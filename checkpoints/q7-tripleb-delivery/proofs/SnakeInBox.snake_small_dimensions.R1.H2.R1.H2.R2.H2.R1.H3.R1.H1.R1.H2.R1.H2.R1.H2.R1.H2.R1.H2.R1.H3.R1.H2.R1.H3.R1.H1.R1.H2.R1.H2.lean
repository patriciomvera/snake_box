import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1141df)) (.fork (leaf 0xf21a433849) (leaf 0x128649276))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbfd782ee)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf55e3258)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1cc2a853)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xde13c1780f)) (.fork (leaf 0x14224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x118e2a26c)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfcdf225c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12789e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec4f89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11361f26a)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xd5da4346)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2644a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1328b4)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021f43685d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xeddd4254)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1398c2)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce39471863)) (.fork (leaf 0xf61b435863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc357f2fc)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12e82c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63cc59873)) (.fork (leaf 0xf21dc39837) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023fc4087f)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110619430)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c436831) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a22c448889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1318b2)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe9dcc252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcad8e240)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xff5f73ec)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x115623444)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023c4778ed)) (.fork (leaf 0x1e61ec39833) (leaf 0x142854))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd9dac248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x14624c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e80c)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x4f01e)) (.fork (leaf 0x19623445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf7de825a)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d439855) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12681c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf61cc35863)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbe15c0f817)) (.fork (leaf 0x16224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1035ff3fc)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe7dc838e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xb0d5a2b2)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11ae2e26e)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x120810)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11620c05803)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe35bf24e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3945a8a5)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114621440)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x110a1f)) (.fork (leaf 0x20220438841) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12b826)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb8d6a236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x73066)) (.fork (leaf 0x19a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfb5ef3dc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe05b9370)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17a2d44e895)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11161b434)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc3a873) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd45a1246)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1a625449883) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x106605262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021f43d86d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a824)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb4d62234)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11ee36270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xe21bc2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10813d) (leaf 0x121892)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11018f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x130830)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11762726c)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4768e9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xdbdb024a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xda1ac2684b)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x15224444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126645274)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12d82a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x20238440861)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10de14426)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x122814)) (leaf 0x1161ab))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224447889) (leaf 0x154878))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x102dfe3fa)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe75c738c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1378be)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc7d8830e)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12f82e)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c5d89b)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x113e2043e)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3946686d)) (.fork (leaf 0x1e61d439863) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x124818)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10960b264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xee5d53a8)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x101163) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4581300)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6a054)) (.fork (leaf 0x13a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfadee25c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdfdb836e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e88d)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110e1a432)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x123816)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x12e25449883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x105e04262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xeadce252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11a804)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce38c63867)) (.fork (leaf 0xe21bc3584f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xcbd9031e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15222414809)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xffdf83ee)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1368bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12589a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x133836)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023fc7e881)) (.fork (leaf 0x18628c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbcd722e2)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643484)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x107169) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x5702e)) (.fork (leaf 0x19623c45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf8dea25a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21dc39867) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdedb624c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023e440879)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10fe18268)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436869) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xee15c1b817)) (.fork (leaf 0x16228448889) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x103e003fe)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x112a23)) (.fork (leaf 0xf61ac2d83b) (leaf 0x149862))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11be3026e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc9d8c240)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14620c11803)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfedf63ea)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe3dc024e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17a2ec5a8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x114e22442)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x114a27)) (.fork (leaf 0xf61cc29833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10a60d264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14622c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf05d9256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13a844)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61ac3184b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc658523e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744888d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe0dba372)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be35c4f897)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13583a)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd55a3246)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x107607262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021f43a85d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xecdd2254)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb5d64234)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11fe38270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11518f) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3945a875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6a8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x117e2826c)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x103145) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf61ac2d84b)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ce12422)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x20238460881)) (.fork (leaf 0x15226444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf45e1258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11d88a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13b846)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x116a2b)) (.fork (leaf 0xf21a433829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc05792f0)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf5de4258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1438d6))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc2b853)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcf597242)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1540e815)) (.fork (leaf 0x16224447889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe75c7250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc6d8d3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13783e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc758730c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44e88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfcdf23e2)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe25bd24e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c4f89b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x113e2026a)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da394668ad)) (.fork (leaf 0xea1cc31833) (leaf 0x141852))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd65a5348)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2744a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x108e0a264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b866))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d5254)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11b806)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc3d802fe)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12e8ac)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc33837) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdfdb824c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2b44e88d)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x110e1a268)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x105603262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x102a03) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb355f2bc)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c63867)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcb58f240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215422815) (leaf 0xffdf825e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da394668c5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13683c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023c4778e9)) (.fork (leaf 0xe618c29833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12581a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x18624c41803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbc5712e0)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13c848))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5602c)) (.fork (leaf 0x15623c45883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf85e925a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ea1d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12689c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c440871)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1348b8)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x108a0f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a224446889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x103e00260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1f61ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x129822)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xb155b2b4)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11b62f26e)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120890)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfedf625e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe35bf37c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x114e2226a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1121ef)) (.fork (leaf 0x1e61ec39863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd85a9248)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x109e0c416)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12b8a6)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb956b236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61bc3584b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x19a2b44688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf025c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x111e1c436)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee1d439863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd4da2246)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1a625c49883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1021f43d85d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12a8a4)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb5563234)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13a2340e80d)) (.fork (leaf 0x11318f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1308b0)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde1ac2784b)) (leaf 0x117197)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc60881)) (.fork (leaf 0x19224444809) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf3de0258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11d80a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126e46274)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc157b2f4)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x4e01c)) (.fork (leaf 0x15623445883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf75e725a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439855) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xde1ac33863)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x122894)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf61cc3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe7dc8250)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11a62d26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc8589310)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12f8ae)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394568a5)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11462126a)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9611421803) (leaf 0x124898)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10960b414)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x2022043e879) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xeedd63aa)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639471863)) (.fork (leaf 0xf61bc35863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x72064)) (.fork (leaf 0x15a2744688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe05b924c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3345688d)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d239464869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x123896)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13625449883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d875) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xeb5cf252)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb4561234)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc3582f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x121812)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19222424809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1005f93f0)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x116e2626c)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61cc31833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1338b6)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023fc78881)) (.fork (leaf 0x13224444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc357f23c)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x5a034)) (.fork (leaf 0x15626c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf95eb25a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc39857) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023f44087d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c436851) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd1d9c336)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a228448889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x131832)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1181f7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb255d2b8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11c63126e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xca58d240)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x18620c21803)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xff5f725e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x14685c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1161ef)) (.fork (leaf 0x1e61ec39853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd95ab248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba15426845)) (.fork (leaf 0x16a2744a815) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10a60d418)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x18622c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf0dda256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xba56d236)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a8c4)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc6d8623e)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfc5f13e0)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12781e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1358ba)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf61d439833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd5da4246)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2644a893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x132834)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1021f43a83d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb6565234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x139842)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe6dc6250)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10c145) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb215c2a853)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf4de2258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b8c6)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24327a1c9031e3e059a6cec9090222367408b4f41810201ea79fc90b0ca2264c3274f3d861e0d8c141835a9e7729145238f198ade243a789c09712213c565658efb15993c8e5748aeb1e3f24340b289109e372b644ae8ada9e2f2bdc7818af89e4b168406789129e6f2adc55a8a8912b22a2a798ca9f02122a8279ccf3915622a7c5508f2b1e723cbc7908ab11e62297c5378a811e723c847968ab11e622acc54b8a9915122a2c53e8a6d1e6e2972795ca7312ae29d2798caa1153e29544a58a569e733ce47988f2114e23cbc5318f2b14a63c9c5218f251e2e3c6c78f8f231e2a3c4c6ba8d7313a53c4e78989e09e2b3c544f74f239e4627e278fcf1f140d3c6e78d8a169e2f3c5c5134f259e4a28d2798cf211e5e3cb47938f29150a2a1c5398a7514de297c5308a5514ae293c51e8a2f1e623c7478c8a0f1422282c4ff8e5d13f93cc650f8a191436042c7984f399e423cbc7968a9b153a2a245458f35150229bc5308f37949a29144a28a469e6b2a2c5448a7312a629d2799cf3313f63bdc4fe4f339e3227fa798c5d312113c865328f0114cd3cbe7968f2b14a13cb67968f2f1e423c7478c8a211446286c5078a11141627fc72d89fc9e5f3ca45184f2d9e4e28fa795cf2b1e523c945194f2b9e4e2902794ca291dfe28aa793ca371df228e2792cf171e42289278bcf1b1e2e285278dcf1f1e36281278fcf231e3e27da791cf231e4a35cc6b889d09e4b3c4c4ef4f239e2a27b2790cf171e3a284a78bcf1b1e2e280a78dcf1f1e3627d278fcf1f1e4235c46b789ce9e433c4c4ee4f1f9e2a27aa78ecf171e32280278bcf1b1e2e27ca78dcf1b1e3a35bc6b689cc9e3b3c4c4ed4f1b9e2a27a278ccf1713e23c6478d8d6b1ad2272278dcf1313ad3c6678a89e49e2f3c5c78c8d6d1ad6272a78ccf1313b13c5e4f38f159206278a789c8ff13a93c46004899100153c3e004898f00153c36004898d00153c2e004898b00153c26004898500153c1e004896d00153c160028937000d3c0e0028935000d3c060028933000d3bfe0028931000d3bf6000892f00053bee000892d00053be6000892b00053bde000892900053bd6482890112453bce48188ff12413bc64808905123d3bbe47f890312393bb600588fd00113bae00588fb00113ba600588f900113b9e00588f700113b9600588f500113b8e479800a9dc323c40054edf91de002a76ec8ed00153b6e469800a9db323440054ed790f2002a76ac87700153b4e43a800a9da321cc0054ecf90e2002a766c80700153b2e402800a9d931c6c0034ec78e32001a762c717000d3b0e38a80069d831c4c0034ebf8e22001a75ec70f000d3aee38680069d731c2c0034eb78dde000a75ac6ed00053ace37580029d631ba40014eaf8dca002a756c6e300153aae370800a9d5318e40034ea78c6e001a752c635000d3a8e31980069d4318c40034e9f8c5e001a74ec61300053a6e30880029d33183c0014e978b1a001a74ac58b000d3a4e2c480069d23161c0034e8f8b0a001a746c583000d3a2e2c080069d1315fc0034e878afa001a742c55b00053a0e2ac80029d03155c0014e7f8aaa000a73ec551000d39ee2a780069cf315340034e778a96001a73ac549000d39ce2a380069ce315140034e6f8a86001a736c541000d39ae29f80069cd314440014e678a1e000a732c50d0005398e28580029cc314240014e5f8a0e000a72ec5050005396e28180029cb3001c28080049caf001c27f80049cab001c27e80049ca7001c27d80049ca3001c27c80049c9f001c27b80049c9b000c27a80009c97000c27980009c93000c27880009c8f000c27780009c8b000c27680009c87000c27580009c830024274800a9c7f0024273800a9c7b13840044e3b89be002271cc4dd001138de26d80089c6b13640044e3389ae0022718c4b1001138be25780089c5b12b40044e2b88aa0022714c4530011389e22880089c4b113c0044e23889a0022710c3cf0011387e1e680089c3b0f2c0044e1b8792002270cc3c70011385e1e280089c2b0aa40024e13854e0012708c2a50009383e15180049c1b0a840024e0b853e0012704c29d0009381e14d80049c0b0a640024e03852e0012700c26f000137fe13680009bfb09ac0004dfb84d200026fcc267000137de13280009beb098c0044df384c200226f8c25f001137be12e80089bdb096c0044deb82fa00126f4c17b0009379e0bc80049bcb05dc0024de382ea00126f0c1730009377e0b880049bbb05bc0024ddb82da00126ecc16b0009375e0a080009bab04fc0004dd3827a00026e8c13b0001373e05580049b9b02a40024dcb814e00126e4c0a50009371e05180049b8b02840024dc3813e00126e0c09d000936fe04d80049b7b02640024dbb80f200026dcc077000136de03a80009b6b01cc0004db380e200026d8c06f000136be03680009b5b01ac0024dab80d200126d4c0670009369e03280049b4b018c0024da380c200126d0c05f0009367e02e80049b3b016c0024d9b80b200126ccc02d0001365e01580009b2b00a40004d93804e00026c8c0250001363e0028023000d36360028021000d362e002801f000d3626002801d000d361e002801b000d36160028019000d360e0008017000536060008015000535fe0008013000535f60008011000535ee000800f000535e6000800d0005) (ReplayFast.packedGroup 6 0x3c845638ab5159229cc79a8f3114ea29cc55b8ab5148a291c06c85b7120d3cc65268a611e6229d45398ab7156a295452b81070b8e2422798ca6f14ba29b45418a971e622ab27bdcf7b14fa3dfc79b8a929efb3dfc79b8f7d152e2abc79c8ac89e372c1458750f396462c848798b111e362c4a879cf8715c63e3c7cb8f29960a2c327c3cf871e523c9c55790f31efa2a62794cac51e4e2aa454f8aa115862adc4ad8ab49e4f43cc54a8a931e6a43d67bc8a78a1e73de47bd8a7e9ef33de487990f51e4e3ca48788f32a1eb3cec52550f3a1b2296a878c90d1436014c50c50ef97a23c1c5e950ed98163c1460650eb98320b1460d50e999720ef465d50e7922e34344328d0aa1cb245c69b90ad1a693dd66ab8f0f1ab1438e6af8f111ac13df67bd8a831efa43647978a5e9ef73dec8718f3b1ee9438e86c8a5c9e7729144878a471e763f6c48350e183da244286fc90f11624376312867ca1b705640d681a6a1b329547898a56a1af1c843f585190e7d435648681a11bb6068a869c7eb0a461c7c39f50d1851a0af413850cf8d06243a866c6250d05432e48b8ec91d822082864cf1f1e2607b2863c58f0b223bc2862c917104626d441250c38efe2452860c67b121d42fe0468ef2a17b2e245c58691121d3d5e18e8f56a17707dc48850b9a15a245a85bc47f123542d61a98e0706b142ce14983eea163242c2198194a15f193448550ad917a243a855c9090bca3a24854c5ef1de9429e457880b114542962e08906a14702e405e8eeea1430f841ef8eeea13f10b42188924a13b0ef417b509b8e961d4477a5099922a1bfc3f1875d115e425284bc9150f0626d43c24e899212179474485e0a12b1e0448a5093903e245a848c6050c0e249a847c84f109621244268ef50bfe1804493508d99e22144679508b8f621ed477a50898fb226943ed5087858a1092842c42712f61082841c3f712c20fca840c91102b608040f7507f91c21dcc2d887d09f573eac20f507d9712081c5c5507b8cb6197c4935079921a40b4221901105da068470290779bb63bca7f4c7731fd141d6489863d0cda1ab2839c8c512323f6448850718e3e3bc2836c77120d941be69e84ab1a7d41b638f87d2a0d716643b987d2a0d3246421d8424a0cf1b0c35650298fd640a282ac95f034936462c988e5041e1ac26cac90d1b2a364482a8da72059419659f8b54a0c717c42f99022a0c3046448450559b2a369c6c89054a0bf0f4c82ec43b083d416e3c38914a0b30f4c82bc43d083d415648689712029414e10c8912a0a3111c179504f8c7a413630d8614a097347c7858d20a093259c10c50479212091408d50459226090c800504399260da464a50418236242281fc31108fd40f64848947022940ee44e89b1114540e66368c7ea06f330c7848cc4a057350481550358dfe245a819c3d308f140c64c08480a05f244c2cf88e10d6140b622182f0a01f403c6a5502ba01e3522814c4cd09a216543b487d6a04f212c4248926a04b16542de5023918622fc49350219086246280fcec51d921cf280ec9070d86164c2de501b8e02245a753cea71215406648c883f138e210a80bc58f0ab93a9e7538ea30c91405622182f2a027167c47087d6a02324342218fcca01f35147868d46a00f401c484500d88762462805c66f0cda3bc27ffc76f1ffd402635789b10d69401e2f0899f0bc53fde7fb8906a00b241c36185930b75400e2cc85baa003244c0e98fea9fff1db47784ffd835224327fdc863122d3fe67498ea11de93fde2dd899f0b713fd65c481fd17153fce48386c31fbd3fc643189169fdf1bfc457881e9fdb086c4894feb842e244a7f4c7711de13f9e78684b29fcb244c125821e9fc7087c4894fe188fa246a7efc9070fd6167c2dd4fdd85660ab47774fdb810a15c448a4fd9921a058c21e8f449f770ae47dd4fd782c60fba7eac91b0cd23f4e459889a9fa30d9c1b18ef29f9f0d9424a83569f9b068c4864fcb923622a445f8fc9923622844e1889c9f8f206440d8ef09d6f3adc778880f122d3f162df89069f870f4c24e84789f7f1ea47df4fc186520cac7774fbf8f563bd27dec5c3120d3eee15a8eee9f73047c0908ef29f6f244424f809303d93ed624f84789f671d543ac8ef09f6311e47d7c32506463bba7d6c91103ee258c0f94fab902e245a761c9150f023b0c3c14fa9891619f27d3c31b06323bba7d2c7530fad3e8e17d83011de53e866b38d769e8f3d1c5f54f9f9e8e2fa27cecf4717cd3e6e7a38be49f333d1c5f14f179e2e2c0a7cbcf1716013e5678b8afe9f273c5c57e4f919e2e2bea791cf2315e93e3e7918af29f1b3c8c5784f8b9e462bba7c4cf2315d93c5678a8ad69f0f3c5456a4f859e2a2b4a7c1cf1515a13e0678a8ace9eff3ce45634f7d9e4229ba7bdcf2114d93de67908a6a9eef3c845344f759e5a2932793cf2714793dce7938a3a9e533ca45174f1d9e5228b2799ca1f1e663c745084f719e6628327b7c9050a6d3db648285349ed724142994f69920a14c27b3c9010a513d9647f827a9ec723fc0a54f6191fe05227afc90300a93d7648480951eb70eec0884f598b56238435b4f5786423bba7aac43b05260bb27a9c5f90bf6249a7a8c9170df621344114f4f8df6213438e4f4d9df215943af855c9e9704544844f4997fa0a545ff4f4797be3bf45f04f458342)) (q (ReplayFast.packedGroup 6 0x3d1a7cfcbbf1f3d3e765de8f9ca1df2ee47cd4f99a4723e648778bb722362f1a877d0ef17a948e65d09237971a48d65bc923396c648c65a9922f967a3e065948f89a1e22c527c8cabb21b143c687390f11f223e2456e8ab91f0143c65828b06a1cf2a8c7baca7715193dde5058f76a1c728247bb4fa19f42438c7ba8d5ca1c7438c6b24fa19f42439c7ba8d5aa1cf438c6b1504ba09634748738d12a097412c6934f719ee2346c8738d109ee3412c6924f1d9e3a34648738d0e9e3b412c6914f739ee643a46604f73a06e332a79dcf3b21d232fa79dd03719913e0e7c18f3b1e92302279dd0ed182d3e0e8758c249f173e2c7c18f49180d3e0e8768c149f1743ac6114f8d9f1a3e2c7a48c049f1743b46094f8da1d630827cacf951f1a3d246014f8da1da30427cad0eb183d3d1e7a38f9522362f3a7cad0ef17b93e7e7cf8f9522362f327cad0ef17b53e767ce8f9522362f2a7cad0ef17b13e6e7cd8f9522362f227cad0ef17ad3e4e7c98f951f0a2b847c64f93960a2c2a86cd0d91f263e2c7c18adea1b32c145844f779eee436479d8f731e3a3dc4878522d8c4e243a915c3d91232204448b52299a2a111468b5227902a187433491929b2343e46c84fb19236126c7d852259236127c7d852239df605740a152219df215842ae510f9232126c88750d19dfa434290fcef9015e023c03d511392262384889504d9df64132847cef9012601ea853d0a712354246424884b2122423a90ecef901020c4c03d521b9df6057c0a15219918a24644638fd71221485e87c86d8a03f246c1938fb49e9f3c147a74fc39f86246a87acec51d9243d480f521586b225d41ad52138b62198c7a652119b9236f41ab520f9b7e37341ab520d86ba25241ab520b920e16f44cd8fbca4131f4c4d187daa40f246c241896b08f940f681e9060a013402448952059e0202b2901c4811235480623c891aa3ff120c48d51fd87de24628fdc681121d47e633f890ea3ef1a1448751f59e0e1b9a8f9c653121547c619d8914a3df3bf43784f0b9e1621ea8f6c821122d47ae41f8918a3d3211c48c51e7908224628f2cf050e39478e41e8918a3c3211448c4f0f9e1e138a8efc0ff120d47762dd8906a3b716e448351d98b7a241a8ebc6b1122547563568912a3a73c7c482862aa3a33bf413851cf9e2624142bc51cd8f0624528e5ceff0aa547267848808a38f3bec0a151c5867224528e1c33d1229470619f8914a37f0d0c48a51bd9e120f428ddc341122946e6781863aa36f3be403d51b581f2241a8d9c103120d46c607d8906a35f03f448351ad8202241a8d5cef7005d46a60d2890ca34f3c1415551a587e224628d1c3f7123146861fa8918a33f3c0c0bf519d9e16115a8cdc19b121546660ca890aa32f065c48551958332242a8c9cefb0c2946460f88910a31f07cc488518d83de24428c5c1f5122146264118916a30f209448b51858c9e242a8c1c64912154606328890aa2ff192c485517d904e245a8bdcf0f11d545e644e891aa2ef228448d51759132246a8b9c6b3122545c633e890ea2df207448b516d9146246a8b5c89f123545a644d891aa2cf044c4845165822224228b1c47b1235458610e8912a2bf179c484515d9df215728adc5eb121145662f08908a2af17a448451558d6a244a8a9c5e5121145463578912a29b1aac4894f119e2213928a7c3fb0802249287ac9b90e853cae48b8863215a424a897c03d0a4e242a7c2cf85225e2afc5608ab7156a3cdc795912f157e3cdc55a8ab7158217d44848aa1154a2a3c87a8a731e4a29d2795c907024e242454f8aa5151e43d4793ca730b5e29d2897d12f1e4e2a8454f8f2b1e4e2a7c8a7912f229a43d45488a771eee436479d8f731e3a43c47b88a091276282a8a7cf27153e44bc4838a8b151e453487a4f2b95122a3c79590f4a29b29cc05b8a74a0eb244c3619074a2970d647e8836506c206f40e08924a293064c4855147857a0b0c7774f219232129448c81631e41451606580c71ddd450e48386bd0ada3f128a0c90d02ba3d1280ec9070a46407289fc7d113721f5a888c427084a239c4be9110a27b24340ab81ad1ff944ee4848251009604427f7cfef122d44e678884c309c944de08b8908a26b1ebc3d98926a267109c4be8424a1e343c450e4f279e4e2aa2872d0e51a7544c68728d38a25f3c9c5554f3b9e76292286cd0d914b144b6488809504a24382895c9150dfe1fcc3c05129989e0c0c628512799261eb464a5125a1f20f042ef8112a2471fec48451218fd641b43e987211de1447e16282bf0fa544767828ef2a2372f1487c8bc2a2332e645bb8b7ea22f241c07d894f01f1445677e830f21a1444e2d586aaa2230b143e8510f85260fda886c16307e9442e6e88f44a21310f48805107834e2432882c15f1219440e45688a9124d44062138979083d43fe25290e0a1fb110c21450fb8a361cfa87cd0f921f6095c48650fb8dae242287cc9130492244287bc913044e414a799c1dd03b63bba7bfce731cf61cf2798c3790f5a245279ac3f312313c8622390b29e5f3bdc2894f2d921e1a144d486809e73243c4588f7b8c3a19f27bec75f0eb63bc278ac9091e96252408d4f2386ca0d844924f17989e0c2c6284f1b8faa26f43e84f0d9e1a25341a284b2a1e743cc78d8f171e463e1c5738f151efa3dec79c8f2d1e5e) (q (ReplayFast.packedGroup 6 0x4b4475490cea72f1d143a38525272645229cac9070d92148c7fb539390ca245a760c7411d821cfa9c8c52523554e3e486804f121a111c0b18f449d4345c475091faa71b0a3c8e8538b806a46aa9c4c913044e3fb29c3c24b12114e168fe91a105164e0e6f48ef2a703202c8bc5357a6ae1d1a9bfc3051de54df6047927aa6f7244c1218feaa6f31bcc8f753779672070c59d50d9964e446a79bcc77190e325a7c3cf871e6e43629bac08325454d4e1139353121d4dce871912f1eed4dc66178c429b472ce432b8b3aa41f477c8d8920f1b463bca9b7cb39036a2cea9b6cc9306e2325279ac9191e6a25cc8d0536b9216187c32b9180a6d3242404a9164a0c3418485a8fb8a6cf0484484508b9926422c64a4e91a0b63a4484a536585820aec7775363839e07447775361811248129afcbed20362fba9aec8c5095224629adccaf252232c29accb890d1a2e2a9abc9970e894d56311884f22dd4d4e312890aa6a31594778534f956e2ad409981351de54d368c98ef09d473a8c867534b9212092c8b2534998f64d1e6458c9aa68b01f48db5343857e4c3a9a0c91304963faa99fc04f25694cf61229000a67718747784e75a2fe39d48c0533999b64cde6748cf69e633cc47795335a47643a4807923d1f2e40ac7c2533396d22dfa998c65d23054cbe21e841ea65b15ac3c4532b920e147c3a093071cf6266485253298ac64572993d0931d4645f2992c6ff26471cfc73b8746a643147c2f790a4a63f24242f6857522bd4c7648a86ff1176425298dc52310c61cfa98cc57722b94c5e21a8428a62b241c3f8852326214c4e2f78ff8a623241c2b686c923b94c3e221841ea61b2444252816322594c2e48a856b25114c26398873322f94c1e73d8e7723b13a3e8b88e8f219d4c1648385ed0ace3f12981c91725864b42980d20125ff127c48852fd817602fc77752fba3ea1ada97cc7e10fde409a97bc917230e4b0c73992f59cf2460a979d19112be463a978d2b9220d4bbe311885922dd3b6676c8926a5db04e409b8924a5d745344d591d69e5f146479752e9920e4244961851d24154b9e789809522b14b961d980b5071947d631f863d1de13a5e74a8e9723e94b8e28d8f2ea5c3057c8e352df9e063f4296ec9150aca22ec94452db8b56241c35e85ed0ace1fac7e2529fa28a4a7a96cce8b1d26457a96bc91711761bfc8f652d58c7a4132944c9150dfe4a22969c9070ad217b47e252d1922e45f48c386fb0c463bd2762d1871d8a424a967c7df0fd2409a966c80d101e3bc2965c6f723dd4b2624f84ab22e94b1e0db81bd1fa14b160e79222a58721344278ef4a44315cc91052c1a4560f4c48b88b122d14afe04292bd9e32241a95dd0f90486475a85dc9112316253485d5055921a41547e652b9847a094c49252b784ea474295ac031017e46aa6e9cdd51ba64802959d1d503a62442958c91b093e4804957c1d903ae3bba956c6d30d72475a955c1ad03623f42954c2270466475a953c15d238d4a961ee83db1ddd4a8e0d681b11de54a86066929f87660e3294ec243044e0882841d08312314a6e8568916a53306c48cb52979016245a94ac03323554a4e2d2915ca5230e8c3f98914a51f0b1c1648eeea51b204c40a8ef0a517326c64e9043190e31c463b5289922a1f8c84a51b3920e46cc4a191aea50f31d4644528598ea3212941cc5318cd4a068758c3ea46330ac61f50ed98563112877d0ef21d948ce5c78ba2a46b2e3c5d4523996ca2dea7cccb6517013e067c08b54a1e343c45984f95962e2cc27cdd0f11655446e58b8b2a9e933d2488d8c549e9343ac7a48c40a1d743ac7cd8f951f322fd2875d0eb18593e6e91b8f9b24722eea91bd22f246e2e92917d22f246a2e42917d22f24662df2917d22f24622d9a917cf81245e2d5a7c0cf891f022d027c4d0f11f122cb27a0cef91afe3e9c7a050f19f2243c458c527f9af635e477b804d1fba00ba93ec3bd0ffd49ee77c80b90102074403d50178ede158c77c866b0aee405a827cefb102a19b482752798dbe15ea93bc8030a7949d6436853aa4e72334316527191d214e2937c25902d149b6225840ca4d7112c0e650e5889605427bac4d50395439e26a80569ef3134c0a64f879f0e3de286ccf87154a43648738abc9f233e1c7c88f75154d412e82590e4a47f412c91f523ba47648fa934ccef19f9499e6778cfaa4cb33b467d526399aa3382930ccd519bd497e6558f72a4bb3244650525b991e328292ccc91193d495e6478c9ea4ab31b4640525398de31fa928cc4b18bd493e6268c60a49b3e0c61b4f47975e3d1a925cbb11e8d49265c38b9aa48f2d745b850f3a1e62d32922d0f316953de65528f909f0f3e1c7bc8a7a9f0f29dc5484fa19a9e3e827c2cd4d1f413e3e6a78d529f2f35346a95243a4862cd2794d243166543ce92190f3166d3e4e7c98b1aa487490c7948f971f1e3e147c38ae4a4873e4c58f52419f262c727d0cd511f41403e6a1900ea1cb34cc872523f9a624392898cd2f226148f66969130a0973424825523b9a0e412a7b8cd051ee143a66818f709e3b340478e4f73996e3dca79dccb51e7540de659903721d232f281bd037198d446e61e8f49a1d630a27c1cbfb1f053e2e5fc8f8a9f1b2fdc7c650ed97e63e52875cf9921d643b45f88f49180143b68768c0ea1d743ac60e4f479782) (ReplayFast.packedGroup 6 0x22c494688a50dee4cd48f68295105a47f2a36d46d1fa2519c8e354318b3e51fe3f587d2a8f7014483c52cb8e3e4b2a720c70923f952060e281c71e454afe489947d23ae1af495f9456a8bb3bec26284c71226239c25a84bd08d611c420a840f28ba242ca3a91c706ca5204720947b28fe4bac2cf85b50b56241c48494311c4a37846f78fd11b3e3c52712d10704822432a40c9131e46389c48b9481288e16cc2d88e251de15206a3e92eb0cca243aa3fd47d258e2432a3ed0f9220d51ee332890ea8f3094448854779222488c4864e258e3e4cd47918e25052a4a6272ec9171de24a3472e5475a8be2432a39c9130d7619944838ff30b3e1fac2b191d520da47d2a38cef11f8e1c1c38f91eea8cf054c486545da8ba519c6e8890d24462442a33d1c70306243402491a8a8bb51b48e38fd102a62432a2fcdd12446244295fc037120d51be2638913097a11ac238946f081e4afca2f945d27a62434a3394711226243c35e86c1120e00dc8cd8dd1009246a2a38d46d238e054c7e852bf898e244c48593d3257e517c86f8916a8c3011c176545da57e517448692231221519e0d792a306ee0dcc84f5451a8a2243a8d7c2511e895196486922312214a6617982f7213a24fc89f94698b562422a37d2bf098e244c235847128be51bc2359469098a131c48988e71df6517c19892bf096a12f4162841b121e4a6448394650b6a16ac4848121235e519c86f8916a8cb3bec95f891328be4a644839465121e244c485803728c2515c0e281c71e4551a6a348424a8df51bc48593d321be245a7f9c9070a463fcaa37d46d238e3f440a9890ca8db05147e8546b9016231445253678b3e16ac9b38906a8d3110c4865467920e4afc4858037236608bca2e9197038e3c8aa2ec90f028e51728d7c9070d761b044858037235d519695f891327a6437c48b54639b3e441aa30c90b23ae243487c81b1232e37448835299921e244c2cf87eb0d7a41b483587d323aa3bc4440890d1cbe18fc8b88fdf1216512c07a9298a8bf1994487545da2e2516e4588916a8b3512c8cb54578d761b048cc5455812a459aa29d02f21f23f32a28c66521bd513e0aa91c6a89b3d2c6df9164a89748b448b54498eea3f6c8e054478b663fa2a1dd43b1b3a511685a8ef2a88702dc2d78908a88323147ff88a49d8f1d1c9918ec71de950fe2d39318a87b0754488543b9212047c0459136a873246c0e98fb4a86f0c3406083af276550d61dd809506a542a62f690a8a86722c448b543182460494492542f9c2a3bcaa16c90b122e1894433917ea43b024c90e542b920e165c7e2542989a2131c8b454279f0e3e449da8a9e9e57245c37b8f2aa38b24548e2897f23e150963f683bd06fa1f6a6f6cdf31bda3f32a11c90d02b206b48d450eb9e063bd27c9d173134a455299ad28d259548a648b922919d649a49fd9334a6e74dcc593890d12162c4c9b78f93165e2d0a92fd22926694d6e9ad925e9e3b48a478e5037a6b640da920d373248143be9af90ee9eef4dcc9af8f7721d631127c6d35f1f1948be9b98f77245e2ea27c5d35f1f1549369af924c9e534dcc7945421a6e63e4a878cf7726e643c2921d37324854a067bb937326be4a027a4cf7726e64d7c7a48c669f373ddc9b98f9aa46f4dcc7bb9236a4c73ddc9b9922f17453e069b98f771f013e269b98f771f113e469b98f771f213e1e9b98f771f0d491e9229246a47748a491d504ba452412a91fd229247d3dc69148f70a1d348a487450e3a1c6498a930d0e324c13cee9ad8f3a9ee74d6c6568f72a83f438c668541da1c6334aa0dc7f522f550660b091c69b4b45246d29194a82f2464a0ac1632315504e88c8b5f16d15046347868d1de9503e1de87fb05260d4aa06c909077644dc7a58091009a3bba8efd1ad1272477aa05c43d02be3d129c0c8af270142be48591f3134e42baa04c443083d4e763f3939c9fb73f6c4875407894a2442a02cab70bea2ad279bc91518e6410c79b5403922212940b1918ca803202c9619186a7ff244c9fec24322c14fee67b8cf9211a339467353f98dfa3bd29fbc90b0a2e4fd6364917ea7e733c49e08cf2a7e33ddc9b98b271f014fbe21993ed8842261c21153eb85fa0bfc49253e98e424f9e3f187d2a7cb10cc21253e3921a090c9f0c163220d4f7e1218fe2a7bb30ec62d8c5d27b744a462193d9984e30ba9ebcc5718b244a46139230a7ab403c91e902b279d43ce428840912314f361de82eca7a71aec4875245a6e649149e98b2527a24f3487953d39e5243ca9e8d36f1621438e666922b199d4dce56c8917245a2b6a7bbcf7726e6241c29290e2a6b732c4657935b0fee241a9e7cd551f414f367c99242a797246414993c9887647f29e3c22d26a645c29e2c9150ad61ed486153c3808636548d553c190b2215c77a53bf87360e8449253bd874a0e329ddc7ed072a4822828c29320a14ee61de87fb06b94bbe9778916a76f0a2c1b1920ca76b2adc0938ab4a7670e541c653b1922e188c72ec6f721253a067408e5d1de14ebe06180c10fa54eb614983af06b94eae2d385a91de14ea602693a7806246aa9d2d15f1cda45629d1c9171dea4b4437d8ec90e8d3c6678c856d23754c8648385ef0a3e4c849d0c99923b14e7e2f885f3124d4c869908906a73b15b484a539b9b2a01048d55399922e243c7288e550c46)))) (q (q (ReplayFast.packedGroup 6 0x22c4a0054ad824604948a78fb8a95716aca5154a98fc61d749f4906d1de1528e3b487fb227d3cd6179897105e14b6648386c928ad4e9606491aaa7cf1d749f352bf84ea0b7aa24ceef214646aaa2bc9070fd6148c8ec54a58eba48b63f387d2a06b2e24a088b8a9c83242c11391989b4f369c6d591b4a93b52743eb5473812246daa4bc0af01623bbaa45cc9b19ee329c6748f3b26cf507466d5495812a527aa44d489292a4d9c26284c71226239c230846b08ce11bca45949728e639046e89035122e48b4a52890b028a243c45890932726515c486875d2932245477d8fe90e421da448788b1122651247018ef32546110c95f5449a41a0d741ab944112120ef478992ad0faa1fb496794490daa47e448893a525b23cd2a2bc90f1162244c89f945711622294a50890d077a528c462828706b9515e7798eff006e243495194571d1e4f0496194a2a2170a1c1ae54a5a45a218c84988b1121d502e2218f44a8c71afc42f917a9c8311ac238891124462432a39c46708d651cc6e8891710164f2aa39c46b08e2245c40594731231525e9b38efb098e244c230846b08ce11bca2385ab0b6616c4a4b89091de21c7c72084c7122616c477d85b31de2204c48b4e41a3de3904a2f548b8cca243aa53d06d0fa61c848055485a90a4b0aa44d49526ce1314263891311ce11ac233847108de5224332890ea20b25bc8e04f35a7824b0c48c81611e69522648b9489121a488c4885489a91222c448754899226241c2cf948923ae43e488294a72916244c483859f2912475c87c8dd11dfe518c48c922d120e522474792c2a917522c779549d8fa60ef4a4e5463921a10f4a31940aa883246421e91fca94f244c2cf948923ae43e448691d51ba23bec78294a12946213c14394a71cc63fa4a2088a506ba483476f83bd121252943eb54a78b3e529c3b4835d241a442c1ab54a7914a2314870835d241a442aa52c6d325f1442e78983bd121242a48ab54a3923210f48d054a1880e214448c51059226241c2cf8895220a3744a4491d7122e243487c880b123210f4a0591a1220e101c6f294a0a92b131c48988e708d6119c2389495112a528ca4a9367098a131c48988e708c211ac233847108de442c48b880b28e62462a51c9070b3e44146e8948923ae243487c89171016246421e940b234247f48838de51c1252866cf8ef2a20b245c8e3880b220a2462a4dc5b30b623bc2a39d2e11219516e8b2894f22cd51963f687e3238151de48985b31bdd442e44a889310fe244c88585b30b623f1c6e893caa2173744489890d22161fb43f191bf2382406c7ed890f122e4034405922d10c64e4c48c947722e2242c21e91a11c1e3bcc9519464a2171f4c2219087272640d48065465806e515a806c917245a45ba81ad01b206a5262720ce410e0e441448c549588de119c9b384c712263beca4a94470b5624242d985b11de211ac2309497201a51947208707220a2462a32c46f08c2131c48993671df65254a2385b30b623bc4a4b871f23dd4036a2f871f23dd3906a2f8e410e0e4032a2fc2952419525e2d98efb0b623bc42cf890720361bd4a4c5495a6ce3bec26284c71226239c235846708e211bca4a8fe9292e241ca2f94651ba252244878665205e43e448684432216441c02880491bc2242477990e11e264ca47788eb10fa20a1c9dc545fa92e1314263891311ce11ac238945f28b651cc487545b9216516ca4d545fa38e517c486549f86b225c41ab548380924042a4bd4972906527c80d949b28ea242aa4fc46b08e22444911890ca93b0b14a48549b828e47b2a41c46b08e2520c237846126ce5264a4b949b08de11849b39499292e245c37f9474a937242c0a389170dfe47b2a4cc915237e250c8e15483a906471aa3bc91902aa51dc0aa91c6a92f243c4588916a92b525448788b1122d516ea2d890ea0cf244c8fa9066a92b131c48988e708d611c448786651bde242ca4a8147122e47b44d991869bdf391c7218def122552568e3945f1219521e028902ca8eb51d448b545d921251f604a8358a6cf4d9ca3e84c528ba24543ae8efb098e244c47393e9290e3bc2a49c90d28f751eca48c90d0092110c1788dad2021521e48789150eba521aa47c0472079523648b88af101651d2a45cdd11bc6462aa44c6bd121d4af635e856d23b93f6e7ed92bca90f4b7448b5425921610cca1254859dfe3bcaa41d45f121937be35d91f523a951de48c8de5234210f44865475a3da269c8be51ad9dfe0dbc7795425807645229b3c71f28fa1314a2e89150eba131c48988e70fc61f4aa3ec4c71226119c23885ab12122444a3e912d121951f60ae890ca8cf057c8fe545da8ba110c486546d8e0e47baa37c8b111495176a2e946f098e244c47384b5097a11ac2338471084a0ac4212946d1216519c7e88efb122651f4a23859f0b6a16ac2d985b126ce242477d8ef1058a245c43186f7266a0a54a1291ad1b36369c1dd82eea8fb51b448594671fa251f4a3a91c6a84b1fb4a128747008e0c2c177547d92263744487866525d643e4a3e8d9f2215389640992ca9c831c1c72051919222462c4a39190a90324348d4893d220d519e48789130cca519c8e38de128fa4bac2d5890d2352441c49e8908a8db1094162890f28da520448986651df638946e894769c4b471c95f8147288e16cc2d889171de2) (ReplayFast.packedGroup 6 0x56e61c8830d071956de291890aa6731f544e187d8a4a7246c459875722f156d66178c492b6a493c635925318f6495c645935b19364994a7e933924bd56d662493dc9fa7246c3ae8fd2ab67246c470876922e956c62c986bd0d6d4f3e63b8c8d24ba4d6c932923b201e4f3c815923d21d233dc674936729fa449e64d928b224e320aad7c90900a23c52879c8b1121d5286a5090f31de556b6a08890eab57244c9ff895126f5568ead189c526fd56a659c865d16754d669ac890eab4f2e545af9238ab4b4e4c8b755a38ef61de48b7537f8ef61de484951eb9232478c4e291eaab3f1fecacf4f17989e314478b937eab4322bca3554a7a94e19b4a4d559fa7563bc439087d8a3e747cc4cb9180ab3b2444122918f1bba43829e4c919279210ec6ef91a2ab37507488d559988760fe2acbd49b227d56562bb9158ab272384805946aab23091487053c9a7922462826c815209940567d19014a88324640b19440a9572384a55558f81124102ac6c66b1e99562e17b893f05e55626334866b1de1426e627909b18a1561e223958580a20bb2ac1c919088e3f5aac0c90d04863f629fcc90727f2264c969557f812a0ecc1a9557d976a54bc5d95243a4862c9c597557b98ca318c18a8761122955e648788b122e155de2cd8f2ea69b4a349a655758b323d32ab9c9170c4a1bfcab8d16f2adf2714849556d8bee17f477a556b8b262422ab4d29b08ba45daab3ce031c0e46eaab2ce151c1e46eaab1c28523a1558604191b51b9a46eaaafc6650cce244448d849d062e13148194fd7923212747eb555da92e35e2aadc91723da26cc8c355598cce243aaabc051076e0bb2aaac1b3035e2492aa9cc7b19ee322c6748c9b29fa4d9aaa8cb131f2a242c5a18b4526de2c9488d4fed922603041139049922641247f6522d9efa48b2aa7c311299e48b448a533da67a244a8f7c6f51efa47ba942cc971932449c6419284a15f242c28e90aeaa9b0c543ae8914a15f39bc857554b8dee4c6a9fcc9070ad217b4852548d922e22bc9619401291a18849fc554987aa0f5ca7a5547837207047e855458ed21fec3e855438a2e3ef2aa0c91320a625548b05343899a4d0a924d24916ee2e0aa9fc4c721424802a9ec9171162424aa9dc315061a44faa9cc7e30eba1f727c1c90f11623a3a76cd1d91d1a477276ecedd1db1402680491512986246a871c3bd051a0d4a9efd3df12253e36a9691d4a83b242454f8f271f0d4b7e627874f18a142b69818917258642b44d488bb23123d443808ef525be46fa978c90d06ca0d8495592f09ee73dcca0e52619ee649827cecf9d1f193ca67948b46a487490c5a4541da83a438a9afd41d19b93e2e7c5935f1f0630e2a9bcf8b186954d67c58c329e7732a479d54f581a253d2a99d4430b2e2422a98d4430b5e2422a97d52f121e1b3c1198906aa5f242c365890eaa5b510c2d68908a70b4e1448c5079a92241e2a83d28f2a0d53c672894f0a9ef3604a7b54a79362529a9b0cd8d26c14cd67259334a803500448b5417875e0ef41dd95231211543e3f8950eaa070f7ca814f939f26244aa16c4332859513e0a2944ea6bb2444462935d282d4ea605893a8aa57089c116935322fd4c06332891b0cce4c02956d2ad12254a4e331856525253d0648d88af1016226a94ac2b92529443648c849d221935e66bc8f40a71b0af49c654e78096539aa1fc76b287d38963b88e24a5c30f5c97052eba5d6244aa94c6610c3218f48c955278cc615cc2af9292a173530c85c887d216d549680d88ff04f13e569208f94aa471f9c2ca87d6aa4313448b551379212022489b53ad861a4eb2a8fc6f90f11547681390910d8e3f12a8dc8c522d95466459916aaa2f0f541eb8eeeaa2b19948b45513923642848b155118446427aa87c56d2a15543628f8744aa171bfc45d8788aa130f4c48c5507858a1f8c3ec538192361d5c4629380aa07246c91583d52a055416487856d0d92437aa81c9192a0323147e454ff8fb242247f685a30186241a9c6c3d5271953f66538f3aa9f722ec98154f1a9e2245aa7cc04f235553de952938ca9eb034c77754f39d823bd2a78d2c30c4647b2a77c61d232553b648c884d0e0a479aa75c91b099242daa74c3b707193e963f38fa49e4b03140648eeea887510c7928906a6b74d6c93054e781624e9aa72d4d329aa2492a71c053121953863f387d6a083242489b893f20813d9680d8f64a06f325ca0fd41f194a40daa6fc7e3223d537609585f512114bce9798910a9b7241c7e2899321495326a649124a9b310f448c53fb9b1a362c55b8ab5269e04ac4839405121149a648b8cd719b233ac934923b201e4f3c815923d27f643a2a66d4cf0fa61f9ca6654d7916e45eaa6acc4f06123142a69cc51060e313aa67c761299d534678d94cf86222452a66c3111229532ea1890718e4241c2a64c0511219531e48d91631306480aa62d40b1219530e26588e7122553060938603120d509ea1385a314ea3e1c5508a9f280a02cc5448f90a84f241c545944314ea509a8efd1df120d52fe7088ef2a97b2dfc5c953f59216148c9fa54bb81a24a3aa5cc9071516509aa5bd0e92673507499c50dba1b62432a3fc5a328fd4e76459939c9feb245c458917ca0fb41f47fa8924a6c33ee49b054b5a3fa38248d054b3922e188484954b18ece1dac77854af922e)) (q (ReplayFast.packedGroup 6 0x40aab57cc31188543ae3da90eaad5b315cb2f8c76ad57313c1828c50a7af4f5cb2f566d915e59b2b54d02311495a9ea45925ead3b4d9c695969ca17f0d741ac8287217d5a965d38f9cad473bcc7d191a6a85f0d74ade942ead430a341a9569f812a5672b4ecce919ee43a49ea4f5fa9c63d7ab4dc28d23a148de91b90eead33031c0489164a66f49949b3933724bd5a5e28f8740ad2b1bfc4578e90ac7b33c4b1e8cf29eef18948c3528598f2321c9428f77192d4a5602580b125294fc69f88eeead270c7c1cb80c107195a4604a945aad1f1aec48752938aee4a4ab46d129184d4a0e9189282ad17516c48450dd921e22ec86e5689971258c45c55591ab222442905c51d0bde482a9bcc70326f15a1e18f839725c959f681c967cad0b43e48c55683922603349a04fb5863e3ed2b40c68b124d430e37f90c2aa9f0c7caa7567fa87a074c8ea567da4ae4d6ab3dc59f0b2a4cf44844e739ce63f12b3cc19f22c93dee2b688bb1ef559de7999200a63b15b498e5675ac623bcab39d36d1de659c6649836f192956863ab95a0a7af30ec6188c4327ad59be78092a2a35b324c64a936d235a422ab36c6ff212959ae48b8e511caa188ca005669922e1bf4b1350a78956127c8535667933a456ab32cf011de9598eb318912acaf3654b2b5663844608ec8b05281a5024a0ab30c59d0a3247727bbd04318e14fc67d790d0a47b48f48154f278fce1d4cadac5950ff61f62837c7530ff6548aabdd57b20de56d29e7d06f279d3d1eabd906f1e8d49a68379268a45341bc914562fac5e3c9c9f8525fa0de497a941d57b250555f6b178f272afa3dda917cf272c5e48ba92ad57b24a940e6abd9038a1e33c9c87852819e4e58bc9404f9b9e4e3e6a91bcf272c5e48da931cf272c5e498a7c0cf272c5e3e027c4cf271f113e1e7938f86a0cb58bc8325247ac5e491a922d62f248a2d745b9500fa0de403a815d06f2055597eabd8c68acbb58bc5ad565bac5e2d62b2cd57b18d559563f8852523b94c763f8931cacaf00fc8d55163923647fc4b49162ab47164c85485c4ac873b0c7fc527f806a49fab24c08922cd3d26b17957b1e4e30ec7a453d5a0de48fc9ea563da9423c049e0563b842a58ecb1e82c520b958f6b1d8917017a02e410882152c7a2384b24891b1f62531c9c9849b2536590c90089152b921f8c37f928920b6568c0af890cac7b58dca968215018258ec21d8211017202f405989092c7a107c8a389172cae0a4c405965502c22442b2ad6551162243ab2bd3cb02be2432ad1d3cb238e512cad15655ab32471c428944b2ab5594e7e88914aca352848d2564f894a5102b26c61d2a79592eb178f271f3641949e88f80a46b48d47ce563d9236590c24d963d12295926213843d1219545648d88b12a29591e1de87fb06a95916ae4875d2375590e48d849b062254fab20d29b0dfe45f26f5ce151bd63bca6d5cdcd1b5652fab1fc3b91e2158f63f193e72412533c900563b87ae0f5485155f78dfe57dab1cc155028a471aa8cc91b0eba5462b1bc4a5122141be8378910a2332e1488c56358ace551e7fc9632a58f4b1caa38f22ac673f144ca8fbc9d473aa47515631840a24427fcd1711ff247eab17cb4f287a2d42a09cb771706504ab16cc4f0e963142b15d36719d158a672b8e532586245ab13c917109a45f2919d23321dd49ee049831324f539863ec8e6123b9589648982451e4a3faab11c59d0fd61c843ea56219bbe37ac85d561f922e2134a3a561d86b625341ae561b8ff61e7c8ac5619971208045c55617922609140668feaac2b091411380b3098e0882b09d43d1362244c26895aaac234e4c211555987760144aac560f893e44b2aacc44305620bb2a21c2c5261d52e67938909153e50147c44f919e4e3e44a5c4f2794e629d479394431211569e5b58b7f2b4d50f6a1e9559122540fe24f903eac1b1f8c7be9208ab230254ac8560baa6a311ab04c9150fe215b48615607973e1a9c5ce56059dde580e0498352ac031fac48355ff8cc2198c77855fda14643daafdc4c724f13e467c88f87280a2a82afcc5190e421fac3a255f7922a1f8c82d52798866108aa33c919254a0a4ca3351cfa54a486a76dc7290e5647728f0d021136e4782745ce8b1db6473c4659279119d57d608f812b29b543ae1b787b121d557ce2ce8f2eabe30a4c2529434abdf0254af255eda06a57ae7ce8b93174d57a61878eeeabcf379c77955e38622578aaf2c35312fe0d528b6d16d22e9578e7e893b706b2022c7795553a89645227cfc7e71f3d4e769ce89149b9347c46e491be9f3f15b43c44f9daafa3e727a3d57d24922e147a38b97249a2eac9288f9f207254d492b8c4726b6316c9328c6b2aa6497a877d57d21dd5786abe8f9ea49755f492555dfaafa3d1a940d57d25013d26abe8f48a2db26bc8b655dd914e4e7aaedc9151de63f4413b91baabb316543f587dcabaf188c85455d5894a02341ab50eba1d63bcaae9d41121755746187828323a1376e6ed8dd92329573e48982431fd55736065804b23554dd68df91c104ee4dd28fec48709125552887c9190526443c6ef91fc9e1f122478755cb9226131cad555c9862a1d8448a55c7877a4ee4ade94beab8b0f4c2124db99b6a36e487055c382c60fe2ae0cdb51b760d4aadfd4e31e8956f61ae8dc306a556ee24d84a722ed) (q (ReplayFast.packedGroup 6 0x380c70582eeaf4b380c705958aaf4724241dd9690af43110c20f513199064a14945941f1e7644c2bcfce0d217d5e76024979b86023cd2bccc3af07195e5e33286bb2f255e568b589c722d15e4e8ea89a122e53e3610a8f8cacf324248a29678af231af42cf91d4af1f2e4caf052159b5648529a4cc4726915e36483851f0bde4762b9bc9070b365cdabc5c12f1de55de648387f12ef15e2628f91d8aa33246c4709518af0f26ecb04578598b65962720ce4112155e0eb598f0729c95e06263875d12355dfe9c984332efb1bfc39f576daa5e089cbb69660aef7244c0ee80c51fd55de6b308f7caeef42848425775856e5a1abb9cf171e02426a7d0c33527895b6666b965d1916496c9ad96d8adc730ec89496e2a01f403c7d0577188862432bb7cb7f2db62da2bb6c56d120d5daea1e866524013a86750890eadcb498464392652dc95da6ba692c2aec30c7cbb0576796ee48babb2d5e124955d8e14a879506b95d861d9947caebf3a44763905aaebb110c4865045922653d4822575b90b621248be513b9b3244eaa74c0b529d154e61de9538aeb354dc623534998b64d22b7bd6f721355ca63f188e12e51487e0ec921e9d4315b435e8ea0aeaf08c478754739f5e51cabaad0a127e14cb63d5932caea74b349658ef0aea34514a74573da4c25cf2ba7d3930866435aba6c5690f561e22ba5d65d2e153dfe483851f1efe4292ba4c61d2ab551f624f947cae8f3bc4966861d21255d1694d88af298d5d0e48896c1893e075cb60574183ae3f0ab9fc1d91f853e1637c946ca327185c8c94f979f2e3e12b9ecf3b2e115cee24f9602adf33c94b7c556d956e55b455a57398a323bc2b9bc9070fe2146495e5735855e53a27bdc90f0cc21af47bd57339f0e446ab98cc5b2cb95cb618f972ca7fb4ff4489572f956e4bb455a56e5a4be325cb728cf6ae5b126c900572baa163c4c1b4949eae535684a53871f0e0e4cd2b93c36906b15c96613965eae470c447918358a463323464d565fa1da597c61d9230a4ab0224b4556d998ee5b627c5cf25214624248378906a6eb24541cf9374a8cf35fc6bd9466aac3241cab08914a39f076c6bf91ceaabb35fc6c0955ca3df1c7c72691eea497492c7c555dfabbe3e2a926d24b24993e3eaef924ca01f403c7c74f97a01e3e5ab2cd65924a95c86b2c8c7cacbb596463d4f299e525972921d2432cb957865d695e0acb72d14b2d571f89562442aa3d547120d564e3b49592ab8f1fecae35253a4a6246ab0dd61b121154fea9f891aa56750f4959566dacda2452b4cd6991211482e9058906ad2b5a5448a5661acc2241ab3dd5312cf5583eb078910ac2b074cb0a564fac9e2462b2ad655120d59069c99640a07f40fc48d54f19caa53c2a7bcd7d29ed438e3fd90e2a6c3362c9b053359c8e4cd2b8ed52f04695c6ea978236ae3348ac1f1531da63a2452b8bd633120d57ce39095f2a3c3478448c55d184e65742a27c3d7289d3d86a258f609edb538c7b64f63a8963d8a7b5d4e31ed543bea7189050a5d3da6a718f68a50b4a1479b4deb9b9e37aab7dd6fb28315c06b8090eea91f2424090948eade72adc55a96f3269d5afea9a92392d7d472684891c9204d5c564839091258615a4b1951d1850247427a5cfb91e955c4ea97822723a959e6488890907660254b3c913b255d59e648483b31222242412880952cf2583a864c91923c247a446490c8a4c7498c87756d99936321cb6c51d3988e316a74cce990c46474ab24c90929ba5922b88d0e11b82462ab87cb9324693e765bb95a6a3cb3efc96191e51de948be9178f9ca57b4af4483570da4ea1b6ab33c9092152599c855568197122e2c85e9680ae17495c645935b193653f4b84cce31232245c66b908d266d5c1e7df950eae0b41947cc4f9f91763e7ab81c913048a074c7f5570196be498aa8ed51d120d494eac49252ac2f244c2649616adff3a7c8545131a6ce33646748ce719ee33d48749130ac2f074cb0b51e58e0a1bf48f25349acb24d24a7e56fda32a24e48cb502b8d7e45ea8afcf1322bd4dce9b9965aaaa35544b2d565f98b2597a7a4c90d164e4dbc7a454bfa97e0d72b67cab7156a5b3c9a75131a0963c7480791311f1e40ac7d056fba896461a93fc0c924fd5be61258220adef3c0c78b56d1ada22422b7ac08128e55bce782956ca337466ca259092a8b7516c4845691ad222422b78cb89171659d61009674addf09448b2545b812a0944a2d4ecd9d9a3b8c2e7927caddb2e245c59035040a080488e56eb97122e2c10282011f453dbea718f6eadd3088c11056e783a640fab72cce91e764d9a739ce7323b95b36589890b121a2c9c9b796ccadc7310cb6a56e1861a3c8c1ae541da83a3e449d48a88adbf2eacaf056dda6be49a2a5fd5bd1b5a52fab6dcb432cb558167ab9604adb353f464b9367283e49a2b01c3252c055b5e7d794f71ddd5b5662b965eada7246c459866b22d1390601d8e40ada309447ae56cf9e0655b27a9cf5325855b0e5c996c2ad9b446c83256cb9b82373ca4f56c9877a0e1484456c7a25e00ec39f56c585f6469ab61cc43174e3e7461756c182ba44b2b5fd2352af55a9e62d92572cb24d6c63d926519165a9ab5ed06516d55aee04692f2ad73419491c56b7861a5ad67e890bead67313c62892df0e9a249a875cc93192a4db487556b1a262) (ReplayFast.packedGroup 6 0x16cc2d58909241a564c9e4891126fe3bcac5cd8b907764834a358919279210eca308ef2b17324249dc913f0faa224c3b987211de2243430e8443316e54f29b0d36103f6080c492571386c20d944898665122e62dc95188b1101654f430e8625084a5c4c216909f0fd6241c1179873122262ec77957138fa61cfc7f485191cbe241cb8998b8b177055c978558587765612a35c76928d562e6b63919ab16f4e4c21258b59fea4e4c21258b3a8822442a29c9130cca1af4a294ed7865e245c6fc901b1dfa16cc2cf953129364a34483861d2a7a4e4c8ef8123121a3c8c21b8424a423244c90888b112261994906876928d63b5c48c5211921216aca5193b92422527c789890d2546110cc5980492f7e3bcc87c910702ae2442c59d055122162c69bf89109daf0eecac3890ca6ff2434221984aa12b425482d867926fe3b5c8f65299922e16cca4d85b1251a18748f658afa1062432868d0d11bf237dc262875d1dfa11bc23384c712262624a6187e3294e62bc94c85ab1212628448852998fc61d743eb83bd06ba383494c844312194a66489875d0fc61f5c1de95bd25320d4c4878f4d9e261d749f48f4d29523f1c21289170c3a620a94cc919279210ec7aa8ef31b424a62c57d0d1131262bc262875d098e244cb948916b15f37dc4869583122162b60fd9360b15722bc3c787910efa22948ae928cb15310f49f250d188de4342a1dc90912220254128985928753a8e7478ea31de96106c20891ab14f238448d94c311c2458ac52c90d08860144c0654c9a992475ac51d63126c1628624f9434b13f25dc1774fdd84ea3f72764cebb1d92479a7eecfdd2d3543461ef90d0b13b241c041839b026246d26e6cdcd1b7e0d62c4dceef1fba53e2c4cc90701065192c0dd81b1219441648a910523855f76920890d164e2cbcbee58979b1636140458fd106b16256483856d0fce3f12c49c1bb1219624677893ab25c5623e1878291241962361b3808b023e4812c45c56d0fe21e22c44cf9124822cbcb6d8f9cb10f0f5c1ea92fcb10b246414883d52c9d620e9c98feeb103101caad587f99ee4f5687493d4b0fb246c470875d22d161ee29188630ca953a61ca94e8b0f3198c8ae5877921a441ca5a92a2ae9b1fc4ba6587599c620c46725873921606c401b919ab0e310dcc37c42d08454d4630e9350b0db10dc211586ba0ae2462c34c3d520ad619e1628744b0cb0a54b7058639ca6147cad158619f3a5782c2fcb7724c55bbe484808f2ddd5bf6b7e890ab0bb3bbc94795cca7ab48fc9ea923d11ce3e5ac2dc2ef12f60bd2bf8c9150ebe4b729bbcb39167624349bb97f0b0b324440ab912cb0af37646f09480b0ab57241869208a53f0c3494f5853920e2424a4b83bb1212014481e8910ab67246c46295b2b0a33f44a4c584fa87a573c488584d877a44fac25c1b100924152c24c91329ea4d8cae751f9921e22c48fc5847922609149b18feaa9af1f94a6b5845921e610c915980307a655cc48c5843921e610cab9d573122d610e7908910b06b218cbbe548f92322424028844302c640f4a478251221a1274a5a811f306a3bcac20c49d1fc160fe8fa9796a3b7241c3f8852323b53d5e1d78049009e3d5ca17583b923622bcc1d583da0e2576287fc91102c643fa8e5c65d23955f563a697d4b0774a348b458398fc641c49045837ad96463ac17d82f290d60d66f48ddf035560ce1da8499227160c6178982f9c0a0bb2c16c29505d95f8e87c97e2b05702c48d558299b826062be9c1572fa5609e4058918b04b402c8b4582381265edac07c2fb301d608681c9256b03f1d7480f57eb875e0c7cbf557a187c25e82c0ec1571de5606eaaa9106b0334a8c0d55817a7523bbac0ac7532fcd604ea269078b023368cad48ef4a3031aec3129180a2470144891580f850e0bdac06c25122813e164068f84a9670b143f190889d8f1bfc457977d1d8e146c94694b2b01703ac08e5809852a555aab9c8bb2ae5601e2b690dcb00b218c3128feeb007246c33288e11fa555ce48b88632ae560062668422afff128cb1f57fd92361994bfdc8b32f295fe68a98e891ea55e2e48496492f15570e25282932b855fde48b88630c3620547f757f5a0e6094448857f39dde013c7ec57f183763bcabf7c40507fe2492bf6d489228d5696b658ef2aadf55bcad257eba5fa0e5c1c655a18cca5682bf4c2511fb15f9e3fd85ab227d5f96483856d1fe55f8e78f8f44afc31aec48757df92220944bdb57dda1b25f6e9e896daa21f246424d910eaf47242402882512f455f66246815908060fe2bebccff21d15f563a78926afa706ec7fe52e9a5d242442b494daafa33d4477a57cf922e18844279188af9b41c498d57cb8c4242a2be4d29b2125382e7018e0b05e543ee43190faaf8f125c49257c59232126c9e557c386960d2417650fb937a1d7c7be907121f5519e1de84431232519c7aa4f539092212c7a957c1892e58fabdfd4e300a24562bdec093293d5eee1668f34a6935c24a9a9348af7322ecba357b7922212740b190e0af6b1274ae1541592221274a0a57b38d7657fc8ea54679232013c024849b0526519c887909d1f5e571abd8c7e320e21f62bd7cb69297a5a92bd6c43321f943667ca90d92cb55e7e6c7979e9e97242486a8f4aaf571f8c83896c8af53246424d9466ab1f242408f958eaf4f))))) (q (q (q (ReplayFast.packedGroup 6 0x5222a47d48f12214956488825124a942561de84432d9211bc2338471098e244c2628989298642544498e6920b616acb5d98b12a5e519c4058916a8cf519cbd4910f223e1fb41de891928ce0a4ca0791472b8236bc907505bb15e5e8c4885095877a62bcb64901b098e244c332846f08c2119c23884b5097a2624a6190950b564ab43fe87f920b662c43f187e92a5e1aec48a8dc9317262d40419488b16b1f8c48a87e908de5b243fc87fd098e244c2d583bd088662bc80d866508c212d425e8989298662e40409147316a4a6448b505b877a110c80d89130cca16ac95687fd0ff262c4a9786bf20b6244c35d952f20365e7c01b81b1122e466445898729b93110c82d58b98fc624543f587ed088651949638fd1006e01246d39199082a0bc284ad8af2f462442b7ad0d108de119c23898972e2652248a396f4a0b706b48878917204e22c4aad917d27264842c39d39330e55e7e1de891120365e7c85f96b51de624541b8875d1166416ab5dce0d1c064ee2c58c443122619948eb98b121f22444bcf8fef1de65b2cb5d4fef835a3fbac57d6c92036131c489866521a211bc2338471098a2624a6189070b3e5e4435e890d205e43e49ce8e6911261da43f598af058a0b0c3ea83bd212a131c48986650d7a40bc87c890d088611bc23384b5097a0144c5c8dc928a5425648498b10b9e24448ec8e5f1fd23bec8a38fb7012642541ac58af8886109448b93932e9e62ba6e4d0d52295442e86b98afaa7a18747f453e588860ac49f24e69a0361fac48684431226199435e902f2f22167c80987d3223e0ef47348425122e4e4c45898af20da24242eb93292e8e519a94cd2ad204e519a9cec9150eba4e72b64d6c925325b2488596c9121a1fb4868846f08c212d425e87e323e237248df808129124b1c777804f08864154488510b8fd6241a94cc7e312294b763f6846f08c21fac3f1890723e2372404097ecad932434b64875d122a119c3b4846f25ba24241dd98972912131c22180512532241ca2992a32556442a94cc91521a211bc230847129325bd41619298a5bb1314b64875d122a1dcc3b884c712261994237846108e212d425e94c30b56243496e82c5082a1f54aae949906ce4b1ca448f4d228e47d404091c53156037c90e8910b1574664071921d122155764868443122616ac48a8665120e1af48178d91316224442e78fc51fb6470c9638fef1fa14b76486898925ba131cb64875d1102224c2378461096a2624aae9499121a110c48a8425085a60bc488555d921a110c48985ab25b64c84212939326054b7679089109fdf055c8834f4d921a110c3ae8915222643e4488910726fe42560ab8fd0b05f2434221937f31755b262638913098a2624a6196c90fae447c48b88b1305e242484a84c529865b243eb982f12121fec3e9911f122e0ef4263846f08c2119c25a8989121a2444a33880b121a110cc25871f0e42421cc5b842d1e9a62ec48a909926a23fba7a6c9130cca52647a68358a12b241c35e890d260a110ca33842510164e4cbc69302b1772434c5d8fd0b05f5b2426294c30fae447c48b88b1077a131c489866521a211bc23398af120e4ea4c1792ad0ff2177c3fd91d70d7e62e4a4f940f2532246448a880b114a408c37f9094b05f60bca6196c9223e4ea448b90d1292e522477d88b1098a530c3eb83bd0fa6131c489866508de119c390907125ba625caae86ff0aca62ac3c4555d88de118494c9498b05f1314a6196c9223e1f5c1de890d08860144c178f4b04a22442c57c9130cca1af4486902f00a243e483c931d312e37e448c97e9122137ae6f592f2a68b021c9a256c9922e131c489859f120e16ac48496c927524344c578eef29123c0477d949b0b6216cc946955d20c21be4458843327263fd49d89071266a3afc8ef506193125dc4212555da1a211bc2308915253252628efd3251de962be26389130b5624242cf89072a6211bc2388917116262bc8ef8fdb25115b262638913098a16ac484859f120e54c4237847129860b1484496c92aba131c48982c30b56242486898b8aabb55742d885b30cca3beca4d8917266a1e84830555da28e55748db89151fb622cc9448916a0c322c494688a4ad930b0c26389130b56242486898b9098e244c16296c90b5624242cf89072a6211bc233847106a60ba48309859121962e60458091317141868308908b15b199435d90deb15f0244aae51df812246da94cc4712e260d9cc5c571381225572b7ad49729ce5bd477758b9a9123bba868c98921a262e2908d44b0c4a4652c5ccd831afa36049f84df9916251aa868c4c71226243c33290d1122a3bf4237846108ce131425a84bd1312530c80d8df71bf209cc48b88b13172243c8688915122e09cc6fc8df7098e11bc23384c529860ccc90858b9b172362cb89859f2a6216ac94c890712123ee48ef832f07364834a358919315e2444c5697eeae2724541b388b112261994b8994a3293e0234488571392120eec906946b1232561c48658b9922e22c41398df91bee406c48986651dfa62e413a82731bf237dc80d8efd12265c4c2d585b11dae2422b89d71327921c844dc89171162244c332880b2eb60d941b0890d0886421cac298b5316e427c48497471e0e1dcc89f88a50ff240ac76e53c9a7923bcc9bf8910ae2724342219713316562e6a3298b91162) (ReplayFast.packedGroup 6 0xa3c7a5547b921651e48208913120e1faca3d808b22c95f8648b98af1216189448757abb15e242c4c497ab30862454bf097ab102a245abf0d7e10c36245abd5c4c712261314ac594c3077a44fca4d97ab1026245abd5c4c5098e244cac594c3077a44fc2d897ab122a5f84c57890b122e18944874f4ba92e3bbc0258f4ab15b244c7ed890f315a245abf0d8971212131c4898471315e242cbf0890d0886530c26285ab1222562c23784672fce44fc1de914b0cca243a8a5d2bb22965ad47c9c157220e379c85d514b921a11bc23384b5097a361c024949120225fb48a55897b12e131cc57890b1226243c7ed98ad122d625e2638913315e242cbf08917312e241c26389131f26623448786652c6222c48674f93898e244cc57890b1f2618f4431890d312e241cac58467098a2624a619685121e0144820947928de22c448696912a62526c78a86f71c4a04844148295105a420ab48d13f077a5a444885041922616ac89f85df25d5420ea509082ad0b19944874f93898e244c7c98665121d3e4ec4b8907098e244ca6197931f263e3487c9685023e62346e09040ad0b131c7c98913298647547c69793315e2434c4b846f08ce11c425a84bd13125224b4290f90b62242c431917f0a3644b448694711bce37740288ffca25b16c49a68f1f225a2432a38ce25052a3bf448394711232420ca569852a8e3389414a86f71dfa3934a38945f00a20eeca068dab30b55a16488809525e54fc67ed93d322e151be332946eb12f131c48998970cca243ac4bc4c7122613142cf94c3315e242c83a86c32b1640bc48690f9299644fc1de85df22ca3c4c994890e9eeb562cc57890b098e244c26294c3121e199435d8f75312e4fc4483902f21f21faca3dc90d0b3e404c3e983bd058a51ea9f8d89729861314263846108de62bc485958b27e25a14489890f0d761994b7a8ef31b5e167c81790f90fd652726d7c4c7315e242c238846108de36bc9f88f75312e5a144878dd12dea3bcc7dc9489292e3d8c8728239096a5c4c4868eef009636548d98ded2e355bd6b7a83632931625e26398af12164fc47ba8913121e1aec33298972c62433c4588916b12f62bc48584c71226243cac5846f08c2119c23884c52986625c041988cb12f241cc4b8fdb1fe5625e4899897121a244ca3c866526ba22944588916b12f625c1b383bd28224702b01c9130b3e41d42b194caa8231fb480956f5a0365bd4a9e4dd1888624327bad685315e242c2638913121e530c33284c52b1611bc2338471131224242d592eb121a43e44888f751ba25044b428f75121a24440f18443121e131c48984c5315e242c48494c30b562444b428f751ba2199497590f92b1611bc23384b5097a2624b0184152fce44fca4f83bd2d755046979844328221054bf3913f077a4342a08c4250126451ab5dd4911fa1580e48685ab222210941de87fb228e580c8a582e91f993dd6c57890b098e244c4878909298616ac33292eb21f22434233847121c2462c6e094891ec6053c7ba8443315e242c2638913121e1aec48494c30b56199497590f908e2119c870918b1b823c4c36a92ad1e8a441ca718d9f1bea3bcc78296bb1c4e072432f86570cba504477a90cf23ee440c74687f922ad5aee26389130b56562c23784671312530c88884252d764b72b42d8af1216131c489890f0cca119c23894c31bb2378cb42890d0886615ab42c9090b565a1497552dda5ba447a8b2c05112264594b4591672a62241c36187eb28ae447c095948ea7e362bc48584c7122661144864daf9b5e245c458890e9b5f62bc4c4890b1b5e360c6be8d8127e136be80d90932deb218c48b558bab16243282dd01b2389562e2638913315e242c3b8877323ea225c449846708e2530c48794772f2e3fa448495291e3e44b283bc909292e3bbc0258f14b15f62bc48754a7912e529a6d6cdad20ed52064868ef325463774a4055238eba548abd2d7a529323844703958aa91f475c87c9078a12b0d8c14393b8a1a35244b5a56c98c4a54f2a38c76928e162be48698af2d92406c26390d108de11842338471098a12d44c494c3212a523c82d875d11261dc43b989152dea36bc6bc89109b5f24542218425122624242d5842d2726245ca9e944b0c3a3bc48388ef70faa2444c179223293e36bca32505ba0b6523c84a98af098e244c33284c5298639a490c88b312125bd448a4d79888611bc2338471096a12f48d0895f2fda527c1b392c7291246a48a382e905d657046bc57ed81260234bf651a1a6fe110c7f796b51fa20baca4f91410126451a6d7cdaf1ddd5bd61dd96f4a0b7222484a98af098e1314a6192192f46244290cc9130b5644faa47d09508865b2426389130cca119c23884c51312530c3b4948f12324864a618989098a131c25e84b508e24344b6498af212a119c3b4948f1232110c80d89130cca416ca558912a0b7242482d8efb2912057c97089172342512c4589255075a4644acb88a4a4ab24240289254a0b72424b899816a43324544598e6924322444701816320b62444221805104a24384c14935ca0b752ac4844e69922e229440a95979026565a8c8c88723da24448c881fb2fdd523e48986651bf2245a84ac4c712261994a619095291e37e448b5817a28e605ac0cc1573031523e84a83bd0ff6242402898af21a22624a47949724aa)) (q (ReplayFast.packedGroup 6 0x242cab9890ea0a7414c1f083df25fa245c1e9891908ee11d4c579835121643dca9c9291072a59b47ed91b701262442c1ad573121d414e1f083df25fa245c37f88af08ee11d491598af0eba414c1f083df1dde0e5c9488917306a0e5494889170dfe22bc74883d3123252341f083df12165e7c4865835b06a242c99f890ca0a754e448990f71216414c7fd9353212554e61c695390b560ecc484548d922e218c290948caf3f4cfc7775539a5320e344709538b11354bc35e90529e533ca459c924328422c4c588896516754e5e483953301a93d9e483912f1ecd51e62319478a217442c48b581db03a2432c48d07131215fae15797eaaf1717d4bc557f3afe62432b94c75d2e515d1eba38916a45f3e049175633ac66241a9abd357272d3e067c09888ac073e04b0158639ca2618abfad7f512195db63f1976cad271324b49545192360c5c2629200a7a74f4ca285483a906245a94cc8e127cd5fa6bf4890cb097612c4864fef9fde2432a36c80d28d9570e22395c2af2f5e5c489580db01a2432be9d7d3121952ce15f94b2af235e4448957ad85625eb2babc3a12ead5cfeb9f891aaeb75d6c48b5355a6aa245aba0d74112355cb6b96891a9f1753d47c555f7abee2452c5ac44510d162e61ee81d7283140c648d90312401372648d9177138245a28a6d14d122540ee81d891aaba30c6cae85489858a52229a2c0af268960b61de982ca67f0b0499f4f8d91ce3e32bc9d79312254ea616193a8a5271d6494951cf9af6473a8f7ce4723dd4db69b68c92aa37546c48d520f9b1236149bb510fa1f24382bd4c7732651519e48682e905ce0a1c95191a8ad531f7cb5458b192264d8c9bd5829aa4e3bc2acbc25128d24aea8c8c4a3092a555292acfd12c395aa688196a89b430bdc6d082eca43324349639470ac8739ccb214e69b14224226bcc917101622c4981505da5364a22a08c86111565042bcac91b2f2a45a448c922b20b9415e48d979522d224649159056a91f202ca8d573d99ae5cf2b7fc90f2bfe458c8b85579921e1894ac486c92af1413648b904d0c36461c76296feabbb22acaee585785da3d146fe8dd729e94b769619188a5d34ba44835825b04a246ab9ecc8325163cdcb9e55e7a20e420caf351f785ea250417b50d1af2a246aa08c6d122f54d76946953c9d0f24242f68e8722ad5c6e1628443083d46ce48997b3a3ea5eca6e8d0a91ba13fb648984cd1fd936561bd9554ae1b485cb868f68a3f326648fc50e587260e3caaa4dc39b9e370c8c64f31a03647c29b6cc9526da3cc2c49ca8b120e2a7c48490652c5e2ce459d8da331265bca7b1c621280137463cb879922ad36be48490a91dea15d48ab56f58cca22c48bb4daba9c63d12aabc2bf2aad50360248fccaaaf110caab545f921618649fa585392120edc028944caac709ccab154ad835e06fc79f4ddd9c164a8aabbd57729c65312a38c90d0886090cc0ed055220e0124c0e512da03646ea841d1071b3e3d128a6d151135a4532b48c6bd23b23f1428f856725855a161b391c0a2973c7c7a2589f888e0144c4f95869c83242c2198e40a2cb0ef41d7913e9b4f01246d3985a9e97245c31288b11d89561648988e10cca51dcbd9547b8cca22c48bc587d915e61f2a3cc90f2536116c860868f231d41061f09100b11b243c332890f0c4a1aec7c155d18102487aa28cfdb28a13dd648483bb22cd520e31288b1230d522614a82ecafc30ebc7aa549d91ce244ac56cc8d24ba4d6c932923b201e48f487496bb99ee33a49b394fd2fdb410c64d5843922a0c3c13a91ba9c0f360c6be8faf093e0d4a6cec867122d458e94d88b122c55d861de83b30fa955fe48480cd07660c7c48882452afe5d8404a8d9d1c0e56747795897a28e417aacfce471c863914acf546d8dee51b2ac5c9070fd64c82bd5d43d03a63f22c57d8af1216131ca618913098a5eac48485ab1222562c237846108ce11c44c4890f0cca4bac48690f9312e4bcc8c581572956610c48a97ed2d7662b43f6949d0fae0ef485f58adb15a4702b5dc3452d75625e2638913098a5eac48494ab315e242c26394c312265eac48485ab121e199497590f9121a244425a84bd312e2454bf092c72912055ca418fd0a91324342219106afc32454c57890b098e530c48997ab121216ac33292eb21f22434bf09489122226247ba81e30126110c8a38f45220e01240278de72ba23bca7bac4c712261314bd589090b56562c237846729860d641de913ea70b3f648838d9f27095746ae88eeeb12f244cc22890cafc3131c48984c52f562424237846708e22434bf08dcf1b8252aca4f57e1922202349795489b15e242c26394c312265eac48485ab08ce11c4a44890f1222244c33292eb121a43e40ae9710af575eac4865603b1125a92bd5d8af12162624bd5984312293b1e48a87e3122e22bc43195f72d2a3b1abd5d58b315e242c26384c529865eac77c96032fc25eac2389712afc3241c83a9120ac075eac23884c71226167cb898906af575eac48784c5098e244ca4494c3315e242cac596032fc2199435d989728963dd443f90cf2c626232c4bc4711312488c48856039226241c7f99603121d5f867ed80831fe55eaec57890b098e244cc2294c3098a131c230846f315e562cbd597e1312e225448b890b2082202c48c947928f610f48a395852f4a) (q (ReplayFast.packedGroup 6 0x365c7db90a0a1934324222882b08463d14a718d97214224446dd8db11b72116c24c84912b621a8483887d4ab634e4c2228909122e56c48a988d911be17bcb3495d7135222d48c4939f20363b548e191f11e7e38f470c981aa1930f841ef90a30d7a54b47928909260a0f4c48c8f1f2456245c10690c929c6365c8508db92e3e599c8f487072be63bc2864c20d2989599e48487fb109e213496190a92cce4764350851529621f5a6e8c9090e0a3742a56c91707a62464486861d1e3e48ac222882b0846452c88393931c4e365ca5691872312428494d901b1b6236e48e191f10932124470c8e3d12493d4e486890912325314a7197bf22a6599c7a9870521913b3e5af9766aaef48ac06980d12a92246485095b29b872434b328dc32545575e9c99302acd3245c45d96692bae4312803c577265137fe6ff83d3123623843b492c09bff366491589191bfe031485095b29bff246420c8d9924560844106952d041237fcad990a11df202e46dd89090ff62464ad982c50d7a245c3f592db2b1656d43ea92c30ece1aa435088d911be63dc80394e3229652c4abb85192cc224347e68f1f23b206d48f082b11d9e42e44d4971f0cee53b48dc90a89d9f4c0caad8ecf1366512c311939f26ae3bd44608ec8a00f24243fd89172be6454c80394b10f161e64a77861d0c52556cb3388b51e9e1d249cf514ba29653ba6ffc4191b3237fc162922b122e0834a9680d129ea428477d8dd712363d1445888c529c661cc81d8f2f1ffd641e70891f6ad6f0ebcb5b50058a464012ab4d71f2ad16416af390bab20737fc6cc8eeeb2035864b7958ff921e24543ae88b32c8548661b38363243163f6b0c911d2069441648a8fd1220963ee2b39716b1f3159c77a58f7921647d4c7ac8630c4a4fd26c9c7e30ea653faa66c91b042a0844a96963b0936241ca669200ad7f5784b5f4ddfa58e60726eccde11bb259926f4cde91bbe5992a06c90d036250326d2cda522923f446c98eef1b7636d4a4f545f921618f4a2f58f39f8e546aa1fc563287d63c6291917ea45f58bc5af92391f2243647ce890f246a48bcb4490351e0a4ddac77c6d31eb163b6158890d0886107a889d0f9048609448898908a3372c9c486890715125014b25566f8a3e149477a966f23355a1648a80832d0939ee74491531cf63bd2c11d823122163ae3129538b1d308ac11055858ee21dcc48991f52b09639ec5790f6ac1f24440ae960eb1cb22c448b58e3a5822462c70d8a91231637e3b9877123e963765bb8b7eb18f5a24c63583fb07e244ac3fcce924ce61fac6dcb271e525f745b79412b1b326ac8c158d79f0e3e4454f929515113d063ae8f40a70b243448c8163087a02349c25069a456202c83458d5921a012cbf458d3898e530c48985ab25d563469d598cfa0e21f52c66c90d25565992c65c3111fa20d7a819c49b20654e2e15c938ab1930b1421d8424a3b7241c98a86c90ada267c8ed556f9236202ca8a4d9d9b3a55bac63d03512223bfcb0c8ef2b18b390c83892e2b1870b149715833848e10fcc1958c1a28e4c3ac5fd147083d62f605e803329f15996486910712823ff2b47c913287a5a3cbc9518d9b9646326d1cda32cca4ddaa30c4bf2f81564e3b4951ab167074c4884e3b9be238c471d89249dbb0a2c1b18356a057579c0ac8ef29e0f45f49c98422a66b4cd448d53c9a51a545276bd39321096166a58946ca69357849a45169862245a275fcfb32e0d595e1649656a66b4a344588dc8a763011478a54e78592539a7fac8632d9144e61df9138a0c326cc3a258ab886e11044924fc187c23f027a6d29b2ab555762cf89070b565e8c488583b92361d74c1d558787760a4cac35453857e417ac39c6a90d4637228bad8452f5a242a92fcb772b4d5aee63b8c8d24ba4d6c93296bb24bd3d8e7b18ef49b7f36fc97956c9ad92245aa8dc8c52a3626bc8ba579fa83e52368218c969d23244c9b195aaa5c718fc9715601858a451c3ea927b2c013f8ea9886a51fc546de54580e715114a46484849f012a094485a91671b9a3bcaa9cc90b23ea45faa04c2c3281145ee3f888b710be1b148bd50f7887a0f4c213512b8cca1af495d5053a4f261144854e6987ae107aa74c31729d1590e48a89070b3e1f9c35e856d2c86450a8f7c28723ee3844b0e8910a877094402881aaa9af130472653e78ac65c5a9f0c90d087a4f82a53c49f25923fa448d4e4d87623c429d3c04f274d5f1e24797c6ae53127c85f539ba7363bba8aec55f0ae64572b29c1d703b2451abf0c2bf2fc1362e6c58d852a9a1d74b29949eb06b475c48690f900a23d12afec5230d861712725c3d31232392c1f0847707be62bcafe98350eba245c1e9891908ea48acb9488e1122239349158917115e0f4c48c98350eba23843f186ff2eb60f841ef94a7114a4f9ca989497214644fc48487f9121e2384956902310be535a9f3c917115e1d74488847708ea4f9c90e943b211d4f9e9f383e107be3bbc9d3804f121957f6afe89129c97242cab9890e9c9b393472591ef30720a5473454d78d7e535aa1dcfdb25114f9ec1a87e3122e0f4c48c875d11c25ca423b846908ea0b149f39209211254c41de943b121960d615f83d3123260d43ae90530f9a1f2c1f083df25fa245c457847708ea62bc48891652f324ecc8958fdb211e3bbc99f890cb06b) (ReplayFast.packedGroup 6 0x62ec76796b51e2e3bcc8e9949f185e25c41d48db518865b54b6c8d2908ca42846cb8f4520220bcc0f18f0d2aa93e2e431890a9e7f241c48588e1122e1dcc3b891f51e7e3bc47c5890e9e7f242c361890d0886242448b866d209e186c35b8f1f2b623cfc36a910722a6197caee904c9e1b384c7864e8d920e1fac48b8ff323ea1b0c80e861b1d1a464cbc697d0a36f37fca968215121a649448a904318e6538454f8f872fba49049218b6f28262444221959d11c2242467f8917211a645c641820d017a02e4b1d90a1236e2444a968215121a649448a820d088658fc4708917073e0ac493c8423121610bc9e9913f05b24864b2251b7984e389489f87731b1641948fa992932063bec8a094e3312164a610682151bfe320c67f8f8712225f74920924316de504ca96890d324a31cc48a90432c7602f405c90a111c244fc6c590650ee64914924924d2a7640646948ce3088658fc6518b2719ae245c1088423325246dc06d87ed07360e8455a98d11f363bec827937721463c7c6fd90bb220e52647188e26b253085448684430846245448b93d31bfe24446c597dd2482490c5b79413248a492492680b9203202f48508d292c762c9c67f922b19060834c94911b162261c4218818d305e441cc939644b253245c9e98ce318e6245466b891726ee591480d8ff5121d389e6fa8e271249649e6eb8dfb214541969209243248a5f745b79249249a30ec651890d19ae242cb6693491e2e50b4b3e925e9b1702346c55377a0862ddc48883631fa24ddcb0c90652d7d6496470875d227d40664868443041a0124841914132064832acec8e1122e645c915971f08d25bd4487520d921a110c6c28d89009251c46d68f34b247110c1589278a9c3645c915891701920314850891b11c25384b8f96f5121d648615892789ba324341dd80511ba20bb2a70d52d019a02cc48380c9322e0314850891b11c2538448a8dff041a648422283bb324608446fe8f251bae5642c91d9231ba20bb2c90d917042264847928dfd2a5a033405989070192645c06290a112362384a7089152a2e48ac6ff89170422083448786652a2a1af448895912b92025478f920d2b3a463c80c8fd1109a3bfcad692c30ace3cb26e8cdd13205648e085810d2bc964866eb9590a9c31d74a704f77922e40fc487929b1eed647e94d903eaff35fe4484591d922e48ac23496f5121d646e7e882772d89454e8a991571e26443a9aed0331235645ec8b890cac4f245c40586fb21e6589ac87c91b20661d84c8756bf96be3e74b5f507fa0622452c7fc9170422085448a9745121e58ec24d964331fe572490059199236126c818581f8422583c7925917842a510c10882152686645c48a87e3041a0824a7f981f1221645e9a18215042254b4c8b9443121e646448b890b0c4a1aec43188e11c4a41fc3ea95390e6a146c9ae5919b22a2442c8bc911122e08541089915322e22c44875917921e084410a991511c23c8448b880b0cca644c6ff952d04220854c8a88e12a7608348d0930eb1df1ae4c775915923650e44c19030a56f0a3495b5913ae3e127c8bb534982ae06b4b3250e192220234870890f2e3e127cb7a525f9a52497c9a45225a54e4892c88c6c3121e57fc312856322e140ae0af91070306471a953c15d254e060c88357b79f6a246a6c9cd790bda63ea6ffc2151bfe24444868d93018a40ea6c9c90d1bfe4d0c104820d042208546ff8911121a24243fd94432956364c48d8915093e40c2a0ac91102c6420ca0a97b71b8240aa8cacde31bce4652a8dd51b123563ee35e98fab21f52cc82f5357a6ae2432c78d8f11215643678f81b52cc93cbe21d8f2eb2170afc82f59099cae394c981939321093cbe15f841ea0776294c605873921a3d3e0288ec9921a057c9abc4471e8957ce48585232305599e48d849d206138664878665219d474613991d0a32718a48c94ed5836a195c48558599de241c4c2c55b1a9c63c7ca624db1962206345894fb7a546242a6e8cdd71e894e7e1de97be9da71124788542d98763c5c92851d398763c5c8e94dff9bfe243aa56d17d13524622864c7d5137e1f4a6ffcdff0cca246c33186610d4e54b41f083df29ea3c948518909120e1fecc674f538c4a1952c67c7eb319d3e2e485862510c64fda6ffcdff120e02f405c9577a142638a6ffd22b122e0854108952d1bfe638c1e983e107be246479290a312121fecabb869f0d524c7c7c58df9122a243422184232b16575c488929b207d55dec7183e107be3c94484943f21460f4cabb8dff2456245c10a952d1ea61fac8644f53a9de3d4ca5689090ff61a8498f88df11b2246435e89170f7252c43e0942d08862432a16c423285a4e4c99585192586575c8ec874123c222d4769939ea95b242448c8917295a1facacf54ad9de21c1c9654f53922e53bca1f87fb307a588ca58542d884649e4a1685171215638e915891b2b6623843b498e2a1930f841ef8f25121250fc3fd90a307a6246478f95771bfe1af49158215041a54b498290c907c20f7c85186bd2a5a3c941e989191e3e37fc48b8215041a24443148f53299e1d4ca5694c512124c141e989192456538c6cb90a11b725c7c6e891e92b164b0a7a9c3d3123218a448b83e107be3c94484891121461af4a9693050ff63c7cabb922b042208343eb86a111b2237c7a984452296)))) (q (q (ReplayFast.packedGroup 6 0x59cc48859178fda1f5c836877331a1368ead48da2ace759cc4869917052a37fc108820d1bb60ebc1c494ff23ee38442219845292224547e8836702ae579c85d5255861a49526edd52d122e645c6ed95c92ce608241068211241a2384405890d052a44fc22182b12ab26114759954d0ee65e74484900b321a241c8ca93d3202a067485d90e11bce576a80ac2b1121a435479a901505aa0b3cab0520daa5a083448b95c91bb6202cb39991711c244fc759900b120e02cc54f890d2f4602e43b991f5308a2454613908d042a4834a7198911df619b496a9601318264a441c991ca41b59ccae4890d1bb6611448a89172a5a0834405991711c244fc759900b120e4f4cbd180b90ee655342218215298a43548a08f1f2c026304851904f241a37ecc688fd10fda46eac86d1f520225994a718f1f209e6242805c8e1227e1dcc8fa8863121a1b0cb1198cf2016186c96a98f1321a61eab39c90d322e0a5410a820d2ce603142218dd1207542c648581b1007242c2b39c90b2b922434c8b82951bfe085410693492ce6127cc83844326fe51848d095c92a5a64928d0c91506223f44b5a91a106ae0ea46da808d1de64c3c21190a108ca10c46cb9011298a3cd4aaa81e31c263f9ac83c90d1bfe127c106890b26920a541d7831f2c3a56f4486937f057e641c77951efa1424d0ab39d5c911c259ccc8b8ddb1076245cae4880b2dea243a832d5491e5d59ce106890d12164d2454f8f871bb6245cae4880b322e0a546ff8c83042a4dfcb39890f0cca22c4470956f32265534832890d057e0ebc8fb95bd23de52fca385065b006362c6399923164e3ca4486890b26de2c4ca108b2f2db62dbcb668b6b2232309c67f9064a9ff0ebc1c3961c9b27364c48355c9ab92241c06080b9017a0854108820d0412246c850890d122e510c48894c72536407cc8a94ff251257dc3bb8914a067446cc4955c9ab92246c10a903301920314850943912213af686b92cca0672434221891b042a40cc06980d10712428420f5033921e2434c8b8917042a40cc75e8eb91d763694c228f7b1f3e242c7be99232bf13696c8b90331d72376c48795c9123624346ff82150422082448a8da5093e24426d2c917109a395c729891b240242dc91583e107be4a6caeb91ed2c3e512c908890b035a3692819cca3284e5f745938f2916de2d7ca09890f123637fc61d8a9f1212491492495c9206634ac6ed8c83042a54b4104891116ee50e491583e107be428c8cd8f9d2472578492595a7122a410c91a958b206948d691a9537188e493c9ee9708aaf71f9cacec56d0b895c2666b8c732072597492b8c8b26b6326ca7e8cff2e115906a1c8910ab930834104891b063e572410a8311122a1f9ca7f82c52a5a0c8c6dd8ddb121a645c14a8443261e5e849158dd12146569a819cddb121a645c48b8215042220cc41a891b087a40cc1e98311298e2454b2084269bb7084410694e1923224344888f21121a244487f8db52cf940ae815890cb22f0844106991729c22464486891121fe36d4b3ed5171b2e3f6292fccd716d64464926925f24a259f28cac39f122a1fb43ae87d6a2f723648bd5553922e4b0c1ef83e1245654b44879553122a0c4485b89112536556caeb944b08463694c8191951bb636d40fc54e1b22e5384ace891b07c20f7ca7a90a3041254b410882151bfe320c65189091236243467f922b0886569c48a83112af60ac4bce842327264064487557b953e3e1c92092432fba2dbc484919b16d64464483891b07a6338c9229249122e42349158cd7184e1fac926957b0d86515c431978d0bda243c48a904318e634ac48b908d19ae18949818f51253640d481f8b752d7d406616d958b25b642b2abdca9f1f0e490492197dd16de24248cd8b6b22324914924924d122a410c6398907280a2a246958b27121a242c589936f1f3a5784a9a957b16be5d9aad3c90d121261144879553920e1f9c48b86bd25b615b499088bb25865954aad95d72aa55676a708a9f1f0e490492192452fba2dbc9248b27121a242467f9917245637fc6418917042a0834ace80d301a20304aa490a1120e2a248cd8d29280a2dac88c95a712162c4c9b78f9d2bc2492c4888b771d9e54dc61d9019075e110c15f9349188e59ccc2b9801249e4f74a7193932cb21facb1392572156394472a93591af22d8491b93d72e42322c71298252e7942ae48389092a5a42ac854869328565e347438ef4ab4f5674c8b820d075e0afca488dff121a611448a830d08860ebc06089070d86245c108820d1222569c88390bb1bce3f44b0e82872bce243c10290f30c4a3862ad3c30d057e243422183af1bae055ca7a8dfd2c3a0d8c1b38fd128e201246d682f8b04b2384457875d0dfe5d3cc1251b7a15263eaaced59d11c25384c8b922b1bfe245c10a8211041a54b44889925122a46dcad3890d0886238448b8c27227e0ac493c8f8b1e7d569ead3808d06ce362ca4f890f08ea5452ad3d4e1153e3e1c9209243248a5f745b7924928262ddc48491b72336569caf0924b1bfe54b410a992518e6244461d959d322e0834a9a8c47249e40e47c397dd2336569c4839405151254b44869925122a410c63984432c7e30ec4708ca3164e33fc9158c83122e389489f953b2c461fac3b98fe920161f54162842327263a344858b1326de5034c3884312692) (ReplayFast.packedGroup 6 0x52fc48684432202538448c8dd121e6085476b8211318259046e882150422538448c90f3122e3b5cc6093232036445437d890d28861fac221952d254e23846e882150422538448c90f3122e3b5cc60932320361bdc48694430fd6110c10680c101ba039c9d7906b2c8a63dc1b392ab06c6607448852a7a65635e433286bd121a245c1088209041a54b4727988d0ace3a3c48595472896244407090a3254e4522b20c91b06225902a5fd29b1162531a991d4e112323744879890d042a510c10898c10fd61af448b952d21ae55c4991861d297e202c47086651af264242b38fe9275e551aa5fcdd104220854c8a8910b183245c48a931d2e8a1bfc3ad90d729fd43ce6e894e11232245c1088209041a085448380bd21e6531c94d98c1121652fc48a890d08865c6c76b86ff0fc655c4b63944b229248944884f77a6aa5d7aa5fc211042a374487999151221630610882151ba243ccc6099151221630648a94e1123255cc48750f3922e43cc67f82151bfe320ca7089191516241c06080b3121259cc61d98c1194652fc7bb8c732086245c7c892412486491405c83bd042208344889553056225ec8a38c27121a2c9cbee90e11f2645045b78b1100920b8c924911b1b5a313cc49925eaaa7374410a930f12193ddec22890ca97f2454c22890cb183242c48380b91ba208441068215210a244448698c108864a9a870c90d08865034470880b077a2444c0f815d121e4384332956f322652faba5d79d2bb54f766398c3b27b937466e8890ca7bb54dc9278c4720724f7466b974ab03f4d246d64dd19ba2246cc0f8f77121237fc48894e112320844104820d042a110c1ef83e12146243c48d849f2a5a4b6cac595529eef374448d981f12122444915891729c2246410882152a5a0f7c1f0984510c6428c48a89071eee1b0c427884d2152515a6d6c49f1b595f2e22497c0ac4f24440468dc1231d607e4888dff1c0e607a6d6c3112d6964169a4890c9c030a34700961c9ba33744221890cae97245463990432e953746b398dd1018a242405c89071b7636d477c94e11232245c1de8dff04220834488890d1f2664146c28d8921065034024981d121636b436182ef052a218c3f58e252c4e47d4be55905877a641423498372889641648888e124560ef44878665300644c4c824f93921a3e4c4885905ad6a2452c1bc911011a11a423a98369ba337441068215320a4e4c211990305d2375c7a25905b20a23846e88dfd2456245c10880c91e4a42846eb95912dea243ac82c90911c237441438dfd2456245c108820d320a428c6eb90e0b20b241cc8286bd121d641648387eb29c22464a96978d1b26243aac8d71f2b2143868709904af97241c48598f12f9640726e8cdd12e3e48ac234891711c25bd44874dd1841a37446cc967312122384a708919122e37fc108820d2b7a243aa5fd54d0eba425448a55bda4560ef4c01956f122a553484a95bc9b3359cc1de8d99214156f648895bd121a6414c0e8dd7033a055ca5f990305f15386b3983bd1bfe084410a829329c263fcb1b8f4f07da57044708fb0b1ff53843538211042a238448d991931fd3ec648d8fb107ba365aa70c43b29c20f5410a94e11b063604c5f4f4f87d258da7d8cd831afa246c1ed8fb0a9c337fcb1d8293122e59cc1de8211041a0854a70890d088e3d3cb96890d088e53846ff8293122e59cc1de880b299a083448684472ce60ef410882151afe47dc764902b21093b261068f4f1afe58ecb398293121a111c4848ec9009208449708dd9280e241c1de91f729c63bec10a952d12164c3c16298c31c1153366cc8eef2b825c7c24d96f5121d5cb648d849b2b82365c6bd815f07ba473cb3283f9298e5cb4a668dd910a238b47159397058a035c17b926d1c26102a6cbc3bd1dde36666cc8d969c133fa4a3f5407877a0e241c382f7280e571a7a7c90d1e9e3c92b26d64d122d44364868919221a3f5c7049414a8df202ca37524fa49e30ec62355e38936578aa5ed4bd153e3e1caa896cd2ac13ae6028844305d957de18894cf26395a867778faf2d4152f6488937303a624345af8b6904a2014422194bcb24b110cc5f4e07877602541468e06a3433e4488d535782c64d5aa30c0f31e29641ea1e94c312d6475a81dc91501060dd41cd91baa40f481c48a4dfb823e022c08e51af921a058c8d756a7aa6a494462390392d4d647648a8f7d263964a66c78d8930a22452b00c9170df62134a5657af92222ddc0e98b5f173a5eba706d0912d21380e7018e0d06b94b5659796daa97b3d145ce96a512222ddc0ef94bcb1675b7cc598b9ca97b2e24a5e54ada95a245aab0cf9d2d4a24440e98b9c9bcf34ac23b8d28ad3f5a7c4884fb5898a3ed2ad9c80b2b65405615f92e4a26322c425289191016644abf7c761063e4822c8dcd8f1b12646a7f3c9251fce2144bf789189e77320c6398c77191a5fb49308f371e764d9c9339130a04b241c8549024a32b08ec1238924b21b48ac4059438aae355c448b500b923613149578fb49d672e0c5cb52079236126c1889206aab3214c42a8926a41b246c0e99666ab930b4c61354e184220834a7050bb91c252926e0cdc11b9e0d62b1bd6731bfe2464b1b83bd12320a4cae091f69b2f365c1765491abca24528fbc3d72a2e451c6cb8f54a9ff245cbf897469bb70ea41b0961cace7)) (q (ReplayFast.packedGroup 6 0x4a5448898ed308a4104850937d1229577e819920f1f3a5d92beed69315163e44bee8b9d2d262a2c7c89241248653345b795df28265b7ab49d26d12365a4c9708dd1121a0ac448584c7308a110c48a839f083e48ac1ef83e1122e18947fd842305b20b74a7c989b1f5e3be404091f51e5647c2970d26d123643cc4864e09a9625f9aa36c71f0ece51b2b49c59f24da246cb498b9d1c122c9c7944e09a99a3822b49d69326e6244435e890d2fba3e1c54f92e11d065a1ca1e866122a219842ef9775319d45468a8863f23ea3ad494a92e51f62633c91683bd122a025424f960f2e265a82b43ce830d7a47548eb863d0bbe4b94c6752e1afba3e1c54f86bd25c2198c33094cb05621314b4352e1a3ae4b842ec9328a5c31af48ea91d725c218f42ef983cad272a847c397dcaeeb1314bba52e5872e0cb415b84c525c93a0e35e86631d06475c2e887eb2bf949b693686652d26365c47095610d76636c5459791205e167c31e98d72fba4b847c38aa10bb2177c994983cb1af5a4c5ce8b271e5253345b795df28265b7ac6dcf9131b55b362cd8dee9b2f365cb4987c72d995a4e9368d97056e2434b49875d214a2452b49c2b7099a4a5c47089172a2a0ebcb495297a4564a5c9978918a4db365c15b8397121a244c266926d2fba3e1cc6b8a9f122263f47484d979b2e2e7c5938f2912223b24aef96df280e5f747c39827153d5b36ac295609b2f245c6cb922b121a5b344868d9708860ac44708665245600ec21990f3324661f4a8a89152a9a0e7cbce964510c65b249e9901b238a0b7c8dd8e3305fe62ec48856cd9216218cc228915073e4f4cb66847508ca3cc4b6456cd92161aec312886311c248aca8a87710ee654e439c96c8ac8b2434c9182b1164e3ca49b99561299a374410796452d9a37626cbc90d1b2e245c8d889091d76242c431964b058a1cb4b64906900a20eecae4902cac973aec8d88b271e52365c486964b284e5f74a668917276a23842cf87eb20d641b4c7b53b595164ed4907986124953aee9f2890ca363365c486964b284e636c48b82b108864f9498798b7084a242c16d82dd27a6242c35d89170c4a624c2d588b11ba2082c8d881050fd6517c2fa8e5d0ac657f2c75c90b0d7663aac6dcb271e525f74a668b9d31b6630aa13cf87153e0ac42218051084a572479a564b921a244cb2597dd1f0e509c54f824b05625912b25cb9f164e3ca4a668b6f2bbe504cb6f53b5964e24344848aa1276a592ac13c913121a090c5cf8b271e52609c05995df16be5b7c5b694132fba0ac4b22503395163e448195561964e3ca49b994cd173a577ca0396dea4db2e7c5938f29299a2dbcaef94132dbd4e5e47199229c5b5b4c7ea9838a7eb49249fa4e09abbe501cb6f58c3adbe577a9fad3f52bbd501e5b794129bb33e749079764a5c32a7c7c397dca0573e1c92058fd863a4b92907cb6f16d644626cbcd97173a3e3c7648b271e515a26b44920f2b5263f2b96cfe92add365e1588d972482490cbee972c9d9349149248b5f16d947de92194cda48a2dbc924572da48a2dbc924941324994ade18792b69b2f3e1c54f80b3121a092cb22cf87153e243402883bb2c8a41e2c13d24524922d7c5b658d9b1b2242ac89d913094a609a7afc909011637348b350e784fa439c7af4fb18fd6167c86451f3a3e6242ab77c909076e5bba7a7c72b0e6a4222769c25507863b4ab77c90900a25bba788c441077e3c42b1bc4411e2140561ca9014b1ff16ac488952d2da22432aa9cd8f2aa55b4648480512da155469d49550ab7b245ca77861d105e461a975d0f904864baa80fc75d203d446e486824303a6446a861c8bb218564063fd9088b0a324541889850a6b3320c79b5667acce246a859c49b216545ce8b989a522a959deb3b891aa4c748cc9319359320152366398915250e52326ccc9171162202c6bc8ef5136653c280ec9070a463b628ffc91b063e13148ff55579212555c02896d1051a4512a67d4cf2a9a246a823c90901663ee4823500baa62167c7f554eb92360c7ca754d7f9b0635ec6bf891b2142402aac8cfe1315e0f4c242518584a65f2aaa8c3bb2d4146be4868051088e46baac1c919051e560aa0ec90b283a5542a3dc8c528f56366c6c91849baf1bdc778522999ae336493488e72451640e6e89798b0fb41a4c3e5445920e159c7f957c580a24042a84d5092f894af6483859f2579546648d9803138e54629e5c9192a2e4f2a852c4cd286d4e869d090a4b06f245c30e92d6a4bf57448505041888661148208fa71229624e4858e471c86218c28d9538a23724344888919087a4432870cf9709a2403a8c6ce592b59531648680512989433648786c9219944de484913701124632b33c3d32ccd5a3661d924f24a25a34a9a55539b120a1cc65587fa6ce61fa937d26f04fd61be21a986e9b8f06242114dcf9b9e371c8dd52258242011c08e56c79dde451c01894f8b0d748ac48b880b30d53816aab82bf076e0144702902ca75f0a349d756459f222a247c38dfb153d4ebe15e82eca54f060ca1d53f5a8265b7a7fdc90b1ff64fd29a4d3491219445626294c30fad4c8e74792c2ac83244448c83d322193f8685b89891fc143cec91898927c941ae3f5906aa2bb1dcc8ae5199887a545c14883f89b37366c6cf9198a9c34c846c94dd1921e085410889171ba2) (q (ReplayFast.packedGroup 6 0x484c4874f559016246c915880f1bd236aca98880d1226526c87d8ee51eaa62a44864e1f901e41c27aac91b1dd60ef425a84c5093a1f8c3e990c9299e3df4af890411dee0a4c7aa89091b424ee484e973b1c5e0cd470895c71c3e056ca2795992eaa588471495252572439a87dc49d058a0afc158965329be3c6ca67875321f60ef448582932e76451c0b096392b324dfca1755319b5637a4405891b1dca203c406922b098e074c20f901f05860af4a6f953129364eacc2389089b57202c48d94c31bd236acc1186ff1016246c24e922b24064a6c90089c5064a451ca0c8ed72019608e9158ee51016246ca61841e9b57202c48d94c31dca48ac0eb81d9317d37a6405891b122a0c446f458999d9e504ab6ec23f03f602248c7548d99ae31cc48a973125064964a46935b191a5fb4a0f94fd2db937a6486922b101624546f48913123662641498dab04a224241299823101a203ca4d849d1dca5f7448682511212246cbda8163121e37a4489849d1df2198c99498791fb6388c4838251121237a4489891b093a0b1415f82c3057a594c8a392b12832530c8b28de52b2e4eecbf396b52a5e369a711c41f084a131425a94c331a6388c48592f1277244fabeed2cd2fba40c4a289041096a530c243920eb04748ac40589151bd2244c87c82931b5537a648d84c7241936ae406880f29362434c4c880b1236243c772922b2f6a36ac6f4880b123648ac772880d101e526c48a849d2fba40c4a289041098e12d4a6184bd090e46bc90789089bd34b34c3c8fdb1df224340b18915123646bc8418de912121fec7e89823222a1fb48e0956508be5052c11d741317d36ae405891b121a48ac77297b5101a203ca4d8915093a57c46ed89091b563bdcbee903128a24104c11953f096a530c25e8487241d36aeaf88909101a203ca4d890d02c66264405891b122a243c24e8ee524564b34aff932930f2241c7ed8f45210637a46d58dad212a383cab283b905d64444c948e3d20a6117c20f58999016246c48a8ee5101e2034915989903ae0764b2981d31226526cbee94b1052638d487c890d2fe65ed4ab18daa9c6b0a4c48a8e35121a058cbda8de91e8a420c9cf8dacb133626448a922b101a203c405891b1dca1274818945120820a4c26389132936121c25e94c3096a243c90795ff2962376c24e890d02c6570c82992b925d6388c1fe8e2b1216571482a937f05d636b2c4cd1af121136ae48681630526420c6f48fd12baa3bca71ac9152be20a4c6ed89092ca612740f281e707f23f3ca07915929c63cd4714890d2572107c71a8424afbb2034407880b1236074c489949b2ca62454487849d1dca48ac77b92af121a53dc87c825103ce2424871841f29865f72a7bc90d02c6390cb298ef7255e0a3c83894f72036558c0e98913293612746d5890b083e46bc6e184c52986117c4848425220e4ee4c68974f31324a8a907c293121e127448691af02c6570c90782930ff65f7487c910f231656fcb329415069e0d1c8ab8df51c56384c8a782f7058a1f543f69623237a4bb4483520f9bb6414c87c92b92fba38a41fe83bd05de0124b5a5053a3165994a0a8df5229d5f768ac8e6322993bae26294c31e3563ae28d98ea9eb701447ad50fb8dfe43ea773d4fd1dcd36ae6d592e29dcb10f44864ee7a6ce507c9144ee991ba3ba47738ee51dd6408ca375693921a2444b49926d1236239cc918b112fba3e1c54f92950562110c82989152ba2428420f4f879f0e596c5939732afbb5a4c473992316225084bee8b9d1d9e2d7c9fa503381764282bc3c9150dfe22ecbc3931ca7eb491c9fa58c39f323b3c9249413318559beb37890a9e773cec48a581fb03e24328a5c80f229543c681590f0acbb3174b2e572198ba5c82b2ccc5d2cb1493e62d9720aa6f54dc92754cdaa6e3122a9ad535249d57865ca95e0ad4b2e54b524f299e522db286ccf2916dd49167949244a487490c5b64ecfa4862dba7ccd243248958beb178f98a47358bc91c4f95ac5e2daa7c8cf911f2949067c892409f0f3e1c7ca5691ad22241a8cccd81233144368868910b22f0e54c8b5415a82a24327c0cf811d9d36766ce8916b1e763cc48d4fdd9b023f72c88ce433221590eb21890eaecf3e04bb356cdad9a244ac03d807121d446e88d8910a187430c48a50b3a1662462852c2bf2149502ea05890caf8b5f14486548fa91e246a7dacfb5123545762d3915cab6756cc48d5015861a40526c5c7691b155bd6b7a891ab1f763ec4835139849e44e2a31c8b928c53fd67fa89169fc750f47f1568f83a65a3ac5ec2b33179631672298c49e833d0448d5593ab26246a745d71f1d1545b68b6891a9fc3246c24f81d9064a3f829d0d3a1120d41067f0891ab2370a1cc8d5193901e464ab2bc0cb2cad3e163aa8f84a31b39448c657dd921a5f745889041153e3e1c86c96932842490c48586950d52245c312886331e253345939032a99b53349078f9d2ec94106b4997dd16225084921924512161a5435488e724da246c94a8b5f16da492448b862510c663c48bf8a8b0e723e4486c9413249662cc4889041122e218c312891b1f862464ab99571122a4a6cae89512afbb243493690f312355a4e486969324da43cc48d55df8ff652c43ee5693ad262a2c7c88b11164e490492190d9299a242caef890b2fba2434936891b098e) (ReplayFast.packedGroup 6 0x50cc48b5451a1f2538c80858d18fd6167c87c94e31fb63f7c2e280dd01da172c78a54338fd6398c7968fdb0ac6470494d90cd219e3a6c32090710c861d149388e711ed53d76a7186bd1b4e398c7ae8919122e43cc48d956f1fd23a6ca194f5da1f23f644884da79b4e246487c94e31fb224426e6c3bf075647f26d3cda71b9a1fac48d922b2f22245487c94e3122e55bcb7a87710ee65c7c4888dd12b6240447ae94ef20ba176cc684dcd9b4e37346d3979128a2245a6e6c7eb245624542cf90f90d7a538c4c489171e5a3f6c2b195b108864044be594ef255641c46f291c12036116c8fe8745060e0ea48de97a71b9a4a8aa28c6bd29c60f841ef8f2d1fb651449c58f331dde423c4885451ace63c942ed89089b4f538cbc889150b3e43e46d394e32f22131cb8d89150b3e43e480897ad255637943f5901b1dae1cfa6d3c91b122e22c4405956f1f921dcc488971f1ba256c4808905d1eba53bc2ed98cea777394472a8e591b3150cea198e189bcb1af4c118f19253647ea711cb9f1ba22e728d1c91909364a948d1551f8ec622bca8f57dda0562c9c597565d8eba2292b9ac31707225cd2abdc1272af54f6eb9893db2cb9522ea4593d4a79f2dfc959524f99ca493c9e78c8b20865f72c3ccc8b2fbb496464d987fa6b653f4c3f5619ac323c5aa0cd6e32e4963765ce890d12164dbc9b996bd31ba4acac11d1bf2932470c4838fdb0fee1af48ee4dbf984e43b4b2f965d2d754f269e4891a9b97372c6df53e78d7a4f9ac23c443083d58e615f9492a1cf0afcbd0559d8d7a5672965cef129621c1c96555258a426362714c7d3058a417ab10c7eb2e2e4e8428c94b10ac65d4aad7c909049656baa51c5952945566648b880d23d963a625b98e8a40f4a6c45d88b1240d5f7e486891131aa5f7aabfc91103a62424abf82450766589a6bdcd7b255e488a8dbd1b7120d36ce4838fdb1b6662247fb544fa4665a24b804f3ba5063cea94fce6b0e855b06b60929eabd30c4caf450e3884a262421155c7b08a4cfc4854e1f858a0afc3ea54d9a456202ca6c9100a273128c89c5313920e47ec8b893132e2d42763f8966c9eab54c4b2c55ef852612941dd95eea1f75974a98cc3b188536aec5e8eeea01b24240268f5cb21f023424a8203231d3dde143985aa1ff41c49bc8ef0afdb127c18f8358a67316543f59338ab6b1facada510f8eba533c9ae4d9fa7c6367cac04edd8c4a245ac78c90b10c663c29d8c90902424ec2b28c8312ca15bc64058916acb73e44b2d8b27234153de48980cd04963faa9e7cc71122a33949e752b396be5a945bb96b8a9a34a6c45890b6ac47202c262891aac3f245c37d961eae8b24241db8de992122434c2994929bbf377c4864debb14a555ab23c90d00a2092c86a540f92122a7ca028f9aa98f5b6c9e88f869b130ebc6c4828724a9377e1b383631bbd45de3fc87df0fb9440e881902322ed480eb5c93d124715156484825128a941760d881ad2d6d37867208de1284952468a39586af7f4a8c1b5836d2aa93a1663b948cafbf244495797dea98b243412594c4acef24448d78ee4a75741c47d84ee59dca3c4c405891b101e20349158909275659dc9668e7f1d0a15dc488849b05265efcb2994912986646482e9202af7f10ec405891b12125efcb3b92cd1dca2444742880d101e4eac789922b121a570ca6382930936530c89f9165281e591c6d0846d1bd55246a6f91652921531e82c891aacef2424b3b8913121a202c48d94c729865efc6f48e43173a2a7c8158f99101a203c9d58ca31dca33fc695922b2e8a1c8489f96231e3653444838a8b122a31cc9598c2729ee18fc4858b1326e62c9c9b797331d9e5af492491191f1e5b7ca9a9039164e5ccc9b78c73122a2e7478996f11b12363cb558edd26da24445bb8b7f16be5ae4b529263185e597ca668c7718765232b78d36f2de13b7624d8edca9ef4eac7898911093a058c487914d21f253dc88756f199ae31cc48a8b9d122624445bb984b16fe2d7cb7896b92bd648cc617965f21da533463b9721191a4974bf6935b29fa4d9c914941f0f3e4d62959ce43122624249d58f1305622434c54890b23ea244c487914d0d7643e495990feae8b530c78983bd133a126c149940f2bca533cc1c8914a98f2424406880f27563b94789880b123648aca6383bd133a126c149940f2bca533c48a9745058a0ac4a6f87b70dfe3b5c48788bb1eed531ea63922b1016360c48d967712263bdcc8792af1221643ec8c990f1229531e915880b298e360477b891b1f5e4ac44885745a0b22432a63d22b1bd23bdc77782bd083d59de405891b138a48ac26396771016246c2638ee5245639fc742891103a64834a63929b251159de9668ef71bd2126cb3b891b098e0c441918faf122a3cccba2842727261bfc80691cf121959deb3b82bd265e2432bdfc2bf2f7d63ae485886331d537a621e890caf7f202c48d84c524564cbc4864ee59dca2442891d1232f7d3b96405891b1dca203c406922b1bd236aca988913293643ec7aa841ea30346044854f55a456203c405891b1bd236aca98880d1226526c87d8ee51eaa50f4236890f24264b3477b94771216427470f8eea9eab3d544859531122637a4c22890ca13b4abc147849d077a42746d0828f235e2424ae390e303ce64127aac80f1bd254c47aa891320e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242448d81ad03620eec9488910a27707a48204ed187725ad27afc2c521f2538c48490ef077649dc83c948910de3d7cb8f91e723c63b4477098b4b14f43e47ec89109fc3246c7f090a1314d5306a6098faaaef242434e88e712364aac2cf90f90d7a538c04a849f06be58dc48b829523fa3f84c539577227641e42219649229658827bbc62530f53d7687c94e31fb22442816cf8d2e5a1fdc2cf90f929c61f542ed902d1c363d7495183bd29c63dda816cf8d29c6167cb9687f70faa0ef4a2e90c90bb643e48168e3d1c7238dc7c681b129c6167cb9687f70faa0ef4a2e891b219206b42ed92910d7a43e4a309789122a2424af191052556608ca058443210a4ebc6e283e11eca49bc7a158238bb61af48e198231fb6396cb8b8f6f24ea2004766502d922a246c95581af03665f1c7af835d050e4a8aa2ed72d0fee24547c692ab1222167c470945d2262245a882c9151f1a06bc0d9972d0fee0b2c16b82db07320e741cf91052e5a0b4416587f70b3e538c47087d5077a40b2882c91b2f8e244448d8915255606b40d8859f0d7a517447388df11b249e482c8421122e110448c922b23fa4414c118fdb219d517686487d5077a176ca2e546181ce51827c6d0f929c6404279ccfe121415e267369788ae5b2444b9694e321f23ce447388e11f1a245c48a92ab035a06c43f5891b11b2237c2cf8fd9123247eca0584432f963c7c8fe8f0907525ca49d792b12456478484890272d221b4cbd157a7a4563b5a8fdd72d1e72238448d88e711be236434e8f8d0362245495594e321f2245c94d84452f9647f41d493af2562118c91581ad2e523f6448c914b0d7a47ec87c97cb23fa0ea4784849f25364aac80d97a725463c440468dcb0da60d7c8de902705c23c1a8fdcf19237647ecc688eab1cb639ac6de970ca5635024958572d92223ce435e89151f1a4aac8e098d11fb6538c87c88e711c2245c48d869d11be629c81f922b1e5a502c75590f929c63f6448c849f1e3e07a46d38e6b1cb65c34a4f8dbda87e4b2a7c6d0f929c64042867d7170e761ce484894ac9e73538c87c8f39219e396c7358f8d1b7a4a6c48d86bd21a23fa440d89170c3a556c4268ea29e7324647ec89109b7b3e348678e5b122a1af46de92ab2382245c48d8fdb21f2538c4888fd91e725cb448c4dbda1f2538c80856f59236202cb7a4f8d8886244487c94e31f9a3e349518f05122a36f494d87eb0d7a167c9558f45219e39ac292815d1c9a1fac2cf94e31b8939368dd8f192a8e03b404080dd1e2a176c72687d5058a53e4baa4e4d893e131472682bf277a47f27c6c9151b7a4a6c35e859f21f2538c7e689172556433c78889111f1a406c37d91bb1e32020c9894f8d9e02245c29187eb1cd6396c2cf90f90d7a538c7ec849f011a24649618f8d098a0afcb3f4f8d9ed6527c93890c90c860b14397871f2ae24c0cba3861d245650fc32098471f1a5b444864f11891206bc0d989091eba47f4be384bd1e2159fe20f922b1e0d36f635e859f21f2538c7e6891525561fac8e091bf1b7a4a8c6e2d7a71c160ef470f4dbd9fb643e4a7196851b7a3714b8b85cb1ee93d76484808b02520eac8b358e5a0365b22867c9150b3e43e435e94e3219e246cc7287eb31a23d74731967f255647048dd929b122e406ca318de52e3e3b7c4888fd9123243444058fe91d36556c84885c50ace4b0c7388745058a110c6c58ddcacff43e4a7190109ebb1af4c7298d10fd6433c48d8f5d122a43e4bc894330ace158c33a86772cfe4aac8dd8917203657e448b94e31ce22444ac089191b32202c86555f98e8a57e438f95b1269959fe87c94e32021639635e98d1219e246c7ae891531ca59fc0d881ad25564dd4aed9843122e58c47318de52bb62444046971f123643e4a719073293d58c6bc89631123643e4a71938b21f2538c7ec8910a71724644059569122202348c7936304224e2ab3fd0f929c640426f2c91b2dea45ac3b9928cb1c33b8c3ea589f85260eecc4f50cf9eba24542cf86bd29c6433c87998e10fd6634494d89171bca4aac8dd901b2cfe398cc8185670ac619d46e69451123159fe3f589170b3e1af4a7197911bfe131ca1985670cea373448c89112cfe643494e91ed23b239b49614dcda1f23f6448850cf9eba24542cf86bd29c643cc3f598d131c24a6c48b8de5255646ec80d90cf1cc6373487c8fd91221373648c99030ace158c33a9450a19f4a6c6f287eb122e167c35e94e32f22131ca198675219e24644888dcd2cfe64342e58dd12ab64a74b485451a59a55c4aad9393258639c43a282c50886421c4c48422b207398c48b8fa90b8a191c30e8e6d0b9619047b792770c89433e87c8fd9122150ce3f5859f21f2538c7ef85c50b96242409380b31e29379687c94e32021638635e98d1122a43e4a7191c1255640426e6c1ad036224246e69290a6eb24549558f5d1d56167c87c86bd29c647048df93751fb609dc8ee8fbd25461f8473685cb1d2653746de8909224a3c5430596730c1a5e4493a8e631edd369e40794ee9ebb43e4a718f5d1b4e3d74c7086bd31a2245c48a859f21f2538c80892ab1bca470480d929b28661af42638f2d0ac6433c30e93ab057e640aa19d4332f21369e48b95b312323f6448858e19eba245c87995b331c60ac4c704f5d8d7a3d746d389150b3e51449558de52036) (ReplayFast.packedGroup 6 0x5aacc6350fba99a43eab66c91710c61894b669067259a1bdc8c4568996be4cccb44559d8fe25672a45d26529155cb65af96b8b14f629cb96890b0b3e604c2e587eb0e3e57f42b198f7122d5a2695996892bd5604ec5382c52e5a242c2cf90f929c624243f5871f0776604c35e869d2866245ac09d81312120eec83390790ac6022cafa8f74b0273744c0956bb922a31ccb5d58a7b14e246c470972d121643e435e94e32fd21b5436985db12223f6448c89172302189434f98f09bdf245c40587ef0fc24be4811885d230d5fa6a7197e929c65cb448598a71236238448b8def2dea3b7c35e869f215e5c32bf4c90912325fa44884def923622c431288e10b3e43e435e8def2b0a379486893c91dbe41cc2b193291d161a1ac53d8a72e5a1fac2e5890b0b3e57f42b18567122243e4a718fd91232242c29186bd1dba245c431989331ee460c96686f71cde4b728c0c9170b3e202cac287dd28de1fbc3f092f920462174a4158a7ae5a629c35e869d122e50cea19890a9d5b48ac8b1570d92165c344318ead2301629e48498a7122a5cb4485859f21f21af4a7189170c4a1fac2918863312663c4bb091830d3e39bc7b792770dba516cb6084c5219251f448856c19d5a1fac48b89150b3e5b04c709216a8b72424bb085232a96419c2b1891128b64772950c2b707224a82b60c91112120c4415b83912d820f7cb3c9100a8fb515425e84b512120c44a3e836506c24b1c7e68ffd3156055c0969290acf324242cf89112e8659e48b18efd3222419a884c3d32211629eb969845121550ce31298f0ae5b167c87c86bd29c65cb43f39433058a1c8438f98a71232245c45d86ff29ba172c2ea959d2aea1cbcba354338b3e5cb43f3953b21f2538ca1988df11b25a6436985cb0baa567448895751cb63f6448c891711761bfc966975b29e2622c48b8f7b1ef9622ec4591351ef643fc77a5699a866238448d88df11ce167cb9687e72a7615b487c94e32d321eec48b957b2a163dbc765879324ea200493e54dd92120eeca6e9492ad332424a1988e11236239c2cf972d0fce15b487c86bd29c6245cabd96991176237c2cf87e72a7615b435e8f6f1efa49dc30e86dd0d0e3aac90b56998fb20eccb4c8f1507be0f84850950730ba4ad4b2a4f15a1ce6492abdc9170dfe22ec484856d0d7a1464b9b974f2af643dc78a891901ca0384ab99149289645c2a19d72d0ada50cc77185db2bb23df47bd89169dc7167cb9687e70ada50cc484976121f21af4a718ee3224a245c7bd8f7ca24b1f7489296389dc7167cb9687e72a7615b4a198f6f24ee1b7448497610d7a538c3ea8ee31d5d50ce35e8e630a3250ccbc84eaf9222485ca2d8eaf31294af6a6787dd0fb2238418f891aaaf71f9c2cf86bd2af64af2a9dce6d1cd65672a6ec08b2d1653748b35125921243e4045968b224a5376a6e9894ae5b2454b96831112362384a67830d0b3e538ca9d94310bb63b8c162872121de110c93b92752f861b74400927d1dda485ab96c9150b3e43e4a71972d0fee3e34a2e837d06fe0e3c1ca838107065adc3e587c31bd25f84b8d8443123248acb088423122253840c492c9235658dab5bc6bd0b3e5cb43fb891528ba0e541c9838307020e3c1bf837d1f1a06bc0d990f929c65adcbe3859f29c623843b487dd0bb6502abe3c91b2f8e386c2e591d9122214948d59636ad6f2454b96945d072a1fdc1c98383071e0dfc1be8f8d035e06cc0d681b12d6e538ca0588e1255606b40d8859f0d7a538c2e585db2bb24f9c8ec89110ee2396c292925523223bc48d583591df602340498f3525455ade48d97c72d6e2442b1bc91b2c6e47f479c91fe9c3743e49b489109e6b0a0c777540ba1f24da4488545d9f1a5cb448a859f21f2538ca2e82c50e42502c2218f1f1e6a386cc53891922765224473869d11c21f04b8d922b122e53bc9658563263224444849461077655daa44d4e3058a629c48c84431e6a43e4a058f1f0e421fdc48b946329121b5436985db287e5f9c966879b0f1a1e748f3884b2faa4722a44c91729c60b14c53891908861c843fb859f21f21af4484946107765e2475c907929120d44780944d22ce4b0c6ff94dd2f2247649f396210e5e1cac9668e9b231144eea7182c508863cd470d90f92816245495581b12276538c16298a719c624642218f3521f2502c78f8721194606b40d887f7122a4dbc59392452de23d7c2ee85db153e2444809902b1fd22cbca9496db16264364a0997332d7a442c2518ed0a2172ddc5bf82d1184e492492689111906386c78f8c3b19fe245495581b3035a1fdc8218c73221638dcc57907d232234a4bc78d8b2a6a582c9518f1720725cc47099257191633c464d8cd730fd442e3908fe912220b14b788c27088630ec67f8c730b3e5c6cb088423122e335c88594e10862489c846901b0e4641f434f949918a22e742328d291e8d44ee48d8911303e127c1dc949f23fa44eaa2ed45d12363e340d781b32e5a1fdc48a859f21f21af4a71902d11ce1a747ae89191c7a172c2ed89110fb2245c70b879b08865f2c8a594b12c423bdc9df84871fc1385e48a891b1222127c95581ad0362502cb5a97cb293e385c8fe81e9207d38f648a972d1f1a51748168f5d21f2538ca308e3d1c72385c70e8e1b22ce0d44c2d4e39923238e41dd89089c7355dc4884e3da9c6)) (q (ReplayFast.packedGroup 6 0x1fac81788e11ba21adc73191972956110c48b96f52ade518c458880b2e3e230caa68fe92f12244430e95df20aa556c95192ab21224254a4a915ea32f5b4448852b3872a4bf415f9798a5f734acb5d506b8fd62384835906d25f55c16b8292b29dbf244476f91971222127c33186610cca50f448a83111232538c22190412ec2543447384c52756633c1de9055309606b46d6550d9232465c3318665122a50f44888311093e4104bb0992326020f841ef922b2536110c33090712a1a0ebc15f95572c224ca475e92db25fa4ecaa86cca31232465c3318665122a50f44888311093e4104bb099230fd6245c33090712a1a2d7c9239073162650849219249184e33fc98083e12456423494d8cd7088634ac5bb8c3b18e6338ca71905530964dcc0d692ab2dda504c5b4924d16fe5e3cb46960b20723c444d9961129e2451cbb980932e62527cb5d90c92daa581cb614f11a9c624548cb943d0cca0c44488849f2082245c48c86632ec23c4422190552556648c3f5866120e2543498083e107be48ac94d91812c024ca475e98f921523c0496d8e5b25463a2c965909522bd3c4622189113096415424f8909012a0eec12892f32aa63c44a4055eda60a5844981562da7ba58b4af6515fa2be527abb0c91731ee2034bb051978b3e460435e919711ce131c8eb5197922224541888919122e465c915880b2561465e48a844329c61af48cb90550622459c3f58ead2556648c48b8e232b16618ca8680dd01ce158c78c82c520e2470480d96110c3a5f22711c915232e37448c086bd205e34ac48c8443122e1fac188916729c6455482a8ead20e6612cc91936f23ae127c991929b29a2458c7f081d72ca60f7cb088b772c02388c651945b0706032c3df931f2159388e9b98b5f16d22dfc58994211d9e504c7118c27164e49149248f8f1232245c8468cd719fe338cbc698c7292e566abc6cc73164e491479492491f1e4dcca0996df2d1a40e461d960b16d22c4c73188df1232245c8468cd719fe338c35e8a892f1a471c8d08f6b2e0a49c493b92b30c8621bc9ee93db185e190464196bb18863a74b6a91e125be62d28cbd167122a110c8c08919122e0c4435e94e30fd6465c8eb9155205e4154756907322de127c221929b29a23f84b298dc729f145be8b7922b256145bec91844329c641543f5891722de245c24f8311058a5c6c211961107be06248d592af2142534490e978d2edd45bea869322a5634ac415e9846aa1b5a5c4d9950ca647398c48b8f6b24e2190c320861d2646556a839c44325ba648c839908508460f8416291471df2552a756c91712321af4485852310c61894af991271daa63e437d884d2c023ab48b758f98d7a63e28cbc91506221fac2218919122e127c35e81d3321a5344bc4929d2f1a4c14bb792c32726218c4d98ed72c2247b4a7883e1228e512c77a908f1e0a01fc6d992a30a4a465abc4c9170d7a242c29188630c4a587c994912731f363e4ad15167922a110c8c08919122e127c18886bd29c62424b6897a3012a0eec1288dd122ce554c3f59173205e4ebc8eb97891cc64ac446f91c71ed241548a090d51e8a48ac93892771b52555cc65978b1e3e190c4378dad052a4b648ec902123ce1904c5a879d0f4a187442d8f4f2311516e24f905d20a93dbe59794c6aec3242cc7b86251e553dde35e8f76aedf5804aa38567260546de72b91b6ad575cc49ed962d2d5657ac6d1976eaa1b39c4a864ebd922e1facb4b8ef50df63af4b0056979ce25a5a6ffc1d31bfe4a728e3c8d911be1fac2cf8e0ca54f057495391c6aa971af4aa58f77a3ea3dda96ed4e3036a4152745d5d1302d4ca67288e55260541cea71818d20a95c363f5890b31ee517c37b97cca15f199448d4edfaa5a164cb6853cf96ee4f3ac78cf9527a25af2b53d89931865b7cb53562191ce13348eb5475922e22ec37c9474a9e747f4aaa8491216d577e48d866511c2245cab794e9a262362a92fc91b11c2648c48b890b2ade18f47f45295a52a497a83cce8f2bad589e1218dff0441532e33288e11bf16066c0c8ef2a27b5af4b965181a9c643e44888fd9314e199448d89110d321a6c3318661287a43e4a71844323026114485913d281a532c8c098a71232199448d869b0cc619849d584c52bf9532e24f94cb063e0afc1d7962720f1532ea7198cf29960ef42ed8761252146062218919314e199448d89110d321a5c34d86630cc250f487c86bd29c6245424f83111d7e410448b943320224dfc8fe83a9303e4eac8c089172866538c87c9011036a110cbf182bf098a1fac83894e90b96577c72d852d0b8a159c3388673258646e4b0894f2a9d30afc262844312123814c0483b729d24a8cb249620a3031af4c5386970cca246c48b90f328653afe25e97feaddf24248a296ef1ddd3a867bd8ea11d7d5fa615f9846a1fb0afc87e55f5adaa5c82a0dc6bd11ae22b4a0d57b9922e1bfcbdc55fd8fd6167c48b953b0dfe22ec3a9950f2f4f3efca7897a726a93cc6a56929b1e615d1615f9744b02754b46ff91d4ae5b2ddc5bf972d2bc1419ebac93daad132ddcb448910b0ff30bc87d53cfad7a4f3a893ce6f1cd6460a92ecc3b18624f5c7aa8c432e42322c92e912730fd61e6b0590392e6261e2c63cc2718762d7c63989152d725784b46960b20724acc61793db188636fcb5d92332daa) (q (ReplayFast.packedGroup 6 0x39c2991c91127b64c8c6718919120e538c61d8deb120e24449ed87e30dfe22ec99189190ea64cb4961967f2f4537ae6f597a30b566114485844329c653cca2d92989bd7407c7258d2b18e2127c6418907308a242c6f58b9d15162c4cb2d84430fc61bfc45d908d248245d424f84431f6a0c7c6bf82bf251d45d6651901f24560f84a78917526164f143b0875b293e024c85091471dee5844a7f5175a116335c84d8cff3246309cb53501f8dfe22ec76b9355203d59fe3a984430ff652ccb3f501f8fc61bfc80f91752e363b5cbaf528fa4564a3c783809325864f14a4f54f3b08a242ca7194f29ce339c4735986732461cf2c33d92330ce58429edd3db12161aec4318625224e624c488891526462464188849f29a255c437b95ff1b5a48ac97e4dad893e218c818988d1af14bf6a68920caf9f242c35d936b1daa5f3c31e918329623d3a9edc911120e4f6c97e8eff122a538c22197a30b5614b4a79905511c206b46d683a9077247f48b28efb30a14bf648889072f4624449ed849f122a0c44a68936f25fa328c99189191516241ca71930124560f7c1f08e8b153e4ca4b16846530a158b64838deb173a320c48c908d151649046958b5f19fe648c613962ca603241c4888deb173a24549ed8cd7093e0c44a6892fd19464c8c6718919151640c498097ad1dae202cb358b5f1ece309cb00956d162640d45bb962f153e574404a960f2aa16146221849f122a0c4482a937f035a4aacc28949f011a024c95191471c154ca6b2d96db162643c4431961f265255b2b16cf99248649247c78b771876335c48a904318e6338ca098b692d4e5b7c5bf962ca9e740fc2448443062241549bf81ad1b5a0ea41dc94f2ac5f42346418915208631cc9208f99248649247c7965b28265b7ca9a903924ae4d6c9328b692c5e57acc3f8c8b193653f49b38ce919ee48e491993d726b2507c66c8ce719ea3dc48258f972d6233fc78e5673ace64a729edd2fd26462464a658d2b26de24446518915211a338c5459241120e37ac5ce93db1ca639b455b927107be0f8466b8e8b153e43c45bb8b272db633fcc918f9b3132630cc788b7f318d49c648893231232532c48a849f20614f6e48389111bd62e742218c3b25fa4c8c48c94cb1a564dbc6518c73122a42346718a8b2482538c5bb8cd719fe648c6138b2720aa4dfc59781b3035e5bb481f96db0912121c5af989931862da4b6f968d16fe582c81c95eb27b630bcb5d8c432daa534ca7292b92ffd4a9e21392a7317d3d9e35d88630c4a48327a9c6bb10c63d4a72dc6bb10c647d47a9569789221212819c2bf2fd240ccbcc5591ae923bc294fd2cf28c6409a97ec907122a0c5c15f8443072a538c1d79799275e5e8497e5165836236b41d4916523fa3fa481f5323a6464a7c488966711620f4c0b1849d29c6564448894e3295624241289356ab23542418895c32cee56444288489090e556c312969712154a7e48a90af26460f4cb8d843d0fc61bfc45d8907308a45d494f977d1cb63d9c29592711eda16ac94c910f32320a4c9ae975f064a50249aa92ef23454b463a99900a8d30eeca349164ad2f0a4c2238ddb2d2d43d677a90f525a142be9c990f6a53f39c494f5323a9c65f829e0d3c125a14e8e45d86ff264e1f8c3a99325265a4e8a906d55b1d8a3a8ab83c7532e0d3fe64889789093a0f4cbb5829328815a5e9ab905503664ae2bb5d7892ed60f4c87b9393122e1bfcb3b94ad10a2570c488576baed65e2415f9058aed724448c097890b3e2454188849b07a65dac88487eb20b20b1487b93932d2e1af448b967722c6580483c93030c3a18942b38ff90b8a396c8e7920d264645528e7c8e11fd21f4a6e9cdd3239d5e262cf9788a56b310cafa5789af122442947d0a1251e4ad293ac917101e60dabc4d7891232460435e927511ce42bc8049781098e5ff2804c8e70d7a40248eb8e630cc2198c838922ca15f13148579620a4eb5e243f8856d12321af4a719845088649d4bd195fd075e0afcbf496113062245c91596010dfe22eca7895a32cde039407b9799063e600aafed2752bfa5e8cbc498451216110c3f8953b1232538c48b86ff11763dacba78ef71cca396c2119085217656749bf9055057a48ac48d85ed0b9a06b4a78849f255e428477a92bd01263c14ad292f29ed75e24c22890b08864b743f8953b123246047b5891722f622ec37f86bd0cc2198caff90711efa4b349bc922d2a1e53c4bad8ef511be3a5a7b5d5192f12611448592751bd6245c3f8953b23021af48aa8f6b24e2190c7bd86409d2f3a5c89a4deb8486089c6e881d304414a6694c8e4b2e3549d6bc484430fe254ec48c86bd24ea0afc6f597e92c22245c969922b29f549d6bc487f122865cdc221953b0ada246435e927525a617342e49213122e1bfc45d92c3259a3c1cc1b9779296549d6bc497372bfa1fc48a19845121654ec2b6891923021af4a7189092da23db41dd82511ba249c493a94552c92190c400860924fa190480894dd314a198495191472a320a1cb9d527da2e64534330866311be5de493e97b0abfb5e24afe89189fff246c4058fff28f5440e48d85f30be2440abc4c59f2f1224548cb8edf1236199448c91810d7a588415f84430fd65844a7090a5205d5e268cb89111bd737ac48451979dbe246c33289151232460435e94e30b3e) (ReplayFast.packedGroup 6 0x127cc618b77122e42349858cd719fe611448a8311208631cc221890719064354a02970d11c2530c695976b10c62d7cb6690f305624424588842319c646842179689252254dc54f90392e42495ca278c3121f6322cb7196e4ad9b245c483859f1bae5114ac586610c7a464c40796ccae1b241c9859845122a0c44488849f2e1a43cc871943d0cca198cbb09040a1c75c3415889072616611448a83111222110c35e959721c63afc2178ddf2ad6241a83ac91b11c21994817958520ea51dc48889070cca2384c2289150b3e3fcc3f592d90ac644848388fc7061a1f74a5385cf21a95b36b008ef4a523127c188844304a2525475f8ddea1ab110c48480510776094486a901128aa36a4b5a570d9222245c9858443120e167cb868ff3288a1fac9bf85632522562c96196cd0cc2375c83892dd2a9555ae7f982d905b63c62be6d87f20725c2a6ebc9070b3e3fcc3f598c50ac6375cbe6570d920e3fcc43185632e194c2e22189070b3e1af4485930b12362384332902f2a3243e48c08915281a2444c828fd1122e55bc898954d2d6a362ca4a949f077a3bcc4848f131e0a455c2f685ef1b314c2e5449241164e2cbcbed8ecf12164dbc58991a12d7a44647cc9249173a5b7c9258443120e167c35e90f3184e54d44888b77279e127c9bf8c2f299a3d5492d89172522562c96d92c32ef20c44b42930b11c255ac6cc990522394c2e695890b26fe241c2cf90f30886245c948958b2dda4b6ca02908d19ae127c6138cff15122c9c58991a126de1af464183112d0a5bdc5af96b924665c94985928b19164984a458cff08860afc262990b2fd25844b9e922b2cd1522e65194fd21da522c9b38ce3245246bca0f8a9f250a30ec9405779922e241c48a931d0ada49d4bbc5291921201441dd825121aa607c948939ba99e4c72b34c917120e1f9cc4a92d30bde4b0cb3452239dde42840a29222a36f1fe43ef87d4a1db335c64194fd26ce48a4933941f27aa3cdc67b96d519d243b467197012be22a7a72ac9070b2639548db528b99064a2abdfc1b12f7d4d361d7933f2c0942fea33973a9b8302346e092f2af7f5efc85f5531877a0ebc78d581b8802606aadcc3af055e56e2945d28b2a62322a92dcc8324b6495c645904318e261fab90cf89240554c6a989720a917335c48b963d29155cbeb97985eadcb320c63b928b2dc9522e875948aad0b02341b3949eaad70944ab5912a9e775c0479d5569872a0c3482e81b1035a55a4b42934cac6717b42b39632a33f07fc8cf5365a6ca4e6a8b4d4cf22d14d366c48ef2a86f50dc7c058ef8cca63ba8c6cb8b231a2e226c6cd8f1b1a3c5a6c3ce4f1ca2426a72cce571cb2426a6c2cd851b0e3c5aa1bd5a9245d51ee48d880b28f54256a6f93db1236241c84a890b075e611415f8915286e0c349d9952d2b0a246c47082bf26994256a71891129be4f6cbf4891b057e61ac221866511c2600cc719131122a417482a512da7a644b47fa534d923622c43329056a9bf4f6c48d866512222384a7194df12161aec312959726ae2464ab784430ee21dcc7a291f51e3e63ac9a654dfa7b6246c470891111621994694890729c65e8c2d5844329be4254221891b0cca238489888b102c60a4cc1d8d8b0ee65e548898e6326fe37947f4928d2ca25d2284ac9192ade199447091311b16533c48397a3324652ac6398915184e33fc2d5936f19462a2c9208f99164e415459792ab25465f6ca4f90951d9e62648ba9249249a59cc5ce95852dbe2c4ca9a91a120724f3cc3f970ab077246c332956f25823c82bcad4e326ad537e48d875d29be5e529f4c91b122a5fc43ae93e930754f6e48893db2ca6110c0eb81d92ebe50f44839059324a584448c922b08e60f7c8508e71122a4acc48393db287a5d7c48896530886584482c891903b2075cc92922b214242347388e6b19ae0f7c6f38ce3151649047cc8b5f248649240e98b9d19fe328c7c88e511cde4cb4ab68b3b164e309c5978b771f1e5f6ca098b6916fe631c6f58f9b1622605c54f4f9199464f6c48881d903ae649423989072ca650f4baf84432c22416448c922b2142538c8468e71122a31cc7358ef719ae118c6f38ce3151649045af924303a62e7467f903518763e449ed89112ca6110ca718423283a063482a541da7b624440e98b9d151649047cc8b5f24864924c918c271f1e07640eb992507be241cc0b8a9f26de30ecb29943d2ebe110cb089059123248ac850908d1ce224546398cd71bce338c67f8b13297a507461794133166533462195372cb236fc5938b7724c53e464858b110c4a3e44b2d941331664fd459390552d1a46845bb97af20725d64b55970b2d761fecbe793d72ada48ccb5c92391b465e9454f4e719dee110ca7188bb2b8e1bfc73893032ae216ac30e8f7d24425d4cc1697b0ae17335c64190432e15619e4709585227d5f6ebed965a9cd7107cb08922b2c014bee65194ab25f55d7e48397a312214c2e613972521da5c82947c9152aaa47f4951808306f647028bac1e703d23d12a2dc7e928c553ce7679413316559fe1888fd1293d4cdea7e8d2b266d4816ac192ae9b97020c6e5808d06ce5b2c902532db246110c158890b0d761894b0891269bd72a2c59391a0a4c72a2c8d089072d72498a991cdd1253958eeb1d929ca7b74f6c9918e718886611448586ff0fc6)))) (q (q (ReplayFast.packedGroup 6 0x495c9ad926527aa33dc674936729fa326c64597312d5642f4b5952d7922e218c31286bb287a1984331904120e24a6cab886f72bfe47d497198eb0a364b7432a4eeb9216246c879891b1dd60f4c96b891124d24b5c48d8eeb07a6244424d97ed1e4149a648a991903ae0764c4b514f90a252b296bceeb1222242c61d92d7035e08f49f052d7984e2e74589942112364b5c48a831112223bac5af92432bde2a7c7c394132dbe582c66b84c51946410c6418c731f3249247c795352072495c9ad891707a63c84ae188512cee0a4c6ed849b2d0a4c2c25a84bd298610f4485914f254649a4bec9050a4d3246c48a8311208631cc66b8c2707a6242c6958f171de65cc401b8c8b193633fca7e936724d2507c79b96d5188630bca5e98412536121caad909f28b15d5680d9754a0a30ff44924e1389360c44b4283d32b8659fc77980931c26383c8a39051009e5b5a7a6c91b07a6360c6bd81d728963d34c2052d79222246c775930b122e1bfc1e9849b087a242c1498f212f46570cb3b885125ae52b4a25939331725bf484381ad0b56530c3f195312fde5ceca1791471b413bae48d8eeb21e6242aa2dc8d928b53bae613930b1236242c77589152e862c4ca10936f173a24447038b5f153e490c7c393f531322da4b6f95352c32328c67f9075164e5ccab0cc91b2c324c2ababc4312ead381e24f8311292a381c955943aac330c4499f839520655d0e48d890b21e65d0aa1dc44328763a2aba1cb9d184e2c4ca108eeb122a246c985890b1232338c488849f098a328c188891719ae34acb428b772e862a7c7c398992dbe423448a9043190631cc5ce8b1328423e645af924324923e3ca9a903924ae4d6c9328f8716d22dfc61d960b19fe4f5467b8ce926ce53f464d8c8b30fe5cc4b0c95eaae875d0c7038e8aa8770574a1d4eeb9dd6242c879891aaed75dac84a5605a45653c2775c91b1222127c3f18eeb122e1bfc45d891908865814162871f0e425844bdc94ff0aca1d7c90983112e555816221891b1222127c3f18eeb122e1bfc45d960512324c2c9a297ed2b8e0f847d089170dfe246445d8eeb1222246c24f93452fda48aca78930b0fc6571c65183e119fe309c8468cd719c62c4ca108d2b173a320c16196530826451c7d78fe10126527c97983352d9631c49e2909b1bc659c414398a1153e5a9a6f1c91712164a8cb7e944b1bc6521496b4fa1a3be5844ab8861d1f421f8c2d58ef7009e3df43ec95272ea60a549e64fa19f5e246c24f90a11fc2024c7d0949ead4f30ec7c396a6a68b246c775891108861f8cb0285ab122e1bfc45d891926164d1490489170dfe246445d96051dd624449a2922b29e25d6c48d83e10fc65fbc2d5953128b6110c24f8c27211a335c6718d2b26162e7415f96531c3e451c8db8cff20821ff4049973b18765a04a4f90b505d20cd48d65209a4563c1cae3961124123c6c8db977d0ebe1d6c3fe97b9253e397c369914ca68b1f8c48d97ef093e4804b299846a35b1f8c9e2909b18e22c4ca108f9912164dcc82a8ecf035a4a8c8d696f306e24d147a39609153e2a2c7ca57ed8886245c48d841f2ca640c480f55c7863e0ebc22189170dfe22ecae382bf2fd240cc8ef90a1072a4f1404997eca3bf245c37f88bb2c2239ac9aa91de9dd7245c37f88bb1232246ca6189890fc6110c488849f1dd60b1438f8721316e53fcab897b906224d443af921328d2542c78997269dd7246c48c9605098a16ac4888cff093e110c3f18ca3096a12f44c494c3184e338c589942112164dbc6958b9d190654c490497ef0eb63baca1e95ff2082370477b8b2726e655849bf98992dbe54d4b948c3b184e5084c4c96df2c162ddc3f189170dfe423466b93932e9e4c9454596ed23422d7c9e796b924664972b94c4252e520af485f4eeb92361314b0287e3298616ac77587fd2fde46dca988919122233fc24f8443122e516c61d8ca3096a12f44c486ff184e338c589942112164dbc6958b9d19064dcc95698993186409c59396df24ea54d4b05960d1dee5efc5bb85ab122e423466b8b9d2efe5d3c72f8a8b229a46842ef93cf153e2d7c931925caf7f109415e965320823704b9490bf82ae42fc9115729a6fe127c22197291de65efc71782871c060dac70a8e112e765d548ce815d25725992b02d30b2f462442a6fd76b29bd397648b88630c7a18fc72e57e1894a5f8414983af009e5812773cc9b1e6e3b9a861c73726415f3618683af26fe6414b5a50759a56245463990752f994c2e483859f2616246486197db11c21994ac292c11e422442bedd30b1232246c1e98f211221430e98590c311c2246448d83d31e422442861c9072616242c8618d292fb6199435e902f21f2246421e940d05262e7454492411626596c767936f164e4684b5e91192dbe436cab08cd7122e1fac2cf8c8318765a34b0198732429580e4848a9f280a562cb01891116ee58f4bac8f21094a058c7ec983b2e020f5c8d28f571b1630c49eb8ca31e2e3d5467f924eafb74c2c48d90c392320f4c7908910a42b0eec0288293087a561c17794911c3e447c04894c92a9a4852befc911012a5f7abbcc907122a15b43f589172ef2430c74a92c2a80759d4a014f4799063d1c15f8ca2a0eb2d7cb8254c1a9823662985c9070b3e1af49859075173a2a249208b27165e5f6cc4c96df1222) (ReplayFast.packedGroup 6 0x3b3c9248f8f2616244470385ab255a242c48b9177122a202c458916919ae57c454f904318e6516cc438ca326de320c59397332d7a4464b6f95352072495c9ad96b3087a612c14984a507a642bc82f97572f6a60bcb2988512df6384ab59cd292dea3f2c46193cf2d6630bcc3f8c4319165b5477351b792225e8c9855887922e381c9f8965d11c262bcb7a88372ade1dcc67f945b173a2c4ca108665310e4dcc76794132dbe2c9c2d592ad31863d0448a90431062230caa68c7316ee202c7e58d291946242c9b7908d116224440b184a52616320c14995f12d662a7c66b955b2e66512c311861d279e41c4a9b91b72072408c92b885b26b65804ab690fb0b56238433286bd1b22633cc6693b8a1f72a2cb808c3121f6322c64d90ed184e10cc98496fd036a3c2ac43c9112f464c2ab2ed3f111c24c2cb2e89151c0e621c9f88665122e381cc5796f51062597440588b112224c2caad944b097224544858163094a10f4ab493ad2dfa10b4978565da7e2238448b86ff27e2202c45889111c0e10f4332965d106252b49c9913307ae0f54bf04e07a7e2238470350fdaf124252703d30b1c0e43f448a839f267e4fc49d997970c7e246448b880b27a663b448b8919267e4ecc2d5967eb1db218cc7696c924be119482d50fdb08a4cfe9f888e11c0e242cc91891727e2242cc578d29267e328c67f930b1222245c9f888b10cca246440590fd122a45a4c898cd7164e2e749b98b1328423b3ca0996df2d0a381c158904318e64234485936f2d26338c6418c3b2d1a40e492b935b24ca4f5467b8ce926ce53f464d8c8b20ce4f3cb998a9f04a20eeca4950fd92324fc4703890b08664ecc87e930a9c0f381c48a93b327e2494448c86652616110c2d5891711621894405967f2a2a619c47087fd0ff24ab494f955aaa2b16ac1868395057e5e644709585017e02ec20f90a12a2959fe9f888e7315e5614ab74e07b08a4942794d24524922d7c794525199ae4c2c9f889192766242c47086650b564ab448b9177122a410c639945b211a202c5ce8c27162650847cc93731d9e49247c78ce3190630ec99f8ca324a2242c48b933f088630ec9f888b10cca246440588e126164ecc2d592ad22ee24548b4891132264dcc9b78b1319c62e74c57976b2eae381c54f8b27309633fcc17967f25ce024c162971b2f421194850804f30a14b9e48a9043190631cc61394211f323b3c9248f8f2e665af488c96df2a6a40e492b960b194622c4332880b11c245a4c89968519ae42342d58f172d6a59fcb9883bd25ce4ce43ea86d515164b3c5bb93cf2ab630bc3118c432de65b5479d52519a525bd47e5989911865accb6f92512c1640e4b98925719164d6c64d926529fa4d9c6748cf719fe4f52c17c44302ae64140d691a9009e60bc04981e72142488c6c19924b05f5a14a4f982f30de519c17595e4a67f110c9f888b10cca246440588e126164ecc2d592ad22ee24548b489113226516cab4933f2ade5bd43de88c32f9a415487c8251047a094ca7192a925ce5fe4a4f955b06c20d9484f9210a67f4c2c1ca933f27e262bc8195177901616ac47086652a321d7487e86ff315e392c77493932e3652b48bb929ea1fb16ac3329519315e392c87e9298a7672444bd1930ab10f0c3479783af057e621c9d953f192364fc41e998d3122a0c4448892912e7e5d04c925291a522246c2d598d3122a0c4448893f107a6126c21e8eeb21064b5c79050839dd6245c312891b29861aec25a84bd31a6245418893f11222058c1e9849b087a4c2cacb908327c24b1cc478ee508be5264c4082731bee35f48cc95d5270562060ec81d72fe53b9648b891b282a4434c20828b1dca4a6cc4097b4b11f126cc4797dea5232444bd1930ab1a7611477553f19222246c9f8891531a64c2c94896931dd634ac5ce920107be0f8494a8b5f164e3ca454f902b165e531ca0996df19fe320c87997eb1622328cb99968927b94806488891b27e2245477592910622127cc698919122e189490081d703b23eec21093932ea94fc677595731231634e77598d3123261149f885ab1222246c48a8311093e110c96b53f192363bac4889845122a4a44188898927e2075c7ee891b1dd62444a619845122a1aecacb930b25220c4425a84bd1312117c0eb81d9255e3eec48a84431bbe013c21297bb29314fc648d8eeb1222245ca61849f308a245435d959726164a441cf83110c4a410494d93f1122a244422182b12d0a3e4cba558d3a6165e8c4885291a52216ac48d8eeb123255cc48a8311122e218c31298d31222127c61386bb26162e7422192d7164e33fcbaa922b07be0f849598ca3248e56a41f083df122a127c188968508c6594c957804f30a22c447c38a9f04a20eeca4955a9a5fa56a4b6d8b2f284240ac5888e07153d491e48d891516be491c5938f2924923e3c24f8311187631cc48b8d2b1906504cb6f95352c164f7481c970b2e6236146c396ed2f5e4bf2baac91b0622245c24f903122c650240eb81d92eaa55c2948c9112f464c2ac69c91b1222127c6138ce312323bac9858443308a5e8c48a85ab0622245c84692d71876246c775930b2f462ddc2629845122a530c48b945b19ae2e74593924516be3ca49248f8f208616ac6398ca3096a34ac64198d3255a1b5467f9291153e40acbee94c731325b7ca9a960b2072)) (q (ReplayFast.packedGroup 6 0x37448528ca319fe4a7498595f7214a328c4888f671232577c2218e4911c264243329519122e48ac45891692262423466b8243121631cc694936f19c6130c25d8f28a53b4a74bff8b5f039e490cb639147249237f4c388423286a376c2188a9f20fa3e1c7598b69249a2dfcbc7953520725c2cc3f970f2d722c9cb9955f79ece57dc48389191c922384aae990924561fac96d958b122e538445896f52ade516c961885b20c61dcc3b8955b27421874b9c55f7a61624446e896d09ecf6424724847707be0f84c57890b26163d9c851929d12213d9e48c8f672bee24427b3d30b122264241ef83e112123c94b684e499c9224647b3930b1c92642448d89171222090c0e9898907be0f84851822126a654bc94e890b093e2464bb5922b062249ec81f94d121423bdc9d885ab1e553d9e48a930b3212246c1ef83e1214624440e98989253a55cc4854f2b9216245c4318f2b2bfe3d9c7478fa90a4239d497b953931b21a7c73f865d2f8a456a9d8c91124f6428c1218909276241dc04a969f00963f4407480f1208e0d5cab995669c9339249e1930b1ba2642448d89171c9248ac985898912325dac48881d3093e0c44a688dd7207e3bfc48353c3b08a245277fd9091312245c985891103a6127c18894d10c4a1af412183df07c248ac22182b110c65a148c3885132363bfc48882431f253bfe7798eff27864b0c7778567012651e2724c91b1222246472495f7a616557448386bd093e074cc848989122e0f8491587eb2bee562c96d94d12ef24b0caeb955b0c463bd4782890b120e4c2c2218dd12d0a108c951914728b2423c2928db29c934c2c48d891132120f7c1f089091e4a5b42c84d30b122e642435d86251c9222c46e9843d1b3624441218163094a52d470c93851b3e500a6cdcdd3087a392447089173212366cb3b9897122e374cb3b930b1cf210f472488b10cca642431286bb1b3624440e9963b21ee4f8c9c990790cba5492c4bd6f51062520c9c984269ba7392447089173212366c48c90fd1ba62464c8498971b3662342219100b11b642448b8e491222366cc4693230cca2384898930b03a60c44242891931fe202c87e88b10c4a1aec431944328b635e4c62955b1e56148442491cf122224647248d932b5d473e73a98d92a7218f432c8773239e3ba4b545897aae624526e9d6f52ade511e3b8877323ea202c458866510c656f4778944731893926c848e49308a2452724c91b261639246cd991903ba126c1888dd3312d3926c8489191c9255cc48a4e49a616366c48d83112872244273cce79087a4c8c72489173212366cb8d91011162241c2cf862510c6148ca2287eb20d64cac40a904f21ea3a7caad4e799c92245c45899091b36246487e880b1bae110c8804dd7920e167c6eb88630a46511496c93030c7a39e47a94e499b364c3c1588d9b120e246c7fc859f3212245c9858dd710c6148ca2294430fd63924330863d1d824cacaa58ef523263a9448c920721994c8e9a1930ab21364247908910a97f24543ae931cb2136424a5f890b12224c2c6cd932303a2073cc924d9392224c2c0e9932392224c2caae8d9b26463b5cac58d92b213246c6cd891726162444a1c81d30622407c48a57ada58652b2a5fcd9b121652fc48897ad2b5f366cb8d955d2f46241c3f58917101622c44848d9b2616374476b95af32124caca6054bf9212366c485971b122e4c2c48d89112872074cb0a8311299e52fcb215779922a5de4c4a4d9b9b363c844884d9ba616245c263891b1162199426896f52ade202c48887730ee2366c31288631cba56f4a238ef120e263ac971851b1ea6110c96e4d9ba616242c9b78d9b099a131c48d891709a255bcaa696f52e3e1994a8c8c73122a24448468ca31a5212ec2618213041e335c2218dcb19fe4f94613940d1fde3ca477996b519c60ea40b1981b2b853ca661d8b132842242c821891119062c9c7f78ddf26e63ca478b949531322a7c9269733285a44f4c3c4d9ba616131c48d891709a255bc3b887732a9a5bd4b8f86652a3224544888215041e082c48386bd0b3e1facc7b84432da25a1498294e12b1636649c988631fde3c146cd58a7888244e2a48c9091eb65242835c6bb0cca1fac83591cf314e63126fdc3bb00a237ea7adc0911eb5590e48396430b3e1a9caa7530ba6164fc433289111c0e12949a686bb11c2565cc43922b07a64b0448b98032a9a1dcc3b895851162189448a983f2a5a4f4c48493b1012a4edcc5190811c31621e48898871e41628e7e88ef3314638629a6d3f111c24d32a6bc25329ad4d369f88917310e2444703866526164d348db85ab27d2058c21e83d321654fa69f4983b2a9a22c44858163094a10f41498f2130965a146ed91a524565284aad944b0c3a3fa477b93cb0126527c7e795e525563f441dc96fd07fa10c495c4d9b92163bcc9518d9b20a960ee703983b122146de48897a326154d364858911310e381c9859885094a0a4c79083d726994ae695c955527c1621e9f888e1310e4fc48db97970c7a1aec48b86252cba624c40588b11c0e3fa4a3788312ab546de48897a32615597648b988727e2381c488965d11c21994bcb863d0c7e46dcc7f98e725d606349f051b79fd255bab2ec9112f464c2ac43d88712165974c918c26acbb33fc61d8b9d162650847cc93f10cca597447091b726e6) (q (ReplayFast.packedGroup 6 0x2e7448487fb26e64dbc54f9733279e5084c4c96bd2e5a630ca9b90f3184e30bca668f552fda0f4c6718cd716ee33fc69589a5194624546398dbf30fe4bec72c918d24662d7cb5c4e599876310cb6a8c511cb25dcca4b8e7aafdb238448d88e7308e594c24f97eca92f43e4c82501fa616446c47388e11236244496898a52752407c1ef90a1255e525c745891511761d4c9448fdb28e5407e2219847317e594cae8901f12295fb647388e12fda41fa968c8e11236239c985891907a65c6c4889205235e245448487e325a1537e470891b11ce3fe287bd11b11c2246c47389a526161aec87b946d29be6314aff891122e6244498590f728da269488d88e11236239ca6f98c52bfe218c31286bb21f21a742219845122a5d5c88381b5036606bc0c68187031661ec7a984270846148491583e1228e594c040831b25fa124424c845b2aaa4efc8e08e212369441e22191071f9a5f1478f815d009e24246d398911df24284c5f51739bfe45cc8fa8ef9088635ec1f090a1228e013c211818d20a935ee2219847084e649415e818f1af543de88d88e11236239c48c83d3087a43dc82c818d123624447eb82e920a9446e985911b1216392435d86253126218c98592a528da57fc4888e751c92242c35d862531264c2c952946d2bfe2444acb9845122a0144ae898a5228e47cc31e8e092962526c89f83bd2d160224a4951f39216611448a89112ba262948a380511c921aec312989326164a94a3695ff2b2e218c8f9917f30265f4c897982b21423e9c77791d11f72452c70494b12936613481e4e75921216acbf38e09299e1dac31e880f236639d4b4784c725fe4bf288dc91b299652ac4888919235e24228a5c0510886452a952c90b308a245472486bb0c4a624c985891907a6244495289091c12446c31e86612f2560ae02882c33055560e48d866526693926470891b11ce2694485930b308a245472487fb12224814a36958328661a748fa94df2b2950ceac1890b0d761894c49930b11c2239cc22891512224814a3695ff1c92110c48d89a510c645fc73a912f286648ac1f08f51212a2384473890b308a2454488920510c6189435d8e7531264c2ca3695ff1236594c1618fa7093e4bf284ad09529f2013c05e905522aa4dac87c8ef5229652c4c14509591c2246c48588630c4a48ac1f083df11ce1aec73a9893261651b4aff8911122a4abc7d3849f25f950ce473890b0d7650cc84a88630c4a45fc8f9930b11c2611448a920528da1fec48d88df134a624ca2d94091df60574bd094b11de20b147a799010aee55c43ef9159116a43e483d540991ce502448586bb10c6189473a989326162384c228915240a51b4aff891b29223e9c8a391631df24b34906507ba0f65992ac1d30b11c2239c4859845122a2444902946d1c921fec221891b0d761894c49886300a26294ae891472b0618f420f91f520aa39aca58922b2a4e6424be755839216611448a88e112362444ae898a5228e014443186250d7645fc89795832923239c221841ea40b246c48c83d32cce50249024e49af462442952c91931aa4a92be7d7cf1de9642648585212661560ec1590a0a54b6294ae892a4a5eb242c29092f4a54b246495295831ddd4f6e4889357282a013c9574ff99ff24f6a941c37b26c13cc679891869cfb39f48c14f49964e3d24b808b8917164634941868f21353b4e24c8ed2a6174c2cc848e4929223f4caf9891707a6246c9158ff50dfe24541ea83d71eb243e4488927b2fe557ce48889073212392448b8fd30c4a1aeca4883d3123622c421e922b26163fd44318e550a46556c37d93e32be64c2cc84922b1c920f4c48d8fd3087a244448b8ff5120e4f8c37b88b1036a64447bb55f3abe63a9c32e8ef49eb31aec1e9891b0cca23847ac98df25813f4e485930b321239241e9891b0cca2384960922b1fa62454aa68917116256ec1ea83d71222090c0b197f3319a5ef2a48d9091c920f5c98583d512123c9412594909c9339247b389150cca2464c8495191c9639243328f67122a245c459875d31fe241c35e939d0ada1f9cc4a86fd1ce6425c74a8ef50c4619f27b3ce49122e3d9c6eb93d30cca642491588b111c245a4c7790fd12324c2c2218dd1308a218cb64901b1222090cbff944708ca11dcc748ddf2385511e7e494472add375e7248665321248ac48b88b111c245a47b398ef21fa24644838dd7122244c4985891104863d9c48b86251c9222c435d86651232642491584430562218cb42979d1e96520c428991b1de651c49a481bb31b2147475158ef9c92246448b89110cca6424915930b09a222c48b484c72ade5bd4c778f672a32105c25d84c3041e5e8c6ef87730ee247d435d86651eb216ac48b88b110c6511c89695bd0bb6645ac77d30b120e167cbc49909083a105c10a84bb0986084c10784c709a23d9c35d8e490cca246491589112da2245c45891310c4a5bd4ab78f931bbe45a46eb88c30ee61dc4a4a949f2f3a47d478996b531de0ef46f791572c6650442f7910310ba52ba7b3cf6712163924332891932124c2ca8c95f7044e244493d929d073e10cc720803b284a37849558dd51ec23eec7bc83e52e324afcc2180831f454a7698599091c92238448c86651ece5464afb8911122e309c5bb922b116245a4898927b048631cc6948b1328423e64485936f0886) (ReplayFast.packedGroup 6 0x3cc2a5bd4b71e6148ee9a3923aa4933364924523ba4ca53f491d962b201e33dc9335623a6b653f4932962b247633dc7cb9267a1d248f29afd35f24cd4b469af8ceaa6cf4d9c9335249a6ce33aa7cccf99249148ee694923aa47f34a491f523d9a5248f2b6dcd2b24753626695923e9e6334ac91e50d5a1aa2432862d0c51e614f069e08916a26f44dc48854d78946535a75fc43f1d7d5a26b44890ea6af4d5c48657a98b325ea284ed09d122963ae72198ea9b1f363c6c4590fb21e2442b6ed6dd12214576335915ca56f0ab495b58c58b6663127cad65b1f2943c687896daae2343e4b88558fab1e4b4498584c51236199426788b11b92588c9158f2112214b4698592d12abe48acac786ff11760afc22196112126187480a890925264e8cc22992312154e8e83893a2aabf4c2caaf911b25a20f7cac783e1122a0c5c959511ba996246aaafd58f122a4b44985891907a6557cc7152d1ab1e0afc221841ea02b4054968911b057e563a968d58f25a2539c4888251016a611c1ef83e11f824284047921f057e0edc028980b2ea1611ec2382bf2b1d4b4648598452029446e985891b0eae199445d88e120ad4056ac790151229563eac78a9f2056446c9b78b27165e5b6c767930b25a22424c0a8c73122a5f9c3b58767295634ac48d85ab1222328c6ff937f173a58548468fef21f2094c8a691f519fe43cc5899561184e5cccb5e91192dbe54d481c92630e4257fc9668c3b19ae565cb0586bd15163f645ce8a9f20564dbc5938b2f2db63b3c58997332d7a4464b6f90f3184e30ecb05876b0e424b341628c732ac254d481c8cff08864dfc48483d32b8a62dc5af98dd085a10c4b008c2f18864db454f902b26de2c9c59796db1d9e5cccb5e91192dbe309c61d960b0ed61c849668c7312121fec78194232ada538c891985f1d121e2cb9297ad192a3a129b6d36d2d9e363414496d52f6a31dc200972f29195b3e8158b2f2db63b3cb9996bd22325b7c613960b18e65b3c779985f1e025c94bd68e849fb3338c7ec8e1f1b1a5cc4c568c772daa310c9e78c2ea4c74c2c968958f1212605488d89112956246c6ff97e70ece1dac2d58fef21f245348fa90f3173a2a7c9b78b2716265ccc67f9615211a34ac6518fb124c64c2cac789090b564b4486487ed2c2a110cc0a89152fce1daca6787672956246c488967707a64d3c14497b510a255947078e151e9a02049c691bf1dde4a6c77b9590a69f4c2c88d89112b1e2424a55891b1bfe2e7454f902b26de2c9c59796db1d9e4b44bf387670ed616ac7f790f9229a47d458997332d7a4464b6f94cf302a63748798c27185e53346398b5f21921fb47d88a8b2ac254d481c8cff04a6110c9bf8d2b19464d3c88d930b2b1e242496885ab1fde43e4bf384432846538cb0d534fa6da4d3cc2f972518ee4914a718ff920aa12d494794d318765232922c9090b56586a931cce324c53f6622189090b5606b482a94e32c353fbeb0a908d2616446c488958f121252ac48d8dff173a110c9bf8a9f20564dbc5938b2f2db63b3c968981518e62454bf3876b0ece34ac2d58ca31fde30ec7ec8ce3248a1c8496691b319fe43cc66b8b132ac2309cb9996bd22325b7cb46960b2072387c6c69731315a31dcb6a8c43279e30ba70fcb9d20562cbcb6d8ecf2e665af488c96df2c16335c8468ef31e025eb4b9898ad18ee5b5462193cf185d5eb66288d870e4a1c8cbd65245a616563c48485ab25a243247d88a8b1fb2338c61d911b12224dfc2218fef2c2a4234a55891b1bfe2e745939245153e40ac9b78b2f2db63b3c924981518e62454bf3876b299e1d9c6958ca319fe43cc6138f8f1c3e538c96e8ff920226264b6f968d2c1640e47cd8d8d2e6243dc63b96d5188630bc9e791a1162646cc28d8e5a9f37246c25a84bd0fda2a2c9858dff173a245469585ab26de4d3c779928f1f36020c1ba926328ca2c4c22c92d728ed387e5ce89090b562a7c70f8b132e66498a70fd8c523653f66b0a844322364c2c968958f1212605448a97e7299e52ac48d85ab0ff62444b3b83d327c23f640d981af009e387c985958f1212446c48894ab123612740b196152cee110c7f7937f25a2605448a97e7299e1fb4ae88443203e3bcc6e19415057a61a4041845f28c9387e8648e1f2e3662dc25e914f27b64abcae89841090e4efa8a7c3d32cee110c147938d2f6a406c8a755d192360f4c221891505125ed442895651c1e3d34040938d2fe5498e639924520562cbcb6d8ecf2492309c7c796bd22325b7ca9a9039122a2ddc9e7987f185e43dc63b972516be498ab0ad30b1222563c48494ab123624640b19508a03f110c9ed4dff898e37faac7c91125a24c2cac7911b12220944968930b203e532ca36891b2c2a57449bf990508864ea4c5297c5228e605c8508fa7036606bc8e88ef31f72020c044952d1bee1c84b8d90872bfe12f425a91b50d7a53247d2903b1b2a4d828dac1850312020c8da989d25064efa6fbcfb12192110c3f187ed236a10a425e84b520764a3aac7c915302a5e8aa96c5ab2a5a563a81dc3ad207637dc75c51b5831206148da5477a8ee5eca87bccd73159407e48891af12314b4698588e725a251b480f89090ff6110c87b87530fc64a4cacf94b32c225ee287bc8e11236446c59390f71626537c968908d1222407c98588e71bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x244cb3d8917093e1fc415f94eb063e5edcabf94531afe0f7cac5891929ea4124c4497992eda4b4c19b92c324ea6472a35d91531814516a9985952da138a6985890ca21f443c71458c19dae6302b7bc9172dee24448a2891521aa243abbbc9070fd645742f6907127421874397872b2a79544622193ff2c2254bc98292869d7f127c1888245292a5c0caa080c9018a3afc1b083652a225dda88fc7eb20da22c4c5787691c86447cac4905f28d6246286ad8af120e243486a95330b3e4dea86ac90d088622c4c5789070fd641b486a890d088622c4332912b261651acb2050d592264ffc121952f21aa1da47218df92c814356188849f21aa5a14ac593052a12202c6cc8f052c3e3edca3855099232058ca8456f79222241c8a287eb122a243c48684432dee43241628917257648148ea8915228a241c488890d2dee432495d9205058a5e8448784430fd65c6cb3d84232c2248ac1ef9597274624341218443058a58444878dd12c4e06140c897c529f224247d38e55250d4e8e9ff93a32a5e06144849055260a013c7d39286ab2f243495d8907228a2444b7b90c92e3648ac22182c5121e1c8438f89172c2259ec9b789152cce335c61d8cff1512490459393d11d9e3e646518c73184e244c5ce86bd2bfe5e247c79597318a641458991a12d7a4464b6f953520724f3c617987f18865bbc9ad8311093e499ca6894fd27323e5c91851d592161b243128863083e59ec915901d28ae4bdc94d903ea577243c8a2890d120e2444b7b90c90e421c7c66b8917187633fc5449241164e4f447678f99194631cc48a8c27098e12f44898b9d0d7a167caff8f8f2576475c8c098c512162c4c9b791a12d7a4464b6f95352072475448c8ce3211a2ddc9e78c2f30fe310cb77935b24ca5b6c8078f3121d233dcb1594fd246231dc188849f28325b548208a9f29a647f4be251d5920e131c489859f121a432438f86bd0e4257fc8eb9181318a242c8ea92bb122e262422191af02c612749f0890923165c440da92a32b163954704910d1e0a4b0c30e8e9d1dea56b48dc56f7951249044868b2727a23b3c7cc8911120e45143f58ca318e624544878c2719064c2c188849f12262e7c66b9685098e3e3ca09966727fe59ec86a96df1232338ca9793052a6a30ecb7b90392c1633fcb4e908d122d43263f58fb12192244ca9984c726f54c1e98389069c7f0614be2509fa6b631dc9339697a46253f2c19c49f075e13144899663116260ccb4b909f08ca0f841ef8e3f06ca53d4b70972320020a54789809303c238948508fe71dee556cac4861d2f523bc284fc4c5124a427c78756e9871e5ba2a58d46d29626164aff9006a62f121c2489040add34654b748924ad2f60cc15f8317098a5a5c84f9317124a3c3e1c982291e1d451648882bf098a243c483890d08864514b419145121a110c48882bf098a243c483906121ce4c3c82f961124560f7c48c90452c0239543f593211b315a0e484968300a21fac35e859f26161994c2291d7235e5fd4bf189191f5660248f191e72c223b8448b941b1c195a5e2439696a28b24342218911057e13148a28915122e244426283171f8624644868443057e243c483906121ce5d14c19930f3002584491583df208a53d472a930b2c4e1fac990930325865344a5684910dee4014aaf9510ae8b243426289071222418448a83171f86246422182bf121e244c72a9611083e48ac943514592120944c52841f07be4514ba25005920e242cc7b85632009631648387eb12261af429198c5200646ca943c917120e1fac24f932129a24c0a830d5330b264dea983c51f26564c1c8305003920e158c80158f5b1ea242a7a4cc2715122c9cbb38c2f188631cc48a8f49283231e4943923125a1506654489072daa50649fd9700a50f4a1cbcf5231a08648c2b77d04324b1427648a875d21395fa648482512fd20144873844307be5bbc8a2965730a63814c0c4d87a96e361c6388915190652dcc3f8d84a567241c4849405153e2a245b490f112193c9e793872523c9446e221890cb08b24246e882452e894e8e4898f2526794a4e5448a9f281e480aa6bc44129ad405682e9664a00b4014483583d8ff61da4c1e549d89a2527296ac2c52b695a7648a8c7320865a727adc909049603147ad4e7d81924032875d2431f31390e7228e430b3a44827e3c59d1f8d557e1d3838f07193dd64848047025e3dd27e3c5991f8d5cd60669734a81f2a24a078906a7f72adc55a93fb0c065bda9ecd7851eaa44a49ec52679232338c93352d1a9fa4b42950c30d099a4a82b8bc5ed2e2d588e86c9412a477320c821923aa51724540418367237548f691e90e0a4b730bc92d928b2c4548ee92b923aa5a34d9c66c96db25a2557aae5d58f2b962442c36c42b30d956362d3958c9b0b36148759336ac7f1124b1f50b7896e122485b563f849a58fa9e8d3d12cb537e6ac48df89f2f5dccb565559aab23efaae5c91303a6572a6c4cd891f2d499eb15908d24cd52debac8c2f24b6310c9ad96d524ca4a2ca5b4e779cee39f2b62d6c506e60ddc4925267a4ca499aac7d58f122d48ee9ad923aa7a34f4496a50939e62403a7cbcf311f2d43c67c393d121e15a7692b973126b64d1c93294fd2d394cde92b934726b64cda933d6db19ee499c7cb54b7adb653f4a5b8f96aabf33dc8079267a1d2) (ReplayFast.packedGroup 6 0x1beca7691e9122e62d443592731d32647c8f64ed79dae107c16293071dea1becb0090d72636203c966890b29623be49538908b233245c483890f1cae5e1cb7b94c31f2a23841e999189caf3e54487930b1219393e4838e4f1cae58d27dad6f71f2a23847da8f95122e241c48796632f0e0c5cb7b94c3057e167c4888fc312324c5c35e890d314a09442218ed31d525f14b0897511b020f7cc5f5751920e1facba887cb21ca56dc76c4fb59f2a241c48796632dee167c48889091caa242415f94c3122e241cbc383171f86246424f8fb50fd642e49159321250e4b0c4d98e5112193aa62218e6a9ca3110c7835663921e3e54985890c9c1b3834483533b8dee4ceab4bd72519ee31dcb4b962a9f2b5bdca61890f1f2a21f4448888d2cc6241c72889172776188c48c955b1d520f4c76b91f8acc7243c483966312161b2448896f71f2a2234a6189171fea218c31286fb121a4deca9987eb25b2407497a8ef4acc72444b7b94c31f2a2234447890f2cc647bc4868907122659ec9ff937b0486110ca9795b512125dec06490a1254d56d648387eb122e405cada958b260a0b148388ef52c221becb2651ef92225bdca61890d122647bc9bd5663920e5bdca6189112cc63e544878917213a223444789131d7e2424483967b0fd60c44486937f04865424a88981f058a0ef43ec5663920e243cb7b8f951222530c48b909d110a598c1d7849f063e5a146c78913121a090c9fe918520ba08a4c0e9665088a111c21c8f1f30ca47aa753c90b122e556c4318ea6a657400c8384ed99db24cac77a57178ace5c5a7cac90f120e1fac7ca890b0d92244448996f72986245c43186252cf64c5496c901d122a599c48c94c3322a127c188922b21724bda953c443254d3e5648696f72986244c7ca95412682032406290a1049638fc84251ef81a603448f74f95921a2e7c6138a892482245c483890f1f2a5e1c4888b5f21d63e3c92192b322325b7ca9a96f70622127c85c94c3122650e41ef83e126ba2464c86890919ae1654ac59405153e1fac9b793ff208a54bc651930525864c0c67f955b10c6188c5898f27297231ccb82903930fe30bcb77935b24ce53f49188c772cbe2c9cc2f509fadde427a7cac90d173e309c54492411f2a24445af90eb1f1e490c95991192dbe54d4b7b8311093e42e4a618913120e243c48b935d123264348468ce319fe4c746518cd712121654ac587eb26de4ffca97930525864c0caad88630c462c4c84d94b92e0a30bca668f55187652da7cac917120e243cb7b94c326ba24646718cff263a328c48485952b16501454f8b9f184e2a24920891518e255cc589965b29723e5476791191f324934b6f953520724cdc4868b9f26de4f3a99bc917122a22ec37f8c71211a320c66b8c2730fe4cdcc60960521154d761e9935d32324e6a98ec917121e241c48996f729861f1418f931d12220afc98b8fb5093e35fc1ef90b729ea3fac123986f2dd25e62906d89518e547e648b91f92419427648a856d21395bdeb7b91430eba243c4888907122e4c7486a890f2dee450c48b94172fca5684a298918afcb243ca0b930b1219450eb7b890f282e450cbf2890aa2875bdc4879417120e24443f891432dee245c37f890f11763f7ca0b9737120e1af448887f10ada514c48c84c520de5e1c18b859f1ce6542c48789072dee15b43f894170d7a131448b859f1ce6518cb9b89110eb21d547d98eb72bfe60dc48691d72e2a1b54bf4550baa165da47df862329e2566491596fea0df243ca0b930b1219450e2cf9143121a4c2c7d8906f1f4a0b1448483bd04a20144b249492a8a71314a294fdfadee243ca0b89070d7a24443f8856d122e22ec37f8fdf2dee245c48788bb282e5cdc48386bd0fe215b4b6895470992514aaa3c9190b3e39cc3a9946d2a1657fc3d495469fbf167c7ef8e73098e53acbc38fb10ea6599c39787272e9a24649aa91e4a9d74c2c48656d1a6162432a0bc9112dee243ca0b890b23b6241c98a95332da22432a0bd4172dee243ca7589131222241c48b96172946242412298af2016447ab0bc90f120e1fc43ae856d122e542c3d488b30dfe5d3448984c92c2e2424a2989191b32147c9908ff72a666222a0bd6f729d6244448789170eba241ca0b87f10ada59b4188950b06d2587414989191016127ca4f8f13292a2424bb195230eba1fc42b6966d0622542c1b4961d052624644058913093e527c049828d1e26525448497630dfe132415f986f2b1a60cc1c7979901a653d48508efb210a5d3cba955239c86548c2ca8e252b1a5ee477887fd0ff2217ca8e9836a9d7244c48896f729d65e9c2638913120e41bc48482450ea65c0cbbd80c928fe4284162975d083d5e9ea7589131222241cb7b87f1121e15b4264961712121d4c2ca958b28a6245c48c88bb0dfe5e9ca8554eb9226131c4898911120e5bdc3f8890f2cf653ac887891928d6244c48b96f7120e1fc4488967b121e53ac8878919211a338c6518a8924822e7c98a8b132cb6630c61398992dbe54d437f88bb2cc6335c67f8b7724560f841ef94f12c4a242454f94b9280a562c61d960b1b0e2e7c544924131325b7cb0598c32a6a4dbc9fe93cf2a5e4f64969909b296d361e5928d87207e121c244922f27b252dca6994d529ca465421f97c09b0f30ec6138c71207248bc6c354eb920e)) (q (ReplayFast.packedGroup 6 0x165480650659236243c48b88b1120e41943f589151c8a50f448684432792244cb52890720ca243448789172792244c48d923b20524f04488523b921a391448881cf03a2517c8a39868ad4b2464671880b12223f240e781d12e3e23148a391452d4a0eec04a95e5051a4d8c792900cad4b243c48b8b77121a2a249208b2727a2241c9e48e4516be2da45bf8c731d9e3e646138b9f1f1e588cb6f95352072246ca1e88b110163f24462908d19ae328c48a890925264c0cb52961130fe33fca4e923aa68f320c8219346a7934f249855065a0ca245a806ce4512ce40344878907012a013408e93910bea4e82832c2bf1236243c722943d120e41942cf88e10d7a363cad998e312222464252843b2a06475c486841f21f2058c72e983d070a0e2c89b98769b1f243c985890ca0cb246c48788b1122a3914a1e891320ca246440589111f925c7c462830d2d0a363c4878907121a51c48a2905d25ed4196489890f1c8a540c266830d057e4194bcc8393087639a414983af123622c4a1e890d268648ac1ea8fc92e3e4eb41a9963f1b6e4b1ca8b9365009e3f440ac91a8aa07246c48788b11c8a50f448693432a062444a2fc967271e4d8a72ed30b1216218c72e890928be46bc48c52399512241c4848a9f280a48e2874d6db21d236244739092a5272c9c4868907121250149494f078dfe22bc783509f922a31cc84f53c9923622c433288e10fd61da472193c9202645ac3d197a89c8b391448693051f2a246c487930b2996245a722c90d120e4c147ca8919121e60f448491af122160f648d930b11c2405cc1e8e452b06245aa2fc91b28be1db4a3d4e5d923622c431298f5202e3972a2fd45f31d63ffa982d305121d434e43186f721a54dee48984cd26f655241c4932ea0cb133483258f39236390cc7954e9923622c4a7490d0a607562c48b88b1120e4c0cb009777267158063fc87fd2b164eec48387eb122e22c4b00930321525c5c8ae93a10d8e1b3428c90272ab64ceca56500b894a0b0c8a3816127954e1e2ca938720154c167ca891b260a1da44838913122e24343f588b120524ff448586c90a46189443190032306110c48882432016407496c92f5280224648d78f2f27c2242476a959f251a56d2814c91b0ed222c4a4e948f122224648d789090ff640a29fecf9512364c143b489071226245c48687eb1162244412193fd201654bca36890d27fa1da448991af088e24249f1818527da486c96a546d923251b4462880b1c9e45e433495892656598496186732ab54c167ca891b122e4c1448c880b116224444868907228a4bdc7ca891b260a24649dd89071226245c486891104864584a4e84431f265dcc8a28b9f184e2a249208b2727a23b3c7cc8f8f2c465b7ca9a908d19c652fc66b936f19fe1334651940f012a629402883bb275e4d2c792952f27bd4d2e4838c3b275e582c79297852696047491d85f5241a5cc2a07c913099a328ca4e8b9f184e2a24920890d164e4f447678f991f1e588cb6f9535281e4f3c61d8c2f2c163d5495a52f792161b2497b5161922624347ca891b122e4c1448c880b11622444121890720164584a9792f7122624347ca891b122e4c1448c880b1162244412189072016573c8468ce3297e1fac66b8b9f26de4d245af844326fe3f4467f962529ee0afc9908908ac4b480cc5283bb018a62fc70096249c9f241c3f585671c9e5984ac452f7920e1fac48b890b0c4a218c96c901d25ed480e6518c27151249044868b2727a23b3c7cc8f8f2c465b7ca9a8b771222241c4848a9f281e5014ac59203279e5bb461d9233185e582cb2f925aa60b244c7ca891b12224f04489890d1222090c4838f952b9e402c8b0952f094a24340b18907122e1fac48d88b1235e0a4c22389092b164c14a20890d1226090c0b1966526ae0a4c2528185210a4fb4b3e82eb2b815106485862510c650048d29440a78312944868163120e245c3f588b1228a46bc484958b2782241c4869145122e46bc484958b04864e3c149949d094a058ca5f87eb11624054c66906d27721c84ac498c908224e4cb27880b2eee4c0ac64c2c5094a6324834951722d25ef29e0c90b0d921894431901d28023c849e095eca7731facc2a93b92671486e489824322c2573caa4921aa34b46949e0d22b27813cbe48b890b10c6189448385230d921fac4588f2f29ee48ac4848f4b1d4e409290dc43d030a0604214921b29754ad695a923aaa93244caa4937aabdb2464149844723494c8699093ff088654bcaf65717ae2e241a92dcf5524b540564868163094a40527cac90f122e241c7ca96f7260e395cbc394c311c240c424f89109caf243c72b89170c4648ac7ca96f707a62464427955b2536241c98388e12f0e530c81f8910a60f243c7ca930b12194cae48387eb0a3e4cac9834e57921e241c48b8f950d7a5bdc48694c31cae64644888919134a1fac2218ed7121e5bdc7ca8e573232245c48c946d120e26943f586bd0ace63ec74996612bfe3cb276bced7245624347ca96f70886243c48389170d7a530c72b9919122224643f589a511be2364706978711c23ed41629611295a3b6c2b190710c3a556c94d903e9f6b3e54b7b8fb5120e243cc8c89170d7a530c72b89110fd6269446f88d912323834bc388e1260e3bd4a76879d0f4a4222a76c91724562464b00885b0e0a) (q (ReplayFast.packedGroup 6 0x534c71498e3122e335c8469248a783534c48d89070eba4f047ea9120a94b4c9c485992312194e76a69891b264e242c4838e290b2a24549ce935f293a133439694a4a6bf648c9935249a4924d7aadcc90d264e638ca6989171222090c312891b1162202c221930b120e165415886c9099a0ebcadc830d072260049a194d72c2210bc6ce8ddf1e96406c78c8e011f7a53d27adc909121a092cbe284432c8e01447ad83bb264e39f4c5294551dde36a495b8fd11c0148fe489930b1219469648387e723494d7e9af97d7afae48fc91e579b808e5e6a981c8632605534e48794d3121a4c2c48981d31221534e487890d2616244c263932729a6092c7f5934101924284158930ea9a7241c484890d121e4c2c48984c7270e534c1888d99122e1894c718911093e6434a6888631d8a461c42790a925b1534e6cc890f31c655cc48a4d99a64e242c487890d2616244c26399229f7b241c28e8fbca1b33dbc86c4fbd8bde3ef28e5cc83208644a4bc2512796be43aa7f5c91303ba03147f54e77921639dc893851d239539f61228e7ca34b16748d250c3b1c64c9c7fa90c31b314be634492f8acb35964bc2937129a6535483e95eaa02f241c3649017218e550c77853c1a782246aa7ac9130486034ca7a936302ba574c860533d821e4cf2c71d8e3122254244864f899f1243c49e78f81173e4c2c592520b920e1b249055259a0864962932d4fd1ee64994b6d90e12c565f5c7985767aece617c618957c9edf24348158f6ea47f33dc91f57d799ee5f5aa66cc3129995b6e67f96daaf0b5e1492b5659acb2495a92cd65924b1402e8058918ae6b1324b9a57a98cd65ea2723ce4731d546968d28906b1c7243c48689171236638ca4e8907265e19949ca8919264e22c46e4843d2456204c15898a9084a242c9c9862527ee246c332863f26694fde9fb9588b1c74cbc48d8665272a246499398e30562243421e841ea65f245c48c891312224cbc993891b313e527448c82b127de242c9ca8907121261243b488d511b61fec2ca8e690fce243ca82856d0d92625444588831ce639842f885f324a651d4aac951e9cd34c9c48d989f293a246448a891305624fbc485843b1cd224444869581252e4c3c121816330da013c1ea97f327c24fb4b089363316236ec6da842f27fe36e47d68df30942124c1f583e7124a0e64b6295e7121e63946e756c584ee5b12c24d327313e527448c82b11222244c21d8e69121a5604987804f07aa6122997c90d02c65312ac4c91b2b124cd2c4fc919264e2434c4f939512364cbc48394a312114f7e0e893dea66b1b2448d93350ac6437a997c90f272a4c9c48d890d056e244c266891112324cbc3b4937b287a4b028d2c51726214f063b296d2a1e343c4486530d9876419a9cac90d272a4c2c4875395a72a243ac6ac90d12322444c6a930ca72b24349ca890b12324c9c489843d123664849e08910a72b24644869327313e241c3f5890d123210f448d8909272a16542b3958b0526245c7f888b1122212940b191a51e41400e48386c90a461fac80158d5921a24640e781d131aa62147775327a64e3914487900d120e242c364943d300e245a993d327201a243c7a09737120e1af42b687f11c8a50f448b859f1ce622ec7505327921e3d04985890c9cfb39f44844f41a01a243c72289131222074c48d88b303a2073c8a38b5f26fe2434221936f173e50f4483891719ae3d0480689170dfe243c72281d3123622cc0e881cf228e259c4868443099a61acb08964d264e415c80686ff121e246c45989070ada1fc4722943d0f9e3f2486b991d1efe5c7cb8397cca0af40344878e4503a6246c45981d1039e451c266943d0eba415a7a0d4bf19fe3d04268986b1e0e3f24c3a9381121a61a4a2f538192324e0484695ef228a480a7a0d00d1c8a074c48d875d122e243c459890d287a241c82b8f4120524f0448c500da01a4da44898917120e242c291890f0d7a1fac869900331ed403648393691226167c8068cff121e1af45ce906518e62454722943d184e2a24920890d164e110c9b793d11d9e3e647c7905f08e21314a61990719463ec48c0891719ae1c7c61d98c5162652f48d08c2f2d7a4464b6f953530fe40e4b77935b12222d7c72a9835235e077c48c8ce316ee2e2484692652d7243a491996969cab31cc5ce8c27151249044868b2727a23b3c7cc8f8f26de4684b5e91192dbe54d481c89152dde4d6c48389130b3e243c4848a9f280a3954ac593f316ee3d2282fd0651c8a417cb298910a0bf41944868cd7122e4da45ce8c271512490459393d11d9e3e647c7936f088633fc6398e4520be107c211847707be53cc028891116ee588c12892af20aa5b7c5af8f451b6206340c4953503be4684a5e95cd20722e24b5c8c2f30fe328c9199725213d53ce832890d122e417c48c908d121e110c735841f07be3914239922b120e4da44898ce30846584466b8b9d184e2a249208b2727a23b3c7cc8f8f0b3e403467f8c73122a242472a958b206a2444a798b772f5e4dfc9579535185e61fc5af804f20724a4c82a923303125c94a7c92fb070642b2806d369121e244c985890ca6d3419472281d3122138a67148912aa03246c4059500abdf0eec48d890f1162241c3f58e45287a259c0e781d12bde02548a3891910163f24b8f95e5051a4d8c792804d26d2) (ReplayFast.packedGroup 6 0x5b7cb448f939946410c641902b224e3e3ca9a982126b6110c1218f932ee6570c671962b29fa4d1cb988c3b2c15570e121938f2a2e570ab44c9171216218c48d88b12d125eaa921d0a51bf62a7c81589112b1e1344ad58b5f2486572c48d89171016584c45889c322f25c7c0e78fcb11b62354a80927b2086320c84693bb19ae449c5cf8c271f1e2ddc1218ca3324a31ccab986ff12162c4c9c48f87017a428ca0993332bd25b7c61d96852a6a582c22197ff228e3944146842330de2144c3a8ddb0862620c83e9659289657ac9ad93712c5653f49a395f51b1a5dccbc192a302ae467ac92cca31bf62a7c81589112b1e1344ad58b5f2486073cae5891b122e202cb0988b1138645e4a80927b2086320c8468cd7224e2e7c6138f8f16ee090c22197ff228e649421196112d124e24c378431017a428caf49517051a338c6ed907d1d665b7ca9a982126b658aca7e934730fe57ac9998b271edd5a268158b5f2486410c6418cd7224e3e3c48d890b1622520c7c3987528265b7ca9a982126b658aca7e934730fe5a2459397329bf737ec488891731aa5406ae5891b11621da4a809613291d5406a80891a9bf7563c6fd8910aff7246c3ae97fa9bf7025493d80b30496110c0288dfb0776591cc5294c5244a3bcc08e9147050e3cf4af2944903d603bc7f2550191625402791cf2323755e1ec719787098e246c2689487121e1334ac989071f8e1da4c79913f0f4e5ea2bc3c911264e0ac4c7194872f0e246c462890f120e245c458880b21860914bd5959311b623544868443324601449c396112a5e242ca418f4b0c4a42447e28f631cee40427e2c90f31c6241c2b38fc525f24302861c91731c65e1c48d880b121e4c9c1588907121216544868443324658444858f4b21855e1ebc3891103a64c3c1f083df121a5be46d7844300a237b499382b1084610bcb8e823924d6241c48b890b10c6243c3648edd048a5f149988f25298a055ca65986d314e195cbcd81c8af0f2d7c5bb8daf16225e1c487932712163b74488930f07a6338c91582b12252638c48b908d19ae521c4838909153e48e43fd85952b162434593844310c649044869327122e36bc48588631222562c48389090b2a521c3fd9787121e3b7498783e107be0f4c9158391062e4114bc49629218a3f6c7f952419946490448789070d92245ca4398e3295e3e0ca9e85670bda224433490171d625512920d241173e5e24b14918725365b9a920ca8924822d7c921965b282643ac99995e12496241ca0294372a6e243c364977118e65e1cc71944f299a5cc47359717206a6044bb39258ab17241c48485952b16243a6d7d32721e62432b14d48731c6241cb14884f1b5d4c3e99382b1261e2432998c90b0a3a4cc2a65d48731c6532c23b9340b14f4c9c21782432f0e243c76e89070d9248ac0e998e3012a629c188903f093e4bcc94d8df11c7636747628f230732406c77a8f1928f1496692c96ad24624992861d8e3122e202c48386c92e2e430abb8c90f290e638c4839771098e133426897811236546c46288b30fce3f1c40d95210fa619ac8385771921e5dc448d88b3290e1d4c48387e70ada638c48b948f1016236c46a911b0d924694abc94751f0a1f24974511ba64e0ac4485911b24f15dc6487891711765dc48a289070ada5e1caa086c91dba43748608911287a0914b3d9895012a0eec24f8f752aa659d48c75541a64e242cc91890caa5f54bc35e9540aee3243c48b8907290e1d4c99387e7056216543fd91450ada5e1cbb886c92622482c86e8525122250f4b9a82450fae1a9c99e8feb274a4284c8a5771a64e242c15897712bf545164878909228a476c4855145a64e648c4865787920e521c4879787122d521ea438907122224348a293272b720eec158809504a23ae4146805108864734487923f0d923d6cc068f25023a17d4a2b548795124904589965b1d9e504c99382b12b720eec48689111216521cb758b77239a410c8948c3b1906243c5af930b26662e7cbc795eb31865a34bac9785122e473461d932729a6246c48693972616429c6399067268e56e491f92a1194653f47b998e3211a0ac4ac38ce319ae4c9cadc91cd2542328c61d94d320ce4d1ca7e962aa14f638ca69891b10164c9cadc83bb239a244c3ae8911012a4a847ea90a72da6579414a98e3120e390cba951cd921a4734985890ea39b244c48891cd1226243c99394d3123624349cb89150eba56e412589110776014422193af24fe4d8c158979d301e6064c8798e32de244e4a43916d26be5c7c25d96dca39b242c487891529a6246c3ae89070fce24348a295b904960eec02893270562521c459856d0d92473476194db1ce63a5477a8f031f4647dcb2456ddadba4faab15d62b26ce5f5aadcd5b921e2241c4848595121e534c48d98e3122e202c981520b920e165448787e7234a482c9fc92c2ab73242487891f7121e56e471451f7921e241c2ca94d3123624543f391a524164fe4961c907121e15b4c71891710164b0ca3a9578a1e32a2454f8907121250148788b5f16ee4ccc488859529a6246c4878e2924823b3ca0991f7264e0ac48948c3b1906638c4858b1324725784925968d121a4c2c221979d2de24dbc5cf8f892eb24e7482191cb294a52742668ca3278231cc833934729fa3dccac596ed24665abcb568c87206e)))) (q (q (ReplayFast.packedGroup 4 0x572c48d958f214a0e7ca8084cd01823fb415b9297309e4124485986d0456089448b95731fea22c49e3901b1fb6535c1868f22aa03244448b950124f6572c48d880b116242941218dfb12120ac4c5e9043044e648c219939727ca12eca12803b1236245c405839f2ae63fd480d872d0e6e4d2416f985525163e8aa12d425216239046f0944b1baa3f44aad8dab2bd2214414682751bb65a8c8c89684a087429448889172a0249ec8218c83211a572c48d880b1162335c651926d1bf62a7c815958f173e242c58895732c3e218c7c38c7329063b3ca0988512dbe646c6d18b272b865ccc67193cf2a6e60849ad962b29fa4c349a350a5a14a490cae5891b122e202c6fd89092d1231cc3ae8e2cad13572cac78b9f1bf62a7c4888c27122e540493d92432d124dbc2218ca32086320c846891b101622c466b902b224e3e3c1218b2721b23dbca0996df2a6a60849ad987f164e43647b794132dbe5a249bf824326923f442218917211a246c40588b12776335c7fa88632906406c4288f93287a644c8b494e9293e5ad47799175069a469ac3fcb132e664f3cc3f934729fa58ac671938f2a2e570c428955b28964b148a397f32bd262dcb4d901b22f9469e17291a6ad13328c48b908d1236202c9dd8cd72056242c58888631f0e520c767941310a2) (ReplayFast.packedGroup 3 0x242aad5d5cb1236429448a875d1222090c45995ab1232245cbf8880b1d8e242c113969509a250a47ea8fe329515a56ae5891b214a245cbf88ec71216245437f87e30eba5a54ad589191222563c7488443057a41c48ef55aba14a572c48d89172fe23b1c48595ab09a24f7aad5c43d1222090cac795ab1d224e240e783d5317d4f7e85297f12b1e244411393df2b96246c85289150eba5e8c80598390cd25feac5fc0b9317d41c616290712c2261acb264ec7922a1d74bfb90711d8d429685289191222129493d816304864e3c9e54e9184864e2405e8e90a0172464252816320164f2c05e93a6a7bf02e49ef50a59222)) (q (ReplayFast.packedGroup 2 0x56aead589132b1e2432ad5d5ab1219391e7239858ab5756ac488958f1fda242cae5891b214a24549a1891724566012ad5d5cb123656ac8528915122e1bfca6c84d1056242647ed97f1297e1d749ef890b300a5fdc7f88813251a41a4a5498391d02399c16d82dd121254ac88b54d98886245ca6c99211fea) (q (ReplayFast.packedGroup 1 0x63d4bc38912b1eb63d4993958f21e62432c7ac9171216241cc7a863d1216521cc7190031c8d563eac7891b11c2638ca4388c52dea245aac7d7871225) (ReplayFast.packedGroup 0 0x90f2b56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008006000004040000000000000000810008080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008006000004040000000000000000810008080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008006000004040000000000000000810008080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 87, 100, 107, 174, 182, 205, 206, 219, 234] 0x40008006000004040000000000000000810008080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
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
