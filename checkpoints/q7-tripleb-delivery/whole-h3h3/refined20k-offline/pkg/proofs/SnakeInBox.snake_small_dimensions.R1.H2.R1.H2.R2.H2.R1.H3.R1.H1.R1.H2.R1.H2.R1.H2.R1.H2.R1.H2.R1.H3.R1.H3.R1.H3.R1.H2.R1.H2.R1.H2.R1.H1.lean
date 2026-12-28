import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12c828)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0xba13425845) (leaf 0x12589a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x103145) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x130830)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678c7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11762744c)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4f01e)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e42c839) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdfdb836e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1422744c821) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x111e1c436)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13623445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11a804)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11f637270)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023f478881)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdd5b324a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10fe18268)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc29833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff3fc)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18628c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da39471865)) (.fork (leaf 0x1021c437851) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfe5f525e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb7d68236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12363f272)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdc5b124a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10e615266)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd3f8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2026a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xecdd2254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb5d64234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12163b272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x85)) (.fork (leaf 0x1a625449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x110e1a432)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x140850))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c244)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1388c0)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e638c59873)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x133836)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb9d6c236)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43584d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf3de0258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33857) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14266)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c668cb)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1101a1) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1358ba)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd45a1246)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb4d62234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x139842)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c460881)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12681c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619430)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd0d9a244)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe7dc838e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120810)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x104159) (leaf 0xfedf63ea)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb8d6a236)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc78881)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf5de4258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x134838)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xced96242)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x102dfe3fa)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8d3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758723e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x1aa25449815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f82e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb6d66234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12263d272)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434859) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdf5b736c)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4c821) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11161b434)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1922a444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe9dcc252)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11e635270)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba354668c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x116e2626c)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ce12266)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbbd702de)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x125e44274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x110a1f)) (.fork (leaf 0x19e27c4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12c8a8)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61dc39853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x121812)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043e841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1a233c668cb)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13583a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123896)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x13c848))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023e478881)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x122894)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13224444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc738e3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11be3026e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea39471865)) (.fork (leaf 0x1021c436851) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc8589310)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2644a815) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xfedf625e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32835) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb8569236)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf55e3258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd219c32863)) (.fork (leaf 0x13e25c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615428)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x144858))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2043e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439865) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xea1941a825)) (.fork (leaf 0x1762744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2444688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xed5d3254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb6565234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121e3c272)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7)) (.fork (leaf 0x13625c49883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdf5b724c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11161b268)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd1d9c336)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe95cb252)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11de34270)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61d439853) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f195) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d83f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1d432835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10c611266)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xba56d236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf45e1258)) (leaf 0x19231c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x10de14426)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd260)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12622c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c678cb)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6604c)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1962ac45883) (leaf 0x148860))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb5563234)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1398c2)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10813f) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12689c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe618c29833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x138840)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021c434831) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f725e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e638c69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb956b236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124e42274)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023fc60881)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12d82a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1cc32863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1348b8)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcf597242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff260)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c7250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11ae2e26e)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc758730c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12f8ae)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x141852))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11b806)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x122e3e272)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e434839) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdfdb824c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c48821) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x111e1c268)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11e23445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11ee36270)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc31853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11762726c)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ce12422)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf25dd256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x126645274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184a1c6c77d0efe24f21c5c715125906d60da820286fb247c35c837c871322344954387876a26041db43858f4e204c3fc43838f5a07621c0c5b712550dfe230893086fb247c40485690b010dee4918131083a096a1adc27306b50de609883ae86cf05e449143658012226c474890a86c720b441781d886c31e043bd820286bb1f5c1ae435f90021ff449e435d8fb2080a1adc27103ad0d662e3882f0b4d0d5e491861b135a18521aac0e901d607aa1a8c45d069f0b9417181d684fb1e4c13e434d857a0b0c0f5434b9b3636aa130c26117e10d261308bee868f09845f6431784c22faa185c26117d108d611a8b0c861308d45854307846a2c2217cc235160d0bde11a8b04846f08dc57f42f1846e2bf2177c23715f50bae11b8af885cf08dc57b423b84762b8a167c23b15c10b3611d8ade859708ec56e42c984762b6a163c00b15a50ae612f8a7a856b097c53c42b184be29da157c25f14e90a9611f8a5884af095c524429984ae291a12cc2591475098e12c8a38847328ac131823914390a4e1318a188513246429c423d922e08f2143c6ff12550a163f889c70fe90a0e490808b067e0372140c7a704fb204c3f7427b9246186c4ce861884df24ac37b8867108109ae10d852b0f3e148a134c0e11241099e6028715180d09865f2800117cd096e0ba89228067249c15280330559093e5288a53049314dc494423b95ae087456c423795e62bd4099c5cd124604cc2e7892c846b2c041108b02845f15ac49240d995862b0454a8967152d035655580d51559002e0058abd15562ab4116800b04ba097c55e80d914d629ec546800b04be08fc55e80d9157e2a8c5528a95152e2a2453c826714d108b653f8965150103665568aab14c2257c531400b84d2036412f8a7d04ba29bc12d8a5f04ae293c11a822f046e08ec124822d001636a46d389de8017002c4f6422d845a27ea124c249140908ee11d8a12846f08dc511422f845e28ca11ac24f1481036612f825d047e095c12c8a91152629fc5408a7b14d629b45308a6314b6292451d80d9047208d450d8a1d142e282c0a28a0881b328ac5128a2701b20982134c25f04ba08fc5538aa9152a2a5c1328a8d14f629b4133ca5914a225645294265952e2a5453f89631501098e1318a0704322822131c235141509862c4892084bf29c410f8a7284bb08fc12d8a5c847f097412f823f047208d45168a2f144e286c50e8a171416050c504425f84b228f212ec2571495096e12d8259049e28fa12dc2571499096651a8003146d095e521821b1489093e117823f146108be11b822f144108de11d8237142108ee124823b14050926124824f1b4e36944ee424f801627aa124c22d13f108fe1178239143d08be11b822f141d08de11d8237140108ee11d823f1b4a368c4ed423f801627a211dc22d13ed08e61178235141908be11b822f13fd08de11b82391b4636844ec42398016279a11bc22d13e908d611789fd046a08dc6cf8d9d13a908de00589e2846b08b44f8422f845e08d46d08d9f13ad08d600589e4845f27cc116c91b13dd002e48b89e0801300244cc800a845700244cb800a845300244ca800a844b00244c9800a844700244c4800a800f00244bc800a800b00144a68006844300144a58006843f00144a48006800700144a38006800300044a28002843b00044a18002843700044a080028433000449f80028407247448c893883d7246c48b893683b3246448e893483af245c48d893283ab002c487800883a7241c00541d191f6002a0e3c8a7001506fe452800a8377207c00541b58e4a001a0d6c723000d06a63908006834b1b7400541a38bb6001a0d0c5d9000d06762ea80068337174c00341858ab2001a0c0c557000d05de2aa800682e7154c00341718a42000a0b6c51f000505ae28e800282d3146c00141678a32000a0b1c51700050576289800682b7144400341558a1e001a0a3c50d000d051627080028287137c0014141800e1374002413f800e136c002413d800e1364002413b800e135c0024139800e13540024137800e134c002413580061344000412f8006133c000412580061334000411f8006132c000411d80061324000411b8006131c000411589760022089c4b90011044625a8008821312740044107886e0022081c43300110406218800881f30d4400440f5869a0022079c34b001103161a48008818709a400240bf84ca001205dc263000902e61308004816f097c00240b584ba0012059c25b000902c612c8004815b095c00240ab845e0002054c22d0001027e1148000813b0884004409b843e002204cc2190011025e0a38004812b0514002409382860012048c1410009023e09f8004810f04ec00240858272001203fc137000901d608a800080df044c000406d82220002034c09f0009019e04e800480cb026c002406381320012030c0970009017e04a800480bb024c002405b8122001202cc08f0009015e034800480a3019c002403580ca0012019c063000900c602f8004805f0174002402d80b60012015c059000900a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x143e45e89308a1b1aa4492450b907624aa284c8c5126113f6460893089f322fc49840df81be248206ec0dd1241117e22f893089d3165c49044d78436148a260c59312410f363558924878f1a9449242cd8d422492158c009098109661e383cd1275064e495888d0326108a021c04309f2249a116c2cd045a2b2c5668ac315820364158822d159603645608ac3159a166c5568ab11536096453f822f15010ac648f80f112422aac5588a9b04b229fc2bb8a80845b135c1588aad155608b41588aab09fa135c2748259153a2a0c1578179049e0a6413184ab052628544a88a1689fb0ac455584d7123e2a5c54d84e904b108b654a8a9b045a0962274ca7f014e2a02273cbbb0d7a2ee2272c9250d4626cc35344e3900615a4142427784ee09e40eb4461926223bc325846089c31fbc4e287f4897324bc25c83fa89bf2d043138b4281c7038c49044dd84321cb428284e889b7188c10144ab895628a2158c2b11569125624a8d6e89b312546b644d785622ada127c24f14a905e60bc8a6489ab184c49144d38e7a249a162cc59058a316a268cb8d0d0a2e3a267ccab0fb632b2266cb8d0d162e3a265c2110686164406f44c98e6e1fc2263cbcb04222f22262cb9b171a25dc5c744c398b21e0c62d44bf8fba24f2154c2a9124d032648f80c912c2031a25ec5750d4112ee35986a289731cdc3f7441f913e107c49644b584a60ee2259c131076d12c6156894f055111d6037806d04b5110602a850912410fd620e82a487670d8423a820282fb05f449143a984221b1c3648923124210ac029825a858f04b43638922856b233c465893c854b0ff44c183f481a30d7c3fa40cd923e03444a780cc84cb13bc39d4211924a099410886d31245099636a892084bf151c2c9425d875224c211fc9230b96101a11dc381081108de1d9892c846b10ac22040e7843213a206ac79f0f360762069c92104d2257407340af8fe627243f7400b896212cc11a823704ae2bc411d82b5054a002c11f825d04be2b4c5608ad514fe09940698a8114fe2b0c5608a5114a602bc2bf891e81a7296453680d5150229fc5618ac114c2298c06985871241035653d8a6914f22a3c55180d515710a961528a89058e036454f42b5858e036415a8aa31576002c56a44b3890a2c6a258cb1d16550b3e2428b1884af0b3c25882b11576095c15a8aa489632b441588ab515562ab45678ac312d22b02158c25715422a7c132825984722a1212bc239054a2a2a11cc2b1096212cc12b8259095608e2259c24f14ad12c60bc8a66895712ac4908a250a12289a255ca2500aa289a251cbd7000e2f62250cc13000a305224fcc210e6e308a24ec49d124233741a18cda893b336c40e8cdc893724ac69f88911a8112566b584591ad1121e6c5822b1b190ae66c980091b290ad61528a8f057205e412e8a6a854b0ad4243824f0549121e0bc8a68849f2944127891f00f6294a242cb0f124a17a45884267980e099c4968255180911f603c89291006247a23dc03103b21ccc3f741fb971a07ec5c7417994c20234531417598a6319c6348c5918b631344c28c4480ff248c0ba807f02f111e649384f510120e7223bc203043e07aa126c24d04ee08c223ac6f50e8511ce2ad84ed09d10b7e16f8783124d11be69183cb1a4911ae4958841137e210a234c7c31251119e17082d703d5118e6558cad0fc224a2230c931117a272c461405980b2016c0e5445b80d2018c0e54459832624aa226c4631261112618c80b3063d110612983ae887317a449244378d4a24920c9c8d508ee24c20c8c1910326075a21ac8d1125510ce202840d127501562858055124510c61bb837503ad10be49486fb0ffe1e7446884278f8a24a2211c83d125510660f281ea882f348c4358d2488171f7c3f182028813072c4ab81ce880f18444914399877225b41d943839022205c49e403d8f5e15e43f7403b8a52160201cc6370c7624f2018c7af0705009649285e50ca21a8a011c0390076008c2048926804700e448f803d080e24840188023004a09a41cc80e6807b248401d89270072247c0188023004a086401e80e501ce249436686b9124a20242b483430d4e100c3f94409923e20242af88190e561fca203c9250ad21ae42f086d30d49100e324864707e31cbc0ec43eb8d1a1a1c49e43dd88360f721f3c9250d92192c35343e58d721a8a1f0c69112790f7e5a38b5a83d32e340f48b8e87bb094c15d40e581ca24821edc7cd12510f664978369083a0f021cac8e5072905fe491817f12da0d9a1ebc41512750f162f283c38b5a169a1e0c3f5125d0efe6a982251aa90e96073892087232394475838c811b02342a4892086fb31f4649416799ce088c67440e19aea0e9201ec923073200ec4938039123e00c401e8023004a08641be8925101215a439586b9050a0e440b3892101c20844353864703b21e6c49443bd86d211721cdc39b1afd0e961cd8d7c87330e9401d892700720e6448f43b190ca218c49e43a988ce25d422e43a78b62080a1d2c95d12410e4e47a83928747178436286210c310e86491842506cd0e7e310862512790e76493873b13861ce21cdcd79045235ea1ccc8090e560e421cbc6530ca207621c9c5cb0cdd07461c9866f03a20e56475893c86fb0df4492417f82fe248a1c9c679137619c21c8c55f10321fca1c7c611135e)) (q (ReplayFast.packedGroup 6 0xca372c5e507851b8e49486fb0d2d1b86411882503b11b7e378855887670ecc49346dd8d6610e41e646cd8dde14920c8c8230d99045e0eb8191022d1b6e433886904051b6621c83e48dab0dbc1b4892b11a613e2369c6f10a490926124891e8d9b1bcc29243f787ee25c41ff46bf91de24b235bc25104610dce1b9837103ad0e661cc892c8d5b00fc355c14b006d1a9e414882b03b11a1e1c6868706c11a9638585588d47201449446999972327c6408c8a8d2f24a43ff84268d2324942f086b30a191a2e49285ed0af60b32342cd031a3119866818d14860f33dc66983068ba332bc66044af895e32822decc87194116ee6438c9a8b6f317c63a45af84ce31222d3cc351891127e61a8c4e85270a4c24f44a38946127a2d2cb93175116865c98bae8b2f2da45be459596d22e0a242c48516b50b261648b388b272c8459c459185922cca263cb21166512ee25785bd193912be25785bb191112be18585b718ed0c2e16585af18c10b2e13384c71895099e133829305960c2c5fd426784ce30da149c4af0526169c5e044af893616845d5449b892a165c5ca4495890e16545bf4487890e164c5b54487890a16445ae448585ee12145a442f785920bdc59a42c985ce0b245914477924a053425d42e185c21e243c882d708ed0f1610e882b0ca20f12216c9030b4905462168150866b12bc19a4215895e085211cc2390ba1093e11c8ab1049e126c56442e784720b9c2438ab2877f0efc24a45c18b8212522e6c3bf0b9918ee2e085cc8c6f348469846339a3e34c2315cd211a5d18a668f8d2e8c4333f4687461b99fa343230ccccb068d185e6548cbc8c2b329c65e4613995232ea308cca71975183e63e8c948c1731fc64a45ff98fe324a2fbcc5518d517ce62b8c6a8be3315463645e998ae31b22eec2f9188112862508c4284c32ed413045db976e09822eccb8b173d175e5c48b9e8bab2e2c5d045d396c62dd2005c00b16a5174655882e68473174411c8a868ba32a0c54e42b99b060ae2184cd8105710bc66c18d86859f36046c3422d845a2cf2131c22d1675002e116800b167d095e1318b24845b1744167830905e208b412b8aee8ba3098c59445cf84c62c9a15ccd8505710e6e6bb839a892b359c24a45cd9aca125226ccd6309b1171e6b084d8877f34f41df45c19a760efa255cd390955127669b84aa869334d41a4434799b20d1a18bccd7062d059e66a8167093a33820b3c16719d916f664285bb98e616de62e85af988e131e1338c3285f3300417c44a198060be2177cbff05dd0bae5fe82ea893f2fe416542678616127c2508bf704ce3022250c4a1182d127e24f8c2484c32f1c13042af978a0aba14ccbc30531128e5df82928617169c18584a3177a131c5e644a389462f6a2d3cba70b432e442cbcb7b0b2b2d9c2c9cb590b232d14242cb3105ef0b2458f42e7958e093a164c49b090a0bdc1738ae9158a0b22242c4851625126e557848795062a620bcca1702f10d2e50a817885730d2c15c84871b210ae615c8d9886970d2c24d84871b1d126e15c8d96877f0efc6a8849b1a8d0efe1df8d5a895712ac6a7849b1a8912ae1df8d5886930d246a6849b1a850d261df8d56868f0d1c24e8ce4868f059c6784317862e1274671431782ce33ba183c307093a337a183c16719d50be617c830704ce3042183c4a1183d0be624f8c2c85df0bbc17c8267181d0be62508c1c85df127c61542eb85d60bbc1338c0c85df128460d42eb893e30a2165c2cb05d6099c60542eb89423062165c49f184d098613082cb098e2f52165c4a317c50abe1a482af098e2f4a157c4a317c10a661a38299098e2f4214cc4a317bd0a4e18b8293098e2f3a149c4a317b9098e1318307045a2bb41774263890a2c5a127c24f05f20bac1658aea849f121458a4179855e05e4127829904c60a4c25544f789ee010c48f436f86de24b4413892a8b1f352420f8d4a8b173344667880512510d0e40e834312410d46498848d06a11626498849106a1045e10e81490256045a25fccab195a118c25f452580021ccc38686e68a47086c29285228a5b086c296852280e3086c03b8070896b24b424684b4849b00041264473843211ca21ac929050e10d43e343c3843a0f0a01dc91f0ac200ea004c009121509d613a82808427084410945879262234c41488be86b308741ac42a5854a24ba190c31f13020c822c1c5790c8609aa2c0c32312ba0c722bfc7f1134e1fe21d1c3a31245028610f80a08adb1854491456b8c36248a232c4651261117622e8930875f0ebc4964565800e1b7a2adc6171245156600086e6844b08944544557907e24aa2aac8591259154e1148900896f215c496422b845612da2a8c581123d153e2c1891e8a9b1a9c492454b8d4624922a4c7c712510d9640b83648463000411845438e86249a29cc741124d0d4e10e81168447088c1a9453784421772293c21b00e1031e063891e8197032c48f40cf819e247a01bc219006d05ee0bd892285470a8c49343b9877224b21dbc3b712590ed61da892c80d7000c03543fd87fa24ba1fbc3f7125d0fee1fd892e87f30fe44974521843a169a113c007044d0ab6156892685570aac49342a7854e249a1ffc3ff125d147e420892a8a3b210c495451b8e72249a28cc8451255145e39d89268a2b08ac48245138e7e249a288c8c31261) (q (ReplayFast.packedGroup 6 0x7642ba89210afa24a43ce81eb06aa010406680cf01ea1a8c43b832f11060404208892d06c6149437f82a8910707f449d4877924a15ec10e857903b224a43ce887112551866493872f0ffe1bbc3fc86cd125a104440b881111060cbc19487e11276001c49586190e9621dc2a1488390e224aa43cc02f01a521de4448883127921d63f18003040521ce496812306a6024411b46cd8f3a0d8c366485f883a217c491487192521bcc46883da896302e405f84b090df08740ec872f1246107449683630e1a24a2433c9250d7a219a140c281102611ee39a847a90db20a436f4867924a1b1c325850c90bf2494363869090bb248c0bd895302f9216e08c8353010a072a404c56910121fc236fc72f0dbd216621c83fa90af249432286b309c9212e10081c8908f023c1aa484584221b1c0be48438d7a1ae40638041123d210607c8103127520fe4928211107b192c37e4835906a249241dc925024220d449146bf825a1afa41cc923042224b416387fb02fa0ebc01680b303d520de363868a906b1b1c3484833805a05f22bbc57b0061029e053857712411c6e6228c6318ca130c61885a68353150c38d81a904050fe62df83f890630cfc417c08b0631209e13184a3045a137c5a7408f8392023c0e6481f8266172c11b477b81da03bc49d4777818607aa2b8c0d905ce15bc55542ab8ae2179c28186f08547249c151898305551ce640c85750fdd0a4e12b8b3716962d7c5b68b81172e2eb414c82eb052616bc61d85b7189a318c63c8c91191a184c65285cf196e186c341ccc70c520c5c31d880f073634243bc8d1b01c234ac24e85c686cf027404c83668443088410146198d4e1b7a2c7c9290eee15222c5c58f0e710d2e1a5858b0ef631a463d8c630d05098e2c78262859f0d2c16745c1869617022e7c58b0c310c1e3bd858b060d0d261a5834882cf162c0b344a38b1e173a133c71f094505e62c7871f02f2099c62742eb8e3e0baa24dc58f02f2126c5d742ef8e3e0bba2eec71f0bb9095e2c78256859305e42c782c8845b163c11642cb8b1e1c7c0bc82ca852705e438f858f052516be0bc858f0e3e16ba24ac58f02f2125225dc1790e3e163c25d430b82f2163c38f830b18e916460bc858f0b2120760bc858f09362ea2242c58f02f2121217bc58f02f20bda173c58f02f20b9a06cc58f02f20362243c58f02f2121c5c145d38016174a257c58f0e3e05e4257463b869618ea1dfc34b077d17361a585cc89570d2c255449d86961272310c77b0c41186e3bd861a862f162c18b43478b1633341a3481b8ef633e2407c77b19f5201e14389288e77094418c438b8f92088c49d425584aa0e2a386c70d0e751fee20e812d04b518363f280b903d5181e30689a90c0d0b8662c82e118b51fb6497842502960f023f3cb8d03f22e3a3f2c327065a24ea3eec9270586010415547db9262192c478850e8b372b0c2cd8ac08d432494325892507ce1b244d886a08f0b1a9c3c281d88faf34ac69684171a26345a3e7cd230ae634923e6c1790b1e0bdc1ef848509be2cba3e5c2a70f930afc160893a8f8f01ec21347c58e621f0e3ff87f08f7b247c0658957019d1ebe1628c4d185e30e23d5c39b0f2f171c07087788f1b19c44da866e8f0f21ac1ea892c8f0b24ac46886f30845002e2c78b1d0e72002a3bdc92f19e60dbc67a458f95ca0e04573434b8b1e24ba0bcc17909ee0d2a38fc71f12511de66c482b88e73095c11646f7925a094c023c41b075d008e0238023006d08d611a892c8ae7220443f82028adf2b0c0788ac089d3013c40c8920835b24ac49386f70a8606b428544c18ade15cc0ec4145924e1ffc39c4143828a050c260414789d2051c2604777933e0f6a2dfc88f12550e3e1c789228ad7248c30f85bf0ad51dce1d783b7049602540f547719246187c2df827a8a73249c1b085388d0731e46488ca30d05042e08585428ecb187c101418d968206345a1475f971a1a3c5c7475d96962d343adc4df165e131a127c127076d08e65a68b1d098d036611c80d9049d098e597826316a22cdc58e82568eb330e46264635968218d45a147518a0611ca3a1cd23110234923a0ccab066232b2349cd051a2d19e65b28b6c8ceb0394224835489ab2e343498b8e881732ac2058cac833719d40cd866e8343248c2df86790342135239fc3db0302109a39ec251075d1cee37785588e730a1c38d47278102028238fcbf3050e2fd22d4c5a90a411a0e30b86990c32331c30d83170e3d19f633e86828e471c8c496453984060ecc37a810b933614e2082cac31582041408581ea8e4b14840ec472384a20e62214c42905611a0e341893c8e43328c65b407380e6149a38fc62919f60b3c184cd091a3634aa167c63b093a0e6c2e382cf01c20c22340c6810405144e5b68b8087ef0fdc49744d389a626f428945079242206c49085470a0e130238ec6fb0e37145c0ad85428e3324a437d88e1084d1c5e49384f5111a145a384c9290a621b8a0aec15d02b6153a382c78f0f1624f237fc28712511a360ec85eb01cd1a1e498849104b9043e1b0868d0d0d0436087810d12751bf616689b10a9917b6491889d047d17ae2f685eb03b11806495893d0762221428f45fd92462264312856c88d718042fe846a8df3179c2f281d88de313bc07346eb825a0d4a374c9290a56238437146e79122) (ReplayFast.packedGroup 6 0xcc45c844f088e069404881bb037d06960198925089e11540d2857b03a6069401988b902f5074e4918149055224b4410892a837f249436386fc837724942bd85790d4e24aa048c925012215ec2bc86a7125502460378821125501be491806d00de2494496841d076e0ebc04880b503d61bf4108883308e9069601988b9124a06940a48923037615e436386fc83771a9c49541a58066113c22a8925034a15e4154892d104224aa0d2c6a7125500ce003821d124a111c22980330aee15d42bd85791242076405980f88347192c080c8f1118d03e639985590e161c3c2c040b38af608742bc81d912521bcc4954033816600cc492891f043a00c4271892881630c7c4be831c8067068c01988070131021639987388067068c10e80b300622494227844708aa00cc0d1821d016600c44928929070224ac04c851d0de622144458397118e1bf43618100806702c4042803305521a5c496403380ea0fcc01986a3050902c610e803112521ffc142403386a60fa41f782ad006607ac0588697075d0216492843d089e111c22a864b01f2231c04286b30232152c21c8352810b046420488ef010a025c1db83ef06a5068e49488d1125502ce49480b311a224aa0b8c9250df20f92059c11f0236249422a844f0166192c49240b38dfa1be42a581a50d7624a43ce80b30f3a231c49286fd070224ac28e8885020102ce059814902f6248a017c11f023600bc492410183a61e74472839510220342059c353118e1afc0bd89228133155c495405781160c7a003c9250c96249404c8455089e001c37e89290f3a24ac02b81490d8e248a02bc8d1124a0aa449688210d2d001e00380991252113c22381a30d46200c3ff892912562344036879d124a02cc08c89291256234448f8171124a1bf4036806f03d6015c143855710421b1c08041a392521e7414240b38166030c11b88210d2d015e493803300820fb41518057108905c649286fd12560e0403788910a3a208408c86c70201001e0038925013222e422a8447089e05c4495882100de1bf408c86c7020304044964171924a1bf40b881490d8e248a0b8c2a9125a273c4954007813224a43ce8925089e111c22a80070e6e0fb41f987ef0fe206ec400881702e2068c468892a8347192c34b86fd02321b1c41c41718f3a24941a982a902e224b4492864b124a1bf436283b1125505c6491864b02e1001e04c89290f3a249400381a30c9624920d1c6fd02e21b1c491407b80f609220cec573000607aa0bdc837124905c635f88c711a224aa07cc06d010a20ec2044007800e24a43ce89251256234434b402f8d661be42a540098c8a235c4634007925624b4213809912521e7421e844f088e115400482870df6001c1a983e907de0ebc1db80b307aa07ac01986a305090026494879d00120a1408c838100de24a4468892d124a00bc3f187df0fc20cac21181eb112206fc00183fb0406107c20e81a3033a248c1d185e106be1b4413d402f92521ffc4938803123e1a8c468892d0f3a0054492854900f600bc4938381018604240f584230082224437382a7047a03e41998240805f0edc11b83e3083a02cc49181eb0bc20104153805110ce031a004c92911a224b43ce821d124a0d4c0a483ef0872248c1d783b710ae02cc1ea887b10fa07ac00185730fc6163c1ed8549123e14cc42583c70012249436884370d5205c42bd81d880131b141af4007813224a43ce8925094a129c227844700de046419a83af076e02cc084887b10fa07ac1428927124a1a8c40188010066247c02082a3108200bc02b800702f60d7c1c188a10da2002445a86fc866b249c1f1828509c61a8c48f8033096207aa199c3350665109e04c8929089e111c22a892b0e66109a2abc5571352146234bc64b11de231a30cc003065607aa213c6f3023e04bc353879d043a1fbc3f885591002109c03a83ef04aa14941d744278c3201b41c084270de6047c09786a70f3a1492213c8d10de6047c09786a70f0a155c44284268c33047c09786a706a62494292892d058e192c37e4427925a249438783af046e107443e89230706192c35884e485530d4c49282c710790406491841d10710266494879d043a24942bd857903b20264080412386aa034a080c1911255026604c843d089e111c22a892d124a15ec10e857903b215d44908569123e15f4494879d12561a9c37988d1055201b409182c7025a04044928645125a0b1c096869112450406491864b084e030c0f58355020201ec42585e10a190aa649486f30f3a0aa41d7442787720aa612a87330ab1068609683ae8203247c21386970d46249c07ac0410f7902664928569123e1294253843d089e111c22a845307de0fb41f180f500f624ac2bd821d0af207642ba8569123e15f4494879d085e1a9c37988d1124e12c421385490d461fac2ac8255065e0ca429289271242247c4968873082207ac1aa893b0082032c153809910f103d6492857b043a15e40ec89290f3a186407a89290f3a24942bd821d0af2076439787ff0ff215d4490886f083e1b34496841d070a04041a1892504aa1d9c3808319011a022c32586c703420aa4439892900da08dc49580c310e221d40f542a986a604cc1c7410190da24aa07ac9250af215ec494879d01ea216c32288d710be24b41b188ef118d03d64928569123e12c42bd821d0af2)))) (q (q (ReplayFast.packedGroup 6 0x331c18b880f1a1232042de8cb31986059c40d8557060e174425d8b41069e05641a94115878e26e42a54113880a105425c40cf924a15341e386490df10156492851d071626e4209840510b20f1a014c43b08a20b7c228843b00c207240888b5516ca1f9c0f28b7900ca2b040f781f703f2116c02c821f003a110c65f84531abe24945d1857909ce15d42bd85690afa1af44908aad152e29fc34a811300520d0c3f480e301ca084402a89531246084c2f0858f042a15ac32384ad047a12a4067892b0aee0d0c4918cff09be2cb453f8a9715822c7414982030f9e0b6c0a88d33125a344c10b40cf97462de42288b55163a2cb449184df0aee31c449285e10ad632ac2218cbf08a6357c225893b1a660454067846f1256054468983371a2603644138b6116e22e1458e825705921d745af8b6d07da2ec415782ef17022e5c5d6829905d630fc3e685970b4a099c61d8c53165a248c26f817918d2174c2eb8261094217a463d860b1ae2188c303856d02b6316c67f8164866f085c67f40cf8bda24b2014c43b08a2019449285750afa01840e486bd0d2a15a454b891f0aee1fe43518029019d0b7e204891f0ad2249216dc7030e0e0c6a149c91f0c46181c02184f3019e0cdc493421781b2209c5b08b71170a095c164875d16be2db41f68bb1055e0bbc5c08b97175a0a641758c3f0f9a165c2d282671876314c0bc8c690ba6175c13084a10bd215dc6388c7b0c160d0c6558d7110260c6c1298929188a14e4170829282df316416f8c5a82cb0a4c3b58c4482a3248c1ab84db0dc21bb42ac4115868605441a184110e1e0c6c388811482a324b43888715063504561a1831b075e1f443e981330ce1044e08a811301c503ce62d8c5905b600fe26189268053249427381e516ca114403287e70876116c03081c9022207bc0fb8059003a110c2298d5f089624bc2538d330aee1fe45d18b7916aa29fc55680d9104e2d845b88b85163a2b0412b82c90eba2d7c5b683ed17620abc1778b81172e2eb414c82eb187e174c2eb826109421f342cb85a504ce30ec62985e9124232ac6388d71197e24a464087ff06fa30c424f8c6918f6323c30985cf01e632fc6558ba316f22d5453f8aad158215dc6388c810ff224a43ff8c31124e00fc699892f0d4624844928d7100aa1b342f086c702ca09b402989550f92038c1c582ad0426104c10b83fb02a200a42f686f682cb137c5aa80d9104e2d845b88b85163a095c164875d16be2db41f68bb1055e0bbc5c08b97175a0a641758c3f0ba6175c13084a10f9a165c2d282671876314c2f4837d093e31a463d8c8f0c26173c6998c450e3631e46458ca5196e331c18b880f0c421aa40b7816506a60d3a354cb2d0ad61a1417085bd097632cc2e88cc3060e059c35440f381ca0cfc622871b0b4e31e46458ca5196e331c18b880f0c420c0464f8cb31986059c40d8d0b0aae0c1c2e885bb0b6e316462d80f305be24ea380cc5909860a3c49346ff98b2261462d46eb98621ffc49446e78ba20c1a366ca7f155a03644138b6116e22e1458e8ac104ae0b243ae8b5f16da0fb45d882af05de2e045cb8bad05320bac61f85d30bae098425087cd0b2e16941338c3b18a617a41be849f18d231ec64786130b9e24844918b2f12a6014c0718c450e361a1463c8c8b194a16f465b8cb3198e330c18b8167101e206c3108d0b0aae0c1c2e885bb06030c0464b46ab901e059c31086a99036342c2ab4695924a15e42ba857b0afa24bc2b4891f0d2a1cdc49087330e560764493821d069e00fc02786aa8d2b248c2c786470e6608f2345c921067e014c0724685963a1f342cb85a504ce169c18585b70bc718d4170458f924a1784363850c8aaf341c68e863719fe18ec342839b1a5a155a2bbc7a1125115c605789288aaf12743cb4533924a0f1c4dc854a87e31cc41f8451d924a153427282110d92248c490805301bd137603281ca88bf24c422f898708c908e62518b2f166e08e2266c9290f42138a05fc0bf03d513160e48061039d11ee5bc84d117022e5a1dac92d083a0ed44c0828688eb022c4bb81de889f247c54b85708613203c18444378ffe249a213c3550e4d10660f1841887df1f2415643b7875e02d41db43a9925616c421142c78f52151426b414f858e0ea2076cb8d171e133434a893c80eb03b4077825906a900a603a8029029d0fb65ce84c516f22e0219ac79d0f850c761b586b6855314142f184ed01cd06fe3af84d5040506ee2f184dc8167200c3f8409188f61fba037c0890a4d00ce05180a503ad001e4958033043a24942278447066a0aa400388bb006215dc18e806e800f111c2278335000e22e404881bb037d001e2298447089e24940038033066a0aa410e83ed0aea15ec2bc80b3124203e40ec43ed924a192c03786c70df90aa61548925139e1a5c3ce892887d332dc69583e5998e346c18b83d3901e342219ac453000e00cc10e8925088e11542278335055208dc49689cf0d2e1e74494433592460cd42bb85750af615e405989210d4e03e40ec4335866a192c4924335924a1b1c37e433384a6160218ec6c70d150ab620284330ef60cdc19e82228553234449442a7925a10741d74287925a10741db424987a621ac4964241805a07aa11ec57b0af2076206ec0dd12c2037a11bc1490dd5074e492857b005d06961c0850a8067) (q (ReplayFast.packedGroup 6 0x9c49289b10aee021402c4081991e173c2d28ca30c36099c65b849f198e0c5c4078d090052206c0b38cc31966327c6458c790e361bfc63140279242020c0308ba316ca11445aa89250bc2098c5b08b7115022ab406c823916be2db45c383ed17620abc17787e7089610ec2218027125624bc25384a5042602045bc8b81172e2eb414c82eb187e174c2ec8261094224844918d330872015400e857718e235c465f84531abe033c0d881b700d207dc0f78cab020624bc25284a70886112c49489250bc2248c4978425136210e42bb821510b2026c1a1833d042d026e4978925013615dc0ac84e30566249c156891e8137249404d831a820731140ac8c51124e30c42f48c39189a05d463d860b020633fc4958415083a24ec4968d1101e6105c6318c791922184c2e7861b0c5218ec1cd877901c2171c24e8d2b1a3634244078317198e32dc6528c811915040e081834309720cec219410382b2249c2bb82850d4624bc49281030866088c14a892909c6031a081c1591862249c2bb82850d4632ac0308ba316ca098c5b08b7115022ab406c823916be2db45c383ed17620abc2e985d904c20bbc2508921165e248c699892f124a31c465f83fb097209cc4098c97099a0d3c6408a97019201b40b2827f10ba2d0c111818e819f114449285e1155a112c21d8443004e24ac49784a7094a084c0408b791242248c2bb80cf084a014c15b834301be081c494811301420ba43f2821510b2040c15d42b7924a1784491892f084a084c25284a7087215dc21d8451089613843fa84b9124e11f420281cd01420d9c3f240cf80c22e8c5b2845116aa24942f0826316c22dc454080d904722d7c5b68b8707da2ec415787e70ba6176413082ef0942084c49784a5094e2cbc4918d330aee110c6b884531abe10ec622828502b211f44938c31039a02841768ba3124a01543f3801d00c22d942bb8c71197e325c3a084cd1902247c54b81fd02ca033c3f2429390f634920c7c18f1275085e2708433124d085613684370991044e23e8284819f2d040c78b428103248449285e11246007c00b85770832020410481df00da04c449680cf032224a2067c081003e005c20c89250bc2248c2f389b1087215dc37c80cf022219a426b807b039a028408984cb009e0d3a089c159124e15dc4978113099a247c0fe87e4842724944d8801f003a15dc10985710fea1ccc02c892106aa247c40189288427007c00e8213042a0d5448f88031251085640c8920842715dc14241cf80c601a40e641cb8d7214ca0e4c6230ec9056e6558d71192e0c6c6518253196e3444341415784c6137c5a7405980b22492088c6490c8e076207bc92500d203da032c92500ca03de0e686bd0a65017e00f801d002e017a030c4e71249017e20c842680b31b240674055803e00745618ac1020a03dc48f859b124100a64958cff1a0a347431b863b07361de407085c70fae1272013c92508a210ec02f84c50222018401380290886112c2298055094e24ba02ac4e717461f9c5bc8b6516aa13140a885e104c62d845b88b8517362ec415785d30bae098417784a1165e248c699892f08721af4540845b1956016400e85771ae2357c0ab84c502a2178421c8923125e10941b386bd00b2116c2bb8929050a138c351847d0ffe247c0e5892703ee09b43e4885900aa0ab41a189210ae21b2439980ce82af3114142847d039607dc0f78159124e30c40ad8ac10aee31c45aa8cbf0686204c40c8c9712422ab406f80e505c61334640891f152e00cc0b2835302ae2d020adc57102261ccc49d80cf04221b24490833b01bd017e02f84dc82b315dc14287ff1251026e4978577050a204c351857109c212e439b8733124e10cc02a80cf067a1b244904061805210ec228801f002e15dc20c81cb08fa0a12013c0290876114400f80170aee009c20c81cb08fa0a12013c92f087611440ad81cb00ca2b040fb81c90222026c030843916aa2d942e987e716f2175c01380291502116c6558059003a15dc63884431ae232fc2298d5f0896129c4928ba309ce1af42f082611a66248c597826309d22d845b88b8517362ec415782ef0942271c3f881590d460d0c0298921102a0c6c15b892900aa10da0accc451026206464b8aad099a0d3c4948c81152e0d4c3ff8159124e2d046188165963a095c59b80d90eba2d7c5b68b81172e2eb414c82eb187a31442f4837d0c221a142e782cb0b7617441838c39189a05d46328c7b18f2323c6458ca3193e32dc6598cc719860c5c355415b805215dc23e828480c300a4228843b02b601840a881ce82b71144014843b0392054649286bd0229009e0148451087615dc2218cbf08a6357c225857109c21fd44938c3108fa07240e5809b022207dc49784a7124a1af40138115124a15dc21c85e11246044c49d81510d920cec49041518e66033a013cb5516ca174c3f3847d039607945bc85d71746249427382610bba072435e8065158207dc04d86a30e6e2a0422d8cab00b200742bb8c711ae234cc02a8c450e66033c10889b90d921b1c2a58aad01c6248c5978263087203640138b6104722dc45af8b8516da2e6c5c08bb1172e0abc5d682ef053230f41758c51187217a4626817518f6182c089893b01e6318c63c8c910c26173c5408b1d195615dc6388b55125233fc401861b152e1a146468ca5196e) (ReplayFast.packedGroup 6 0x342015c02b006a05fa028c06700a202fa354c6fb0c71085e498879d042d1a5637f8c448d0b1a144968d7111ee35ca342cd71093235ca0fcc1f903eb07d40f5468396aa2d5c326c64d124916961e98d1a8b471ccc39a81d881e303c42d145678b4a099a154c5670e6a0aa233cc5bb0dcd113e3218921155a15bc17b42e78c860b9c227464394fe029c540457d96de2e042be457f8ffe03542bf464186ae31422cdc6410c8607622a4c34d03de1f22234c92908d227242a442e785ce03642cd8aac8c7324a43ff83da8c5f151c3ea462d925a0dcc12981a081f703ec16c82228643020c190422186561f7c1104621892e20ba30dc253092e20c2305cc5908ce316a303c299172e2eb2156cc59055a316a190c3310641024e04981ea8bff020c0f54299874a0a62133c3a504cd0abe1d282ae8bb70e942ed4261874a0982165c3a5059516be1d285ae86170e9418545ed88821dd2110c22103d5176612182308bab24b412984b5010e0eba2e8c34f06fd173e497836907f5100e398840282031e9c08045bf8b9204cc2e282a712451446191805d06310c2624684990a210b3e61c8c5302ea17a463d85ff191e184465180f3196e18a40b78309059d01c60cc82e5011201c22dccc8b194a185c07986290c760e6c3bc80e10b8e12746958d1b07a605bc65b86990b53133c64b459f97360fb426886788767248402980d28513249c1b083b309e60a222cec2490f0e07aa1b7c36f125d056e49184ff02b515ae2b589cf0aad164e5a086391685162e62c879118b515f60f48b968ae3103c285419d8f0e0672283c5070dae2482115c471045515ae3dd87b90a15156e39a85050edd155e3dd87b90845103e20785bf124d155649684b7139e15522a7c7ff0e561fe2299c63d106914a635886bb1279147627f86230ad9142608e811b0af60a02278c00504050676124819c89d324b4023841b09cf021c1dc405f80f2017a023c0471259138608e81250bbe16b42e284ba89bb20ac1e141e7925a04c415341e183ce078449d4061923e03a4030442b8856148226dc5c90a4110ae09985c50b92248c496842b075d134e1a68926874b2eec1008bb8845b0e9411684c9166d08b61168b4e89932d045a18b2f12e62cb2262cc7118de1e8449444bb8d4e1c92259c92b0b6a1bec258c50b095b273c21144a98b3a167c10141478a8e051a122c24504610de6496848f06f1128629484d681670354059447d8aee02cc494446f8dde03542ac445b8136112e6598cb5099e325c2dd415589e2055430344138f3a104a221cb8d03ea2e3a209c8d10825109e2ec85d5171a2e3c5c2897716f105ce2a781730aa1104e49884f913761422204c0a70a950e2e49384330f950d1e1a3838a85d70d1c30d429985320baa1d2c22d16a10e2e407862085f3203c68542ef85de1c7c17c8c4286cf0bbc61f435785de30f218bccc9062d0cf6494840b0c5e18b425f420184021b0448f43378ee624b2183c785125500263ce800886031bcc49542ed8e521c3216fc1490ff50b6e41186d284e709cc35642c9925a123c25942b78962249a156c78908ce1e4411042958f5a21b20ddc4ef037508de1b682368513134c493427f8dfa24920c8c79b0321098e03d82888473128c2c9422f9006157c3fa40f78c7e03da10bc8d709f9084e47884fc8397191427c41b791a224c20d8c3691259063e37d892682df331c18b415b8c46156a0abc5b90b5103de29582c6814f029c117891e81cb2484071895301c903ce2e7861a819f0c6c0ad8253082e24b2040c0f302de24ea032c92101c625541d24061923e01e406640278aee0a140138065059a24940c7843b08a2110c01380cf124a059435c86bd00c22e8c3f38b6516aa2c742c5815716c22dc407b8b79170a2e6c5d882af05de2a0402a8a9705ce095c2c9875d16be2db45c08b97175a0a641758c3f0ba6176413084a10dd630e462985e9195633fc2bb8c711ae232fc2298d5f1a6620640ba8813155a31ec64b87cd0c1618442cb8c810101063e2b881678e661cd4088406599fe32fc228843b0886009c0678cab0aee31c40308ba30fce2d945aa8b1d0b16055c5b08b71124a059435e80f716f22e145cd8bb1055e0bbc54080550d722a5c17382570b261d745af8b6d17022e5c5d6829905d630fc3648aad0f9a165c2d282671876314c36382850dd6127c6348c7b00ca1c6c63c8c91003a2cbc6228159124e1a146468ca5196e331c18b880f1a12174c2ec8261094217a430586130b9e186c6b884531abe320469985bd0052040e659809b9036330c0b3406580c22e8c3f38b6508a22d5458e858b02ae2d845b8843b0886009c04d892502ca1af407b8b79170a2e6c5d882af05de2a0402a86b9152e0b9c12b85930eba2d7c5b68b81172e2eb414c82eb187e1b2455687cd0b2e16941338c3b18a6033c081857700ca073402d86c712460a14375849f18d2174c2ec8261094217a46388c7b0c1608446558cff1ae232fc2298d5f00a6037c265830109c218444938c810b9e0b14647861b18c6328c63c8cb71916331c64f83171966203c6618d0902ce206c699802882cb24941e389b90a95044e35c81148207249403c81cb123d03de492801f002e10640e6853300f21ae448f409b9242009c49285770e721ccc39a809a819f018c07b409b8d92016608882cc804f))) (q (ReplayFast.packedGroup 6 0xf02070cc970dd61a6404d831701c122262ba86a0905b05240eb42ed905a0bb23c4c4fd13a613e22f8c6b50ad2152a2c5c931104211820dfcc450bee17c462c8c5b0b1631443c48357037e220e5cb82ae833f067c0dc837e8357070c0d5837e8bbf03641738aad0bbe2a5a38dc46d0e3520ce1ab88328b6704e42d9830a90bf327c61d885e883f107c4974879923e2a5c227487798ce183a43ac56709a2099a439c4c31861063e0c7851690df1bec3a2474f924e1cac3a7854290db3114261871490d704dc20548678a8a1f5242fcc4d06350bc60df80030df90ae617882b890b70d8c34b40fd81fa2b0a1edc73f03520f6a280c9230d9e14023fdc36718a108fe11f892288e311c43fd46df8dc21b7c0ec485791a21c32102c40f0a8507860f0820480af124402b46a588b2234422f423f8bd608fc0ec403d9026142401e86a70d4a076211fc5050d8e08fa425c0a70aea0184490430b8c7a0c2c32b484591a21a5a420c2190861193e49685cb0c9d0b6639982d90b4520f603880a5086120ee468810090731234355835088f711ec3b8483781b2131a419cc51103b319c36947fb88da1dea3cac5970fa6159c24f410d95860434560476f9a0e345c696849d077e0bc415c87ad069234a467f86608e5f01c4126445b8b7a116a386c8210d2d1a06409854e8c9f24b447a87130aa918b6025806a8bb71d743b7456196ca2db42ca881c8a93329465b426796ca12542b386bd04cd0b6611e80f685a7078416c82d283db15240f687c883f7158438640d1971a2e3c0fd80d08023348c0ce8d24801b0044006862c88df1cbc09a846e8953046c25444e1826a193c27042ef8bb60bba130c26105dd17762ed85dc873709842ee42f187360bc2307c6810c1d1d763408c908da71a04647422d845a1b4a157cbb3055d1b365a686cc8933126447b892c87df10341f744bd897a2492396c75d12511a963ca86a488cb1194498417f82fe24b22b5c56b1255104e20989308bbf1fec4924071814601c20abc5df02ad14ce2998924870f0e1c49642ab8e5a0aaa16fc2df12451c9632388250b921b92375c725125115f62be85a087270f4c014426992421dec134893a820b19242a286c7072500165618ac1000a0412133c6eb04cd126e5cb80be85a70b4c20c429989360a62418c3df0b291406280840681c30f4c6828d1b1a2e34ac693849d01c1011602281ea8daf319436b47fb8aba1b243fd476786aa039231fc4d1172d1366129876681c30efc1a4839b09b20bc407082b88953049431f40ff8ffa20443fc40e386aa038a07ecac101fa03fa141c2831241001600284a881bb0374490422b8456248206ec08b0412037225ec6c9097920be17c8d1a8f1731643c58c5a8c87316462d858b0c851c6e240837e8dff1b5c37f871a904f31343e9481d8b4207a45cb432f995632b4194c329065e24ea40dc77b0f7920565d882ae901f348c2ce8d248ff718f435a854c84430cc4110473b891a075c1a7873a8fe32d2c36647e999fe325c651861701e624ac6458699193e05bc67f85b907a6348c692874300520f543ebc61902051f2e17287ca8fa7318c36b428384120a0a29ec53d0a451f46490848106221dec07247cd8ffe08f414242d385a6078238cc4c707bd02c60cb819903ad016e02d8069016119561a187f88aaf24ac37d87ff0e32238432a85570c7118fe2b180b284d718fc13547cb81120c623e1c3df16dd1eee1ef85968f7332ac656874104411eb626c80e08f57169c15683a48f2f30ec62642218fc608823c8cc9f0637318c36b8c8a80a3014418d47858dfa00140df45a196de16823bcc29916de2eb42d0cb7908f62e042d04777993e040a3b9c8d1118d1dc65d6829886470c8c28887768edf328c30b869901e605bc31483d31a3634ac24e86c081ff03fc49d47678a220d323b2c9230d8e1dc23aec6fb11a21cfa356cd230d5a3492394c2e30639147628e89228e4f13fc2b64725991a327c640844a84e7020c07240a5809e0294139471f8a06039a134c20704d1093612681d6867302240eb422b811603720ffc1ff067208aa241c5af05960e941628c2e88cb120c23684648e2b169c1d2471181ba24820e5c93111ae072a387c9250c96163a382cc590e0a316a290c5c50a411c36324854509411c2e28280e68d4b1bcc35247078e8207ac195ccab065632b2381c73f06c118666558cad0e82186420546fd971a07e45c746ed843e080a342c5af07491a0e65583291959190e3c482028b8f1e4c40987f6849b0d3c12644c58b8e0382167c4c50d0a0b3a2dcc6850b7100a6342802886971314342834a8b6f1a0c32187cc874b13142db41798d06190c1d281788937190c341849a8c1f1314307437d898a0df22d7c6430d0616ba24ac6430d0612522c8c6430b211bae321868310391216321868309090bde32182f681b3190c06c43df8d060f7a243c6830c86121a2e9c6830ba5002e341800b16c62dda257c4c50d06190c1d284ae87371a141cd40e18d0a038236bc4c518f11b4e3418b608d9b1a0c5af4681898a31ea33fc5030edd081610281de861719fc34042cb8d06131432182cb0b6e1a5418546c18d0a17343d546bd83d22de2356c59d043e15ca355c93104ba065c1a745a197322d942cb417f892e079a068c1f1127502fe2d0829880cf20642a7403590fa) (q (ReplayFast.packedGroup 6 0x9ba1ffc1d702920fea1fecb1d04090f3603d846884df1204137837f1a2206bc2dc8b650f290e2e108820704fe0e2c326871a862724b424685d48157029c11e872501550a0e141892a85b711e448f4283884a201c11d892100a60cfc493888d0ffe07b4129892d0e4a0bb416d87cc845724840298209045507b62698926830707b40c187c884df11fc09383cf0775097e29481738d861432077c0ef04450516699849c815724b448f84a51322129c145828f096e1ef423f8355024e0f3c143403b925608ec4908807028a0ddc01d826d04ee249c3ff83f900e2247a01dc14506d20dbc11d8921100e00ec055883d02a9057639281d882ab24b4495872509c624ac0c885690d721e7c06a815d0b461be4276815501cd0576401892b01aa13b40b985510db61ec404c40ab807608ec4908145123e02940388430807705141b4892d06de24ac4038927111a0ff401d8807028a24ac493888d06ee02ac11d892100a600cc3ff807103ae052c01b84f7073900ee48f86b9101a13d428d803b0ad20f340b9815d0b5a09bc10141459256201c0a2825f04da10dc1fc425f828a002412e8cff125608ec55680d9094608b400589211abe1094246848109121a1c4968d1116f2105c1418b1d0ad6081404f831305e62dcc64b8cab084e2e142cf8cbf07fe0a7c202840d186203f42ee8d33062e2e8c0388815152a0d5c640825e850710940fa8807124e203427a839c828b002412e892b100e1094200873704da0a0c493888d091a0514496872505d9100648f823b1242002412e892b00a610942408489067e01c428b80a50ad6027c18882f303ae1c440a4820707de10022b9c671137219ca2b5c33f00a6109415d828d07fd145e21281f5100e249c3ff8317013e134e15d872b0f06150a149c2931a4512de48f828f0582206a25ac91f053a101440d44038af615e436f43fd925616c4434851e845f157435c8819045e1e6c3cf86c90df20f1a1fcc73704da1c5a1e6c92707e21c5a1d9c64d07990e4e4958601111624ac30088dd08450e3644682ec871315d40b3827e86cb323467f86eb193e026c65c816f05d60e4a199c92d091a1bda113c575044d0bb649389c90f3e03541f88264847708ec3cf879b0df215d43648819015e059c16642d1924e1e7c3cd86f90aea20640578731022212f2167c19509220dfa113c22704fd08ee2ba823b1362179c364854d010a0442141c197033209da0a2c145124e1ffc403845f08b224ac31c86e30e7e0f6c2d8850b0ad615cc25a425f8b6e1de4167423b903215d40578167097908d6359859b0a95089e32385750f8a100c2bf41ff881a07fa102c2390fe21d6c36641838306089a02dc6c904bd008e24885d080131e740048369125a215c49540098f3a08143ce88890012179421c8807084a008c053823d046a1cdc13689270ffe1fe411d82790002016a11dc3fd081e1d542a142359112248400485e5004608f400080a7087210941e08235111224842128053001210e42f28023014e15e41e08859081e08f400088070ffe0fc414f851709ee00dc02d4235924e029402d420589c6247a011c79d11122484004843900a6109410a883f0782111c01189271256215c44b40238f3a1ffc1424009804615a42bd85790012249c325891f11122484029826d0f3a201c212833f04760844495850d11a2215c3538201125a12d404c884b04a6167416182ba8013002401188890ad2247c490879d084a01c413b821d047a0bb405bc92d091a0032004c0b70ffe0024444892100a61e744038425067e08140118569123e22244908071067e192c05b82110a1a1ac435d85790af60024029879d084a0d8c34b88c90506027c18b4205925a123412982350a9e1cac15d815f0eaa0a441fc8542816f008c2b4891f0012222411d87ff0f3a201c212854f0e560ffc3aa8204815b02b405b82ba80471e741688889107e008c493879d042a08ea168c4e3123d08ee49080530f3a10944958857125a123444b41f591220ffa011c79d0ffe0a12004c8891242111c2698569014e247c0fa84d30c961e7400482110a1a080435986bb0d621a0401141f5924e029402d864b0002027c11e892b0b7e137202dc92100e2075c00380e901061a2a011c569123e115421e844708a62224490807100b6001c13b802280b7016c03c80e90106073c05040238ad2247c444892100e20cfc004820904221ffc22a843d088e014c4038425000e008c49684b50baa094c05d81eb0e560aec16883890522150a011c64b0af215ec3ce842506c623bc34b88c9050602b42b4891f0af6029c12a809f08de075c11e814b0b92136c011867703ea08ea141c7ff0f3a201c15d854f0e560d941c682910706221c2a140098ad2247c2bc857b014e22243ce8681001107e632586a71075002622a843d088e114c25284a71242014c2128283067e0ecc38880eb011a223c325879d06c623bc004854f05da1dac3b487cd0b92136c25b867304760ccc05c81f8911f24b425a85d500e9134e22a843d088e114c444892100a61e742128215107e134c495879d10ad134e32581510a961ae4359891f09a6223c44b892689a724b410a83330baa0cfc12981cf050a0aec3ff84d2912f24b449085d5067e094c38882bb112b020c1a6488f8f3a1a023f6c0a503ad08ae490833f04550c5e21287ed105a) (ReplayFast.packedGroup 6 0x15d4490827900e210c2123c369126224ac3ce864b045d002603f80090f3a0a6c1368737124e1ffc49586fb0eaa00ea004c93100fe002413c857b0aea24842b4891f048e0a6c13689270ffe1cdc49586fb0eaa00ea123c0d5043a1cba117c93111a21a9c27c422b8f421e7416742298f261a02113c36309b5060e2b486d880ff01fc4988183100615a43ce8284830724ac03f8227030608a41b784128453248419f842500a6247c2c5892d04a60aec15e82c31262192c46884130f3a20a441584fd047a126441f84e90bfe1c420c1c07f126215d4350407f92561094113807f123e060c115892100a60cfc11485690d721c9408a85e701aa138a115c07f045e247a114c92d06d2094c24683130576133426c42258f3a215a0c4c37d0c21060e03f891f0f26138a04ac79309c501fe11381ff1256002421282db1242014c052883d067e01c41268149016e065c03f82db125610940048227124220f403880a5049a02dc10e8191047901fe16082e9094e32fc0c883fb163a103c04a82110d8e1c4403f83a101060d3400382bb048e0bd418181eb0e3606241f74095955a0364102822b16f2128c1168b73170a167c0058427174620541778813192e24ac69988110eda1d5440b876b138e105c490833f0ade014c1628cff04fe192c324863d0222357c37c8b650de20f1c0738c310d721aec35885f906ae2a5c1d882250be616dc1c180ed0afa165c11487710ace060c61c849f057605d43e982530c1e0252174c015062d0b060048921107a01c4052824d0292087419f8053084a02bc0b387350e5609fc06a82110d8e1fd4388807f0d46020c3ee82e883070b04490833f00a61f243bd81fd040e060c44a871085d30d340f5824705750b6e40c85750d920e2405741ff894a07fa168c92b0b5a209421140359a4a0a4c01a42b1841e0ac215fc6c9057d089e4958927111a1ffc37d842505b6249c16886c9044d0b6e49082db0e9e094c496872505da100c14242db80a60cfc0f6426f8d7609ba15fc64904fd09a6495839311b609a2159c48b068a0ac2150c1c90c390a6e39b826d086e1fe2148c6230c1106a649386fb11a2063c0d484ef0d4e0ea2060c71d124d013647080c08013201c0048931009a1cdc13689270f3a1ffc3fc875500750136004804d06de104c49540c19256223425940959a22176a026c009009a162c495404d884a013442c89b10012201c4968253012a24c42ba83e6812b2484029833f05760a3404a40ad901a13d41ce404d80120a6c150804d0b1624aa026c42512420cfc02980ad001224ac4908053067e24b4271891f04a624c4325842511a20a4420984fd105212643e6823d09d2249c41f80c100990a8600489310c9612f214dc0090f3a24c2148c4dd10560c242df42139262192c1094187830e07aa147c5090d4d09be405826e85170f441e5893a8507026c3c88cb284df233428a4265924e1cc41324269925602644328392847712b42b842239032168c057404d83d60d3402682ba83e71c4448f4095924e1ffc04a41c584120dea07bc57901ed05562d1827c8217154c49e40cf8aea18f436486dc8183020c38840bd829620b204ac92705761cac3c1803a810f021c04a885c8077042c493403785360a843de400d83ee07cc0f54009900e24ac01d87a100121cdc1368927111a1ffc3fc87550a85002601d84cd006e0a0c1628ba3132200ec65f823b12420cfc4c38c810f4233fc4958aad01b2128c116800b00a600246af8425123e2a5c2b780a504560d3c5bc83fd043a05240068b730322109c5c28d3307f61f342cf8b1d051a30c42ee88150b6e0aec1ab85a1060a0ba418185f30ee2325c655837d187218440ba80f30da6033a01bc03b047624844038037017a247c060836f06d20552060c03b05ca02a418b40bd85ca02a441e8316806f24ac4038927111a0b6c212880704762484029803b1256249c446833f0ffe07b418180ad05ca1e84054851706de0ddc22b843f0862155c019814b006e1a2c06080bd108d02ae42c8150807724ac11d8921100e00ec39b826d124e22343ff854307f2247c0388277043a0bb43aa87f8807700ec35c856909c61e6c3cf81710df226e41e3403b80760a0c162823b12420cfc5d18cbf094a26442538cff12562ab406c84a3045a002c02980091abe109448f8a970ade0294038822b16f202ac04f82530566075c4968d11043a05240cb8417032208f469983fb163a0a7c14b829d080a08142db8c3116e62dbc2be8427170a0fb43b8839b102a30e41ab81750be6183c1348961038a08ec490833f0012201c1088207071609fc111864905e60ca437c837f02a211641e680c8838b1c4418a82f50622325c077837f0bb6034423687d31276127c0fe85670192165c0e28b6484d3101414b8921123e0294038809f03ae065c3e884b508da0dfa055c03b050608ec490891f00e2029419f899100a6109415d828d07fe00ec141823b12420cfc212805305760a446188ba3123e08ac5bc8aad01b2128c116800b094a129c15f82c101a2175c1cd8991051a2164161828f051624ac2b78a97058a02b465f8cff0012357c0008c81015605440648079069a203c6998b1d040a16dc5b98b6f0afa2e141f68771102a30e41ab81750be6183c369838b04d225840c1846d04dd09a6068891f1242357c3de826908e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec03e891f014a01cc003801f004a0954494803d05a62644492806f050a1f043df807b00c601f448f80a508a6111c25284a7011201cc10e80070292005c07480a103de003401a806d11621afc47888ef063e24b4143809906760a2a036c2850f6e02440b187d5063e0cec03640358686204c18f4025925200f41698991124a01bc03d806300fa247c0528c81163a114c22384a5094e1604409809d124a00242c08d33050a1f040d1827504fa23c4409850905aa30c45d18257045a01f454b82e7040a2dcc48f856f0d422ab42db8b6f170e0fb440a83570016109c1cd8c4518a217a41be864b04fe1b1c59786cb0d861edc6558cbf04620094119892b16ca158467f86a70e1a1dc40b18d1303ce0e6461c87d516f205d462687470b2e1b4c62d86130fa603cc6458ca5196e05bc1e98d1b0c6e01dc2d383a50b7a112c04d8d051a2e34b424e83bf05721eb41a480351a4d02760448073064a001c0a4833b002e007c07480a103de0034036c43300d901de05f85670fce061a039c45308aa075c04480330a4d01be03189251252114c223857b0af201dc01e807b124a24a403e891f00de03a403180a508a61154041807301420ca449540778b0207e4495406f807a24a44c88453088e115400389250c96029c03d807d123e0294037807b014a01ca037c06f03ae0d6c1c14073814e01bc0eb8251125a0894495403d924a192c495892900e6018c492899105a6114c2238077013a049414288d10e1a00f4179892c813b0b4c4c889251252111c039807704fe018c229809d0a12160412882251259027646880010d4e07644638667078901de000823d078a04cc112892d04a20a9a039c92912562344492899100fa247c05281f100c60b4c2298447094e01c40eb80bd043a001c07480790e1a24b420e8321007a0224050831f03de07dc1948343067610cc25c403d807a1fac140406d87ae12e2031c925125201f448f80a500da018c003807300da018c03d89251252264403e891f05a6111c03b88070172027c21a892b0fc61f843ef88d10f8e027413880010af60e5c1b5409d8c9609fc36186cb0e1a24b41538399024e07ac1af819d000622141d3850a80ef2494494899108a60b4c1c2892a80e701dc0eb406d924a24a44c8807d123e32041698b1d08a610f42238455094a129c03980a300da009404e8961015609c40008925013e24ac67f864b04fe234405c892505aa30c45d18257045a002403e8a9705ce08145b98b65061220541ab800b084e0e6c6228c510bd20df414286a3107e247c2b78cbf0d421c343638aad125a344c0f382a707322cbc2db841d0b42049c0848771187205d462686d302ca1be442c8d330a7a101414e828d019231640fe87d30c1a10cc1978c8b0006063402480c50c2632943e782670e2203cc2d382fd0c520382055c385125502761388925050a1a8c03e891f1256234404e809f0e1a24b41538399083a049c0848075096a02ac066409d870a2492036c073124a24a44c8807d123e02940f8827f05a60a1441f843d088e115425284a703ae02f400386c70d861b2c1988327065a249404e81cf11ae1acc40087fd0d46247c1c0806d037a24ac064870d008624b4143841d02fa041c49d818b0c06221433e835f072a21f408541cf846e24b4112892a813b073c04e8225125503861d280e082cb24942a58165108607aa1c2c2710462234438682511259009600089250c8a1acc0e988d704fe00940ec852b0b060e142da892a870b196c32b40a3814601ba0f8c64b124901ce492864b125201cc468892a80e7115422982d31252264449280a700de01f448f80a5088e12942538385124a15e42ba80a70af6247c05280e900e6017406680e50402031442d870f125a02740f881d6870b001c0eb835b06d715e42bd836b0e52216c496438386d608c20f8c1f106d7000404f823d125616fc41586e4813b24b420e8149025a0a1c42e8109020e027449d41f183ae0d6c39441cd83fa07c40e642dd996a026a140c2c705010b563ff828482cb059410081ce85a71e7449441e383c6079416982d505ba07aa1b1c1310412077a1a2c57b0af20d8c0ec80310a4901f63ce84e280e701f4039431791a61a9c46340898106022418b43378cea2482190c92512521e741428575124215e4229821d000e168c11e83850caa0c844384329924a15ec2bc86a70aea24843ce8453088e0874003823d00d21bcc07c4317800e075a188c0710fd908ae3ce822b12610a26493872b05110c265b68b870b3d0bd6496889d0c9d0bce128858085db094c28842e9866e217216dc2e709462cdc3f88b6f090e18fc05b417f925a09441b5817e859f094431042c59a560b0624e86c0857b24c43ce84f884e72484074827285772484556856f0b210ad6344810e853730bc436427992521e7c374418796822d0c26f8923031a061a085c2b50215093614287f9048f1ccc11e40bf952e247c4908aad0ade099a05bc2e709462cdc3f884c707be15845b2849505321af405f407f8c9a09fa026c04d1255002603f826d0012085405b892712561bec446872505d902de03f826d124e1cdc0048335126208543cf879b0df21e4c0578343084a24b405b848d04a609dc3e58921125612f437d888d0c8e0bb20c7c927111a063a004c5790af600241b78247125a118403f8569123e) (q (ReplayFast.packedGroup 6 0xd465b98b850b3d0d165bc800b0bae109c2688b6516e10cee1b986b68673125443a429b87020ad20d8c29b124d01ae03581ea8243248c44e823e822b0dbc08a81b10825046608c812106ee0d4a021c0430c090cde1b782a4866724942ae86a08493348c692887f049207e2198c6ff0fa50cb63e986d70d2a169a194c567064f02ac2c98784864b23d43174113924a15a408943238266172c0d8833282b714744d5815a846b0f4c11a43218d722492162c923165a137c162431f86122052180c44d13220dfa17ec34310321c42030c0610b2d0bce00a800f12620dc41a842db86460ee216bc713113a156a121c5e90be61a5462840b98486176405c858082af0b9c263410f8d6a14d4470815682131dfc3be810907c2043a169cb65032a2db45d18b7917021dc43c28b96858b2cdc3f842bf81aa153a15ecba3102908c6138823081cb248403a80e4856f107c20e89230bc215b215ac4b112550a9e59684948543200c2e34299970a2e6a145cc450986209a143c5e1054107e62c981f88503200c49442758db62182102c205126109be22e89290f42153a12dc88d0a1501d603a83c9079e1dea122c78305ae249a120c4390781060e0c1892484771cf4496402b8422248c024802b05be0ce426542359a3618ac162422f8d460932083c9230296013c0834227924a15d413f4221814e1fba02cc6c700b1084e06a87cc840b12341de40ad815a249a0c7c4ef031d01b6036823a8393046c1f881c883f714fc3ec87d483f318d437681868127024c09381ea83ef24c43d1822e83e3012406941ef92621e7411741d59a22212468941d189d613ec07341cf853a03220e4c5e70de1071609981310cdd06d6446886e83530fac2a941a3893212342aa419d8dea1d12030c2e700c10636272854b0a9a248c10880530872096a0c5c55d0a5e20342cc84f50d7216120bec22d163a095a078c92101e2247a01ac491006905d614c848505b5059608e8226804b12140124023804624c20abc1410b6504563ce8844821720e4498410983aa0ad2083c1c5124503e615f892481db1c6c498405b80b62482074c5f112490386354892881bf224c13740cb822a2492062c79903f502ae00d8017030d028e010801d030d028605e83d8813b072413d409382fa00b404940978f1224c2034c9250df208d202ec06900ba077a016c17d005a096a048c575103202ba047c9310f4e084c4e887da8113234415e407b925e05241bb82a480e7248419f80de80df0ea40da851880db224449540638bde2492030cb2d12462c7426f8718808b139c1d74007924a001c49085750d4100d6491817f017a248c496841d02620dec16483b702fa025c120400d925a094c2744007924a00344918007006a192c49240358d8e09fa003c925001a248c00389290bc200d4022823d032224aa022c65106b100d64948007124a00d42d6892a806b08f41808344800f24a40038034807b08cc1224035924a15e42bd81f91255001e4958455088e10f422982d3001a00d44938007007a018c618833f188a24942ba856917462cb449184df163a018403680bf0b4e0e9454b8aad123e15bc2db8025187231343e98c9704ae08b459b87f116e62dbc5c383ed102a0d9c0ba875d19461a64005842705de314c2f4860f0c2e32fc0b78347190232fc64b89250af215ec49185e10b76192c387876509c21aec2d180ff0d6234cc64b869902de1bac04d82f91a26346c31b892312561dbc46886a70dce231c2058045072901b649286450d21018e491892518b2316c3c584670e1e14cc0314061924a00343638922807b24940538569001a248c03082010e1d001e00689230e1e003449189250af2001c2d1806e800f00d449389250ad2247c22a844708a60034491892d0a6601c4100884b000e0d6c61880a705a610f45d1899101fe00f4351806300da07ac125858106460adc1f183b8807b03fc2b482010d3a1aec58e8b2d1246137c2ba891f017e2d9465f87f900e6023c49588d109c200f43e34073902e15a448f856f0aea2ab454b8c81163a095c116892309be2cb459b87f116e616dc5b78b8707da20540128367187205d4369800b084e0bbc62985e90c1e325c6518617093e344c49685e10eca0b8430c87d3196e322c0b78c9f068e32cc04d82f91a3618dc699876f0dce16ec1d280730b4e2de430d8c4480e7248c26f8b2d163a0e9416585a701da31143b685fc80df1384495406d923e010407580ca80c7080400c808f00f624ac34f869d0d621aec2bc857b1246178446886a709c2231c11e83950de6226423480f90a3a0882022c8990a3900f6379823c806b24b40068923124a15a448f80a70bc20b4c229843d088e115425284a713221ffc395822901fe195429980630c961c3c36382010d761ac44258007006a023404580450402023c03d803c808b01b4491835500ea092c40f804503a101b6066807b085e24aa01ac5690402212c48f80710aea029c39d8035011e01ec01e406380c622344954063924a248c2bd857912561a9c16989250a9e1cac3ff857b11a21bec01d874b08de08f41cb815707b50116312827a807b10bc49540358892011419b402585b61dc2006c2d3124a24a4006892705aa1cac2bc8929124e1ffc49588d1111a1aa439681a8801b24a44928025001a09444968225125500364928929007a) (ReplayFast.packedGroup 6 0x241848b6d188a20545c085f70c820e2c1be881d1872328c62686170fa60d9438a80770126159a059c823104a249c494838d0f99024e00d878481030d0c410893112462cbc411808100e2020c48f4081840e2084498892f06de00b425284a701da0204246830108b2325c640892902fa08245bc8ba3197e208c412823d1a66357c4e78093125e0054128823104e21cec1fd80db01ae0a7414b80830f79024e0eb8237163a0e040dc86f9001203645c680cb022631141848b6d063e247c54b85f7102a2e042b7837b06fa181c2b387fb187620746268ca30662185c1b286850e2a2d0c61885fb0df6142a041c6f90225015e22187d7005100b6497893105e6081415282e5017900ae494882510460a8c4118825047a24a4057802b04261ffc0e4888d09de1d4c437402b909e2094429892f016e24a41b788210796208c11e80af10260a940c28931124600246228b1d10320d0c2468c81139e30c401582190bce074408982bd0aee0b8c1a78027050a024c16f81190d4600b422081eb0eea039c125824509ee02ec1dd402b99022084498892f06de0f2c1528ba3165e002c4118825047a02dc49480af10322ab41b88813163a03641c284270736213c4288853030a2d94184881506ae0df44918009188a190465f8c97102e0d0c2468d331abe273c370811101aa02cc10d84d70a5a148c13f8285123e2a5c3e087b70f7e1b0c400856f014a32b430880571246029435186c3094e12941a1848d08760b8c1a78027012600ac11b8119010607ac23381a50496071c1dd835f0186154c07781cd04b1020e10882df029e17b202bc3010106204c64b800b10322ab41b880d9070a109c1cd8309102a0d5c1be8cad0c222db41bf8641102e20441a18923002a08dc08c802b0372015c62c8c5b05c21c143c781a880af015c5c6881d16f2181c651837b1872159c626871504d5020e0eb835b0e760b3c05c808316f2061c1568175017e207461c849f0e2a0a02151c927071a1f3205dc0bb05450af65b2891f0ade2ab406c8b6d152e0dfc498892f0196248c10c8ba3165e002c1b88385084e0e6c184881506ae0df43208cbf192e12346998d5f0602116415e812d05be046401684410e0e015c3c280e70c222de430385f906f630e45a18567189a0b2c1d38280857b247c038856f152e24bc5d1800b155a0dc406c8385084e0e6c5b28309102a0d5c1be8641197e325c2468d3303ae0d6c39d825104620b3c05c83fb0106201c1468b79030e15c462c8175017e16c440e8c39093e1c5420586130503328c135c33106c906164118825047a18f42c1802f0dc1024e09683ad0f96075a02bc48d124604c4045805703be112402e809282ef05dc0c28468816f09ac3708219104224c41b7848d0d5609ac428864d10aa0f4433786c90d961b0c5bc83cd104a208c11e86e10c9a00bc41089311252208c412823d02aa11443708219016206642d180af0686065c39d8083192e2e8c65f8b2f1246357c1b783d716ca05f46408929155a0dc459b8d33125e1ffc14089271862247c54b835b06b200f42b782bb163a061c3668009017e02dc3e1883106120af462281bf1876127c3fd837d065a0e9c651861706ca1c5416584d505590f5e142838d16ca05f45d18c8112522ab43268d33125e0d6c01e8b1d19fe061c0b880090df2074441b80d9017e1f0c41887bb123e2a5c622854b06120c7c15e838b0ade1aec12187fb18760df46268331074e322c6518c9f0c2e1a641b280f302de0f4c014809b1966118c20587050ebe1a121e3c6fb0ffe150a1c6c9270df60e32135c3cd165e2144326885507a219bc3648aad06e22cdc5bc89231046209411e83cb1a6624bc4108d5f1262214c1b7821b023612341358b65032e05f45d18cbf125232043cf84a109ae247c54b856f05761b345b68309063e0af45c083d708a2084c142892718621edc1ad80a506ae32b41e781d7163a0df464b80b900120dec3088cff188a0e2c03b80f30c8230e424f832d074e322c6518c9f196e32cc1e343d7925e24c424686ab02960a941098926878f05bc1e3426b9046209411e826b12510f46410819512610f3e40987a90fa90f36326882112622154428819507790f2e497841d1246249442a8825109e208c1e58925047a107449186c70c9209fa1e5c6e10bd6141436384068793204c3d487ee878f0f4c04d80288783158c25043bf96f21eea1dec6c70cdd0ea6492857507cd036606c87f10d9a132441b42c586e20b1218fc5d3063d0e9e63486d2874b31a43ae43a198d2183a1cbcc670eb90d9e2d786d684870d9c121439586ce314a1abc35704850e4e1ab8c52855f2e64157438b97321dc20bec17d16e10e260be8b72801705f4005422d845a2dc21c2c22d16e50e0e116800a86ff16dc2ca437b8b6e165a173c5b716dd08e6173823886a30b9c25140d981b208e2036c06d1255024e0498922868b0534286433b80260cea11fc6490c8e08fa02cc059124904660a4811882b7056c4914089811224c20fbc12f03ed072608e81c886030c044984261974605f45bc83450bbe09841fe8350863f109c18f826086a30d4440a437786be0a121b8c0d909450d665d1839b02fa002c1ac842716e22d941b889250d9218f41134371955a03641fe436b96f2134414c41658c7a04942f285ab02c90d660058b73084d))) (q (ReplayFast.packedGroup 6 0x8065c7868f17190086010801f007d050609b81390c8504fe09f81410c85006600b8019007d07f6497893111a6191423b84f90b0e20ac11e41f3903a21cc04d41f1878e249a0efc4f1030d073632d8656818f031c4904005814600120e3c579079102de58e8635016d07161968c8a83732c7417340318062234c38641b38fa60e920b8c7fb02e1026e61c809a83531f0c418409b872a026a0b6c62902d90696497836907e9063e2bb87f6831b1d243a987f2830b1eb4699834880bf24b424683730771017602e805e82f306e40ef4029904200a20bbc79d118d05d6184853316c905c640e87af074d05a626f87c302d105b61f482c082d3137c5d1853302d105ae0f4860682d32d94024416389be2e8c58e8533017d053e1758234828f0d0c2a740fd899e325c64f40ef98720e4a06dc25b1255035e2f08764819330ec24f40c78d92051a031c14d00c6248a061cd2310fa349205dc48d05d900fe305803e816f20dc3dd40b383f21eea04dc81d074e020e34a8c4c80ff248407581f080db08e43f886cd0992055a02bc63d106901462b381870f7501264188607071600e60f483be805f2c7406c402b963a0dea014c8d10f3a1a5a013c929190220944978925104608f44108083012600bc5b28b1d04ae08b40368ba300a2311465f8027011a34cc6af8855109e273c01482110b1a1b1c334865b0cc62ab45978b79171e036414c8b6d063e20545c086070ff6090c1be802b163a2e8c11e8cbf02361cd42f381d102aa05c405780cb192e247c17e84410092039c3dc85f90c2233fc5a180f300ad00ae37080d5042615142718c31192e247c54b8c390ade0dec6268567074e0cc4651861706ca0b2c38a80a30bc500a658e8257045a24c420e8ba3047a32fc0468d5f04fe01fc0b581670cb2044433281550df2088c02980af171e08640e88b79192e032c556891f152e0d0c40b881105321aec06c856f00e20dec40a8cff16da0c7c39d85671702052409682370c0e0e043fd824318760df462683a71946185c079802b10ba0cc46458699193e05bc1e98029013632cc231840b007214da049c927071a0b52041c823104a249411e802710aa213c49186c704fe0e3c0b585050dc100be4928027005e058c0b4816b0d6616d42a6865b0cae2384494402f8dc220944118925047a18f4017402b805605ea040c92f083a01ea03bc6ab0d4901ce0c7892680a301444118825124a24a40908009125d014e041892480a3208c41288211262249411e807700da009c046811b02d6014416682110a8a0164491848d067e094c0298319099a07ca028c02702da208c412892f124a08f4040802702d6208c412892f124a08f403b841b00da0234049821113661a6c491818d00a60eb41d581270a8a0cfc1ee805100e5024e013816b10462094492823d04fd01de036802710aa213c411858d00ee1b840b5822680db248403686e10a82009a040c215125101b64908853104a213c03688231242213c42a807680db20640364077925e046c49286f90a020024494406d8236168c33f405799fe2ab435986b916ca247c54b80bf0ade30ec0bc8395074e328c65b816f07a600a404d8cb3193e322c3e9869506cd009e0138823104a2484260892901f2088a013c027124900b606a84e2804f208c427882510a2215405b8027104224c4246802d047e208c4128027047a1b1c13f402d8d8e00ac1de81c50cf6082423a402b8d8e08f4324811102ce17ac28280cb0d1a17e430e40279046209411e8d33125e20846af893110a621441b789230016009c39b89c70e56168c0b389271862086c58e8cbf174603e412b8aad01b20e14213839b005605340a5814908ee1b6405e80cb069e2d9448f8a9704a208c401e820106122db42b78929190233fc40a837f00121e7c2968357188a1fd411784d701920df432087b700821c0440e8cad079e1bf43098c970c0e03cc6518c39196e31340b7805680570dbc1e580270e6e0fec49480b7125e2084498848d139e208c412823d1246009c4e385a302ce1cac493836f079600b4015830108b233fc202840f174630c4597800b0e6e2c7412b80f9155a03641c28427073632fc25384a5043634cc6af885310a206143cf83c1001214b42918b6501da1fd411784d7123e2a5c622830916da320407e877b0f6e1efc052881506fe32b41e781a500da0d5c3208c97046e16c41be81d70c8618441288231007a20740798581053a328c0638cb7036607f40b78b8d0fca0f4c3038187005230e405f809b189a1c5419886ea80af1f4c1e98c8b0eee00a2015c40f0aee13343fa84d71252247c3e087bf014a069411b834e804f02dc491882112622cbc4118825047a0f2c699892f1abe2154428836f016600b465f8ba3004e24c45d18cbf091a357c0a6814b02920fcc58e80cb02260d3c12b86b3123e2a5c1808b3716ca15bc038815708b205f405e86cd1252320467f8251046200f4184831f04fa02bc0488009100e205464b8343155a3114167851116f215cc0c38177017e05d41568c3b04861fec626837d103a0cc46518c8b0c2e1a6464f80f306ca05bc34283d30ebe015a013c02b042208243378b790f1a19240888b65043205f44948c8104fa02bc0488c97155a0dc459b808102b211f41a780271862247c54b811906b215bc15d8b1d0c160dec36686f903a2) (q (ReplayFast.packedGroup 6 0x17141e1429592620a5428741fd802204dc0fe42a18116125c1b1429593a213f2147c01902821ab2144c819057d09863f3826085030bc4165426796ca2c745bc837b0652099a13cc91f124a24a4139c11309c6179c2f280d484d71be42d1875080932d9458e806d16da023c17b86070fce2d94024860704c313540ef424f8c9612f2122cc9f00320c6a121c04b07b908d636886c5097d01565b287150042006401f86fd00aa0b2a10dc21b125101465b287410656014410dc2010886186210bc569054100e64418039055d08560fd85ba842308546454203924622742e5838e833b0d840ce8202815b249c37d888d0159081e2f0811283fb2d9412487cf0f7613542b341979a0e065a0fdcc45040e0b2a0fbc1730c66105c68941f1923e248c49285e10225079608182dd0e821eac2dd4037990200da0e9c921155a15bc04741cd806224920e4c79311ea07220e5cb1d00d90726389881303f5070e1a08428806300c449541c1861a09ca0dec0ed057106e664f8141063506be58e80d882e334140b841ad988a17dc43983568357198469441a785f218aa0cbc2f91a3905ce1e9862a82e30f4c68e416d994a32e20b2cca30c2905666518cb8829b0e0c213400b8016109a08fcd5d0c7504666ae85cc821f357426241019abe18ea07bcd5f0b9903b66af84c4809b0134496407791a201da050c0a1125d03a6171833a81af035c491405780ae2492069c1970231023e047837e819f018c19b40cd823e07da060c57b039102c60b881f2811f01b4173406986fa184a021c5750d9209fa018c043006208a44944043925e00c404780cf0c7a16d435980c1125a0da449380e9014a107401880d3094e129400381d30162000413889290f2603dc27180690df2029c021892d088a11440d381af007a03341aa8075049d010e1388015125a0da42e78405081e0d3c39480ed00860a5c40d40b181a6249c25284a70062204c060892d06d203a405289290f26138c08085e505b20884058810f025a08dc0de81c1019a01d41da410f80e2075a080c0310f26138c31e84a5094e1acc4968369014a10240588101025a08dc0de81c1019a01d41da410180e2075a069c0cf018224b40d28926819f033c359863d068a084421c80c1125a0da4074841d0202129c2528409029a24a4087823b0e460584069414d81d201c405e40d380ea034a080c0c1124e03a40528929006218f40a4892d06d2238407b810b051e0402074c2451241016e490857500b5030601880c1023a046c2bd81551251030601887251252064407b81d8806300c44944037985e249c62284c3106500c6359803707522484060892f0062107401b864502b21e7436a892b02ca00dc49780e901821e742da864503a61acc01881a5029a11dc1a28579062e199c25d8071000202f20b2c1fd0549056601b8645124e037c0e9879d0e56153c16a85791256223418b81f107221d2c0b982950df1043e24c848d042d03064978037000e235c322879d039624ac2c3882b0b6a1acc0e981ef047a0732026c1eb04960b6a018c037125a19140e98165006224aa01bc929048a2484074892f126200dc045820905020da42468057032a01c4495836304d6079401a40378182013401b8281021e24c2060c04d006e24bc498828106d212340748921014a042c35580c108bd043e06781a48183070c11b404d806e13445bc892f1abe03a45d18927185e056465f8929190214cc3ff857700122cbc2a7800b138e20642eb8aad07360dc4017838506d62054495804d11c2223437d80c11a261c241ed87cf021e34cc23d816c82b300dc497893105020da4246825c8107249c3ff8288806f24bc498828106d2123420e8d5f01d22e8c25384a5048a32fc4908aad04c215bc1b8802f070a0dac40a8037125232040048c45099a2a5c0dc847b04860df404180a5069e04b4495826b075e0ed417f830301ca029c0ac8d3318621d6410d40839252020a01bc929190224bc0048c45125624c41358281048a24840d680e9014a2e8c5568371005e0e141b588150ade18f40e98261197e12942538369091a357c03881ab054600041388723063a01d4156872b04f208d403480a7006d0ab6618835706fa0ab4016812500a50ab654b81b908f630e46268d3304350a8e058823703ad06b64948083924e24ac44685b519fe09845d1892f048a2ab41b8802f070a0dac40a8c2f06ae03a4490856f197e1acc6af8009009a1ffc47086fb188a344c056839d0e56190454b84f3035a06e4185847b0a6230e43e78d3301050a6612c856685271be4286410f8c6a043c3e1828b952e0aea140c92d125624a4135c5b50c7a074c35988e103221c9411e8069039b09fc29581cd0b05096e2f282be84b324842b78aad0055091631e8244816702cc2b342358ad212a411a84e2848b1b24113423f86820ac20a7c72b0121020e261828b192e21dc1cb8083194605bc30a814e81d318f448f80e903a61794016892884731d5401d42358f3601a20efc6350b26077a0abcb1d02ad020e64b869919460e5c04183a481870a4c061893c82db311461c8c4d192e0d5c32081f306fa328c67f8c970c2a03cc0b6834a843707cc64b8ca30c2a344c4968cff01e61fa43e9816d99fe24ac00c81410d5a1ee40b641f3988a1fec0f9421598763134198420790e61a120b9c6af02e5) (ReplayFast.packedGroup 6 0x24c4325800b0f3a0a52018c03104f1042606c8923165a137c1a440f1924a1b1c13f40e183b2130438f40df96ca325c10a40cd925a10741b681a08113080426a853880c322343c0835480af0d34136833f048500e65b2888304c200e201dc9270e0600ea005c929125e2e8c477827900c2248c0188b6502fa249406f8309102a26ec02189210ade2ab465f800b00ae23c464b8d1311d6239403e879d00122a5c62281ad00921fec4958089019a20ac11e87cd012609fc1428c310d8603844008759059e1c14176871505aa02dc0b7834706760d12070c03116ca19ac32e8b79171e0a6206fc1cb005e0a9454b406f924624b420e836d025a05241744061924a17840304025924215bc5568049004a00c45964061924a1b1c4dd82cd0af205ec02b892903de24aa02bc057116226ec39a873300c2248c492806f0bc21b1c123850d0b8a14842fa827a80df24942f0805880c323bc13c80570e56249c49781ff125a0da400389c70e6e22ac45888b311d623944dd8499083a069404083f7125609044928183041e052c490834f00e208fc05082510e4608c411d892900ea201c14e829702661ef404c84dd014e21ec126854b0ffa14a202bc8b300ae1ce4492405791de24b44978369000e09e402b892100e2018449388ab116222cc47588e513761264492806f124a23bc496892f06d222ac45888b311d623944dd84990d8e05ec2c785e104fe15e4495812712521aec2f086c701fe1bcc294839f0132156443d825507320d2a037c923034a107404080bd00c60d6c00082510e4608c411d892b03ea24a440381330a3203fc1e2887b00de08f41bb406f84be2492030ccbf11de09e402b833d1862073445988f11a2623ac47289bb05c60b9449480ff124a1ce42668921155a2a5c2b7806100de24ba030c1cd11de09e402b833d16ca22cc4928739155a0dc411688f1099a2a5c490856f035e2e8c18482c1102a24a407f8c81197e30c46228c971a2623ac47289bb00c223bc02b8453124e0694496406180921d640f9813905d605bc1a3806080df2d941b8822d035e2e8c18482c1102a32044948c45192e02f4024875903e604e4175816f068e018649289230d8e2e8c06b858f0bc21ac435d85290e0a0e7c44c831b04f6091464f866d0cbe040c5bc8b8f105e01842b386330e2a19e40c24057925624a445588b30dc603844dd804303021ffc49280df111a09e402b88b311d6239419a80ff101215e4131853b085a03c437d88b1111a22ac279806e81e321bc3bf8781072204241b0852901e21b0c3188564839b24bc49281cd001224a20e6c9bb124a23bc49682531162126449185e10b1e05ec363827f0af224bc1b4832304f617ec2fa892908560c1a02bc1cd00ae248a0c2c2f3028a0cdc0c24031806224921b1c2f7016e0f92127c5a5049d0d7e4958cff0e860d8a173ccff125631140f9872102de1d6418d8c9f020605c40fb810106be0ae2008c0b7193e05bc2d2863302020ae407682f70022051216fc2e70f5e0b7a159c4a708420aca16ec57b0375093e17c8693049e0b7219ec925006214cc49143298e4205bc68983290b4a348c0fb833c8653344c496872102de16943198101057203b417b81451a4a1d0c34983d506510d8e31485a5067b040419e42f190261e4c3fc418585e2061415c433d85ee0b7607682b882eb2e8c16e8175102a249404d81690b22138c54b42c38d5a0bda09cc759192e04e2019c0a7006608740aa42459246102c19e8726837302b454b4139837204e40ac404181d601020accc97190224a43908159048a1ee2020c041058618b21afc0ed05ee051420b8d130d2504f609e840a86ab13cc437434b903e09ea151c76d054506e6640809b0eb23204494872102b206e42054349906e05aa148c8130e561ffc0b6c7930ff103f62798290816f152407e816c800b2aac58e8837016e0012047c08f0c0d001655589210f760014015432d8982088a141cc81065a24a2028c051050602ce010813f063202ca1a2c82f0c66047c15c810f0683051467f8692867732041088c9f03c90cde67f81aa837b327c0b6816f068e040c0d3882f03790c9e303832702d50cce0b783318b4a0bda196c72102b2014442f400b82fa002a16ec02f0711085608182dd04360852194c2e1050505ae0d4816b077e0e2a18cc02100321bf20f2cc8103c90b5e40982d6862f311416f82e7062721cc3ac42cf988a1e5c167430b8192071216dc2db0b520bb20f2c30b027a0792108cc4504210c2e6408929020621ac0f2cc4503c906f617b82f903790c0e12481fb8dce07ec2dd43018fc632b2167c1b310e60b62157c2cf10e60b52107c063041d093e69382fe824f0444093401180220abc349420f849e24920e1c20f0926070a08ccd2d023103de69680f6828b34b40a242ff9a5a12aa17ecd2b02310be669580f685ef34ac0a242f39a0e345a080cd330201047e699811e85e334cc2e0416590ee0592176c3a102c90bae1be816485cf21dc30842df8742184216dc3a10c250b6619683a485ab0cb464642cf8fa632320fdc48303f5010e021892481d3003c07441ad85de06b2160c815063e06b2047cb1d011d081e1038924857b204c2d187ee8563168c10b42a38ed6101a093c2a303b1021e491892d024e021c1c342af8e82040a156c31300990a961998aac8547)))) (q (q (ReplayFast.packedGroup 6 0x20540f982eb01e624ac0ca84170e4a03fc3e6823d124e0a1440080b91256009c5d1892501ea32ac65687410fbe1ecc3da87e3030e026405f81d510c6213436d8b2f046a13fc14340b982a2316409f81e303f20a840cf40439242249404281a6804b248c5968162802331143ac8cff125603fc0958010804732fc64081f3188a04e40b78cff192e0bac079892b0422327c0088d13082e05cc08a81e50362116a008c1f3188a04e40b78cff192e0bac079892b01fe057c0088d231a4a04dc10f83d5081600fc0a8402199fe32fc07a8b65124a138c54b8351045a2e8c58e806d02f6325c6408309102a07a40c981f305d603cc045891f00e224ac0298c45186230bc0a787ff028e223414285790042249461887ff050a029c0a3814f185e33fc65f80f516ca138c54b8351045a2e8c58e806d02f6325c6408309102a07a40c981f305d603cc00d892b00a6123c0ca84a5094e264462281911a26008c689808b123e15bc54b892b16ca00945568a97123e348c12480e5054d009631480250252076c07140259a262ab4045856f192e33fc5b2810105ee16940b787210e8200940c38411092a0e1c0728b2c804b1a0c0f0832e8047159c3cb821102a600441808caa804308f401186f9043a16b4689873b020e029407e8b2d02c61e5c1088153027a004200dc0f519022e8c5b2892509c62a5c1a8822d163a01b4184881503d2064c0f9817b0116247c038856f192e33fc4958053091e264465f8c450036007c010832b0496203c0c480f30172325c49284e317462c74640832b1256007c00d880f00a6092c010891f0ade123c4c88219020e048c0218024817302e410e872102de05cc08a8103193e0c6c3ac8c310f9a0644091806e81731cec1a781d7028e047c05c4193924a138c54b8b1d123e2e8c07a8b650c0e074c0b8c085034d009626f8cff197e03d45b28a9706a208b45d18b1d00da05ec0c480f30612205448f8c45004a07cc390816f02e604540818c9f063608443ac8163185e0294596411599fe05c417b81148247137c64b80f516ca138c54b8351045a01b40bd8c8103120c2440a891f197e06440428d1303ce2ab40128b2d067207cc1088122823f0d6c493405381ea2e8c4928cbf16ca24b4688819304f224a4640805309c62a5c1a8822d023e069c4908aad0ade06bc0bd8309102a24ac67f84170e4a1f34618804901fd069e49280910e6a010a08fc929125a06444954053925224b4492879b0f3e24ac0d3892912561e7c3cd892d124a014c392832c80a72ab407a8b6506e208b40c982790ade24b449489911256105c67f822b08b21e7c3cd8c811a2207a45d18925197e014c08f8a97186206bc0bd8309102a023c07f41a792421c94196419f965a02fa0c9c1931255063649288130f260934389818c832724b43898813124a1c9449487930322093411e818d8fde0af40b38181858e1edc0cf41799a2224b44958cff082e060208fc92b13921cac37d888d05a208f406a84ef0182063443740ff992e31140f9813905d6047a011c92b04f2065449289910e56053c2a787cd0df603fc4908817043a17242d68825032609a401180a5124622741d14149863e130c2fb412b851e0c6a06ec34310320372088c03116ca2c7412b822d018a0c2203cc6c9076501ae248807900d60d3c0a4812b02f20d4a062cb1d00da036454b8aad042e031435c86c90e66059c14940438222010a0cfc8f510cd025604a892481db0bcc0768cff03560bfa01bcc45185e00dc09c811f81e6047a0c0c6290301047e314811e83030cc40804175836606043ac8c830012311208fc333020104660d382f7020103de0178174801709e4005892081db03b407b8118822b03b408a82fc820303b4080811e824f178409340e18b460382075c0eb123d066e16f831682ef08341594007832a001c232403996ca00e206dc5b11102036a076c0ed0571043e491803116ca05f2076c10f000e03b20b0c007049d057e003835e82a7001c1944011800e00420a8c00705cd048e00381bc81ef001c07b4101800e040208ac00705f1042e003826e819f001c10240c7800e067a011c0070045025e003810a80fb001c3554079800e117a035c0070d0d0116003825c807b001c2c440299262194c3d28096800f24bc00389251242192c0214007800e24a2005c23b008a057c0b08122800f2494035879d124a066c0038071007a0b8c05e892b001600a449381a5125901ae03e891e80172344325800b035a05dc41587cc807b066c038879d124a192c005800700fa24ac11281ad11a204544968177091a10740e1882b0f9a08f449380a503fe02040d280cf03ae0d6c0a88723007a1adc128823b07ee01d414680c7053a01140b0815300f201aa0cdc92b1252249449185e109c206e4414823d033506e632588d1001605da0cdc9250c961b1c16640f5867a09e2050c7370141031e14b81ce80df24b4246806e80b71e4c47a871310262484063805b0a060c942a386c906ba04440cd409d813a248a075c0eb01e906b6414877280a32d9402841a1955a06ba0b2c1b9039500de49384c3188a30bc64b8641006e05920c2c35305360ed2002c03116ca2aac0178513000a0e2a06fc103099e037a0b6c81302d9060e04d881d0632126a041c0d7010500e60d48038830320741d38695062505ee18482c08297) (q (ReplayFast.packedGroup 6 0x24bc19185e1001a24a40048011811e025c203400d925e003c00685e109be02ec19186c719fe09e464b892b01ea2d9465f85690aea15ec54b8921155a06844948c8106a215bc004822d165a09ec0a683090576188c313861f0072010420582ef0d5a004400a8c3106ae0624079816901ee0094390830b02de327c0b98103022900562bd8575124209e42f0892f0d8e0c8c004827b0c4e010400885e100f2153a008c33f125e106c246836912561e8406a809b0e4a0ab2006c015125602ec497800f0836094c1b482790aea15ec2bc892100e20cfc494800d124e1ffc49586fb0aea2484446892f009607b413b821d00b500360088013001900564958927111a178449486fb0ffe099400a879b00b100563ff82848023249c49487ff001e248419f85e1017624bc20d848d06d21b1c008801f01521cac03c804d0aee1fe2008c927125224ac4978009111a07ac10f8082801f24a407a8b65040e2a5c1a8822d0bc202cc05b8d13174602ec65f80c303420c240bd881500fe2e8c07a8b65040e2a5c1a8822d04f2178405980c303420c2440a817b124215bc55680b71a2602ec65f8049001e029c6408011186224ac3ff872b00c2130c13c8a97163a113c490856f174603d4556804916ca0d4411681a1061220540bd8c45125e33fc64b8cbf03e6020407980c7002a2de46898cff192e24ac07a8cbf050605bc2d2815f03ee027c08080170585031e4958cbf01ae0094205879702a5003e1038a9704f2178405980c3124215bc5d180f5155a01245b28351045a0684184881502f602dc68980bb197e32040088c3105ba1ffc007407f985e01fc640801080ff09e4490856f155a03d40244015832a24841b48279083a0824150801500fe1062061c575044604d40d3409f9902344c64b892b01ea32fc141816f0b4a07dc08082f71a4634940fe87870f2e027a05bc92b0bc202dc059857b002624a205dc92b125a178405980b70af6004c49440b78bc202cc49580cb0176141405b40bb92561c942d1889d0bc2172c363861d0bf21c2c05bc013125102d615a851f06de1a92059c11b025e15e402c40a9925e002449587250322080c11e808e813f18640a940978ec21dac057408f8ec61db4057400d925a123400640798d8e24bc0048323054501a60e5802f152e2ab4190806880db2d940fc828080d32064155825b00f1017e05b892880b7249c3ff857b0e5608f415f86ef047101465b281b301660b62018c63301d900561bc80b50591004e0c886e1024d003e142879b00b1002e00580091249002e0078001002a069c490803116ca2c7412b822d0ade24ac0098ba3124a320467f809f04660dd41388001099e07fc2538095052232fc54b8c310f26204c036830902f620540428099034e24b46898aad083a012404780f300be123403a805b01621fd4053800b0b9e0a7414b805080b724b424688130f26249404f823302da02bc110880500a2002c14e85ce802b09c41ba83f7051a3164622829f18620d642fb8297080a02a4022892b174624946408cff046600540078001099e07fc0188b65197e044440a8641103a01a40798097125a05e40b780b706361244244830f05f61d645bc80c50e4a144c11e860700b6034407d86fc816324940b38ba316ca2c7412b822d00da0c2440a8c45009202c440087fd0fd609fc07886cb0d862cbc06182670c5208441b1810081370cfc05d4091992e1c1c390408f813601a2040c2eb0b5201a2028c0a70ad21ef2014c92b00360644028872500510146392809100360644497823d0b460cb40ec80af00a209e4038808b0686086439d8431010212440ca8279009e0a8411b80850aee031a040c923010206ec6184081974603d45b28aad06e208b458e80d9061220540bd892302120aa4012802280a3064400d892f04f2168c11e80af00a6013c0904029847a055200dc92f01ea01440f4809102360494016891f0ade2a5c06e8aad035e2d941a8822d1256105c5d1817b011e014407a8029190215e43cf82850c92038c5b2811b024a00b454b8351045a024448f80dd155a06bc184812f042630c44938cbf19fe006c5d1827f102a1b1c07f89231a2202941b48081012d014601480f516ca046c092802d152e0d441168091123e15bc06e8aad035e0c24097821318620d642bc879f050a2de43248513037e24ac20b8ba304fe20543638b2f0576096402480e319023114320818300a1038e3cf88130e260602028ccff197e31143ac864105b603cc07a8c9701fe04e4688816f02e604540288022805300a40db892a81bb04bc0d340919242024439981a68173325c19d404f832a2064490820901ba013c038808b008710c40354021988a1d6467f892b059e008416d816f01e61694319810105ee0514407869300321c540214085924a138c48f899100a6006c042848f032a08a449380a5125601c4150809903ce05fc18280c7022d026649281910e4a08f40c64085924a248404281a680870abc640845a804302dc64081c48037010c07a8c8116ca24942718a9706a208b4495805303d22e8c25284a7197e2c74036817b061220540c9801b0042004404c81911a25026607a81e903262e8c5b2892509c62a5c1a8822d163a01b4184881502f6320465f80230022344c0d380f516ca24942718a97174633fc65f8351045a01b40bd8c970612) (ReplayFast.packedGroup 6 0x21c01f4021997e004c492892f174603d45b2800d021e001c556802f061220544918009190207cc00c8b79192e3114141816f19fe05ec04080f31a2624ac056815f013d000e67f8cbf001a043c07a8b65124a24bc5d1892300122cbc0038aad005e05ec1848815002607cc04080f3163a00645bc8279124215bc64b892b04ce084402f8c9f02de000c2d28021101e07dc05180df022900864958cff197e003408780f516ca24944978ba3124600245978007155a00bc0bd8309102a004c0f9808101e616940fb8b1d003209e4490856f192e099c1088c9f00061c1c40781030229007e496801102f215ec39a85e703a205640b7401b924a044c2f385e50059000e4958cff197e003408780f516ca24944978ba3124600245978007155a00bc0bd8309102a004c0f9808101e616940fb801916f209e4490856f188a325c00180ab01be00c40b087430f9e102c26a81fa803309e40028007124201c4492800d124624bc0048991032a014c247813100520a84104805d0069004e13c80130ade003a009c925124215d407c80c2801f24945d180f5000e2ab40248273152d001e492857501f2030a002c925125e00344918009124a006c4968011004230c400f892b124a006c4968191082e34446228ba304f2325c4978cff001a043c49180f516ca32fc2bd87350bce07446408023061205ec40a80ff0c82003c07a8b65174624ac00d892d0322008c0108c310026007c10c8c811a22105c4928cff001a043c1848815197e05ec07f892f0862179c39a811b023a09e40ff8b2f1246206428180e108e61b2454b80050a0624942f3873508e62a5c00d892d188a00846188ba301ea2d94006810f125606440118309102a190400f8c811a22105c67f8cbf02f603fc2bd81d1192e2cbc00c881d010203cc0bc816f0e4232ac656874104361f8c0ef860702ae06a2002caab000a050c5bc808d032a001c01e806b009201ec10584150219003e4908019103a0204079817902de1c8410d86070a262de40ca800e803309e4497800d124603d45b2801906320b4c303851316f2003e045800e8047046c08e8925039600bc54b826b1559008600f892b124a006c4968191002631145d18279192e24bc67f800d021e248c07a8b65197e1ffc395888d00c2008c184817b004220543fd8025124202942188725005608f406084ef10de1d4c3a68757031e01140d185c30816066c079817902de1c8464081f28057249400d801112590096495892500ce0aac39280d4804724ac39587ff00c2223437d8925039600bc54b8aad0abe13d40c58069033a1b6c2d880b4804324ac39587ff00c2223400d892d174624940068b2f01ea2d94392802116f2144c3038327040213540ce84f509de0a240214021802609e4497800d124606540278491057e2104085401f9256249400d892d082e34446228ba304f224bc006810f124603d45b2892702ca1ffc395814900c20c240448073102a007c30387250a260afc0278b78803f31146178641124e130c492892f19fe00344918cbf02ea00da00dc013125e00344918369091a01142bb82e3017a006c03381a5124d006e009800d124624bc1b4848d008a0b8c05080bd0aee10745d1892b003603d45b2800d021e2cbc556802f061220540bd8923124209e42b7892f125602940838927185e02b45bc87ff00c22a5c02185130056022419385670045006e1a7807d00ee04b403d892f001a248c49589270ffe1bec446803b01b60612009c27900e224ac0cc892f05ca033c4968191034e2482008c92b03220034491892f001224ac00d815c801b0044490800d124a15d42834011925e00e4493800d12560044494879304f2029403889250862002400a8013091a0bd2009c013125224bc008800d04f224942f08039124e1e4c4958315061a0bd40b880b304960944188803301a61d9a009c929002224bc0068279124a00240388039124e24ac00982f5019a0c441ad800b01d100560ca8209011602140354013801a24ac16b8105002500460f8892512520044006879302e100465d18929007230c400f820709be03d45968b1d017e03245b2817d155a0b14184881501de0b64493835906ae010449781ff197e0044492892b0096009c2f0889d02b6011a008c92d1a260da449285e1009a05bc1a3801500aa123c640830b08b61b1c06b802102ee094c1918025014e0042010c01f007230c44938cbf188a1c54170801d0041015600684cf197e2a5c4928d13007230c400f80c901ea2d94596817d058a0c2440a80ef05b224b4026816f06b20d5c0208347002a040c2f0856f125e2de43638055026e04ec001814109fe188c04e82b7026624bc4968369007230c400f80c909be03d45b2848d06460edc62286fd00da0abc257405596f200e4618801f09be2a5c2b78b2d125e249c07a8b65197e3204185845b05961f9c221878500aa015c62240319256065c0188d13082e0462026c01f007230c402f8c810615012e00682f51255011e0068713113a24ac47a85cb039209d2020c2db1251007e020801e80870a2c48f4041808215d44924041924a1b3c11386490c8e088c4944039925208a400640258836248402383b903b6077403a8064803f2e8c58e8aad01b2137c07a8b6502d6081c43c4015905e18cc1a08100801f01c405282090085003649286c7001e))) (q (ReplayFast.packedGroup 4 0x249400282291862311413c800d174603d45b2810f018a0c2440a864102f62de42b788130f2633fc597892b197e0254057800f0fea001c54b8759155a010c028804101e632040584017800608a44938279125e0034491848d062201bc0e080cc80172494004823d043a000c1148927125e09e40068923014a0c441a7800b0639004e001879305790046001809912550026001892b013224b2002c925001a248c004892e8007006c54b8019124a0034491892f001231140098ba301ea2d940878b2f000e2ab40178309102a1fec0bd8279124215bc67f8cbf04ce1e5c167804101e6007c67f8cbf002624940068923125e00246228ba301ea2d940878b2f000e2ab40178309102a1fec00c8279124215bc00d8a9704ce0b3c0bd8797008203cc4958003082e009c00887250af61cd42f381d1019602bc04981590d761ac440b881102de0ec40b9846b022a039c3a980b918621ffc0da4003925e0034491841d1a2600640068b2f000e2ab407a8925125e2e8c13c89210ade006c54b8267163a2de45b2810f005e0c2440a8923001205ec6228013192e33fc4958cbf190207cc04080f30006005c00e87410fce02440b785a503ee084464f810300620c0c0b040039902344c0068b2f163a00140038aad106e2484497899100062a5c089802100c6) (q (ReplayFast.packedGroup 2 0x1c04c81c7006603ac00b4005800624941148927125e09e40068923000209c439b892b125a0644188821d047a09f2000c00504f224bc0068923000608a449380a50f2600241b48015001224940018229124e204c3c9892b001604d409780010322004c15880a70aea08bc07580168017002c0088d130006) (ReplayFast.packedGroup 1 0x492892b1252052c4948001000e2482000c925125e001400180010e6e0bc43518229124e09e413882171256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008008000008020000000000000000010049000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008008000008020000000000000000010049000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008008000008020000000000000000010049000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 84, 87, 90, 100, 173, 183, 207, 219, 234, 250] 0x400040008008000008020000000000000000010049000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
