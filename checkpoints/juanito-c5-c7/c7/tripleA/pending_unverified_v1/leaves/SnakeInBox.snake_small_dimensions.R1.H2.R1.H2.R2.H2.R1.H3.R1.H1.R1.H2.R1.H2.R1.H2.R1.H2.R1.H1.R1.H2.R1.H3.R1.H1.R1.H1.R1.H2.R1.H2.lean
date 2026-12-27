import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1b232462849)) (.fork (leaf 0xfe1842f81f) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x5602c)) (.fork (leaf 0x1422644b819) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43a85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xb9d6c2d6)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a29451885) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1f23d474879)) (.fork (leaf 0x1922a444885) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12223c0880f)) (.fork (leaf 0x17a2744a81d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x14621c42883) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc4581300)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1f21e43a869) (leaf 0x104e02262))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023f45e87d)) (.fork (leaf 0x1a626c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdb5af35c)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(prev h 2 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 12 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ba344668cb)) (.fork (leaf 0xda1a432863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13a26c4981b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xbe57523a)) (leaf 0x1161b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3745e89d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x19a27446885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124898)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x620b414825)) (.fork (leaf 0x1121a1) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x121812)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1e23a454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb3d60234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x10f195) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xdfdb824c)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 4 1 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1d63346588b)) (.fork (leaf 0x380400610b816028020) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16210418829) (leaf 0x6604c)) (.fork (leaf 0x1b22644a819) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1fe2043f87b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xbbd702de)) (leaf 0x1e2304588a9)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x19231444885)) (.fork (leaf 0x1ca2a452885) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1962ac4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba35469895)) (.fork (leaf 0x107169) (leaf 0x12c828))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fa3d45a875)) (.fork (leaf 0x114a27) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16a2744c895) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b3364)) (leaf 0x1822f45c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(conC h 9 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde19c31847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x108133) (leaf 0x11221404805)) (.fork (leaf 0x1422744d895) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1021f43c861) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e88c)) (leaf 0x16e2cc51893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xee19c2b837) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x110a1f)) (.fork (leaf 0x1622844888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xd95ab248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1f23646a899)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15222443885) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x1722d454899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10117b) (leaf 0x133836))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11b806)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe1dbc24e)) (leaf 0x1ca31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1d633c668cb)) (.fork (leaf 0xc217c2e851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x60040)) (.fork (leaf 0x1b22844c895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1fa1f43685d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xbad6e238)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1021fc3c877)) (.fork (leaf 0x15a2a452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e45c879)) (.fork (leaf 0x15226444809) (leaf 0x126645488))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x1ae34c49853)) (.fork (leaf 0x1d21e434849) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3205c0a813)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14621441803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc6d8630a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1f21e434859) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023fc7c8f7)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x13225449885) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdc5b1360)) (leaf 0x1822fc5e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 3 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 52 [60, 36, 116] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 6 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea19431825) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1201c02803)) (.fork (leaf 0x17626c4981b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x114a27)) (.fork (leaf 0x1021fc3e841) (leaf 0x114621440))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc057923a)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1d639471863)) (.fork (leaf 0xf21dc2b837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x15229c43827) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f23646b899)) (.fork (leaf 0xda1942682d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1021fc2083f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e23c43883) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xcdd94242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3b4758e3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb55632c4)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16e2644b887) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 4 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 1 4 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x10d1cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7c078)) (.fork (leaf 0x1b226444819) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3c4778eb)) (.fork (leaf 0xfe1dc3783f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xbd5732e4)) (leaf 0x1e230458891)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1151dd)) (.fork (leaf 0x10a175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1722d44c895)) (.fork (leaf 0x1ca2b452885) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x19a23445885) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1b235c698c7)) (.fork (leaf 0xda1ac3184b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc21741081d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3105209411821441004) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23c4748c9)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xb2d5e2ba)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1822f450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e2344678cd)) (.fork (leaf 0xce18c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd212414809)) (.fork (leaf 0x17a2844e895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x20220430841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc357f2fc)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1a2334648c5)) (.fork (leaf 0x15229c52889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12581a)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x1de1fc37867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc748d9)) (.fork (leaf 0x19224444885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd159b244)) (leaf 0x1f23045c8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x10a17b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb8569236)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023e478881)) (.fork (leaf 0x1b22644b895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe3dc024e)) (leaf 0x1b2344648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1be1842f81f) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x820c416829) (leaf 0x5b036)) (.fork (leaf 0x13225c44819) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1fa2043e85d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11c808)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2a452885) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023e4748d9)) (.fork (leaf 0x15226448889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xd219424829) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15e23c1780f)) (.fork (leaf 0x17a2744681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14622c42883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc5d84306)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1f22043c869) (leaf 0x105603404))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023f4788ed)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdbdb035e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 6 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1a23346288d)) (.fork (leaf 0xea1b432863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1762744d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x10d1df)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x19a2b446885) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd7da8248)) (leaf 0x3783005e8ba1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1151a1) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23dc5b877)) (.fork (leaf 0x12e23c44887) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xccd92242)) (leaf 0x1f23045c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb45612c0)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2644b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe05b924c)) (leaf 0x1ca32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 3 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 1 2 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x19a32c4584b)) (.fork (leaf 0x380400610bc17028020) (leaf 0x129822))) (.fork (.fork (leaf 0x104131) (leaf 0x73)) (.fork (leaf 0x14226444819) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbc5712e0)) (leaf 0x1e22c454891)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3744e85d)) (.fork (leaf 0x105175) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1722a44c889)) (.fork (leaf 0x1ca2a452825) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a23445885) (leaf 0x128649490))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1b435863) (leaf 0xf35df258))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x14226410819)) (.fork (leaf 0x1822844e821) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x10f1f5)) (.fork (leaf 0x18a25442883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc958b240)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18a15424845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2644a885) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12689c)) (leaf 0x1822f4588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 82 [84, 114, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1be3446788f)) (.fork (leaf 0xee19c31847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xb21240c809)) (.fork (leaf 0x17a2844e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1021f430841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc257d23c)) (leaf 0x16e2cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021e43b875) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1a625c4a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf216424819) (leaf 0xd9dac248)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f236464859)) (.fork (leaf 0x10716d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c62cc558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13224444885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd0599244)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x104a07) (leaf 0x10be10266))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xb7567236)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1422644b895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe2dbe24e)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 9 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 2 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842e859) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xc3)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbb56f2dc)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1f43a835) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x13225444885)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15623c45883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd45a1246)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1b235469895)) (.fork (leaf 0x1d21a424829) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1a624c29813)) (.fork (leaf 0x17e2844f88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d45a875)) (.fork (leaf 0x110a1f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x106605408))) (.fork (.fork (leaf 0xca13424845) (leaf 0x119882)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x13a25449885) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xdcdb2362)) (leaf 0x1822fc50841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1a433863) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x3205404805)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1021fc3c841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc157b2f4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x16e29c51887) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x10ea1b)) (.fork (leaf 0x13e2444780f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc216424819) (leaf 0xd8daa248)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc216428849)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x112a23)) (.fork (leaf 0x18e29c47887) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xced96242)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae12423807) (leaf 0xb65652c8)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16e2644b817) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12781e)) (leaf 0x1ca33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 1 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1131cb)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13e2744d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11d80a)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1e43b867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23645c899)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15a24446885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd65a5246)) (leaf 0x1fa3045e89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3182b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10218420821)) (.fork (leaf 0x10e1a1) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc214424811) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1f23c474869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11a804)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13a25442815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 10 7 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102181) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d802fe)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1f22043c875) (leaf 0x131832))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1fa3ec6e8bd)) (.fork (leaf 0x1a626c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdadae24a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1111d9)) (.fork (leaf 0x108a0f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23643c859)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23dc6c879)) (.fork (leaf 0x19226444885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd1d9c336)) (leaf 0x1f22e454899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1fa1f43d875) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xb8d6a2d2)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4e01c)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x128820)) (leaf 0x1b2344648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 126 [125, 110, 94] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(prev h 2 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1b234464849)) (.fork (leaf 0x1be1fc3085f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820c417829) (leaf 0x5a034)) (.fork (leaf 0x1b22644b889) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1fa2043e875) (leaf 0x10de14266))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xba56d2d8)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ea1f43c875) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23d45c879)) (.fork (leaf 0x15222442809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd2d9e244)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234464851)) (.fork (leaf 0xf21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x12622c42883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc4d82302)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1de39c718a7)) (.fork (leaf 0x1f21e43a859) (leaf 0x105603262))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x2023e4788e9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdbdb024a)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 9 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1a432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760d419813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x13a26c4581b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbed7623a)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0xf21dc33857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2a453887) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13a2344280d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xd75a7248)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1b43582d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15229c14827)) (.fork (leaf 0x1141a1) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11e22443883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x109151) (leaf 0x121892)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x107145) (leaf 0xb4561234)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x117195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb836e)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 11 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d63346584b)) (.fork (leaf 0x380400610bc16028020) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x78070)) (.fork (leaf 0x1b22844c889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbc571238)) (leaf 0x1822c454831)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746685d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19a31446885)) (.fork (leaf 0x15229442825) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x128649276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2342)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ea35469895)) (.fork (leaf 0x10a169) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x13225c0c817)) (.fork (leaf 0x1822844f899) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x12a23442883) (leaf 0x11d633270))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xb155b2b4)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x1822f45c841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 3 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c31827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10a133) (leaf 0x11e21c07807)) (.fork (leaf 0x1422744d88d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1021f43c841) (leaf 0x11662526c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc1d7c23c)) (leaf 0x16e2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d2394718c5)) (.fork (leaf 0x106a0b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1a22844888f) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xd95ab354)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f236464899)) (.fork (leaf 0x10616d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc21742884d)) (.fork (leaf 0x1c629c51883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x15226444887) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x10317b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11b886)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140850))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe25bd24e)) (leaf 0x38c3986b0ce18e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 11 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 14 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x19e3346584b)) (.fork (leaf 0x1021842f85d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x43)) (.fork (leaf 0x1422644a819) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbb56f238)) (leaf 0x1e2304588ad)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16a2a452885) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1922a444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd3da0246)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1b634c49853)) (.fork (leaf 0x1d21e434829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3a06c0a813)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3e47a875)) (.fork (leaf 0x10ea1b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x119802)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb224a)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 3 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 10 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10a20c02803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1161ef)) (.fork (leaf 0x1021fc3c861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ca38c51863)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ce2a453827) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x15a2744680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd85a9350)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x19231c24847)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x14e25c47887) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xce595242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5d642c6)) (leaf 0x1161ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10915d) (leaf 0xe0dba372)) (leaf 0x1aa33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 11 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 1 5 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1121cb)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7f07e)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23bc7586f)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xbdd742e6)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10c175) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1722dc4c897)) (.fork (leaf 0x15a29442825) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x19a2b44688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd5da4346)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3105209411021441004) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x108609264))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xb355f2bc)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xdedb636a)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(prev h 3 7 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 13 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x11e22c0780b)) (.fork (leaf 0x17a2844e88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3004004087e0f81e038040) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc3d8023c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021e43a859) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1d22a4538a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12589a)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1101d9)) (.fork (leaf 0x1de1fc3784f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1021e430859)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc74879)) (.fork (leaf 0x15226444885) (leaf 0x124641274))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd1d9c244)) (leaf 0x1f23045c899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1fa2043e87b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd214424845) (leaf 0xb85692d0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x42004)) (.fork (leaf 0x13225c4a819) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe45c124e)) (leaf 0x1b232463849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 108, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10aa13) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x620b414811) (leaf 0x5d03a)) (.fork (leaf 0x1b22644b819) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11c888)) (leaf 0x1e2304588af)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1021f43c875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1922a44c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x123816)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1131d1)) (.fork (leaf 0xf21a424829) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ba2744681d) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x14624c42883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc6585308)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f22043c859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc788ef)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdc5b124a)) (leaf 0x1822fc5e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 6 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1ba3446688d)) (.fork (leaf 0xea19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x1021fc3e861) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbfd7823a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x116a2b)) (.fork (leaf 0x1ee1e43b867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1e23a4588a9)) (.fork (leaf 0x16e2a453827) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a2344280d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215424819) (leaf 0xd7da834e)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1b43282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1c629c528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14e23c44887) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcd593242)) (leaf 0x1722dc54899)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1101e9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb4d622c2)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe05b9370)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 11 3 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 1 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10b131) (leaf 0xf3)) (.fork (leaf 0x1b22844c819) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbcd722e2)) (leaf 0x1e22c454831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x108175) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1d232454889)) (.fork (leaf 0x16a2b452825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x15a23445885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd55a3344)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf61b435863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844c891) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1181f5)) (.fork (leaf 0x3105209411822042804) (leaf 0x11de34466))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x132834))) (.fork (.fork (leaf 0xca12422805) (leaf 0xb255d2b8)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1aa2644a885) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xde5b524c)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 5 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 13 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1de33c6588f)) (.fork (leaf 0xee19c31827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1021e430841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1762cc51893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f21e43b875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1111a7) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1a626c4a893) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xd9dac356)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1f23644c859)) (.fork (leaf 0x1de1fc3786b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023e47b879)) (.fork (leaf 0x15224444885) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244)) (leaf 0x1822e454899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x10817b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb7d68236)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023e4788c1)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe35bf24e)) (leaf 0x1a2324638c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1b63346584b)) (.fork (leaf 0x1021842e851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820c414811) (leaf 0x64048)) (.fork (leaf 0x1722644a819) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd70238)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x15229444885)) (.fork (leaf 0x16a2a452825) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x19626c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd45a1340)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ba354698c5)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1322540c815)) (.fork (leaf 0x1be2844f88f) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3d46a875)) (.fork (leaf 0x112a23) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc8589310)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xb0559232)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x13a2644a885) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x1822f45c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 10 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [126, 106, 58] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 0 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105133) (leaf 0x9211404805)) (.fork (leaf 0x11419b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1021fc30841) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11e80c)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1d638c51863)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x16e29c51827) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x10f1fb)) (.fork (leaf 0x13e23c4580f) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xd8daa352)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1b235464899)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf21a42c849)) (.fork (leaf 0x1c62ac538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13222443885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xcf597242)) (leaf 0x1f23045c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xb6d662ca)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e25c49817) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12789e)) (leaf 0x19a31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 11 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 1 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1151cb)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13a26c4988b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x11d88a)) (leaf 0x1131b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1e43b857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1822f45089d)) (.fork (leaf 0x15229c51827) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15a27446885) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c628c31823)) (.fork (leaf 0x1101a1) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xcbd90240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11a884)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 7 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1e234466891)) (.fork (leaf 0xd219c24829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x12621c42883) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc458123c)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d434859) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1e23b4688cd)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3ec5e87d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1181d9)) (.fork (leaf 0xfa1e43a865) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1021fc3085f)) (.fork (leaf 0x15229451885) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13222442809) (leaf 0x124e42482))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd259d244)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b2d4)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x54028)) (.fork (leaf 0x1b22844c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1288a0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 5 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 126 [125, 94, 62] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 2 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40dc5f7506da0da419c8358be917d62f4c5ea906916f62e6c7678bcb20df2ee452b8bba9d9f3b3c5d8506997aa2f4c5b88a5116e541ae833906b1701419e8338ed516d5419e833903516b5419e8319067169541b682f906ca0c7417c8318b38a0bf417c82e8b24a0bf417c832905b161e2c445828b0715ee2b8c56e8a3115bd41b6836906320ce41ac76a903517a23b3c5d88bcf17762ee459c8b4b16b62dac5c08b9b16f62df45b88b7316d22d645a48b37165e2cc4085863713f93b3e835905f20ba418c83390351daa3e24767906116fe2c3c5cc8b2517662ce45ca8b4b16f62d6c5b5506ba0d63b545b6506ba0d640d45ae506ba0ce41ac5a65067a0c6419c59e5063a0c641745935063a0be418c58a505fa0ca417c57c506595e240c45795061a0c22e82836d06d1daa40d4835906720ba418c5da8bb717423e245cc8ecf16fe2db45ae8b4d167a2c9c5899061960a28dc5834ecf97422dc45278b729f132e845c38a53171141b6836906720d63b5481a905d20be2e745cf8b8717123e245938b3d169a2d745b68b7f17022dc45b58b5b16962ce45928ecf15f22c3c06b8b049d9f2bc47678af29f13418c82f8b13162a2c1c57c8f8915e541b68368ed5206a41ac833905d20c6417c82d8b83170a2dc45b68b5d169a2cec59e8b2f164e2c4c58a8b0515f6005c56e8ae2a0cf41748338b28a0bb2c748198b1ea0db3b548368b6e9dab2d8481e8b62a0db40d48368b5ea06b2d4481a8b52a0db41ac8368b4ea0d741ac8338b3f16822cbc5948b1d1daa2c7a836d06d20d62d0a836d06d20ba2cb2836d06d20c22c6a836d06d20ca2c0a836d06d20d22bba836cec51d862b6a835d05d20ce2caa82ed06120ba2c62830d06520c22c02832d06920ca2bb2834cec31d822b62833d05d20c62c5a82ed06120ba2bfa830d06520c22baa832cec11d7e2b5a831d05d20be2bf282ed06120ba2ba2830cebf1d7a2b5282fd05d20b62b9a82ecebd1d762b4a82dcebb1d722b4282cce8f142a3a32826d04d1ae9415e8268d72a0ab41346b85053a09a35ba828d04d1ad9413e6b5904d941635a2825c009150a002a824c0091506002a823c0091502002a822c00514f2001a821c00514ee001a820c00514ea001a81fc00914be002a81ec005149a001a81dc001148e000a81cc001148a000a81bc0011486000a81ac0011482000a819c0011476000a818c0011466000a817ca17141a289a816ca1514162892815ca0d142e288a814ca0b142a2882813c8f90015409647b800aa04723d4005502191e6002a80fc8f100154076477800aa03723b4005501991d6002a80bc8e900154056462800aa027230c00550119182002a807c8bf0015403645e800aa01722ec0055009916e002a803c8b500154016459800aa00722c40055001801622bc0044fff801622b40044ffd801622ac0044ffb801622a40044ff99116001a7fbc889000d3fd644380069fe722140034ff19106001a7f7c881000d3fb643180069fd721840034fe990be001a7f3c85d000d3f9642d80069fc721640034fe190ae001a7efc853000d3f7642880069fb7213c0034fd9909a001a7ebc007109600127eac007109200127e9c83700053f4641a80029f9f1c040014fcd8dfe000a7e5c6fd00053f2633c800a9f8f19dc0054fc58cea002a7e1c67300153f06338800a9f7f19bc0054fbd8cda002a7ddc66b00153ee6334800a9f6f199c0054fb58c9e000a7d9c64d00053ec62e280069f5f170c0034fad8b82001a7d5c5bf000d3ea62de80069f4f16ec0034fa58b72001a7d1c5b7000d3e862da80069f3f16cc0014f9d8b62000a7cdc0030b5e00027ccc0030b5a00027cbc59100053e562c780029f2716340014f918ada000a7c7c56b00053e362b480029f17159c0014f898aca000a7c3c56300053e1622f80089f0711740044f8188b600227bfc45900113df622b80089ef711540044f79887200227bbc43700113dd621a80089ee710cc0044f71886200227b7c42f00113db621680089ed710a40044f69884e00227b3c42500113d9621180089ec710840044f618012107c0054f5f879200127aec3c700093d6e1e280049eb30f0c0024f57878200127aac3bf00093d4e1de80049ea30eec0024f4f872200127a6c38f00093d2e1c680049e930e2c0024f47871200127a2c38700093d0e1c280049e830e0c0024f3f8702001279ec37d00093cee1bd80049e730de40024f3786ee001279ac37500093cce1b980049e630dc40024f2f800a0dbc0034f2d800a0db40034f2b800a0dac0034f29800a0da40034f27800a0d9c0034f25800a0d940034f2386960002790c34900013c7e1a380009e3b0d140004f1b8686000278cc34100013c5e19f80009e2b07ec0004f1383f20002788c1f700013c3e0fa80009e1b07cc0004f0b83e20002784c14b00113c1e0a480089e0b051c0044f03828a0022780c12b00013bfe09480009dfb049c0004efb824a000277cc12300013bde09080009deb024c0024ef381220012778c08f00093bbe04680049ddb022c0024eeb81120012774c08700093b9e04280049dcb020c0004ee381020002770c07f00013b7e03e80009dbb000403d80029db701540004ed980a6000276bc05100013b5602780009da701340004ed180960002767c02b00013b3601480009d97009c0004ec9804a) (ReplayFast.packedGroup 6 0xe941cc9028a16b281c502872f2169465635381871409464e0e0846503d1464650081ef04e242c28c7ca03231b0864858518b9c4e4114714518993fe15ec8c3c67f0d914616244918392a2280a8c0c79b0f1a28040e08a06a22b1b7c88a517f941204fc15e517d94023dec7c181ec9f0b28047be8f8503d945ee10c8246a2f31e5c3c682410432281a8bbc44b11c227fa8bac993143145ce49c89372022405c817517193f6029c0b1801ea2df082438989fea2db251c4478854a2d7278450d51678d9e40ba8acd07d0baa174408a806913f545364c88ac91319450e030805714393b9e773915b1e7210428aed047120e45727faca1b13ba3fd44f1513f851a0a1c147913f228645348ac9166a2d33dcc816511b8f421e5c88d5167827e1e5c15e51658b4220a28b1c86d10ca40aa8acd14305624564102879f1401456650d8a0512ba279c4a49157132a266453e89ff0d1a457c35f861922b1458601b858313f5457e38b8a12a2bb1fb445c515b882610447a48f51205145664ff868d208e1e843cf89fd1402083450986bf120a22e449b87ff141e01141af80e101be104c2088ee701463d241e79028a2af2344509515593fe111c8a7c0410361453689f828f050e0a348a1914d229e04fc3cb82bca2a724e4509515182660af27f6cfed2055446e4fe813b0579453e8a182b1229e08143cf8a00a29f286c4f38949140a25744ff9109229e446c817899920921a9453e87590ea61c9c509891d0e2e24e44ee89e3118e24fc3608ff50ff2242c3018a0f14220d7c022841101c2037c1e58ee72101453e50d899b13c62464509514da286286c4f38949140a25744c98995229a453c8a889ff11b6284a8a8c2050f3e28028a7ca1b13ce28144ae89e3229e27fc8a8911aa29f28144ae914f22a2446a8a7cabd141e01048a751519232284a8a7cabd141e11348058a0512ba06cc8a7902f1232284a8a7ca050e4a1abc3ac514d940a25744a489e7132a266c88d813f13fe4534102879f140145363cb82bca2374424467902ea287286c4f38949140a257415991430a6e264c4ca8abd141e284c46e88c911b627fc88d899b205e1c943ac86af008206ca88dc9ff143628144f18919205e1c943ac80412235452e88491498d4a40ba8a3c0a113f9450e8a18a04a28b17bc3ab51439436279c4a4895d0a6e26544688a12a283233c46b902ea27f1dbc3af8a09050e281289ec6d10db240ba89dc55f13f544e64b2895f140a12bc50d51378ef21dbc4ff8a0302a644d6050823ca2670f7c1ed89fd0b522842898c033225f029c06f512d8d0e19ec817512b8d821afc7db8687205d44a61ee8414a24f28040f691258376070481651239402042c13581eea2430104507511fa0fa02843a2511d80e6284288dc9ff0d5e06cc0da8a610f3e280288cc8fd134a273288bc5231435445637181bd205e444e824902ca2230e8c1cb9028a21f284c48e88c9127d44361208a02a217148450d5109940a1a743928758a20f112c26651059432264c5618990a2070c2c5075101929a123450150ff9d6e3b1a842d0851be143f68428deea1f742146f650f9a10a37aa841d083195543de8418ca8a1eb420c65350f3a1063292878d083194543be8418ca0a0db41b461b5071a0e23082876d071183d43ae8388c1ca1d341c460d50e7a0e23062834d06917f143968348bf6a1c741a45fa50e1a0d22fca86fd06917e141ae8358be6a1bb41ac5f25067a0ce2f2286dd067178d418e8318b92a1b3418c5c8507fa0fe2dda86bd07f16e93b5676a8b66a1ab3b545b25035a06a2d5a869d03516a9417e82f8b46a0f341e459a50d1a0f22cca82ed05d1645433e82e8b20a0cb419457b50cda0ca2bd282dd05b15c9432e82d8ae2a1933ae456750c7942e26aa862ca1712a5430e5068816a18328343f950bf942a13ba85eca1509d942ee50a84eaa173285427450b794160b8285aca15045942ce5058010a163091450150af93f6007c5148020a15b008c4fd50ab8e461cac854c2611409429e1438260a14b25244ca50a3837227fa850ca151432252c249509f907624844a0509d94321dac4ae898ea1370b0c504509988223cfc20a5097818e02841cf80e2a12b1b14849c69f0d5640ba848ca0f059e0d54181508f9292252c120508d921a243c5008153211708140f35089818600bc07350879406028412050859bce40ec6f45083993a40e464f4ecf997a089465f506ba0ce2f348358ecea10303240658a05205217cc83dd0412055419e831906720f541ae833906b1735418e83f906316f1419e831906716f941fe5b88b7320fb02944fe85dd015627ea83dcb97175a2ebc7c48b90a0c7418c76a8b68a0c7418c81a8b58a0c7417c8318b48a0bf41e482f8b36a0f32cbc5989073a0e627f42d185ab13f601c4500507380da01d44fd85a7140141b6838906d184541c660a903f182d41b6836906b20ce30445fe907720e22ec45cc8b9b170e2dec06a8b70a0e341a4836905f20c640d48338ed5182241dc6098bf920ea2f945e59071166e2d248398b5916d22df283bcbff17fa29545d0507597fe2ff45e98a5b17a941ce82f9063206a3b545ff8bfd17962f345dc8bbb175a2e5c8388b3716922d645b48b7916e22dcc083863113f941c65dd8bb917fe2ff45978b31021218cc4fe506da0d241b45fd506997da)) (q (ReplayFast.packedGroup 6 0x14f429d52b9940e280c10c89fd2572252c84352bb93c6286a95cca07140608644fe8a01027a408480d92ad252249fc4c692b1050a042c95989ff11b6284a95bc3ab08214ac650389fd027a408480d925f25620ffc1d68418a56b3a444a58e92a2db1fac8b652b193fa280450192ad2522016c031829f053a287495880b307424222959ca030432490a958c9fd1406498c050811a9dd7280c0a99268a2f7280493f901b204240948bd9237141e497c9568eeb0f2e280a957cd770fde35e2953cd8f1b220ba417a8a1c9dd73bac5039295254e0fcc5328415140a149c298920114314ab692f92a4a55728448398069105e4aa63f089faa2f72804503901b204240948bd879714053c9e0ff8a1ca46f48dc509517b93fa02cc245917b1e4e4a3493d4f279e523c9c8cb8410a2f7149c2988a13127e286c4f18a1911b625744ff8a0502a645ea953c9fd140e498c94a84df04f94a961fd839508314a8e10c90b0a52b27f49319294a4ef27f41d09287252b40a404d811a9f9b3f345039021204a4a54504814324ee0b0a950c3df07c22abc4e64eeb93fa281c931811b04fe0a1426f8eeb20514a7e1ca8412a537105420883a124d9497e946927aa52b3f3454f87d50f9227f409e92950f36280294ad295204a408493a901b24fe497c3cb929b24f54a069409278a53b3d0c908529b93fa280c94d8a0709c64a3494c84150822426493683a12522283c0398a11107a284a94cd29b07b24a648cb8412a537281c11180ef05094a6650383f724da498c1118284a4bf49fc94a9025204249d44fe8a07203609fc92f8a1324f648dc9468a0f250e104c20883d924d94a56810901b24f64a543cd8a00a52b408480d902524fe4a543cb8a02a52b4a34503927514ce27f494a83cf07b24a642098399252f281c931929720514a6650383f724da498c94bc22304f94a5650389fd082a10441f79293023603bc8cb5293813602cc936529193fa47dc08c80b324c54a361af8a13246e283a7e6d01b204240947e68a09153e1f543e489fd24ea04f4293852b14fe284c93d893f14321e6c3cb923711b628045018a0f13fe0d7c0a9928d07c20eb420c528d93fa27344a5928ca51f17942f5902aa51b280c050823d14053f3650381430fb214d493b85370a5e286450d928524ea2acc7d98fcd0f821f0c2a5865d251a196c7ce8f9f24f54a3650987d90c7a1e8c4e68a0112de24fc8b782c6a51701ac944c0af23ed4a1e1ca83a124c54a164f28a1aa50708840a6823ea2df08348b78a08a50328445498830a4ff1b8c0e18a06a4fb286c4ef8ab313c949ee49d8a12a4f320b45085277851a0a3c93ac9df143549ce8fb9271815e27ea929ca9f0fb5495e92b9252a4df1eac3d98a0704322812936c3ef07ee40a2935ca050eb22a6c3a852698486280a933d10109824532919d233018e0382932ca03012e4432931c0ef01e640a2930c83d1196250a92fca0704fe3bcc141525d82fe05cc8165233a42a037c5249232a4b7280c10c8242a4b320244088a1ea4af0a843d68a06a4ab0a6c1538a0924a71ed4502525180e60452927ca090a5e0a5415f524d943227ac4ad8996a49728644f88996a493219c437902aa48f282409d82bca48b03ec8d29028a487054c85850b7941e27ec3f38f3b216e4284171847d092d49060bc817d143948fe4fd856115221562913d22712d6281291eca050456098291dca1323d224e449d88c9120240ba91cc335142148de49f8abb127548d60c6902ca46702a481452319342139450d522f9432236c89c8994a45b0b5c16e8a0f1422237c8d9522b866e2842914c9951431489e89c84ab1431489608e89fc9de3210c1ab8a0e9dd327ec7748ef1006e42b2911cf391eaa3ba48145221940a4844395822b140d487e50c887523f148764c68a18a437237c46d8a0f0736286290cc3f70826484c90bc841142148560708a2d01c5484e1ad8412a423097c502520f94322564852520d91c2236c905c4cd143148261408a06a40f242c509508b94020554845520593fe058c0b389fb240715ec35f5201943627b44ae87b313c544062419101143147fe5088355059e0cd28feca11066e29cc19d51fb9402079c0f78f051f0240b28fcca1911b226328fbc11513f947d60518095205147ce83e860d22c2037a8f8c295050e0a5c50d8a07133e278a852ca190ee642928f7c90d142547b61818a0ea3d714cc15e51e9923a246481751e784ba28128a4c69d229147963848a12a3c714a48f0c28d0585477e48f891b205d47760ab868f13fd476e46c8a12a3b306cc4ff514b940a452c3ac51d790ea0ee4507519991b646644ff51d5943227ac84e51cda39a385a8e5d1cb1cc9474e8e68e18a3a3473470d51cfa396399a8e6ce13208638528e5ce612092398a8b3c6d522cd462e8c58e2aa393462c71651c7a31638ba8e2ce3b080638f28e1d16f0e22428a8e0ca1913e626348dfc949129646f611e8a02a3773e8c81551b993fe081485151a3a27225748d18a1aa36f411c21551b58a4e286a8d9ca13107a242c8d8c711126d46be1318a04a31b1dac3ba8a05231a280a8d6ca03090208f28d5c309141d468e82191a2a35312cc11751a7836a27fa8d2c62501fe281a8d1c3f7072546861838a0ea33f0e9c1ce9028a33b284c4888937107a466e1d68a0ea333236c46e81b4a32f) (ReplayFast.packedGroup 6 0x321c3c38d191d6a43fc7248e7b1d0636fc7528e711ff6396c96e8a0519e6342c15e82c7249e14d429b82930522286c756927525763aa450c8e9d14263a249138eb11f6a3fac95a8e971d56196c753865d0cc63a842a585511d36229438f8e950e3641645538e8b1cd625047428841107239fc6f98a1f1cee40c42b88e6f160e473c5858e5f20ba41e482f90351daa4b7c83f815302ce078c7c783e1104e208c8fb907d0aad3e3e86d906b20d23034838906d17c2439460490ed186a313c6188c4d18d2320464c90831976334c6768d071a2e34b469e8d4d1aca41346c58c5118c631f464a90f71972333c6748d031a2a34ac69d8d4b1ac2415c6c38da51b72373c6f190851bfe418c71989cd128e25cc4b88e0b0d86387c7c786a91f222e2461c8d91171a311c6cf8bab18be36d45e18c791b962f746488ddf21c643d487e8c07196e37ec8758ccb1c0e30bc6728e11188633fc8e88c5b1a26389463a8d27238e323c69c8e3921e6352465a8d5d198e41546708d8319f6366c6888db11a46371c69b8ddb1a8e43ec6ac8df920a638146c08e0f1b2e474c6d68e231b8647246eb8e3721f2391c6fb8e511c06395c7068e4d239a390c710918b1c694b7e50081ef00b6018c50e83ff1146411444689cd237e043c059809b254a40a296ec7d51412050c500916f057a4b6e29b852f14324b369668a1aa5b328040b1806903dd4a1e5c385ed17114b466128167184d4b2e28b8a1aa4ff28048b7879513fa49fc0f780732556284441e8a12a4ff27f43ea8a09028628048b7927f07ba01cc05091f6a4ff28040a989ff1412284493f85371432284c471883d128149fe504814305793f367e686ed140245bc93f87d90286281c8109025259614dc50c92cf058d4ac661c86a718754b2e500916f0fb2050c15e52ab80e64aaa7e6d01b20423f348bdca1322ee4ae27ffca11105a2ae441552c9879e0f648144f9f87f64a7a7e6d27f0fb2050c5038fcd203640848128a1324f648dc95c928d141e3e7c96492cf258a1e7c5004f9f941e281c7e68fd11f3e49fc3ec81431f6a406c81090251ffe3fec501917b140244f436686db0de21bbc50f90312592236c4ff92cb259e0b0c16385350a5e080c1078a1b0f4627f432d865d0cc2198c2a5854f0aa21f0c43e8847108a4ac44ec87c125a2086411292870ed6028496bc3ad25ab010406f528793fa236c4ff90311406283c9439105139a3f841d783e1111e208c9529291083221e41ff84050c12184c8a192d38aae27ea943c9fd1406283c4a580a1047a06840ac89fb250e47b406f87ef0bd21d547c6856f0ab94a1e4fe9287081a046a968ca07050a03ac0789287143a0ffc20c83e1021a423c4e652b193fa14bc50d8535140e4b3c50192bb2562489c4ae89cd140a0f8410c8261254a4a441428197021642c2967c28d050e0a3c50d8a05259b257495d52cb8a6e25ec1d584130586100c14792baa593286429b83ab099a104c1618403051e4b1e50d9227257545ee93f8a0f0fb2050c5038fcd1f6a406c8109027204a1bcc8bd863d0c764b141468287051e286c95d8a05258e25741d58a18a58b0b0c1638537040a4b1295fc8db13fd4b1696289fea58f4b1c95f89cd0a6a0f5c20852bfa082280c7fd849125624afc20988e70806153495d895512de4312963d2c7139a4ac420884131ea2100c1fd902914364aec81e889d113e489c4b7902b1432253c26a52c7940614d4208841307b60f3420183fb142220ac8148a1b207a088c44e889f20561fac4fd8163013a42c2962c8db14314afe7ff8ffb2562104c2018a1b257625bc913920d11c94ac629b852f143225bc95d517b8cb61e9432f89b10f4d49fe5038fcd2042406c8128a09153e1f543e489fd027a1e6c500927f22f64a841ef83dd07c20f645018a11256201a40578163023a07bc07580f124c6284c93d9237257221045079287257d4af61828a2f22054afe5099177253227fc46d8a191406058c4e6918504794a6694c8a0ea2ef23748bb8a18a53300e40ff8207060a0b941768a1ca17f417483c52b1940e27f41ec901b07be40941f089cd07ba280493f813d2042409c4fd92b1217e4a6450d9227257e28648c292bd14264ae48bb84cea58743ec6cd8ddb1b62371a95eca1113fa0e5c1d59263141e04743f092bca583088c11f52bf9406252c4ae8a050432421a94cc9fd07ba0f84940928d140604f42019299143225bc95c52bda0e620aa85fd027203627f41ee83e113f64a04810928d07be40944e68a03140249fc09e92bb08064a6450c90bf25714a661ec83cf140e14ac2099299072e299c94b50bf940628044a590bf02a627fc46d8a12a17f08f450152b18142280a95cc93f14254a264fe8069251145ee50487d5203640848bd9237141d45ee5038a091f9a2a7c3ea87c913fa04f43cb8a0320364084812925f22f6281495c920108060eb420c52b9a55a497c50c83ab083210445098a7f07e624fc8bb8a1b252a278c2439227099d45ee810901b14121f543e88a9f13fa04f43cd8a071f9a1f248bd879714064ab492f92b914320eac20c83f3252a02cc2439178a573408480d925f13fa04f481292b9075610642088a1314fe24fc50d897b13c54ae65018a07043227f4500813d2042406c92f927f204a412c95c83af0832104453f83f325620a0c85f84f10026))) (q (q (ReplayFast.packedGroup 6 0xd7c1aa9337126d4d46509931913e24d449ac934f268227f427d84fd151613fc1d7813b08224d841aa9336a6c304ec164924724ae104420b835f1eb2145c50d91b113fe054c11e9269013602cc81483fb1e8a3d244f091a3140a09240db8a39237146c646d91b0a57f284c8b78205257e24da9a8c4fb26324d049a889fca6bf27fc46d935d8e221afa9adc9ff22de284c46d86bea6a304cc3cb878f26a2426a9acd34113fa4c6427d8a030f2e1e3c503913f02660b0a9abc8db26ab25749145353926e284a9a7c9cb269d479680a9228a69f4d049a783b9140247943cf8a02a6a344fc50351e593fa04cc50084fb09fa13fc96a80a113fe47dc83591e520e61bec555879f0f36281c886826905854d3e500934113fa4c6427d84fd151613fc43b813b1426105c4f88f59269e1e7c3cd87930586281c28b826926763ca488683fb016640a2939c9fd20e61694939534f8f3e280a9a0c9c926814c8e501907d0b9e4c8411e534ba3d249fa995c9ff0d164caa9a0d31909f613f43d0879d0f461e545008a07268227fc9a58a050ed21e5450384d914364c6427e84fb14261e843ce87a314024d044ff934b140a257446d89cb075e27c427f9229027e4c8a9a6c5850ae6287a9a5c287027e0b0a9a4d229268f257450d5345a02640ba853d0a714094d0e0f58a00a683280c1028153058a09a4934533f850e0b1299ecf4520514cee143828f143628144ae89e0a6733efc81753379216284299ac13f08214cce1af8941154e497a998c69522b94cbe099932d8142037a995c9ff0ece480a994c09b20514c664e09318a64b1a448ae5319939628641db84fd09f6132c5098449263227fc27f932514021c2449b9217256e04ec3d189fca64b13f427d8a19076e4c644ff84cb089210ec2209324a3ff284403791fea64f1a3433e91e8a64b13ec27f9325264604ec4fe532589fa1e843ca8a03140e1374816931f84424c7a991ca1308220d7c49b87170fae47aa990c16313f54c7e0a79268a63b156c4fd531b852e1efc50253199432111c2655317940a40bc8a487310eb143763878a12a0d71a2434191bca1970c341898a1ca0b7174c947507791b645dc4ff8205036141ee4fe80c701764b2408d80f70c5241ec81450698af6160c2c08a0f014204d41d680dea0bb08641128a050ed2257483cd1490eb141d69368a1aa0c341845d4506da0da41c6838907520c641fc76a903520be41e482e906516162c148348c0d17fa436406c8b86a0eb41d48339069181a41dc5d45075a0d2303c8728c0d20ea2f82830d0611f1243645d55061a0c24194585905d20f2417c81a8ed520fe3e245c65065a0ca416c8648acd1596432c56e8a2b15bd41a6834906b21b62eec5dc90dd17a6295c5ea531594264c545008caf0e1e32b298accad22de32ba989d313140e4c545048d41051e34fa989d313143635043dc8d3ea62b350492b8d3ea627350492a8d3ea62338248208e0aa61f4c3c4fe8e3307c238c2987ce33112a38c2986ce59208e396a985ce6b142645dc73453099ce2412c73953059d463a9498293079352281a982cea524623a8a975ce9125d628648c28e92a5d73a444a58e92a5cf3a5c74c92e7244f489c50d52e7a5ce4bac50c530384320902980d02924da0fcc94252ff8b9240aa79ac9fd023204545258f34a5fb284c46c89409e6b104420a90991e6a3d6c81452fb830605ec50e52f99aee1f8c6bc5295817e030c50e4f299e5e3cb47949294a5ef058c0f452f58eae2812979c58113f54bc61608a08a5df411481552ed8e5208ac50252eb9d2e128474c52e99d5e3ac2973ce9722723a62927c49d249d4b961418a06a5c73bcc81452d581424b52970ca090a6e0af296fc17502e22872927c4a7257540961788a1c9f9b3f343c790249f1f05dc0c2902ca42f0d6c90b528da2de4a3493d52c5a4f62a9c4a052dd88ce40b2812cfcd0efe1b8c36a901b2042409482592dd0f2a4b143c68a089fd7280c11e90b10916087481452b78a624ada95ac1d9047647da962c9fd027a1f645018a01142649ec91b92b922f64a3450792c5256a3fac93f89ff040a054c15e81ed036e4b6c502824924ba3d9c7754feb943214dc1d584cb082246141f089cca56b48dc507927b251a14d41ef9247082208141d589ff143249fe50988db25714b767e687951f9a1b5450187d51412050c50089fd25ba0f7403980a123ed4b767e686d50faa28240a18a0122de0af45018fcd0daa28048b786e325ba07b40a989ff13fa07ac031805b02ce284496c89fb255e374c56e90cb20ca2f548259025204e408480d86e10dba1dfc3c2927f1b521f54504814317fa32b46a88f9d25a234c466c8783197e2eec6a08c6b190e1e1c68c8eb521fe392473d8e831b7e3a947388ffb1cb614d429b852f25b63aa450c8e9d14363ab493a92bb14263a245028cf3256a489c7588fb51fd62a9c74b8eab0cb639ac4a08d0b058e3a9c32e884110720a4c1488ea10a9637cc50f8e9b114a40c42b88e95143a2c1c82c83ff16163a2c451905d1d0a223483c8e7f20be39dc81a8e6f1daa473c83f8f8f1cbd4b765088fcd0daa1b8c5018a0122de27f496c89fb255e374c56e90cb20ca2f548259025204e408480d86e10dba1dfc3c2927f1b52283c3ea8a0902862ff46568d511f3a4b446988cd90f0632fc5dd8d4118d6) (ReplayFast.packedGroup 6 0x34829dacd0927694eae68393b4a76f34149db53999a064eda9dccd012771473667f93b8a79733f49e553cd99f64f2a8e9d1d327994f2667b93cca1a7434c9e451d399f2434e8698cdaa3a3337c869d0d31981462e8698cc4a107326484151c99936420a87bcc9721ed471e64a90f6a1eb324c87a50f1992243d2879cc8f21e54c3e98790f0a62b322c87850d3a1a64c52987cc8d21a7434c63753a598e6434e8698c54a7473164869d0d31879472e62090d3a1a630a28e7d0d3185943b660590eca1d3302487650eb980e43aa985d30b21d1439e60190e8a1a7434c873530ba1a63012872cbe321c94e7e5f090e4a1c72f7c87150e197ba438a984d30921c1437e5ec90e0a1a7434c86f530997b6434e8698bbca0c3434c5e05063a0c6418286cd0d920c1434e8698ba2a73b2e9c869d0d3171542fe8698b8ea0cb419485f53d3a7a642fa87fceb321fd4bae75a90fea19b2b2c8665059959a4332973d2e720b24baa9d0d3a127394c369869308a7434e849cf530da61a4c2a9d0d3a1239d4c3698691caa743395c9d0530d9caa4c329d3d3a727454ea69d493a4a6234c4498753a7a74e471a9d4d3a923914c46988918aa74f4e9c71253a9a752388a988d3111c414e9e9d391d0a7534ea48e95311a62247329d3ce07274d4ea670293a8a623380c988504f9aa6413a9d7d3af27314ec69d893aaa7674ecc9d653c5a78a4f029e3d3c726254efe9df8d1d27854f2667a93c8a107420c9cd50f7a1ee4eea87ad0f5277943ce87993cea1e343c49e85315a62a322487750e79802439a86fcbd721bd417e82f907ea1a7434c86b505fa0be3b52869d0d321a9417e82f9034a1a7434c5a290d11612433a866d0cd21922b82983d231260d49de1ca9276a6fb09449be51878082461a9c1c69927054dce9b98a12a6834d04509522da45a284a8b9d17314254fae9f58a00a66323549985391a72227fa939c5a924e54c8e2e89322a8f34c0c501533b851a4cea9c3c90d270d46c68d88a12a6c7161c9b15283a506280aa3bc8d914254b6e29c92daa40b054c9025267a2ee499a8b6d04122d9490e9218a02a3d747ac5045193a326280284fd09f1425441e8838a18a8eb41f42ef5473a2ee113aa38d07300ed3e1e7c389fea8df090450150b79ed242da929d2531411478e8f18a08a8db40ec1a6546ba0961182a34c285140d519e13f8a06a07340e438154658df62802a31c941142551863ed8a08a06f40dc328545f8f12281aa2ec1e91401516e1828a0ea8b3132c50c545793ba286aa2ac9db1435514e01089faa8a306dc4ff544f836227faa26c7531409512e4c78a18a893265c50c54478ea22812a22c75b1409510e3ac8a04a8831d545025033a066164aa1fc82b142150f682588faa87740f42e35081817a4202a1cd049118d50de81b812ca86b09f450354338a3e286aa18c525143550be4188a10a85b411c45c542b8ab227eaa14c23f1405509e0f68a00a84b07bc500542383ce2802a10c2c71411507e1628a08a83b1b1c4ff541b899e2862a0cc4d3143145368a68a18a82f0af4504541585862822a09c6c113fd504636489fea81f1afc4ff540d8d8627faa05c64b13f950262b089faa80f15744fd5405823227f2a01c6c513fd500608d89fca7ff0ce450853fda0820dfa9fdc33d14214fe608b89fca7ef007c4fd53f5927a284a9f9c807141d4fc64028a0ea673408499c5115838a44529f7c21f0e5e28129f6c9ff0d9246242c180dea7d7058c0f3535b840a4d6a9f4c8d124514f9e05e809701c54f964148a10a7c7029c01a80de9f0f3e1c7c686c4a7c302ec0639028a7bf410442a53dd850e0a54503899f14354f6e1438795140d4f664908923143d4ce68099338a7af27fc3ae9227a2921b1a89cd139244d4f5681c81fca0cb419458653d3a0ca2c2a98ad31519614f4698a8cb2a79f4c5465a53cd9a16343a9e5cd0b1a214f266858d0ca78f34c469a53c59a6234da9e1cd311a654c4e9898d44a7834c4c6a353bfa626350a988d3111c194c3e9878e34a61b4c3472e530ba61639b2984d3091ce94ef698a8cb6a7774c5465c53b99a16344a9dbcd0b1a294ed66858d16a76734c469c53b19a6234ea9d7cd311a794eb69898d48a7574c4c6a553a9a622383a9d3d3111c214e969878e36a7474c3c71c53a1a61a397a9cfd30b1cdd4e769848e76a7374c5465d5399a6263532982d3051d4d41c68388c32a5d74bac74a52e7a5ce3a6a9cbd071186941b68368c4ea72b284c4fb927ea7271b6c369902ea72310f40bf81b6a71f05340ad902ca71b3d3c7a080e2a273128489c8a18a30f00d4022918713f54e2e23b847920594e26500890f121644740f453879402243c485911d03cd4e16500806923f54e0e3f2890911714e062a28541143d4dfe020804310094df650380c704ae4dee9318280a2034404240898ca6f327f41e980f302354dde501823d235a44044c6537590864cd29b9c93726de1c5c4ff5371942624343858936a6df284c102934114014db650180b322194dae34589faa6d3286c7f08fe513c14d9e2688a18a6cb280c84380a10496038a8bbd17714254d8e2c0858b13f64d8604f80dea6b33b6450e535193fe1b047db86bea69f132c50c5341921a437449b531989f613fc98c934113fa4d3c9a8916f040a284c4ff89f111b6284c1d7813b0822)) (q (ReplayFast.packedGroup 6 0x54ee6df8dbd2a76202c50f554b9d06477c74053d59876060461c4f71a04a3dc49ea502585ce4092a97ca01037e54baaa4cdf5242e37ca91ad21726a546568ca9234aa8f005c00d91ecaa8b27fc3bd94830cfe1a448f4554393fe06347b78f7928261624a2d55418b3654fe89e9464aa7b2eec07a8bb8aa7736fc40a8dbcaa7336441798d8e9eef48447bb91aeaa6f401c8f450b98d021a648f4534b8d0e19ec9a54fbb9f763edca215507aa0e4ae27f6cfa91fd9525ea4b90b8aa6b485c1aa935311b2283aa99c8d923a954c67e0944caa5f016ca2e4f2791b645dc0a99241233251440188f26aa5b4bec508552b93f64c745499408a67b1064a2d8f59267954a64ae92f4aa4f4524a095525a51e258c97a5523a16251447839168a9bb331c98a939b19c24f249e58d83209e4f1c6d090511b6a360486b8d9d20a636c46d694dcaa43283c2be951f8fc24fc2a8ed40104ea51baa8dc411082a3d648885519843649a297fc5d725fd545e252920aaa2b23fc81755139c7653c471e550fa0e601cc034950eaa23054ca11550fa5a61f84508530fa05e47a4987550b943221cc8fc530f92b24aeaa78c89f29e1462e7a791aea90727fc2bd935eaa13111421f902ca85750ac3f79508a0c33a0c4928e80a0cb472c83290e121d630bc83090e718b64eb4879947d21d230c46238c6120e243946268c63273e31f48e39483231631e48788cd1199a4c3c6748ce519c24c4c9db93b927964ef49d893c1278e521ca85550d91a24572a85d3bb273641446c38d831b02367c6cd8d971b6a36c46d690d729bb37346e494dca0733f0c2a28fc70a824e049ec9038aa1348fca04804323d9541e55f9152aa0b45dc9a95503a56e283aa80d02922220fec20b54ffa94213daa7ec41714da1052a7dd217082153e641e8a10a9ef333c8788ce929c3332c9cc8ce5276247349dd93c129c153d64f791e924f5524677e80e92921525ea4b82aaa5f7283c4398a0f0fc223642be94d0a5bf4b7c97d902ca9e70b4c81454f1913a40aaa70d39b1b0e360ca7054efa57625e4a3154ed87fe101450e54eb847242a2a74cdbf101e36f2a73cda11b3a522ca6f54e59192256491454e3919225644cc54e19b42366ca6fcdb51b62372c6e394dda0fe43bc6fd8df9291e434472690d4a23b44744fe54d7a9ae27faa6dd1e91435447690b883d223a3cd2a6cd0730df25172a6bd25d28a153568f492baa9a700e44fd54d1907a4fc2a67d16f13fe470c51c9450a99b41cc9f254cb813202c481454c989524d9a82fd26d2923444420b530994324e341cf941aa61736ac6e253a39b5637028e8cd7d1b25434e8698d98a0a735f46cc53bfa77e414a827d3bf209d4f2e66e93caa79333749e45315a62a330a987d30f1991474e62b8c70a75b315c63b53c3985630fa8e7d1cf1889439e6158c44a1bf437c87353cfa79e434e86993c3275a474c8e8918ba3164c3e98793a5a74a4e8c8e5d1cb239f473c830d06126154e0e4699382a0c34184984533fa67e2822832d06529214f4e9e9905ea1b34f4c86c5063a7a6418aa63d3d329214f3e9e993cea1a74f4c86953c3a7a64f0a9d6d3d32759474e9e991d2a3a34f4c8e8518ba7a6462a987d3d3261d4e969e993a4a7474f4c9d151cba7a6472a8e7d3d3239d4c2e9e9930aa6134f4c98450bfa7a642fa9ced3d3273941869e99060a9274f4ca4954c58f8a255aa61c7c510fd53064538898a97f229c40f54bd914e1fd2a5dc8a70cc952e6494881ca96f25b443e54b592da1adaa59c9b1135d52c64d885e0a95f0abc24d54ad880e0faaa55c40706c552a62038104a94f101c06954a5880e0122a51c47d08a1528623e81caa93f11f400a549d88fa01e2a4dc47d08e952662598494a92f13d4279549589ea05ba833c9ad1031418e8319066a923418c5e15493a0c6524a86cd0d9292142fe85f8bbea73b4e745df505fa0be2efaa49d0bf1789524682f8bc4a0c3417c8305305a60a3aaa973ce8725cd433e74292e6a7434e8473f50d5a1aa39fa9d3d3a7219d3b5676a90cea91f4e9c722548d9daa3912842cdd12109435e6e890d6a917373c86b54899b4a36e2a43cda31b7152166d28dbaa09b41346c653afa09a362a9ded3bd1b154ed69da93aea6274ed498953aba7564c4aa41ccd519d952066698ceca8ff334c67750839902420a9cfcc832105472664191c8a0db41b463450e5a0da319a86dd0db21c9419e833939ea8fb436c9cf50bfa17e2e9282fd05f17494e7682f939ca8f73ab475850cd95ba4332864cadf2199416656e9058a06b2b7c82c530da61a39f29d4d3a92069433e9d48e46a1a34ea47205311a62238fa81ad3111c85417e82f8b8ca0c7417c83150bfa0be42fa982cea126094b9e74592e6a743394c9d050d59ca24e829d3ce01274d3b566ff93a6a10b379484250d79bc6421287ecde121f941fe6ef90fca1f7377487d50ef9bb643ea87ccdd921f14f466eb90f8a79f4f3c6ca50d3a1a635fa9e7d0d31af541366b3904ca77b359482650579ac6415a9ddcd6120ad41566af9054a737357482a50539ab6414a828cd5920a54f0e9e19050a09f355482850d3a1a6413a9e1d0d31aad4ebe69793aea62734b49d753b19a564ec29d9cd2927654f0669393b2a78b34949e253c79a464f129d6d3ad278d4efe68f93c6a1a7434c9df53ada1a6) (q (ReplayFast.packedGroup 6 0x48ac91c95ad9db63c5c50e55b39412284c100820b22de28644ff8769140a1dcc5018aa9140e5614aba821924124b94ac98ed9039a07440e781c113f642c405695b311222844ada813f141e42dca0a8581245648e429790cb242e56b450d55b3943227fc3b98a030ed22814503821925ca073485880ad0142025c83e959313f607040e781d124123b64aba95851412284c100820b22de2aa409f94150a5e286cad9940b0b422844ada8a0f216e160491592392196485cad6d1af257e454c48291e90cfe56b2adaca11140a0d54ad892391eee3da481655b3940a286407c862101fe189c922919727c248448d78f7701c244e47a5902d1d9651247b48f65143a458c8818353141d56c650880c3017e432c50e834f27fd560e50d9369249956be5028a0926fa282409f9420ab4b2864abc89ff0ee6280c5008a092b4a56bc4fe81330142560aad7ca0913fe1da450295af050e1e5450355af93fe252c3b48a050ee6280c3ca9574ab5b1a7ca0155ab8b02500a865c0c3017e432c9f055a594322804abc956113f627fc3b48a050ee6280cad294212b5627f405093f123ed56ae5049421050e1e5450355a98aee15c49ec55a5827e2822ad1ce8327163a02a77cf77205955e65008a19141255e410294ef140604fca10913f0f1e281aa77ca01141255e410294ef2842568cad28a13050e281c0a987950f1e27f405090b10496569e071959f243e283aad2d57929de568c5048a01040a5084a0b8a691436054c50c8a0512ba45d49148abd141e010483b8a12ab47282450082052842054c50c91bf014227f4ad182870f2a281aad1ca0114120814a109417142628040a98a19237e02844fe9561140a29a450d931b2ace25745008153237e41f44a5894924d225141028795136a281c96d826520ba08948f4942528863eec83995a19f861abca0480432145451639a9144a9df04fc504537d850e1e5450350aba27e0994921559794360a3450355958f2a27f2abcca092af25654acb8a032b3a4884143878f140d48864fe8a19140625244ff8a012842284c46d922f214a48748eb922123ee037c03481d9039e45844fd938929b5488650180a3223e1d2491090ab0f1e4df2acec7a11405565eaca8a092af227fc5008a192b2e56744fe9289014227eca0091f71da201cc0318a11111e2b0444690691426236ca6d93dd050e0a5c14a8291140e286c9f8921d23ae4da43c780df01c640ac83d8ec9049642c40b39331281a53bc8f493390e6e517aa77ca1329de49d442094ed08314fc603993f11421536e4ff8a1311b62824a10941522de4d6c297927f26a21a44a6d559d9542565aaccc3ad254a10641f99028ab2f5654504957913fe280450c9597143656644fe9289014227ec8fb807314225674a1093dd27e227344858a12ab3f038c51a80e4a7e302844a58949211e4d9412591d701ca458451a8a0f11c61f849f8883d1425567650c916f240e0764509927f237e236c914959b939e2732accca092b320a1c3ca8a06ab33286c4ff8a192842284c46d9599245e48a44ae916f13fe1e843ca8a072aea086490492e521524844ac981c1039a07440e780c713f642c4abd907d014202b48ca93e1248a3da47ae940b0b4247f2accca19129625243ca9574ab2f56545049579052a14bca0a5575940e0864aba925aab2b04fc5045593814e058c8585591a3ba19fcaae90b0ab1f0a1c503558d8c4e1884815557993fe286450295792b1a286c4ae922911b6284a978c02f14395636abc8a0513fe280450c8a091426236c90e922923ae258409f852f2b1a280c3d0878f2b12281c14692f1257e485c208558d941214bc09f9417282a082c787828d0532281c3ca89fd0142037c071940123ee3b247688a1d07fa105aac5c78f140d56264fe88fd12162414508902f00e61c948fb911fa23e027c9b5557b93fe50745479412aadb27f4ab690372af5561e4fd8035059e01bc8b85585940e08840dd92e4a3bf23f44829148aaf328144ff8a192af2477c50d895d2896236c50951dfaaf2282450c89491406270c4a28a0513fe280450988db289644e44ae813f0a5e505ca0a916f051a557c95c8a070d3a477c3ca943113fa4a4cac1d1bf2acb07648fb556d8c3a55b2abcca1914022824ab089fb136a271c4a389c3128a28144ff91d712fe25c4abc8a1b027e5594509958122de50843df92cd22d64da4ab391e9123a24d48a4867f262e503481585811fe62274507928106aa1062ac0ca13128a27fcaaf92b92aff1a748f4557da6365082abdd57b143d55864a48a03014e5582abdc9fd0b9a1654a055579943225fc8eb8a09140a28042979564aaef433c9825575839a4b92ab9c0a124a1556e6e3955aaae335dc1688d78aadf31b40e18c6aaadb187c50f556b859e01bc9fb556991b6284aab3ca130a5e286c4cd891925b55596504894513fe45fc99a916f2abe284c8a488fd242e4dcaab1d373282d55860b191be9f433e9c7d0555f9292280c4ff941d2826477454791bf2abb029c4fd4fa19f424bd2aadd0ef1c9a37e4868523da2de2802855d0ab247a281aaacc9fd24c650028acd1590ba227f2aabc7ab24de281c15090a8aaab0b348db55538dc61b7c81751dda3ba059c50153fd85964ff295ed2bd141d54dea0793512a6d5546636939318d5553e5828043160d553665e92ed197d) (ReplayFast.packedGroup 6 0x4b329f8ca0313fa02848fb940114024a244fd8bd51432236c5fe93f1266156964cd902eaaf3280450495792b4a08145098f91027e50827c8cf970f42282409f8a011406054c7cb8a09040a3a7450c92eb1d52505c5348a1b28f6418498d93051f22281455887692b765654a11908d284a3a248678aa11cf63e046438a0114064b448388c5321ca2ffcaa78bd320c643a46188c4d18c64e7c6788a092636054c66c8205143235443ca8a071a363b3cab790ab04d609940dd948118fa41f404b80a7015a2ee49348f952756471c4fd94c712963d9c5078da7216e333c87089cd205a428446c8d7719d243ac4cd899d2092125caa4959928924ef49cc8c2f2936475c8b193b1189211c470e8e492776317c6c38c79291243c46658ce5239a4f049cd8d831b4236d47d785a11baa435c7d48d8120a24f1c9e68ce1198e43cc63a8c5b188630ec7c78c389f5336746d88dcd20fe37eca4790d51c9a43446fc90ef1b8e37246df8dbd1b5a0c546cb90291b220be46c74fafa8163ebc7d68fa9247e511c7db8f8f205e428c8048043227556567cb8aa1140628247cb8a01040a505c5348a1b14323e445028ab1263656ecaca80a720fa41cc3b4815328161e545038f23129625144a389b524d24b3c8b5822523d23fb4a238fb72b413fb67fb8fec9e47280c5048f9714020814a0b8a69143628647c88a0515624c6cadd9595012e02b43b4907320fa1e54503959920c23a7475492eb28f64c1474490cf2a92346c6788cd91d9e321c62992d120e22ffcaa78bd320c643a46188c4d18c655bc63e91c7199e33a49cc93b121ca4e7ca4093ab1aa24eec826940b014e27ec0a98ba11e4628fc73c942704d609940e081bb177249a47ca94c7141e369c85b90e111b235dc87594491b0e30bc8eb8f8b2ada52246248e1d1c9237544e68c5f133a31e48b190f11f5a3ea46659059171233948e591cf239a31749d691d3278243cca6e55999c7638f41f983fb205155b650d931b120a26e4967916b23d23fdc8b18faf1f5a3ea491f8fb7288d3e2e46c940b13f6242c4e6899d107a1f8484f92fd22c6248c4e88faf1f5a3ea489d94471f1615e4ab64f9580825424a274f239422242c7918a0914020814a0b8a691436284448589cd133a354468d8cf119b2280c5038ecf190e2864502876918a64b44838954f20c643a46188c4d18c655bc63e91c7199e33a49cc93b127764abc6c38e7b1ba6418474e8ea925d651ec9828e89219e4c6cab3954921ca4e7ca4093ab209a2ac40a98f971742283c6d48041075a522483b90a31c3a0384a248ecd1c923e5490b84192b323d2471e924520522ee47ab9067a98e36f4870948b21d630bc6248c5f18f243c46658ce5239a4f049cd8d831b4236d46e5907f1bf6523c86a8e4d21a237e48778dc71b6236746c09051278e4f346708cc721e631d462d8fcb9886439c61d90df0e8e2e249e94f95940228241028a0302a6283c020944f21463dbc5038445224e286483b8a1112160a2450293e524f24d4ca3187eb0fda3f4c7ca8fcb23d240fc3579509031e3dfc0ca90c3295e206c83394b9214252dc38e862f24d221e438d82671faa3e6431655bd8d5e40baacacaa11402054c50c91bf20e6081496b8a0f11b251248eb913113f6565450390ab284e28fc4878f23142156ee5008a0302a602849c390b12b76047ca1291911df63bcc8d455bba0e601cc0348a1113f62244ad794f7941e3c8e41e95b38fc24f927c8c2870f2a281a7cbca011412081450c89fd0266505ca108a6914364c6c9bf8a0515621da43af8a0302a602849449387280247dc8df90b113f63bec779807304ce2844503899f0e5e4b348b589cd1242246448e89231fde223cad78a0f11b256e441e87e1289240ac95591d70c52038c06f945f0bde010c7cb944727e63efc99c8f91208e46a4a1386e70dd61ba4a5f94b521861ad47bf8f8ea3533c4c78482a9216a46a415655af875a4b529bfc9fd02660a1c503878f13fa280c0a980a1251247dc85889fb00e6092c508959f01c6039450791d711b220f43f0937eab4b55e45ff8c8714023a7450c92eb1aa2282475489ff18a21dcc5548769140633645028cf325a241c487295a52b5e27f45ea813301424a248fb89fb00e6018c02d8a111ba64abcad9916f040207640e781df240e4d4c5098e89216231ac73c8e49242e20f410f8219210655248348a0f1b5232fc68c8b07075a567ca4090631c3a10448448419017e09449d590e90a5e287478f94ed1e464a9c61c93bd186251ec6de8e3d1d02312c6239487260a522c8678c6318be31f463c91c729ed56ce5018a01141227f40999289014247dca008bd517fe4cc450954d1a2c22c1a998ce9d1d524bac50481332842505c534947b260a0a1c68c8a0714360a44149829727ba28040398a1113f6280c0508a191aa2242cac190611cf62734446888f205641a43148e891776433c998959f01c6283c8eb87e129a14cc650189fb20d22c1c500807314224abc6e9805b00c641cc05092d119b2321c06180c904ae092c5c48c392162059c0e9933118d656cc3f0950f1f4a501aad9ca1d2a92392450d89fb1742283c6d483ad254e0d4c70e841929da38f493a906523d2151c82c55af943255e44ff8769140a28249be8a012af228644ff87692b4a56bc3ca95b2ab732864432924cab6f))))) (q (q (q (ReplayFast.packedGroup 6 0x28446ea8a3f232611a4a128265215609ac0dd9269012e02840568bb91f2a40b485b8bd32b3251f4a638fcb1b4e35dc87490e118b64ef461890eb18ea313461790f318c631246638c7d18be33848e38c79279a333c87893c719d2332c828939919ca36049d891cd27764f046c3939b2912360c6d08db521ae3ea2a4eca092af20504a6d8a01040a50845098a19282e29a450d937f140a257450191212892475c91487691f2e44c498d958102a653847698cd91d9e4b448388c5321ca321cab79083290233c4ac48fb5133e346c9d5899d05163a7475492eb28f64c148308e89219e559c4fd954f17fa35445d088910b424abc9de863f0c6a2f4c5dd9063298e43a48708c3121d631346178c63189231f462f91c718f2333c8788ce919964e6467293b1239a4eec9e08d872736360c6d094851f96316c63a90f3198e33849e693c720a236046ce8db7293a50940e081bb1f2a283c84f883d0fc2518c9a993e51066248c7ce871b06461c84a5d94bf0cb23e6c861549daa92280c50c91d7226227ec0a98a3f03ae374c86b94f71ba639ec7248a031432475c8988e1d00824b5ca38944f012e02b46d484452b3236c4a4e8dcd044241fc7ca8dfb291e3dfc86a8dbd2ab53f2ea6390e121d630bc7e55471900620049f2549da4d250d48508ed1092e1264a4e94a928e2040c1ae8f5b08313b4e1449589051627ec5008a0302a6081450c942728463b4c13290ab038206ec9348097015a3e5450790b71fda284403393fa9fdb41cc448883d0fc24f941938067083228741fa83ed205156261458a011406054c102890f12164234a138a111da63c4c0338265038206ec9348f95216e4fee50e835108323c7c9fd54e1805a038476690a2a0ef2874a768351083144860a988d9224241da9bfc28726fe1e5450355818f2a281aa6dca092af205045008a1913fe284c46d94db12921dcc852921d23ae5604a708a0512c2562495f8fed29f55626ac489fea9c32824500958122de28644ff8a1311b6536c3b98949243a475c852957902825384a0a9573257214bc50d89cf264e3ed49ad89fd24424584996557394122804abc8a1313fe286446d94db0ee6252490e90a529c256048b791d7245e050490388fd120a2844ab9959d225e1d3c849901529d640bc06f916126a155ce50089fd2ae64882ac0d4db141255e40a09581284156263d09588ab032864504913f0f1e281aa70ca19227e1e3c50354db93fe286450988db141255e40a08a0114064fc4a6d9421282a45bca708a050ed2557c8ef8fed2b0214bc50d4fed943248a4ac8c95d2b21557e50c955f225e475c90e54e19412280450195790282284c9f894db28422864a70894b0f2a55d2ad5c9ff0ed24524abd55918a5e286aad8cdbf062a36f2a70ca01141255e40a08a1327e2536ca0a852f29c156d64ff88db0ed2477cabd523f8b9a176c81554e1941255e40a08a031402284c9f894db284227fc50c88db1436538410c959313f648fc4cf95852aea4b9490481cd03a2073c0e08ed92162025c05695b5120a1a4495f915d285a28443f88ef1247156d650d899b14060864ac989fb0402082c8b789ff1432236cada913912ba25644e79211214e40bca8395b121265644ad58a0eab6b0804105916f13fe286446d814124525124ada876923ae242c95f921708323d6c7f6523f94022824a7095790282284c9f894db284208041058fb5240e243c47e8905247e1e548654feda0524f848fecf472421432e5088a030432286c8b789ff1432236cac2957525ca48240e681cf03823b6485880ad2b6a44e44ae89d72422454c8658ef127fd56d65088a032b2627ec50d89ff1432236c91487692b6a283c85b8581247247f490b90cb22a646bc8f490932b22500a7dac63d139948fe5098a0114125384abc814127e2536ca108a030432564c50d8201041645bc50c863d0c761e5431c89cd2b0a55d49729209240e243c0e681cf03823b6450890b1015a48fc89c895d2422432cad890b7245548fe501959313f6286c4ff8a1911b648a495d876923d25644ada8a0f0b0248fc7e19402a9c32824abc814114264fc43ca8a06a9b72824a6d828d0f2a281a897c9ff2af6504c4fd9161225d536e50489ff1432236c50d931b29b628143b4895d2452512c4a289472ac227eca708fb51f5726744cd9149288651347d58fe720553ed650d8a0512ba27fc3b4931b11b64cec96793691f6a246448e91e922924c5c7dd9443289a50348158fc91f8a3fb4ad48ff32067165481954e18f2a281aa6dca09050e1e5450353f198a2280450192d120e243945048cd913fe2ff46438e9d14324bac6a88ea913fa2f5494480a113f650048fb8ed100e6018c5088dd312164abc73d93f12842426c10081d9039e4afc74490b118d6392490b883d210655242978a0f1b52286ca3d83ad2b3e41849828e1d01be106477c8ec9219e45849538a1d29da2c1ca6d8f1f1c7a418c3b48dbd21d228146798c31043e08641288c4d197e346461c8c632902311c63e93ab18be471c9de8c79199e521c8788ce9291653829f8c9fd1402280c05091f700e628444858a1914124fc495f82b3242e20f48cd9334a7e3280c4fe80a1280228244ff8a1911b63144500941714d2286c98d93f1140a1da44ae9229289625148df908f23ae059c13380df140e45844cf940d2afe) (ReplayFast.packedGroup 6 0x31d461790f3198e33849e693c720a23604a738c491b06317c9cd8c79278243c48e68ccb19c952b69b49269286a42847aa8499295a0fa2855ca1923ae28040a98205051644fc50293692156490c8de9427284a088c79b8f67065e044c8508499294e52b41f48f2b027e4b5ca7080e3141e03442f79162a18728645048a1b0f2a281c89f8cd91d9e4df4502895d1a3633c4aa78d511742430c487890d121642346298e791402321c5088dd5147a0c94190832b25a208140a9956f22422f4c6f98dbd1aee41c4a13924b2452418c87290ab04d606ec0e091d721063ce404b8bb91f2a3874a4094c71b4e4eac87093bd21da3924618813f2b3231345fe8c6321d63f2c63e8c2f18b6471c6248c75199e317c8798ce918f2331c9cc90f119c24ec466593cd277633949e38d87239a4144a4493c11b02522c9cd8d8329bd4c5ea4a8a092af24da450c89fd0266028498b91bf02a6056450089fb14262434ad783dd141e28443f0883d0b4a4f9298bc9fd014228240999495143655e49b48a192b5e0f745078a1114262364485883d26a627349b7899f282e281c206913f226227ec3f093e520e61bd49128a0102a64642a6fcda11b3a537a9b4c895112627f47d5c3dd142152565048a1b263627fcabc8a19292a4f6c502895d0ed256744a289471426236ca258fab13fe236c4a3894527b628143b48a1b12ba1e54503931b259a4cec9b487a3123a47a448c8a01262e3eec34e95612056510ca0689fb1fe6226c7fb8fc51f9240ccad454eb93364b3aaceca1914124f6c50287691436257491488db14254886a4a89ff1386430a9fdc21d24c9430e5048a1b14324df4502895d0ed248a446d8a12a7cf04cc05080e327ce032c96454959412286c98d89ff143227f405094952186251484793fb14264884502895d0ed24b3448c91e922921ccca21522193fe52544fe80a114322824861908f1292252c0999365043a55ce1cc92c8a7f7267c4cd905d140d45168a28a04a18704cc50d931b14320f841e789cd27ba26744cd8a0512ba1da4a4e922923ae235c46780e322924c5c840944ca92b27f4509890b07ba28429f5ca0100d24faa832d09320964652a68d4d116095276a4e8a189f4f3e8c7d3945eaaf355e43d1906514125254abc89fd02665084a0a90c30f3e280aa77d3e129dd430e861852f1435430e4fe8133014247dc83994011426243410290dd1432443c3c98a071e5203cc7cd8a0f11b248dc9a091972262037c4fd8043034242e48df946527064e4c8f492e51f8e0864a038a050ffa430a832d579143241943d193faa9f74914310904320554fee4a48a03141227f409980a1211e50041338793140d3fb62f793818be640aa832d4952af241943d19380a707411c9c150658f3e280a790c8c912c248a29c0c9fd1412284ca5d8a05027e2864ad78a0f11b24e04534941726824dd48eb921f1562492a9c0ca19142627f4504813f2b5e283c46c8da72a92392405091f720e650047688efb17aa2434a5d8a0517fa39ec744954f1d3a4bac6a88ba11d52286ca3d931b20c225743c990c3260a433c9148a071a36475c3b4875f051254f4133826b1c3a44c407180df18a63364921946f216231ac4fd8043007a00b40cc8c85216e05740ad9383143a30e46bb8c27270228446ea907706a238f48b59457083226748f48f2122c6151c6c785ef20b22e24832538193f6427c5028a13107a1f84a319353280e248c8f4870d1f923f0c9c085f1288d430e4fe8a1912ba1e4c9258a0711b23ca40798f9b141d512690e8ab128914dfe8cf80deaab701740328a1c9f37467c96a5495aaf2286450489ff14261c2448688db292a4ae47cd8a050ed21e8caad4f9baaf227fc5098f9b0e121e8c9bf52338d0a5574835537f941227f4099937f284152567cd89ff1432284c46d9579141204fca109415292a28143b4922912ba14bc50d54958f4627fc384813f26ff27f44ff879f0f26280c50380a1043250048fb92e526fe443485880f31dbe3c0c78582130d123dac10b8215295e5254850816d1e6600649194f9b93fe286450988db2af224343848a091f36430c502876925721e8caadc949140625144a589ff13fa04cc05091f7237e41ac83981e5283a4ce4a3250c394120a1c3c98a069f3727fc50c88db141252ec50287692452257450d828d0f26281aa5fc355142152ee1438f9d8f26281a7d4c0cb20513e5e8eb83ad1f2e512aa3eca1913fe1da4914941d12c244b2a4ed17515525122ac4c903122a40baac0c95928913e5e4718a0ea6ff4b940ea90b0a9b74c6c50d55799432282450095790282536c102942126fe44fc3c78a06a6ff2824abc81411402536c1029417284229a450d8a1326362864501815326fe28144ae8f97129625144a39561237e49a44fd8097014202b44fe9581044a0994a139425121e41cc51f8a1111225624ab38ed3a9ee3ed65028041075a428c07095bd288e17bc06592ef8be64bbc81455bd8d6256f2ac4ca192b02281450d956720b956063ca8a069f2f282450c8a0129b655e45098a03224205041029417284229a450d937f140a257467892d120e2054c66c90611d3a3aa4975947b260a553c5fe8c871aa22e84a24922923ae1da47cb8e1d2262314c8728e492a923a2486795811d9e55bca709589210639ec7da9481133e346c9d58ed3293a)) (q (ReplayFast.packedGroup 6 0x44ae5048133292a46a429b9414aaeb0f441f19028a14b268c4cd9596a35328244ff8133014214dca0b915f235242949b489cd2b124f745038a05051a0a3c3b48a1b12ba266caba8a012256455c47191412292283c9f3c3b5230e037a895c9ff0ed2266453e80df225e4584352912aaaeb281450d895d0ed2028409995751426089446d92f5133229f49f350a593fe028429b8133214a53ac95f95752afe430e8fb811f0f2a099c5035575a21a42c4261816701be45849ad557f942601cc0ec8a11237a21042618410a9d704cc4ff80a10a6e42948af8a010f461e4ca5d940123ee281c5029073051a0a3c79480f304ce286c88690b112ba121c26186892052038c06f946501964584a26940f0d3a455c8a0933929d542963b48a052976280495f8a13242e0ec420851a9814227fc5048133155a28047bb8a1100e611b4abc83d107c646a48af8a1311b64294502876923be44bca0e84c323ba46f2852c0a1212e4f8481480e309864fea8d4ca090266505c9a184bd0a5a131c8868a1b26ca038c1328eef26363bfc8d45579955a280405089ff026647dc08f937d0f2a2814503826704d6564c9a189fb22be56d45094f779216284aa4aca09292a3ddc501957925da04fca1052ed840a1e7c5005579941204fc7bb8a032af21e844fe557994323ddc50189ff0ee62524a4a95790f1e4bb4852517393fe23f4482902f0cfa4f5a978c03f25e1429650c89ff0ee62524a10915f1426236c852921d23ae037c8b0936b281e4d44507868d22e63cde41e8faaa5db281c086911f25da48229b5c9ff22c200d49b5940e9eef282409f8f7714125254abc8a19284208145098a010f4627f4ad783dd141e284446c883d26dd3dde504813f1eed51f66df83171b793dde7bb8a1928fa25144ff8a09292a55e4a10941522be284c93f88db1e6e1da4297840d143655fc8974f37a92a508450c941528fa55e45028f3713fa1e544a4894b2aea1e8c5004f3781420f3c1ec840d29df4f840714f77938651f279cc7b7233f2574a21547d941204fca3e537f970e17bc5c4547daaf24da4a3e937f13fa1e8c50087a12b1227344ff8a09292a2864a10941522be080410592bf142649fc498919f0a5e286a8cfd01d2b0a281c4ff8a19139e48a48cf87691e7228147bb8219208e4b9490481c11eaa53ba9bfd57926d251f4ac489cd13fe2824a4a8a190266426ca108a1322be236c93f937f0f3e3cdc4e7852f14353cde0508a071432527491491d70ed2038c5028219018e48248438f3724c54dfe50489ff292a04cca10915f28fa286450988db24fe028484d957926d256244e68a01233e273c2978a1aa33f281c50c9229214a1da4502821925ca52960e690b0a8fb282409f949528fa282429794149e834f349e3555f940a4f8490884ad205151f65568a1b1412280409f947ca9f7189ca7d547daaf25254a3e89fd0f2a281c4ff8a09143250848af820104164c5c5098a0511fa241446d82191eee1dcc917955f212642a27bbc9fd0f2a281c502821924123d5497281c1039a27fc50c8a1311b65614aba90b12b263cdc04b89fb27c240a49088f77235e44e47a08f4b205a424ca4e80e11eca3da48b08ecb2806064433f8193205e47a4a5291532872011c90b87fb220551f690383dd142152565049495051a281ca3e878f140551f65049495051a281c534947d0f262824500820522fd51f6abc949528fa28241468a07052a29a48cf87931401467e50c8a0513fe1da43ca8a092ac227ec4fe81330142505c8df908f0d2607649ad922522c216047aa8ef301be467c507547d94120a345038a6926d25624a3e917f22a30814500890d142551f69b48a09051a281cac48295140a29a43ca8a0913fa51f48a85589956e2732a3ec9ff22be27f4050813314321da49038a1107a228f4912931714022454481914928fa238c4678a0f2b12567c8c38eed26fd4c5e4ff915f14321da450988db23be557aa4aca1914125254501913f0f1e281aa4ad579292a4c5c86187a32b3a029c4fd80971e72286450d8a0926d2270c9ed8a0512ba1e545038947128a25244a5931b140208140a9926904ca0894a13942520e628fc5088a13027e45fcab3905d1da5567650c8949129646f40a987a31401430e504813f292a553cabc931714124da49be8a1b0f2a281c5098e891d3a3aa4975947b260a418486790c32b3a1e8c4e6899d143228144ae8a012242492c855811117a6418c05389fb012e3ce468d8cf1227e3364767956f190e314c968907121ca420ca4093ab23ae38749148153040a39ec6a88ba117fa43a46188c4d18c631f48e38ccf19d24e649d893bb209a5524acc8e4929ee51c46d392d7065e0ca418f83311f96509296bcc87140255bc838906321d230c46268c6318fa471c6678ce927324ec4872908329024eac9dd904d2846509c190832b06663f2e1358dbd1aee37545dc8d87298e3f2ca4492d6a8e328041028041289e46e4222843f23f628fc89354f7a6d228442d092af29ee354468d8a191412281c89f8cd91d9e321c500956f18a64b44838954f17a6418c8748c31189a318c63e91c7199e33a49cc93b12776361c6e990e5210652049d5904d23ae38740a982051cf64da45d0804128e2513c8dc8da9088a10fca4491fb224e075ca56822104ce3e545dc8f7f20cd4b5e8708c5b21d6) (ReplayFast.packedGroup 6 0x284cabf94df0a6e5052a6fc9ff22be0acc147828d257619fca6f9392ab2b281c50482870a6e5052976cb8701922e22883d495141214dca0b52c5a58a284a8d2cba121b246945c355bbab6243b4814802f018a038281dcdbf14e236f28f7c02f23d94c9646a9324a34b2e8486c94c717122ee48d29080a577286c81791e912ce4aeaad4c287140a4b3c49795b4a70352549c095a9140247bc050879f140547be504813329d6283c50091ef207656ec509853707620f7406f937503564dcc46c910728b24e349768fed090e280aaddca0902664b8281dca01207602843cf8a02a07728240998a01076240ea7c8ca0302b246f281dca0929d6283c5088f7701c6037c01e802d006627ec2d2933126d22244a0092e10a6e080c77c903aa66328443f093e5107a284aad4d381141204cca4a820525c145768bb941aa0672464963558b9aee1f9c6bc50cb91a61f94a1650ed9b7e36f418c83111439528e21e902c9ec3280c0a991bca9d70104a755381a702280c7b0879f14013d86a4a83b12702280c5578f61292a4e04a518a090266280c4ff878f140e43b4865958b0a6e5052ac5c9ff013e27ec345878f140e2824509958b214a2814819914b27ae45747d595a8a29723348a550cb940627349b495a9941204cc5098537282a505c99a8287051a4a3490b8a051436246448e93532066452e46a902ea1db1e3c50387a1141204cc4ff80e301be458476490ed229614dca0a500d9876424c61c514b939a1e3c5038a1313fe562c146828f214a281450d875d25ae1a3433e8739264e452c817900d257143b6504813326d247dca00807300c603ac29b8a11282a0a2481d4f61a92a0ec4a4a8a0902663ddc5088a1311fa24149c094a3140627fc7b0809f13f61a2c1ee8537282a4cd41aa8a0f21da562c50250338eba1c9488f52339b220bbc6c74f61941204cc7bb8a1100e6280c1ee87a123ed528e504813313fe457c29b9416a94355d49319404a073410c931512ba0e64da4a5254ad8e12284a9c0d381295a44ac5048133292a40e429b9414a0730ec439f8aaf141240e44ff80a10266037c8b094a122ee038c29b94592416121c12c938d142628143ae92d7214a27349b4878f0f42556450354a18e76503a81cc9ff141204cc8af8537282d43b64ff875d27ae452454b9410a70352541d89380ab170a1cac55381a92a282409994ad270214dca0a5381941204cc05080e301be27fc8b08f7714224e048af82b31426028439f88fd13fe04cc876937d140a1d7496b5381941214dca0b54ad941204cca4a94ad0a6e5052896d1772725430e9e38df920a243bc6c08dc91b2e36b2840c5ef2101433682c8549219952b6050912b13fe2824a4a94ad22be0acc8618489076244b27f6c7930f46281c930d2631f2944b64ff91bd1f8e04cc06f934f26ca45848bb939314093f1e8ee86891401430e50494ad2256525486183b105663c3c4ff915f014204cc07180df1dfe45847708ec920763f1c50854a58c8e47da7e3d369154247dc0398a0129761e4c5028fc7140d40ee9b48891280247dc20b93351da23c6450e50c3a1862824a56912b292a2734ac493dd140a40ec1d88a07056627fc8af80a10266038c06f91611f8e280450994a526a64e4c77891dd237a42c4243822322b552960398a07014245dc9069459271a121ca524fc793fe1e8c7ca8267221a42c4243868924c64e4c7a79177241540ee5048a07051a286c4ce828f051642949ee82b31e1e284c1d88a1113fe457c050813301c6037c8b0903b14023f1c34286870cf644b44fd91e927c649845074fc7940228144ff92d727262a9446f88cd11aa4834507902f22724f8c4fd85a528ca3f1c7e29407288e1fac7f6503b942227fc8af813320763f2c4fd93e3141e237c41e9372a07727fc05080df22c2038c5088a0525ae4e4c552917711be233446a920d28b2283c8179139271a121c9f1926313f640ec91286450c8254ac9698fc90a8e1fac9c09446a07727ec5088a05014241cc0ec805b21624bc4112903b288e17cc2f885ef20561fac9f29407107e40e29c9c9ff28062a94a074f03940e42c4a1a8f03038e444c9c950c3941252b489594951eee2844509890d1402082c1598f0f13fe457c4dc8ff6a94b498c08f83d12aea4a5c11194a49fef0ec44868a0100e6241405089ff0266038c06f8eff22c23b247fb91dd237a42c49c484851dde092c8618f0904ca55d485a8a071e9a3d247a782310f2a445490594a129463e5476c8a1d03923d847c1830f246651ca7fbc9ff026643b43ca937d140e2814146828f23be500ca6fc92d258e4832876c90d140201cc4ff8f9523ee3bb41f18f552aea4f847a78a05241a477ca0154e19e9e482a833d03d27be40aa7cad225147a5002a56ca090266525429b94169f9719fc348902f23d2233495c52d793fe5044a0788d5229151c650481330a6e505aa7bd411154e50327a0cce11e8142ae93194349da747a495c559d80b603c49125233869e51b2895ca090266525489595610a6e5052ab0ca03141244fc3c78a06a257282409994952256450429b9414a283282489f878f140d44ae05089ff141204cca4a912b129626044c1914122be55845009233281e45841d880deaac346fc4c1898113fe55840b389fb281e55fe2c09161141e53ae1da80dea28328240998537282d))) (q (q (ReplayFast.packedGroup 6 0x4d6c89793511f8e40bc8df91e4aaf3284c4858a1122a227fc50c890d1402082c0398201121e0ae43b98535245702ec50880c72aea030c05f80a127023d7c9f08795140e0864078910d143a3cec9158f172471557eaaf95791426243ca0b82c9121a4e1c47e92e114024fac8ee89ff13f61ddc2bd871125ae1e349684f5586aa47be1ee84109d973b2c50e548f8ef6505aabcca1325c255e2987d30f143555e6509890d2af214dc50c55799426243c500890b142201ccaaf89ff270e058c4fd857b1f8e1df446d9483281a477c5029421050e281c3c783dd2af155f63e5957caa9354ac2a3902aa5c32434970538d94324e341cf920aa5c328040a99386a88756f4a215495a3ae037a9f8d229157a45d2910cfc7237956a61f38a10a35356ac5025181829e42c2a6dd25529b54d0e8a4872d2885557e55689cb2abd51c61f39250aabf2804050955f143251c4a0b82c90f1a1e745038a131216243c50880731f2a09ac9a1547194020284509890b120a243c47e938714224fac0a98165029e059c03989fb13fe4d0cabf94710fa61e343ce87d7056e4604a088a071f2a4b5c816909304e2281425290a8aabf557ca0b82c90f1a281c14691a91425557e50080a11426242c487938714224fac0a9807313f64d0c8d48a6928421e343ce87d7140e3e548fb95b501de03cc13883e32abd46a6500938702a627fc46d890f27d627ec0b388fd120a26e44e180a1143646a450395a928421f4c3eb87cb26be55ecada905d2afe424c91790a8a35328049c3815313861e343ca878f284246a491093f0a20f41cc9fb5381a70227f43d19106a947110ca515107a20e2824a4a813f25c13b3e13290b0a5c32804504820525c1441e504813f220d4b46ac78a04a72f19fc8f454d1941204fc883531ba67250728c2d38b222d4d3e16c91eca39f1a443f6942ca42b128c90555178876545aa8cc14f2a31557621d849d24153ebe46b94deab2b56c487680b92051441e8838a0127021e8c4fe4ee79dce0382883c9ff270227f450494951426441c8af95951f5e237c9b9883d108614dc1d88a11266a50541ea93db140a557450d828d0f2a281aaaec7a1142648dc48c89ff11be280caae939323ba3f2c9ba89fb22b648527d7d38113fa1e84504938113fa525429b9415141e0ed47d791cf14360a343ca8a069f5f22447d78a10a39f52545048a1320c23a244ff91cf11b63a7c75492eb0a6e505450783b5241a1474a3d9305219e44e4501934f090a121c8c2931b18a24e045e994d120c62ff4874939725a230c46268c6319b236a4aca910721ca27f46a893db0f2a27345028cf1140e346c3d190a525624694ab7828b1d9e321c8a58c4721c231f49cf91c7207e317c8759481199e31e461793ab19d243c462193991996316c9d88ce518ea4eec8e690f3209a4f04663939b19c236249e69489278e41446c29549251a515c2098f9f07e640a404b822326ea567c0e68eed2869552672491772a9238746d48a0f1cf60804105893113a238f4a478a111baa55c41aa8d81266a539c6de90ed063a47baa47ce49140e283c50193e313f638746d4820104164abc6c0948f06aa4cd420983cb065a3d1c81491ed012e088c9ba802f2b3e07347aa9434a91f36846da8d9d1b6237348428e7b1ba64a04a73907f1b7a37eca4790d51c9a43446fc90ef1b9236b46cb9539254e0c6c8164f559dda40a47ad8f5501fa10741a98a1ca39f52545048a13270227fc5018a0f076a4f8c4fd8537282a5654883915f13fa4dcc95c921712323f2c9ed8a0527264584abf8ee701c1537e3b4895d128a2662aaac4692aa956569c089fd2b2a1e84501556d9b2229ac6c74f779aee0b7c6bc5595a70227f43d09495141227fcaca8f771422441c9c089fd2ada14dc1d894152aba537c50d828d239e281a9bac09721623bbc07151cf8f2a27f2a6fca1313fe237c8ef915f28064774487890d0f2a281ca6f89fb00de473cac954df851a4c6c50989ff11be477c8af940311fa241433f94df205e47a44d989b7133a259c8a9943928ae4dd490987f70ff23fa41ea83cb07f648fc8339028a39f0994a2e556da92a28249c089fd140a14dca0a82870f2a281aaaed1610b02557406f4f8b941214b4ad0c29528293c8e1439414a34b531c5dd8bb90c4e4692a49cbbb0c4a2ee2addcc3b20ca30e288acc6d222a31aa9a7d17711b64d3a8c9d45d232606ec8164faf86aa3eba896c9ff237a51647e3912ca10740548174fafa6d21042acad495141e0ed45048f77142236a4509890f121a321c47e8905220e080410589ff22be3a249c08bd313fa3aa44dc87a10f2a280c66c8a071a364b4476793e32b0e56545028cf12b6a3a7c7d780ad012e420c29b9414aaab110424281652aa9420e6ea8d51142255c462889ff29a2418c5fe90e9272e4394ab79083290230c46268c6318fa471c6678ce926264ef49cc93b12776361ca4492b1188e317c63c90f1199633948e693c12736360c6d08db521ae387473c92eb14122e84145828f051a56ec95d8a1b28f6372c8669061260a41fca4990cf21c243ac6178c4318b631d48798cc719c24f349e390511b0236746d88dc721de37f4aa4959906aa37e4a4790d12742393c9888df727a2370c6d68d9724664a9c814805f06260f2c9ff4faf941e281c50189ff2b2a2814ac38a09076a) (ReplayFast.packedGroup 6 0x4fac9b78a010982110c223843d040a054c50992fb142201cca11942508ca40b478480a1048d47be3be948f040a27fa9b7d17726de27fc3be91eea6df13242628447141e284c09d917713e24dbc9238fab26e14fae501879f140613148bb8a0127d6081488d53eb94061dd409d89ff0af61a2ca07935b0fae505a8f7c9ff295a4c5a7d5c843107a3eac208536f942645dc9b78843107a284409d91eea7db1dec9f7821924de2814ac3c95d251e4bd290dc94b091228628b0d161008627fa8c9c7770ef21db43b09367140a0284843825301c53b4e509890d1da5527e8a49093214d42ce29b8a1926be284a76bc0a1280142be50c88690ed6258c8824fbd93d2286aa4bd497055156a683985a52b5247da88bd13912ba445a978ceff25e145a650d895d28ad3e0e7c19168a093280c2409268a9a3245ca1650db9b7e204c6de506fa7a243e49d1d03b274541b683e87431ec14fbe11293ef140d439683890e518a631448368c3914c630ea831d01920c62f545e9906f21b540ee6e9903b1ba9484e70e83b31c3d45be5098e7b121e39e2838d0712a9f553c4fd916f13fe309c0b08c24aa9f553c5008c270d3630928b7cc251f8e309aaa7cc2523ba309a80ccb072032283caa789ff0b162c1280ccb07008a2c12836cc4b20d9436ea6390daab1730ec3578c38aae355c4ac58a0e9fb73f747ed92d2a94b41cca52531793fe15ec342940ea25f514451c90a2a22b55bc88a8a06a10727fc50c877d26a2504c8419228aabf256ca2555b7818602fc9f08f3b2b6d4256509890d14264254aaf8a01040a27fc897931722ee236c46f945914320eac507512fa25e4064aaf8a01040a27fc8b79213140a284c4879095240e284403993071376477c98b88db11be452c50c8a0f207e1214a68904926424624a0889fb1f8e19f47de80af059e4e2485890af28a63b5c77a90b3293e08c485a82712326047caba921b09464832a68c9ff140253440509587076a1d8433f93eca62f557c500820513fe484c5028a13225e477c4dd930722de483c98b94d101421d849f59412a25f557c500820513fe284c84a912f245645dc46d88df28b228641da8a0ea45744bcaaf8a01040a45bc9098a05142648ac9078a0501423bc48de890511fa1cfc9eb4ef193fe3f1c0b18ef1272548ae5009213140a557c102916f1426483c9098a052abe081498b512f9402481c50880732abe08144ff916f24262814509909511fa477c89788db11be452c50c8a0f207e48ac9908767231250444fd8fc70e7e3ef405782cf271242c485794531dae3bd4859949f046242d41328271282a1e747ca522baabe08144ff9213140a284c8ef916f245602849f3512faabe08144ff9213140a284c8ef820b22de080484a920f262e0284915941d225e1cfc261839f1fee4b42915d55f040a27fc105916f0402484c5028a13212a1da49158761282948fe5379418a4270284509890d24253fa643b8f54a4272804509909512162844039921307ba47da968d2d12829484e9be879d28294b46243878d0f3a242c503926114214fae8b083b101bd479602083ad01cd4a969529402aaf31e548fb522b9432242c508873b1fed484683489faa0d745248c452718d0a49c483551739aee0b646bc537ba6f6281a824c7770ece426c9ee8a04a6031d3c83290a8a54b3f0ca954ed1a3ee3b44a004ef1aafe27ea80ac0df01ca3d0c7779028a12b557c8a89094a3af346c13d8d18a12b284c4ff909511b614dc50c4fa5815e46f2990c0730af64c847d25095aabe27fc8af909523ae14bc80a8a1aa41f2434500890b142201cc4ff91df0ece504c9028fa4a02b284c4868a011216284403988fd120a27fc29b852f07ba28643be92051f4a4d44a09902f23d240549079153289648a48de8ef1076621cc4d980b3013610645079285254a4c027d2c587141e15ec7d25095aabe454450989ff212a236c29b8a18a12b284c84a890d14014256aaf89ff22be475c509890511fa425450785872092504c9a8902f202a14dc50c8873289541264ff91d70efa14dc50c5095aabe284c4858a1100e627fc8af91d7212a28148ef8767240a55eca098fa593f602bc7d2509581424254aaf8a131216284403989ff120a23f48af91d7209248147d29351282640bc80a8537289541264ff91d70efa14dc50c5095aabe284c47e890513fe457c8eb82b3212a02bc11b89fb209255ec8ef9093215212d4917894b1431412654e853714314256aaf8a131216284403989ff22be475c1ee90949f4b16242bd89fb059e4fda84ac90b142223f4482890d13fe243c8fb9095240a3e9450c84b5090a1e545038219231e464c824902f22e619f4853909328393e964ff84bd129648a429791ff143627ec4ac857b26a240ba84ac9ff153a1d9c54a8771143212d43ca8a070432463c8538fc72129501ea038fa525a5475e29b91d72abe45444ff8a131432236c908921d138a25249155211aabe45444ff8a190ee614d4915d55f22a2284c4868a01262e475c105820105660ae44e18a051426242c508890d140201cc4ff80a1121e527489c922b01c6484410c8a07081a1e548fb522b9422028405d80c72aea47dc915811ea3af14dcaaf8a13121a28048b7890b142201cc8a889ff11fa24140508a19262e475c46d8a0501c6037c05d80c722c255d48fb811f2af2)) (q (ReplayFast.packedGroup 6 0x4c349735071a0e23192aa2d07118c5418e8319544a1032e1c5c492ed21022812a48c69b13f605ac34b8a029ee304dc4fe865502822822aa1c17f2a8550aea1589faa60344e498054a1a94227f27e5cfcb14253de67bc8f70a6972a8c9a54ee78af63b9aad4d5a913f94dd69ba8a02aaaf1eccaab4ef79dee5242aa0d5411401533e38894cea9eb53d45095135a26a280a8f0d1e1141157b6af68a18aa335464501536b80824daa79ccf3914094c7e98f8a02aaff15ecabf555daaba2862ac9d593140548d64879234a9c727aca7154838ef6520a9c4c90d2711563e4a5958ea25f44bc4ff5617955a27327cacf9513f953668ee94d8aa0f541c50950cda19a27eab0ac4db0a15584e3f4942cac2321049fa54f7a9ee27fab07c8db229954564839514ac0736b46d796031b51460e1d883b32299430e485883d22c955868b18998a1d7531c87090eb2ac2281467992ed239a4f4c9e090df2736439caeb8d8318ea366c8798db1198e3734670907f279a430c9d352f99eee4be4508514f93fe054c8a7521ba436460ab06d3111c9d582e50c88e30ef24872b04c3ab141d581e65e93ef197d498693089fc9e87037c7a180e49e63037c0728f311e865762afdc9f32bf648ac9b856059296252493456039b4e55b48e85067a0ce4b24af7841507de4442a1bc401286d5806502928f288157fe94489faabfb37e49d3528b93fa0f7494555fb91b2284aa98ca0512ba54c4a9455f9a33e2812afbd0fd274e37e4afad0ef21f640ec6e155f382b205aca0e55f18bea17f4a0455ef883229fc20855ed92b621a48ba55eb87f657aaa94d529140957ae1f994f1207a40a2af4d36f22d5579e98392e4abcb2674815528ba51627f2af1c9fb02b201ac01c82cf015e4fda8fecf4923f957867a29102abbf28641d89458a2cb28443f09164abbb284c9a995db9e6e4e7a836d21b20d957667769028abaf316c62e8c5127aa4f0a987ca1b13d64c3aaeac205282d52b6a568a12aba727f48fb922507ca498aae8d16101c1573e825902ca22744e412a94409daf27f40998ed6ab7f2eec5dc9493248a281aaa8d5512b7e444aae6cb87017a2e22ae5d0eb2ac14f9e4fe813b27cd570e63686d718d54e9e6fd93a721a2570aae4c22321613b9e8b08581141e0eb477380deab8f24345095571940605647d24f779eee55c44fd55c5a74e4ea4ae1ce4d21a9570661d95bd18714d860199360aa9b32f465f954d0e56281aadfcc6d18d63e6636b81c7140d5126a248a189fab2814a228ab3288152de4f88a12a4b31a843519259229140e681c902aa32b465461c54f988d653e450954b9850e0b227abcef32801537603489fb0d16543a8a0d1412449419e1cb92d187ee104a7fbca19072e127c90553e787ba3cd2899d13324e54f5e1ee91f6a2830f64931536f933a4a3a7e3d07d1f8e1d048de52659432238c439921ca457485c50952dd88c64b727c1d07d1f8e1d048584fff942217a42f3928f143e22342cc880d1ffd3c167828f82ab1f45dc260921ca9bf1e643c891e3140d480e4ff877d24053c263ee902aa1d3029c073539f90861042ab1d56314114f3e1f78416a95b485c20853eb8982131409d93eb13f652b4500915f2349539e06f9213a2c24d7a8d2ca0302c63e9280cd019234945be8b7921329cd4ea690993a8aa9f553c80c93cea74b4064aa793a4a397553c80c91caa1cb43949cf51c9a1ca47229e9d01927a5436680c90d8a17f406485f539da0324e72873d54f21cd418e83190e8a98f4064a634ed5a4263b52869d54f2032434a9d3d213274d4e868b793a0a787553c9e150d5a2de4352986d16f26195236909948ca1a3484c8685311a4264c42ab0d54f185d5516aa78c30a0e341c4626515f8f1e1e5c503913f28293e967d28a02a95b04ec26484c522ee52b44ff84471426283c4f8890d22be505c7d59370a95b4fac09d84c1099213148bb94ad142627c448693532a8a283c220843b088e27ec3cd813b282a52b450989f1121a4d4caa28a0f242e49fc938841107c20f7cab0877d283a503c3cf8a03015e3c24886815127de40b482594df128a452450287932b1d537e3be94db2b1252ec4e68a07140a0a348a48a1b29be273c30192f4aac34f8cab055459f56284a938d2710d06280a8afca13027613242629177088e08445078fab26a54b2e4fb89eb082e4b2ca0a53eba7d613148af813b2a8a5052910cf491eb247d2aa2ca03227e1e3c503515f8f2e280a9f5ca1327d604ec26480a101be1304262917722be06ac92389f72a89457e05089ff22be1a2c910515f93fe04ec05080df22c2457c778c77926bd457e4ff813b0142037c8b092472136457ca0793930ee64d945025545a7d604ec26480a101be458407184c1098a55140d389ff1de2485c9158eef24ca1dcc9b7914121353bc69f5813b0992028406f9545034e27fc2629177212a46c49b99246aa8b4fac09d84c90142038c26084c522ee091c7778f0914024254915921726a64afc3eb9246a45704ec8ad83d926693c263cf91bca6df27fc345935ea7d704ec26084c522ee4fac9b78a0123de3c244ff857b2456457c9ad92050d1602848de522b9e1227fc2bd84c502764fac9b78a0123de13042649177248e48aca0792050d1646f450989f7212a46c48bd92172a8a286c9498412a45713143eb92469e13) (q (ReplayFast.packedGroup 6 0x46de23f844105ae119c0b491b6a0731e3c4ce9039140d4d0650090dd0e22533c7b1944ead431e5cb50500ba1ba402c9a05689943603bcb445141a28247daaf2c155289d3d2e7a592bcad432a642ec85cb14125a84af285370a5e286450d94b7111a2524af6902aabcb282454c85d90b9614d429b852f1432286c48594b712922734af695e4ad4328240999414ad3f27ec16b815f27ed5a7634c8681205d599eb3f8da11b3a36dc6e5907f210a4e9c8b78df92c7e599a893ca0102a6449ab4dc2192d33280c05090b0a6bb4d744ff5645ac8a4432b4bc219210d462e8c590a8ad2b21c494752af93fe1ddc8c45195a32a30ea7bbcdad2bef59fcafb5545a4564da420855fd94120814a10506fa61641ba94dd06329e6553497c967f188e317c63c90f1199633948e690d921c2572c6218c5b18ea43cc6638ce1279a4ecc9cd8d83140e346ca9e93c727a6414486f8d81278636748e98db1262a37349e49085209e414c6d695f79b9257da904ca070446281c0779208a53f4a7c964929aa53f0fdc94f55c3a0e61694aba8a10a1cb418c8e490712a9a4be4b3f8c7d238e333c674947f26264ef46298c4918be31e48788ccb19ca4edc9d893bb1b0e52248738c5b18ea43cc6638ce127724f049cd8d831b4236d44ff90e5278e41446c08d9d1b62373484295c31b2e40ec6d695fca1cb55348725079a0f22812ae1d06320e24724b3f92f92a9a520463e91c7199e33a498993bd290e314c6248c5f18f243c46658ce5276e4ec49dd8d871b3e36d486b89ff21ce316c63a90f3198e33849dc93c12736360c6cd8db11b9a41fc9d38df921de37246d68d971b0241449e390e5a79a4f2c678931527aa581e9e191d2a39341c48e49607140e4394ae18c86ac0f41c48e490e52ade3212838d06320e2311cb038a052a8a4f546285607a0c641c462395452562314aaa6d54d2c0e280a97cd2f9141e3ddc9578a10a39331f48e456938a4e49b4a7e4ffda0023ff44ff914929ed3f267e18fc924d54fa650c89f1128a4fa2b31c78d141145ce1a883591439418e83194f397fe3dc45fe4ee980763ba4a7993f6a55f4abc8b989faaad755ac4fd550380e601a450889fb264a540cb315025a04a449280dd1492672406c9fa569187be047ab47c3dd23ed5a363158a06aadb36846da8db71b4e55b46cd568b84d65012b44c0f324da40a424f910aab2f269c4ce9596a6e3284c4fa9370aceb41f4b3a532981664ca2b43c9fd0f1a1e6c5038a0100e655d2b42ca13107a5a0e4859352ad031e345035185a30a286a775ca0304323baaafecdc71b8643f487d95fcacff37d49158df2acfb4c1c9c0567ba272257490556798f361e4c8f08a06acef486c2409588aceb17448de5673a3ba1cfc8de518184424602b38c9fd07ba4942b37c9fb006a039a928d25113f959b68329402a92328643b2964eaa6b54d450951dda3ba524450055af826a56ba7b1cf6f28463d8c8fd566b91b2236c507804113fd539e4ff877929cd59a686e870b282d451e839859f228e47da7c8ca03014e3e42b33cd9721de36cc6e35659a2ee2604a2c5217a6d2485caf74f239e462822b32c4812cca28240f08a1323ee59642809414accb28245008a132cb214d4a0a565993fa286415989f1212a4afc90b83b32cb1598e8f492c4acab0ecc4398a0f0a6a0f6cb2a5661939e4ae2b2fc9d713aa40de81b93d8acbb44bc507535593d64d52a4acf710c264584a4a565b9da22872a29c3ad27c542b68568a2f28a54fc69f88a18acb30f7c208565791b648a2aeccf5b1e925762b2ac3550821586e8cb961b01c5594e86e820528c15946aa190a8a47b281492090a923ce0a740678a1caa1f543c507561ba7c2586c91e52f1ab3e4bc406f564f943225744f69174a4ab0a8492a8a050f7e286aa81d217107a540ab26cf351e32105a9b0c3b126c13e3ea488683216156f6ade8f8eac975774507564990ca21ac4349647a5aa283a968c52b143541366799063188e41c462f8c7f238e333c674939927624394a4093ab277641346c394c721c2572c6218c5b18f643c46658ce5239a4f049cd8d831b4252149e990df27864eb48798cc719c24f349e390511b0236746db90d721d550de075812f286d55de09a957725920e649685577882a10441d2926caa2b284c48e91e92a2a23449a950619432111c905547b943651ec8309576ac8b4db4994561dac325872aead5d51411515650d916b158e5152b21c131143956f682595bca887510c5025641a24a5092a34d2e51ebe51a2b1fcda92ada369ab1ec8df141d58eea10826d284d402e805927aac734194a7b5511a1ba1c2c3888a0113fe01cca88563794263f0c8f4902f201e4ae2b1acac5212955d64fe92912aea0f8c04d9260ac673dc43e694db2829532650c8397299158c64ff857d0afe283c223944eab9f1294ae7562f8a86287ab16c9ff281e58ae86e8711282d4aa602092a9141d58a6b1380ad012e4f848cb80e0ac4f037c07280bb232d4aa68b0803325524b4ab12c9ff0b024d7aa73d48329cd588e80e916aa47b40a49f080cb2a5157e60c2817f2bf13e6e050959f1dde3e6a8dac9ed2369437686e923cab53167cad4562192663fd2ad0c5292b41587e46c9352ac3b53e49a9561b817a54a27a1c0e51e865762b0cc90f14254b9e0199161281d3ed67da89fea61b) (ReplayFast.packedGroup 6 0x10341e783d901e203bc075945b20520bac94c9640adbf28445079139140a284cb7090af143614bc6a796df143227cc53f90a314061e6c500878d190e190472487652dba51843a58ff926d2223497f89fb026a4a227fccd1b19e23364503956f18a62f54a9e94c721c2572c61d8c4318b631d487996bd19c24f349e390512d76284c508890b20e2471cb598ce927324ec48318c5f18f243c4b5a8ce5239a4f0482b96af27365ac46d08a05215e47249d593af290a3aa474e92eb25d24c1450d91c5140641f44e693072b0a50cc7fc89fb00d245dc4ff8a0302a6286489a966b026a47948a791991d9a07fc7b9818f032a52bc944969f07b242827fccdd314223a2450992ff29d23fe4b3396e3250145ce83e807307ba04d48fb55fba84a09c408f56e3a19e24c474156e1943228143b289f32146280c4ff907d2dc25b8cad78135141e4fc44ae8a1b14fe284c90f88d92b4e037cb428ec914220f7420c95352bf64b8450081ff14c201cc9c4811f1db23be48b95471a3224892b71d0a3140627fc836879b14015b8686e89ff2146280c50c8a050eca27cc509870b140241b4b70895d27e248a45079177229d5b86509870b21ba27fc8518a03140257944fd907d02a642c4b6f92e11ec241b46438e89143228143b289f325d63aa474e8cd914364ba498286410f1a1f5c5ea8a071a36353ca9e8221044655bc72495af026a29fc8e28a0f1b4e569c9f8921f227246d47b395a3219e439496494012c4309d4b1050e5a98e4384ae58ba101963d345c48d8f21c9588650d94012bde099c915943327164bf28dac70b21ba509ca88942304e228448399401107a1f849b493e4adbf5b7c50954c5a98a178ab6fca192146280cb6f8765140a46d410c8a070a0644dc3c58a00a36b428c83e850328dd5b7e50c96df141e23642938a1b2146280c8da89ff20fa5884439950b22024754a378a05043241b4503878b1401588650c96df141e23642938a1b07be14d48518a03236a27fc83e81352c4249bcb70925328c247dc83996e30432281c3c58a0102a641b47b0947125124ddc9f895a7091628444fd949527c220f4a8387e12a2a41144e791631f4e3ee4a0356e3943246d42938a1b2dbe283c46c8a0512ba272491456e1a14641f44ff870b1402140c7b056219406149c50d8535143246d4a3790b12436122c0a9921f27e2569c50080df227225743858199140a1e2caab80c7140e494caac56df8a4e286c29a8a19236a428c50189ff2b5e5b7c9f7926f2c420864503878b2146280c4ff907d1402054c28191bcac4328643bd8a1b140a5884a94895d1fbe17d42fc928f28963fd44999460adbf428c83e850328dd588650d8a190ef657b4502949112ba1ecc3048fd924523e84b109460adbb495c15b9460a09b2814468919912f241327a4cf4901a1547e4fd804122c259aca8f8a0ea147428c3cb85371411428e4ff8a190f2e1e7c3c78a091402281c0998205227e5082968c9f9143227a4968537f970e2e24065937eabcb01a44ff8a0102aa00ccaf28f63214557964ff80332bc953ce500806929e547664ff91d914c2469a92ec46908ca4972b6dc95d27e15b6601680c301c94bbe1cf83a924c54dfe5c38b8926fe573497756d1a1be5b42b6bcf5b25c55b5677a9028a79f0f3c9e756d3826a100405b92c9082d5206a40904eada3413c9e19481a9024f22871d5cb21c2438c5ea96cfa9264f4ab66d0ef2d595b2e86f93c2ad4341f42ea85d113f65a84508806b0f2e5b2450453599ee24d62b64c13b27ad4d661ee91f6ad4b5a945094ef79dee4d62b50d6a114255b1e503937b045240a27a5ca0f07363d2c90550c9ad763674b62503593f640d4864800d001e2872b62d0531b66580c6e696c4aa4b2814a92902aad8b4214afb554daa9a28128a1d1f7280203ac8a153d1a7a25ae29dcd1cd277233cc67092b12d7a4f0c9d690f2ad874e6cb5856c198da554c6354f41ad7643cc82896bd1e815afe87996bca1cb4f4c86f90e49def03b477b53c5a0a25aea9fcd22514b24fe2b46d68d17714ece9d690f32d7a33849e693b327365ac4b3396bb20a24f1c9e28d19279255bca40d1d326294136ade9440a15b42b44fd52a1940a2674aa65039a2ee4d4a830ca1907564182986d685141d4c468298db32c06371cafa8dc32d5a4f4486896b91c9a4c44725930ca2b34524365530d9d124c32b10d62120555536815928f2a994be65028a192a5225742fc9104ad4341f42ea85cb0bb21744b5092f9027627ec485879f0f1e2804503806922b20a3491283d9143627a481c92a0a5f31e5c50454f394024374388942502aa27faaa6c96925e959feb3f954d29e64be48265603a5f2580aae5d4f32b9543aeaa694f325f259fc87553a7acfe4e9a8b7d67f22dd553eaa694f325f2553a9d2d4f32749472ea7991caa1bf53cc86f53afa5f24eba8e8d2f923a13b56b3f8ed4a1a75534a7990d2a0a74be4829548dacfe52329ded2f927794c56aa69314a3934724aa69480a8ff55348e4947ead7b553466356bba5f23602b5cd67f1bed41c68388c7ca0c7418c62456b7a0e231fab5ad54d19955aceaa68ccead634be46c156afa5f2361ab56d67f1bf15aaeb3f8dfaad53418c62356a786020bf49fb56a59d1251eab51c039234d3dde6d88d971b9a3dda91fd23f26cd5a365dd953d2d19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236c837899f0f1a4e042888f5f217613e4a5490951e722734ad3921d24524da47ee888d1fca3b5c768902b1dda3be4a574f398c8252c45038fd90f1a431c9c0878f14063d7c83796e120fa486c4a2908f1f8e4fbc7b98a051e721edcab391489ee7280c8d289fb026641a49fd935b232e4d94a104f5f9ea63d7c76b50c78a6a52c6503878d141152ce388935d25ae45dc46f8a05141e0ed4acf82532835432626394e6a09f4c549e393c920a2413c86454c5876647ca862cfdf218a5314a3a4fd9940e1e4c50054af9f460402aa8c793140141be50d906f0a5628628c0d18114054a0e46f85812725461e46a914b2292461a809d2b92af64e4c9a8901d20261a44817522d93f605a491693f6a0df286c837852f141141be50d906f25d64ba494196e120fa1de4293852b0a5e04d47548e9d1a9e284c98288db0e221e5caa886410f1a52bc90e92291fb20ecc7f2968f1422541c48591b3236221e490b887b139a52cca589307203a431c7eb9474a95f1e3468d8cd9239255bc838879b190e471cb598ce926264ef4a9e94c70c822f5487095cb20c6280c509871111b63a2409a91c51c922e8483e921b1fbe25144e1906d2d2e46c49ca8c51140a33c49158c5f25624e6463c8c43276243c462d93bb2d6a31d4b578ce521e64734b5e93c119c24e6c9e696b1278e368482894852d7636746db94af141e36a41d695ef07b245c47b990cea2e3284c38888db0ef23a04aa5847708f2246c81f869d205a56ac8c389fb00d248b48b854af94265a1479b8a1100e647dab47c0732d1d55463cd8a00a39f235c48991cea68b3b3450e52c3a5865ab2ae2c3b30ef208647c191f326bd41be9688a12abeb41fc87e903b1b8d434eb55954f21a636bc6e495f520de5ab4b5c95c49ea33d447ad9400a02f4d4c8a993512826405c4829344a507286c941852f14114a0e3c68a06a14728247b88ab528c15b86b708a090a6a428aa3cca09140a0a1c10c94212ab2065c8c5518d93fe282410295fd049244ba851d6e1141214dc8514efb8a6e2822a5bd381260e1e4cb0b8a0726d25472851ca1320fa27fc85196e1143252dc3208efb2b8e1e4c5038f9b2a7a346c7548a03231a486c7ef89c7136a41b484791bf128a55c4a3c92832ce64fbc0ad9551140a52bcb708d5119e2428c66c8c530c822f54a6390e12b96418c62f96b7190a471cb598ce927324ec49dd96af18f243c4b5a8ce5239a4f049cd96b11b42310c62d8c7521e65af467093cd278e4144b5d8d9d1b6e47249d593bd290a2864502876b250e27ec2e492eb1d3a2824724852f0276286c744951328f65b1482793c9262a474c9e190df273a416486685fb0c22154c2aa91e92a523f548ea927d2afa403c46c94f121ba40bc507946524be409c1d6943f07ba10628c6d07d13fe428cb708a19141252dc3208efb2b8e1e4c5038f9b140614bc09d8a1b231a4cc4502876b12ba18448ba53319436281c50c8a09050e0864a10819726621dac4ae861122e94cc650390a7227218443079104a31b2864501907d2162463410c8a0512ba18448ba4f9b940628249c08133260e54749b48f532c2e486c847957104ea3e6c4fd8f95244a283c8399330aa3b2824099951d280209d4079826f216250840d080df1e663d0a77dca132146280cb708a0913fe41f45008153216208148368641143252dc9708efb237656245038219231a428c50196e1141227fc83e815321624fbc102906d0a5e04ec50d957d25f146ee5048a0102763f749b489ff141208148368153143241f4afe928924a227ec50885c9111a4bec815912f215e09245024efba146280cb708a0913fe280410292e120fa054c858906d0c822864a5b9381026644849838f852bfa2734a6d850f04d24da47ee9583217a3b5c768925109f23bcc7af8efb142252a444691bb02015b86b7085310f361e3483e89ff214645cc50386412dc25b8c7d38a1b1ff214dc509860b20fa280c5008153216249bc50287631f724fbc836965328c253cc4fd85c90bae553495089cd111a2844039919127f13ee60a992e1292a3dc4b294fa78a565b82b71d6e10a62428c50189ff2b5e5b8ab20ca111baa43b4b3356e3adc23fe48518a0313fe41f43cd8a011ec212f474f878d140e490c24384bb190e346c32092eb1d5233646d396e321cb55bc29b813514263a246a780e328f639241119599026a54f45ea90e525925902a4ac90b271228441388f94adc714acb7054af987656f461c4f73a6fe4a6a7fcd2d1142559065ea95592802439413b8d1aadc3428c4ff907d22e65b8294cd0e12b9556c6ad89666adb728643b296daa16f4ffc08f92391eba42dc16d80331e85581ead78a0eac9f3d949c551738f1a1e6c50392b3140153ce38594f314014d660399358adc35b843088a1913e6428c3cd8a0122e6280c4ff8153140a1d94b27921b226953ce03494f304e24fe2b27d0dd142651248fc9177229e283a8b9d6e10c2227fc8518a030f36280450c8a050eca45cc836964ea2e7428c3cd8a0113fe280c0a99173243644d2988cd9d23924eac83891c72d6633a49cc93b1275e3684a428e891426599c98890cf209e552c9e4958b2c0e4c52b6fca1311b25a128b9c79b1402190450c89f314262814b708765289245d48fc91730c165b7ab4fca0f1402054c4fd803900d24a249fc969f081e) (ReplayFast.packedGroup 6 0x1df4306940f11b6284a927cf4324265a84501907d140e086483296e114321df4847914d11b6284a7a1c793140141968e0852f14353f1e0999420a0df086498051c1adc228248e08711142547068e092d12dc2484c504877720de28143d9860b28c1496648591dd02a6481496b941111aa266c48c8fcd24b250f2837d6e1242628243bb91c120de5a8450192d120fa52c48868485096a3e0c8588a131f8e490c0b1920513f6235454694f720ca555c30594609f8f28243cd8a00a9630864ac28a06a0df5b84504906f0e22284a837d06f14254316501921b12fe48148de506fa0fa5b849098a090eee4704ac28a072d4228647ec8a0125a241bca3087b3140a4acc50188db240a46f490d921d245218344eb8fa124fd431e50889fb111a4bfa7d0c90511fa420a837c60b242556163c68a08a383286c29591c0ab473a04ad1850d2b094bbe25e91a4a383484c5048fd90c2247028e7c945239d4706b708a19142641f4500871111b6484cb508a030eee48148e05277a4ee10627ecc79b1411574e0a99134a427484c50c85370c8204d4ae98fd914024bbc034807313f6284c508906f25a228247d08a050f665b843b0871128c2431c992890b20fa484c50c90c52afe52c47ec8a0123023f1c25d80df230e40044cd89192a0653d44108fcd2879461e8a48fcb0d96237c8c38a0e9f8f2864501907d1f8e46f47b08f4327260594941904b133624648bb8a0f205a493c1d6941aa5df574c7d090c52dc241bc9688a091fb252c4500907d2426286486391f7244a4da407980ef25de037c071916126125982b68d3d32da1598650287610f66280c83e8a130e22540c7a184872052032c96b91dd1f0652549f789cd1faa4bd435d9660a61328045018153035a46427a1ca0320fa3f1c7b092d6aa07266c47e89ccaba75b8483792d114123e8450287b30ec23f6450092131432431450194b1218e41f4543850514263f1c7b091a50e2227eca308f711396574cabf8ffd2a05574e9bc91f7244a574c1f28f43261245849ae4fa1a18a484c50c8a0325a252c4b4b84bb026a280cb4b848720fa463c50494ef1f42190484bd09724c60864aac92251ea6074c3c694349f4328243cd8a00a18b1e5c50450c7826a190450496e1218e1c4450950c7a0fa484c50c90c714065b8490d906f25a252c4504910d24de5a5c50287611fb228048d289fb2afe41b47e3939322ee400c8628fa1227229eca0d4fd98f362822863c797141151d68b0858123d94d768bb81af26b9484e320921328ea04cc8638fd9140641bc968909529623364754953d25d65b8483e95c51aa24e0498385111ebe27349b494a523ee5004794951d01d609ec8eb827504f209bc88690b11f0631aca1084bd1ed6437495a8a131d123a74a328c8511b651eca62876919e6281483894c717aa4384ae5906318a2317c63c90f72d6633a487896b519ca4edc9d893bb2d5e472498993bd0266425450988db21ba49fc76f907d26d23b445d092ed27a6437c87395d7277231d49e090f327365af4b588ce11b4252149e693c720a25aec6ce8db71c92465cb1380e322c23b2400c940313f64ce48e790cb285a28446ea8da90aaa435c9af8db120b238f46e695f521a641dc7868c38a98b4874a62940eab8b484ca3a906f2dc2571429b94c2ab8b5b843bc9475242604cc7ec8a0320de4b44a589697043212f47c195c52db6524450783b323e64b5485955c59fb2280ca3a92d129625b8410c96992d2e12f49098133142608643bc88db245e4874853819b2b89484ea3a81331fb2280c83792d1212a52c4b70907d2436251484791bf2d2e3f1c5028769242649543d9942121ba0694509927f11b624649135213940a559c82e54758c8204d4a3a535f9b4236d494d8c3b187256ec0c58189239e5902a3ad6e114121de48378fd9140641f4a3a879b14024d7ca6184bd098e3f1c7b080df2426284aa61ca050ef22574968922911b6284a9afd07d25a252c4504879b14023f64b7087791406086495995931f0627ec834935f142551d6b708a0928ea1c44509547594121e6c4e18a1320de4b44a588fd914062804836921b2d2e28144ae96e10ef241f446d94752896131c7e391a529ce27eaa3ad6e120de4b44a588fd9140628047ef921b2d2e28144ae87790f663e84a3a85e32986251483e968f14220ecc46d8a050f661de49ca91b323d221e47f395309fb34b44a5896e11fb204cc89f8f3921ba284c38894209e7341bc96894b11fb244fc09989492dc21dcc83e87972842284c46d85372306487406f91f3035a1cf4a074fd98f2e2822863c5350a6241bc96894b12dc2140c8638fd92d2e280a7ecc7971411431e504877925a228144ae89c92452236c50952d1a5a2284aa58d4b1218e14dc50c50c7a96214dc5098e9d218e281c837899f1fb252c4099878d27021444320878f14063d7c85d84f92952425466c8793190e3aa46a88bd525d62e84b70907d1d1251ecb388a111ba6392479c8769140a55944e693691fba223476b92891da227ec8e7924d207a3e8c8cb81011df2038a926ca0525da236c68c8a072a2640ac4ad9583249a3f84adc96490efe1e047f192851b5231446368bbb1b222464806967eaacb280c90d91bf27f6465c0719365018e508496495649e733f643208a07218e1e3c50194b1026641f4b388a112dc2)) (q (ReplayFast.packedGroup 6 0x1df43b58a9d140650844ff87a30432080c10780a11df65a5cb4c918b235e429c0d081a301b602ec89c92c9249651e476888d91e764a54507835323d93b4e3cf8a009df73f1c0cb9698a73b5b849ce852f14354e76b7089491406486ca748a0125a24e745038efb21ba3b4c0998971212a14bc509870b2842536c143908f133a3fd499d89350f46271c37a8ff32d4249e2847c949140602848474ed39df643749ce8a072dc2251ca748a0125a23b4c502876b213a04ec509870b12662324a1092cf26de5692847ca05128e4a3c3b589491406486c84793ed1f0556964a292d102665084a6d92cf2a625692769c9491406486c9ce9697140d3bee9ce894914062514a7496e114024b4477d813312fe425495c93531da648ac7e887a30f3628144398a0f12e225fc0998a9d0766281c4a48a03128a486c5008fa513f61a0498b80a10c0e47940209135211e3e0c9f781a32882516c99c8f4d2b8651927d2ca032ae23e944ff869d2be53f464a48a03140e486cb4b4efb94264b44a748efb140a42748bb895d0ed64e7450396e11292280c4a2921b14024704486953311b6283c4ff957113f604ec7e887a301421854300966b23ca0eb4a3796731dde4fbca2095291f66557c915945b23da3d34ae192c92ab20b54969555f940a280493d923b2a7e1ab4a32859d2abd562e83891c72d6633a49cc93b127765abca6390e12b96418c62f8c7921e25ad467291cd27824e6cb588da11b6a4f4c86f90e718b631d487996bd19c24f349e390512d7636746d88dcd2bea47249d593af2912435c866958b21a554fe93d923b26723f147ea4fd1adc204ec29789491406486c46d89ff2ae227ec50089451192283c4869177140a2574a74876b140e4b448e087a3136a0284b3591e5075a51bcb3985ed27de186ca2095290aea15bc3dd87bd2abe49ec92f927d28b63f447a68a1f2b8654faaafca0126724f642cb94649df72524501921b273a5a5c503520393fe236c901539d8f2628027c4c5352dc15a865038a0302660284b50910ca17f42fc7c4939cac1f1df4b0754e9940253a450c879b1df553a650094e901421e7c50154e9a9d22804968955f0f261e8c556879f0f363e6c503555f8a6a5b82ac0ca1911925602a74d6e129d214dc50c54e998a227fca7496e102662e846428a0125a24bac8e0955f01423f7c75495c70f3e1e4c3d1879b19b2281c68d8bd51aa24e048e4953d260e3d7ca63961721c24da4a5295cb23ee50047688f2920c603ac137827504f2317ca1090b1221a3e3c63596b718f2284c86e8edf097a471c87888db24fe519474e96b32d6a4d4c7e7902119d2339498993b7277a4ec49dd96af1c9214bc8cb8a1b2d4a4cbc887916100324e4ca018fdb25a650244fd8cf31f7e4ce44118f871f2647349c18dd50dca4f045078da90dd61ba49cd9489298252d4b5888970d6636847eb8f0d1b6a544c95390ea9fbf14d4b70555f94021e7c501531b87664cbaa74d6e129d21f5c98d8efb14314c6ea748a010dee5b843eb931b13fe4b44aaf89490f261e8c5018a0701423e6aaafc5352dc142061349380a63753a45008709142553a650092d129d22abc4e1879b0f261e8c5018a0701424c6c77d8f9b14314c6e50094e90f361e4c90d8aaf1406281cb4b92d127025b84050910d138659cc3d1813304ea48948399465140a4c6c29b8a18a63727fc509894524fe1da446d931aa9d314d4b70503b81464f82842c14d044242c286bd0d7210a40ec6e555b194223754ad85533943221cca995667942647a491b50eba1ae43aa94dd29b2cce53a48404f4393fe236cad5521387564f8ab70ca090f3628028e0d1c10a6e5b82832d1dd02a653dab50cf9504ce5082b70ca132dc25a845028a1920ca2574909877d25a2236c308944a9f07280ca10910d29b64fbca9456a19426470490996a114063e0c7a190dd2dc228643be906525a241f446d87112abe14d409d9421212a0a1c5038fdf218e56227efd1c12dc23d0c38890dd24265a84501906525a23e0c09d9421050e3a742978e8925d614d4754947b14321df446d955f0e12321c6a8907d24363f7c4a2906d237e423c99191a518a20594127967113f64454add8cf31422374c2e4968d25fd557e50c88692abd5a3668c92132d4233648e49071238e5acc6749313277a5aa462f8c7921e25ad467293b727624eecb5791cd27824e6cb588da1290a4194a898bd52d1a53a4a6390e12b96310c62d8c7521e65af467093cd278e4144b5d8e492ccd3e0e7a196e114021c245094f439e86484cb708a190efa419496896a11406470483e8f8310d2431409990950a6a49fc50988db2452273c4e690c7a6d2190c9449251218d3e0e7a192132d4241f450196e114321df49688f8311b6284a7c1ca19243a48148df4f43a4265b8450c877d20ca4b445008f43140a25747c1860d1426236c48693e9269649fc48c91589f0728648328f43140a484cb7092d1213a236c5094f439402286490996a114064704b70907d1e8627ec3428f8302665984aa88a0704320a1c85881a50f3650827c1ca012dc23d0c4fd868524262a348e096a1140628643be906525a241f47c18a0704320a1c858910d211e3dac8a6949d11ae44e44ae906f214e066ca084f838f2628027a1d2132d42280cb708a1920fa3d0c503821921623e0c0ac924f2cc3) (ReplayFast.packedGroup 6 0x2864501912102664b441028fc702a602848588f21289228148c682492976283c8dc95e5107a547a98bc535141155b66da956d1b513c86790879d262e286429b8a089e433c849cb90070e22284a803ca1314065b84050921b262e28648d289fb1e42401c09a957ea00f401c50196c90142486cb709317143246f48ee910d2ba64e5c79092d1281e45dc46f8a0f076a506c5448a1b210e543ca59899b2065401e90d8a03272e3c843b08a05014245e2b64d31714325b242958a1aad934e5c98b8a190a5629ecb6491dd1e42284c388931724365b8450192d1234a49a44fd926f200e26d44e192c722f6506ab64d6e1243646949cb96c91e424c5c50c8a130e2227ec2bd90650cae194c4e187772b0a281cb7092d114f6486c50191c12d1e2844a958eeb140a496405091bc9dd7486c98f8a1914063bac92d940f282205948bb90032c6e573ca0d568fa72e5b247908a130e2241947b896e114060284b47515d94323bac8ae50659e421ddc90d92d1210e51828aec4a922ba503ab64d3170a6e28629cbd317143214dc5045007a00e4e5aa87cf71026651827b9ca13026a0f7408f80f304e2465c9c495352bdd4c5eb70921b1e425a5c98b53d780e64f5ab4bca032d2e4842843ca0324de421a98bcf21262e3dcc3888a129ee74c5cb70921b2ba6280c0508f21237a1de48ee9569281d588e50d895d2c4645a2ae9d5d31405512e1398a06a6374fbc9379528a81b47740a9940ca54b0f741aa95eead2f280c0b180af23794c5e504852f14064c5cb70921b014246f48ee91a513f63d847909697140a25145098a1b12ba1da40508a0902664b4446d92a52afe458498d944aa54b1da450d8a092dc24b449ad94f71ffa3f1c8a491e929b6266c966569794124c5c9688a0324363c84b7080a1237a5a5c9528a0723ba14d47b993810f2a3d7a952d6e11406486c8d289fb1e42284c8348f2115524c5c90d8a032d2e281cb708a1b141202848de91dd234a27ec7b0813325a247044a29095254a3f1c9b2840d075a543cabc52a5a3ba5b8496891c121ba076493f91e9254a28443ca96c8a62f284c504852f1e42282498b92d1140604cc84a8a1b12ba1df490d96e1234a27ec2bd9065284257f486e9536a0cb2514b7094db2ace4524add90652c0956ee9f7824f20f14c5e5098a090a5e3c8446d96e12436280c5048a05234a27ec2bd8cf30efa354466c91c9128a5a5c0508d19237e3d849d591dd02ca314498b93bd26b64454add8c871f8e41c4b5491c718be5acc63c8ce921e24e64b5a93b119ca4eec8e696af27824e6cb588da1290a3c8450196e111b61df405091bf240a1c1438a921b1ec246944fd857b23ba50340b28a1b2d2e281c4cf92d102664254a8c91c1259e536c4a38945143627ec2bd92d125d628446e992fb2a563f0c7c6930f23d2412c86d91f1258a49d4816948b12ea20f441c95391d3a39246d48d9b0a6a36d46d88ea91b9657d46e396a521de5ab49d38e3b2a262284b1752cfa436280cb4b8a072dc2028403983dd2af14c5e3849316aa6f236ca9b927e9f131e4c5034f21a4365b8450189ff02a644d293bc35524ed4c4683891c72d6633a49cc93b127765abc6d08d9d1b6e372c98890a7a0fe5aaa9ced3bb2d5d51e64ce899b28f153a6ab39442adc35b84a748537143153a6b70853729d25b84500939d214e2814509959111b627fc790879f140556463b592d12b2248a2790d4e9214e28143b5939d25a23c8450096e129d2429c502876b273a4b44297813b14361e4c4ae8a0722ea48a49f488711f124374385893328424b3ca6d899d214a51e69479531205d3e26968939d2dc214bc50d90a729d228143b5895d27d245d47c494db2ace40bc30395309f1328047c492d129d24e748538a050ed6243485796e10a5e286c4ae93e922ea21c43cd94790f26281c09d91c12842578cb0b9503133a40bc947902b0e623f547db8fc31f7e0284a1d946501ea41cc9fc55e3adc2083c1018a0125a253a49ce90a7140a1dac48690af0a5e286c4ae93e922ea21c4a85947924521e4c503813b26d226f4af18a11111a49cc947902b24fa1cc47ea8fb71f7e519293ed2d129d24e748538a050ed6280448696e10a5e286c4ae93e922ea21c44de9369076604ec81791e92476559c92f927d107220fc41087bb0f7a1064af5943d016644f47688a1f206253b2af1d17710e20ecc50d8a0f140a1dac50095352bc64ab449890b90c0e451ca9f9464a55b106450d8a0f24fa4ab41ff84052bd64a44165955b006247b2853ca132dc2280485394bb21ba1c2c7e350a7adc214bc50092d1273a286c7c496e1142624343c98a07214e47f410c813b29d23bec4ff88db269648bc93f935324524c5ca0e8919139e27eca4f9617285a1e8c411928b142147f6500879f14053beea748efb07665b8450992d1273a429ca858a0f143628047c48793140e52ec09d91fd22ee3b4ca3c879b2842080c10780a12d2e01048f280c701764b24aac8f3b1da247b41a99294a3fb284c4868793140e0864a8592b926a648a44e7922b227225743cd9617215250843d1879f26d2067c0cb819d1e52106495191fd01664cf49bd4efbadc24b449ce90a71402286c3c98a07297645d489c895d1da6280c10c879b1df642a2a3cc7a31401429eb708a01273a284c3c98a07297604eca7487750ef6))) (q (q (ReplayFast.packedGroup 6 0x27fc50c876314263c84a859175243a45dc72488d11436283c97592e91d523a7498296e114064ed47b880a1075a1804b3595d323ca476492193ef1ed256f43e494449ed3123c7b491ed2342103c7a69558aaeb01cc1ee95751e5649da9dad6811a9e3364b70956f20e2314ca9e94c717aa4384ae5906318be31e487b96b319d24724b328cf127324ed49de91c51b52283c4ff8e89142657b4502876314064b448e094612dba1ea43d887af0e9a1d2c3cd8d1b0c3630ec64393b1014204d41d69161229e574c62190f127764f5cb4f91d901ce07fc62d96b52d5e28446e9856f0aea3b3463a8ce5291254ec87991cd2d7a4f04670939b279a5ac49e390512d7645bc98890cf21be3a0c74095a32a9642fc23d8f69219a450c20791ec9fdf286c2959665140a57b450992d10ec63c8450c88db243a185cb408d4f2cca33c466c91c92bda28143b192d114263c84a858a0f2dc2286446d921d07663fbc68d93ab277a36a4ab790711fb2321c8e396b319d24e649d893bb2d5e522450d8a7f2452280c38892051c924bac9748ea91d3a4c1491792b12d5254f4a6394612dba1d2c3d887af0f3a2f5487095cb1886318463c90f12d6a33948e693c127365ac46d08db521ae48b4a0980a1026a574c02093d701ce42c48428a1104465254a8391b12456485c20c89cd25924c1c7a694332c9e516a916d1c51d1257b4b708a0325a24c842bd85730b0a28446e989fb2a7601a4057803b1b964fe4916907f01e6568c77490cf24664b0c9d354b1933a4992957d2af13fd5996af6966529621c4450954b1ad02280ca5891832d31483e90788fd229547ee46a8691281d460e8c18a032dc25994af6877723f629ec50996810a56286ca5885312b0a5a5c24284b51e424b448e091dd02c6481411d963913f62354aab857b0f3a5184a7b93591422242ca958fc32c6e3f36a7a91e92a06266c7e6943cad2f281c50191a52d2e5464934936d13f647740b29205240645dc8ae941b24c659142529125205a139ca1a5639a3ba058c90289fb11aa15ecb1c51fbadc2280c0a996812b0a281c10c9698a9af284c46f9684accb280c4ff80a12cc94e46503939128a2535c7c2912523f6042ca1a5665adc257b4959878d140d460e8c18a12a31b38ecaf58e3ca55f1a749575265911a27328c1d5ed14321dec8c196e11406236c38892051fde281c10c9698a87b2084a1e503da6d227327f7c78d2bd942ce48591b0abff21c48b6518393fe280caf680a122e55a06af68f2114064b4415d852f0a6e286c50c8a132d0202848c18a050eca52444ae83b3245259ac06f518394065a0405095ed05764b4484a8a130a6e28642978a1b1e425b848b989ff0ef21c4493f88db2b4e24648c180bb018e037c96491610f3a57fc8595681abda0aec50192d10a6a42545098537143214bc50d8f210ef65a0450287b32b225244ab3895d11922344438902f28f254c44e68fef28a95a06af68a030a6e5b840508a190ef6284c501917313fe1c4446d920521620864b4055ed9e42280c9688a092bda40f40998535270242549839264a07b57b45048f2114064b44099903d0a5e14dc29a8a1b142628643be88db212a56449148a0527b6508486e918d24fd40f65048133140657b479096e113fe57f429b8a1914264f6c8909591140946364e792658c922732af6ca092bda14bc50d55ed941214dcb708a092bda284c86e92650266280c050918d207a3c849688a1911b6487491483b312ba037c502916126b6477485891bd04325994503909524fe562448c93692bff3f2caff55ed941214dc509918d207a3c849688a1911b648a44ae8a051406282409994212bda3c849688287140e3b5c29a95889daf282409996e1140650841438a070526286453494db24ca02848c6903d1e424b449b48ed71da24944508853514264e04ad388db27ba22347af90bb0176560c27c907b29520402af6c13325a24252932ca090a6e28240998a030142463481e8f212dc24b4450c92652bda14d450783ad212a284cb0788db10e218649149591140a4224b388fc721ba4d6c93f8919139e3f2c4e689fb26d24a22b38ca032dc259c4508852f1e424b448e094db05220a4c9ee89cd26d244ac44692891da247dc81589fb00c64c9450e8353083253b493a91e90cfe151ca04518d941214dc5018a0913fe5b840a980a121624fbc1028fc729b604cc81e8f2125a228648c68a052a5225748ba93f10766181cb23518d940628244ff96e102a6028485882051f8e574c0998f2125a246341258249141e51448bb958f230621cc0714fef9fde4a3a81eca090a6e5b84504903d142643748dc8a0325a204cc84a80a1262e3c848e08a190efa1da495f927f2702281448c93071ebe59c44e6962714224da4895916110464a249698fcb13f540f650485371412280c7e38a6929b646e49688133212a028498b8f212dc228643be876915524e0450293071ebe0a1c1499671139a281c85d8a1314224da4447888d09f2560c76b8ed1205652a4314903d020146e629a8a08a62f282429b8a13262e28240998a0325a25b844ff82051f8e425453494db02a602848588a191e4259c450891b9153a0eccb2494b7270256bc0719375260e3d7c1348f85217a283c1258eff139a281c27c886d292e4da444694a920563b7476b8629020146e64ff8a092dc2) (ReplayFast.packedGroup 6 0x3c863c68a08a3f747ec4ff53d7a7ae27f2ac8d5911431583eb078a18a5074a0c4ff52a3a546280ab43c79d2d0d3ebe4f38faeaccb586423755edac3211c2834d22b06c13bc677889feabff175caff51738f2e45ca9fcd3f913f948fe91f8a18a86f0a94a1b5659a43659629fdd3fb14055b86b7090691422280c05095ed026a1e749eb5069a0d228145098a032cca0284af68f212dc24b44b41871113fe054caf291ad269157965019665014257b450996830e2227fcb7081532162574c3858c8719b24b449758ea92b5e369c3ce95e514323a7ca7184bb0a561e345038d1b21c95796af695e50f1a281aaf2d6e114065994050813527ae41a450295ed25a2284cb41871113fe56bc5078f212ba612f4b6d8a1b14fe1d949f89139243e437438595e513f61f8441e890b02a642c48c09471236a41cc7b393e526d25884a005683abda1e74b708a032cca0284b418a192d02054c8d695ed0a561e3468d8a0725a204d4a758a0f29ae574c25d8ea91b4e42c4a718e9f19b24bac872879b190d5a06b418a190a6257b48348a0513fe1d84b328a032d06286409a8a1301425a0479092d1121614ac53d94d71436037c50787b322c24f8ca3089fb264a461c8008fcca69356bc2938a0f2db6286ab41d6832cca280c96895af2dbe283ab41d5ed20d228143b28a131e424b444ff88db2d0614c42939348ad07284c4ff88db25a25a0c50989ff11b657b48348a050eca04d4501966501423c84968883d141e4a944ae9229242612f44fd91bd23ba4322952d665142620f450783ad1b5248acb7092d12bda5a048348a050f1a281cab78ea91c9227fc46d92b118a204d46788ba11a9e280c66c92eb14364ba429591c5254a57bc74e8e892a0e374c1e7879b260a1e746438bd521c2433c8b890472b45438668d8a072a7a531c87095cb1886316c63a90f32d7a33849e693c720a25aecb548c5f2d6e31e487b96b319d24e649d893bb2d5e43c4b5a8ce5239a4f049cd96b11b4236d48e493ab277a522494d517991a2241c9a9506994060284b70906913fe4acc503878d2bd941a6b3281351426280c05095ed2dc21e348b98a072d3647740b189fb20d23bc450c8a7b22f1425e63681c518d545e60509179090e1e34503879d212e53bab4dd69b1405599650995ed2cca281479096e11fde485c28193572ba627fa9abc76325a214c49ab8a18a42f57b490b878d140d485eaf692170faa598cb708a032bda284c90b871113fe054c977963121ba4b8438c870b2cca28147f787b30ec63c8496891c10f3a028409a86072ba657948aa924328e24f5c25c848513f6283c9f7907314225144437883d0fc24bd47ea94b12a9a44ec7c695bd0a863eb4469965f28c5598e90b95ed0faa5b8450195ed1426485c38889ff02a64bbcb1890dd25c21c2c7f79665140a1d8cb408f2125a24704b31861b0f3a281c05081352bca4554a3893d713f6283c8398a11107a52c43f0928f111e4f92b18c71113fe1c2c86e80432c62513c8e189fb00d23d8a977d21721ba5b845018a132bda1c44b328a051fde1d8c79092d11432542c4ae8a0f245245dc8a75217abda59945028fef0f661d8cb4092d128c2185c90b4f77941e36a49198f76a42f57b4b409665140a3fbc3d9876325a2518479092171ee25614503925314265b8450191c125de27fc0a994e301421804ae99359248612e42428a1127de088c7dc92f51faa3f248ec9685246e234c4e795bd23d227348d38fb722564aa28ecc9ff14f6283c8aa804123ca07fc10391d91d9a3d34060945b081e0d4cb2d52ef94263aa4af696812cca28147f787b30ec64b44a308f21242e14ac74492eb24a6561450392ef1d3e51ec6a78d1b19e233643cd8c872dc255bc83891c72d6633a49cc93b127765abc5ea953d298e4384ae5906323924eac9de8e490cae194c7b88a032562310c6308c7921e25ad467291cd27824e6cb588da1290a028430a860126b228446e994d724b2283c6d491bd216236d424393ef0446435c9008fd50d421a8ca9d8dcb20fe4e9cb5690ef1b8e36c46cd92331f934b24aac52019c7656642058f28a9c7280c0a980b3090e46f2977d5ed14f614ac7b89665140a3fbc3d98a130ec63c84b708a0325a247044ae84bd25de1314a71899911b6234446c89ff141e054c7b09269013602cc98d85fd24023f247dd95f12a564c748398a1105a252841aa95e12ae948068f4902f1336480290bcf71140a1ecc5098763143252444ae83b310e217fc91493e92a6223248f4902f28f223f4a819201242e53d27f7d5ed1436149c7f7878d140d3fbe50d852b2bda1e747f793b5142657b438590dd143629fcb328a050ec64b44790950b141e5b8450189ff02a6028409a914f299e4794921918128e245dc21f84452a123b34111805b00c648a489384e122fa44e47bf9433054a0a8c1338a1d28020d4ca368f4d25914ed69da86172db9568e74085132b455b7696895ed2cca28149da83b31432286c7f78a7f0ec6284c790950b141e5b8450189ff02a65b7405081350c0e574c02091812aea47949218a1127de088ca4a8f692452541c9a991392456485caf789cd25924c1c7a6943328b611149c54f69a2ee3da482653b59fde57b4b328a050ec64b445098f212a16283c50196e1243a45dc9da90dd229d4ed6af6879d25a257b4b328a051fde)) (q (ReplayFast.packedGroup 6 0x4874914946310e244e49f68a1b2716487ca7e8ed12802100492092df140a3df488b82672a0d487e9b48409139a4c1ca184f33adc20f741aa8f5500e644a408f90991e665b5aaced59d27e1449e50989f12a16283c90e912724514996acb9264ac974fc486e959ca7e34bac85a8a1313e2586490d96e1026a4fc44ff871111b646c49ca921d2b3e0eccb2553f1942627c409a921b25d642d450180a11ece5864b7095af141e4fc446c921f2bba3eac89890dd25fa27eca538a110f3a1f8489c8a031402054c858878d22e6281c502918128e2257483993e526d2500413a82672309529e500879d27ad42d650187790eca27fc50280a122e55426b708a0304464fb4a845553aaa6281aa83c78d140d3fa61d98a1313e25b847f48a111216541c9a9922b2a8a4a7c85a89cc9e0b284c46d89f12dc2243409a927f26a655144e69679216b273c50d51278766284c4f896e114063fa4508890b2a0e4d4c91595452b12273450389cf0446542694f8a1aa7db1e34a5893ed140d3b36b7096789edf1dacb7083551fd24a7c9a39104ac575b84b3c4fedadc23d541ca8f331fd9523eb7091732ba94bae9758a1313e2486cb708135291e236c3be9229243a542c1d98a0f1eaa2844b158eef9426242c09a8a0301425b84a83935324565514ac489cd140e273c50d96792aee280411192052161523e09a8a0301424bac50989f124365b844ff959d21ba59a4a478a012a16054c50790b1225e509c8f2914f1dde3dbc76682511e0e45dc222958f2a12449c50290b524523c143038f85046644e44ae91172862529c77f8f48ab3b27fc09a8a030142284c4f8921b2dc2567484a912121365754a6d8a01297628143b5950b141e0eb48f28f550bda28449d49545139a59e48528a1b221e2574a9893e9205d4ea65008a1313e204d450190952dc249ecb3c8a1b2a625452890ca1313e2567490d877b2a16283c890879b140144864ff8a03014204d48f28a1313e2425490d96e12242054c9d4922926a642c4502895d24563bbcabb8a1aab3b284c4f8921b14121deca858a0f2b3a1e6c500559d942627c450496e1075a04d47aa8a110f3a242c4ff8041140602848f2877b02a642c477793a9140a3c842f68a072636567450d96d32aee48ac1a9835d26a645dc8cc914f1e1a4d129d4d17313fd4bae50996e1026a4bacb158a1325d6236c4f8813514064ea484a80a124365b849a992b9216e567c50796df2bba582c50883991e663fb4500559fa45604d450180a12dc2567ca2983ad1eaa27ecaa284111422473c4e683cf07b240749f091a8ac1704d4501909526a6284cb7095dd1e6e44741d9960b2892426c9ed8a04a5d74ea409a96e113fe42dc86e87d7282d42de5098a032b5e283c46c89f1026a4ea484a80a124365b849a996df2bba48ac79b8a11076642dca248073140a2804a5d92eb21354ea609a8a030142284c4f8921b2dc228249d488db0e221de490e83b301be569c5028f21140e46cc5088f5507ba4c24507939f26e146ce8b08a130e2204d4b708a032366242c5079353006a56bcaa2901313f54c265009161026a280c0508a132dc23d541ee8073141e4e7c08f9309202d569e09a8a030142284c9d488db13e2486c5048779243a0ecc06f91612b4e1c44b7092eb018e02ec80b92c9245610429d4ca09026a280c0508a1313e2486cb7089ff2b5e283c46c93a9140a5124b6d83b3143644c47d589fb26e228040a990b126ea3dcc50896df12161e748da878d140d3dce5048a030142284c4f8951100e63dcc7908a06a753280c4ff80a122e54bae50180a122e543fe87f92d125d543ee50180a10266458480a910ca6174c2c87d53d19c9a4f449d456838b0e237c9c9561588c65852b5ad1e926723f149355303a606280aad0d5a114114d0e5029343205d5ace5c38b892b9a3ea28e3d1c714015ac680f9280aaa7554c0e44f958f463e52b57c8d113313e567ca946ead5b054c3c88a00ad57282450196e1212a56a650095a92cd2471e5559464a1ef1694b4e9464ac07280c0578039216209248d35253a4a65002a48d21b09025242a8fc0332a3d414e8299602ac8b026c8584f2f94063cbc10e9644a12f31444ff8c75275a425c8ca96caaa4f549c4ff4ecf8f262802891d2e5224650d287cd1252711556e1f6955aa9ab51e4a6a54e1873e53840735033a1623e561338f94ab37280c8de90b12436566cadd520fa2ee236ca2c5527a296549a809d013139946264ff876723be46249075255851a4954852903314354e8e50180f304ce498c2439644a833286c96b962d1232540c85292c728314a765028a1909524a7490552d98f364b629a6c7bd0f764d3287dd0fb1daa39349d493d1274643e296cca0114064b640b18ecea1ab46944fd5419a43645dc4c09418a743074c912548d831a42a2b06d0d127a25834a4693a09dab3b5486a56b9a91a435287cd0f92d715adeb5b90f6a0e341c48e356bbad6e471a831d06318c1439e8318c5ead535aa462f50dfa1be439a9dfd3bf2d7543f687e96aaa1f743ecb565057a0ae5aba82ad0552d6143de87b96b2a38f471cb5950f5a1ea5ad2878d0f12d6954dea9b89fea8f31daca3c5013a02627faa74d4e914093f267e489fca02f405c50953418e164d02965d2d125953d2e7a58a18ada70304b695645ac8a280a8bcd1791425) (q (ReplayFast.packedGroup 6 0x571ca5d8a050ed6536c86e922b2a6a56f493d9353142225ec93295ff251e3b34a268a1b1f825452acbca030276571ca5d8a050ed6536c86e96e127de56f4208841326d20f74b0b9589142259e4acb8a072dbe286c111952925924a3c7a295ff257a27eaadeca13140a1daca6d90dd245654d49a98a1112f655a48ab88d924ca49ac97a89ff2b7a283c94791a72bfe534a8e7cee1216a2824b708a030276426ca6d924721ba4bac26184b7243657548f78a1313fe27c49069095257e4814aee92b9245655145078411082656244e68f55079e281cacb90a527ba28448f08a05239e286c858959b12ba4fbc7d7969525e93b8685a96e11406282409d909b248e437497584c3265e458477091dd0342567c50089ff141252ec50295692725567e50196e1216a491c50492eb09864cbc77081a113fe47748b090dd0276486c9ad898915524254ab195dd24fe567c5074ee1a16a282497584c314064cbc09d80a101c63b24b7092471dc2426ca6d848726ea42c48ad93ef0496464450091b113ce25dc4c48a1b25ea4f3c7d451b1a70209a47ce5191a456282409d96e1248e284c4f88f0b257d42d609a8a13216a280c8c894830f362802a41d1dd02a6058ca4189faa323284c85a92eb098612dc8c891b1121a4e1a8d8ca132322236c38890b50ef627cc97584c31406121c90d96e123624e54aee922b2a8a283c20884132b1227347aa83cf140e407450891cf2162463c78a8223140a26649369346a39f284c501907d015e4a4c99489fb1436410c2bd91cf2bfe52c47e5954923d14e1e5008a1311b61c443bd89f32dc2280c485938714220f7499084112456405a8c8c79b232202845015191a5d612dc26190b5142627fc9c3877b13e61304501848724365b8485891910822104c9b483dd2b1228443ce9173140e28141118fc922b6419c7a291a314364fb4aff887113f6266446c92bca32342c497584b7098642d450989ff270e27cc2608a03090e121490d96e1232228443ce917928a245f4937905f243e3d5a937d3ef0ef627cc9f6926f2bf257fc9c289faa2fb45f4a91517993e6284c90d92eb096e130c85a89ff270e4644508922b140642c49f78a010ef61304243848521ba45e4b6f935324f6283c4bd948f0f1a281c8c0822327164fb493789192bfe510cb5189faa717286c9c5905ea32328044f983dd00e654d408f90dd232259363c68a06a70f28043bd89f324365b84501890b270e4e245088207039e0f747aa879d2c9a105c50791f7280a21cc46c823725263bf47ad8ed91332286c994878d12ba48f450350b5a5d6130c5018487216a04d450180a101be45845098ee323ba06a47784ee3826a280c05080df142659ac0718ec913e65b849ba915b24563b8c9b891b11e16280285ac13525d627fc9b089fb140656bc50784c30142037c01e80e31d9227cc2608487090a12dc90d96e1142623647d593711402054c858937527de456c85a8f0b2bba4374a288251140a54447bd905f24de4c6cb0d895d0bde4114ab0505fadc2286c90f93cf20bd544650290dd1402054c05095112846284483992ab0fc21e74a8f93e51fe246d44be9163140e1ea48a24f0badc24e2448593871e16073c50883dd06a23bdc08f50b5940602843b2917314093d9e3c68a070f3a09d4a0052eba5d63d9c90d96e11406284c4f890b51412491c09d90dd21364fc48938a01297628143b5950b141e3c144ff90af0166026c8508f6f092e526cb324f05942627c446d921d24520ecc78250afa436280c9758a1313e242d4b709247141204ec84d93f12c32449c50094bb140a1daca858a0f215e536c86e8f672c9647740d1815913f63fb450896652c5649942d295ff08e6286c97f902b251e52644ae95292a6242849f48fb123d20e8492f942aac97280c9758a1313e242d4b709247141204ec84d93f1243658648938a01297628143b594db1ece42c49f7964b14225994b15926508e6286ca4c952921424104947564b940627c43b5950b141e28047b782230f26281a893d6e1248e4374504813b142657540ed91ef13fe236c89353f1ac32486c9c080a1260e27349b48aa123ee50040ef826f1f3a280285ac79b142627c49758f672c32486cb708a03140242d49f8950b141e592c38888db245e4e54902921d245248d41d991271ee204ec52c812f02725184851879d0836495c4eb8a0714364a4c85891810432088c8c28a0524da3df413982750e963cec81693f900b6077c0348f7913f646ac88181af2af5449e50989f124524874a858a0f1406449cb228fe8ac9704d45018a0113fe054c90d92eb216a284c4f893f12a16283c7b3964b225e5674059809b046e428424b949b24ba57b43c68f811efa448c503525da4ba3dbc502559dab3a592c5018a0113fe054c90d92eb216a284c4f893f12a16283c7b3961921623ccc5088f071e2a563ca27803913f657fca84878d140d3c56438878d2a12281a783ca1313e228443ce8a0321624fbca858a0f225e27fcb0c96e124560d4c1ae8f0722ee2344a278031007227ecaff93ed14363dec78a902329fa3b44200924125be412c3e39442a0474da44e692810f8e45cc81194429e2b286c1ae83532c3244e490f94fd1da2100492092df143a28147be8f15222d3dee7bd95229e0f284c4f8950b141e0d741a9922b0f3a3c1c50196192dc2) (ReplayFast.packedGroup 6 0x4d943b28a052d361e2c50353ff844e40b29b2d36513e2284a9b2d365141204ecacb83df2dc24ffc20891ef1402280c84a8a0914065b84050917f075a46f488690dd257e283c0ec8a1315765a14b6b8a10a7ff4ffc4f88a12a7ff280cb7093651402282409d922b212a4afca0b51ef9406565c240850724365b849b28a01141204ecaea89ff07be426ca0b8f0f21ba082c50989f111b6492c84a93532202512489c922b23de28142088415052602841d68a0f2d0a284403992712dae4ffc91c8f5d2b6e3c7c76d8f311d96479a9b2ca0126ca42cc9bb813513e6565c1ef96e108220eb4a3b52e3a16250047a892e2a8ef1de4acb8a032dc2283ca3b9101234a27ec77380a1237a47747788a12a6ef280485995971406054c3bc89f31426236c0509376a16704d4b70959721664d941ef83ad082142ce5009597141e51dc50189ff02a627cc8599101226942ce50189ff0eca28140509172a6cb27cc500959707be280c3c68a0726ca27fc3bc956921664404507913713f602bc0b18069285204d4500811f2bf609c486e961d28b944de4ff90b3141e1de42c09136a6cb280c50081532b2e27cc9b287792ad2440489a5365826a5b849b2959707be53f45008355142229b41ae835313e61e3450391bf0ef6280caff90dd21fe41f48bb914ea0fb2814b70959707be53f45008a130ef6280c0a989f322024ddc8d2926920fa02cc94989fb299e4c6c8b695eb2bd143fe5018a0102a6281cacb925b2a5e4402affd6e126ca565c1ef94fd1402284c1aa8a1112160d741a989f30f1a281c8df8a0302a648ac3ce9353251227ecaff952f140a43fc0599293143625743d995eb137e45aaa97d5971402284c5018153140e496c283848b09fa54bc793829f07e20fe4b635365941e27cc3c68a07237e1dec5008a032b2e284c46c910126c946fe5018a0102a6565cad780a12d36283c8d691bf140a512446c8a12a1ff280c85891bd2802122ca488ef32d26286ab52d6a521fd51eea3d90fea5d34ba487f5373a4564dcaaf4c9f30f662574af45025837e4092a79d4610f1a1e74a798a06a1670d548598a10a53f267c3d5916aa16748ac859513793fe27cc915956914261c4480b50b393e642cc509527187ba01cc08f5571942222448b2548394021e749eb5597ab2e520cab889ff24e244dc3be929f14125b84501813b2136536c92390dd2b8e284c4f8920311b649fc4fd962d015e469488693ef2a5a286caa88919140e41747918a052a52180c7d7552da9064a7c504813b2dc259e2ab8d29f14125b84501813b2136536c92390dd2906571c89b95972ae257544fd8a1313e254b45028f95284a4fbc93491dd0f46467c50d910f12ba54d48948a112bfe1694a328fc529aa2514a865129943625743b589f102765b8450183dd22524f9c208909920e60ecc994946507e63f14a2a9623205e26d4b575535940a257450989f121ba443c3b5922b2a6a455c93d8a1127d22464b5a90f6a33f5b84b3c5425ab2e44dca41929f2dc2282409d8a032b8e491c86e909b2baa55c44fd952d1f2a28143b58a1313e2536ca128a1b221e54a42f2919f0f261e8c5039525142257fc97d928f2542411499d8f9f26515496502876b143654a42f2895d13e204ecb708a0307ba44a49f38411213241cc1d99329208a0fcca92962322d2251cb4e899928ca2344b5a519f942627c4915919f217249eaa12ca092dc204ecb3c4f95940a1dac50989f12ae227ecb708a090276280caea909b29b6491c86e95c7237a44348ee87a327de467cb3c87931436281ca948f950446099c2f28a11280257fc97d92c925423e7c99d519f940a284c4f8922b2a6a558c93d8a1111a21694a3296792672467c50d552da976282294fc79b290744dcacb96e1140628048d289fb29062824923813b21ba08148f789ff142615ec4f888db23f64254ab1920525724d4491591bd23d2026c50d9293253e44a4a9654cf9402533c86e8a03013602ccb708a1b25264f3ca7e9029021e50949a082731e2206fc1328031143a442c7a79436a907280c50091371426520cacb80a123794d965018a13290602848de5137ab2e5b8450180a1026a46f4886913726ca491c84d81dd1d9e27c45094ecfa70209a47678a06a6cb1e6c89b56d7826a280c05096e107ba54d489484112132047c1d296d6a26f44dc4f88a12a26f565c50091a513f6574c4ff8a03014246f48ee910d026a5b8489b8a09248e426c9c09095257e43740ec8a1304d248ac46d8a071dce4e4c50293fb26ca55ccabc5137ab2e28048d289fb2ba6280c05091bd23ba04d489b8a1329ce58948cd5597ab2e27c450955979406565c11d91dd1dc242d4504813b239e2804ae3921b2dc2426ca5d8a050ed6536c92390dd25d6130426184871426455c208841326d20f74b0b9589142259e43d190a5140e5b7c50d8a0f221e56f44fd8159257a4b5c7a2803b24c647b400e93f8ab7b2814aff950d28f1455e50991dd14024374915953524f64d4c508897b2ad2455c3c989ff140e05648f089fb14361694b5a9464ac27584c9475597a16a2824501813b239e2804ae3921b2dc2426ca5d8a051dc2536c92390dd25d6130426184851426565c858809b015e27ecade84110826419c9b483dd2592286ca818a1107f6443c4ae90f72d3a515ca8696b4ab7b280c05789fb0276))))) (q (q (q (ReplayFast.packedGroup 6 0x40e450d87b328c255c4855d59714320f3c88892c92dc248ac79b8413141e3d1c83055719426280cacb8a191402054c24296e121f259ec30092f4a0733fdc90c90389e17280c0a995971432121c24296e12b5e4d8405083b1141e27ec07180df1f564dd48ad803d005a43e4785938d24c64b24aac92712ae1528e50094a30f1a1e74501959714325b8424284871402281c10c90ab20c2283c95981531426447487c920b072e4a44b45d68b26f543e681c843d21f14a465018a0704322804acb8a19090e12141cb84bf24c64a449c881cf286956165008a052b0a284ca7789ff0eee52e450195971432121c24296e10f3a1e34503821921565a1c0508a03090e55648c78f3f241a4812a5cc9ff1406565c50c8487090a284cb7083dd14221e34a6b8a07141e08641d590ab241a482c908843b231e44940869434ab0b281450096e12b0a0814a5c878d140d56165018a01140a054cac2969b140d42ae50384a509524494855568b9426237ca6b935314224e24039968aad0f53f420b8a0f072e535cb438a10a9df280cacb8a19090e5b8405083b129de0f3c20b879d1ea1528e501959714325b841e7878d22e6281c04d82372652043488884a9286a482c0e081bb2945565eb708a032b2e0f7c8f783b328de262c4c28abd12f2283c78c8a09027610447aa8a13245655a450888d1212a27fc923909b2baa56bc86e94db140249ccad096ab2cf2286ab55d27b1402284cb55923aab43280c78c8a0902765b848f783b328de2af45078f5514222614acb83df14264254208922b248e437493d956913fe5754500909b11a223248bb95a11e46286c50389192bba459cb0190f713f5495e50192570f6641d278cc79b1e3251bc50988db25955aaeb5a8fbb28c93c663cd8135140651bc50988db140247bc55e8a0f22ee3c6486e914e9e33284cb70959707be280c8f783b328de2af45078f551422242c208835d082e3c649158a010916236c4ff95af10e223444bc898513165aac949919d14364a7ca9795e929e95aae50996e12b2e0f7c50191ef076651bc55e8a0f1eaa284448584112456105c46d89ff02a656bc43888d112f226144c596ab143657aca7a929f140e4accaf4ca052bd21ecca9856aba3de0eccb70959707be105c1fb879d25c551be50180a128de4374b70924728de284c501870b0e2228044ff81532d5646f2965c9ff2ba62802b55c13523de0eccb70959707be105c501946f14261c2c38889ff13ee5aac240921b2452122c50081530f1a281c9598a0512ba286c936822321615aae86e96e10f9e491aa37c13514060284a378a132d5647bc1d9959707be5b84208922b14064b2c84a9352a8df284c8f783b32b2e0f7cb70841128de142c4f89234a8df284cb5591ef0766565c1ef96e1082248ac501848b28de5954508890b13e24d4aa37ca1328de27fc89a96ab23de0eccb70959707be105c2088f192456280c8bf8ee521364cbc0718f011e1e458476495d9143a5a4402d8057140227ec486868526a6261ca07546fadc244d4acb8a132baa28048f783b307be1044915890d13e24d4a9b2d375205144d6b5591ef0766565c1ef96e1082248ac5018a1313ee42549a956ab941247bc1d9959707be5b84208922b142627dc4e59352a42327fc50191dd02c64844a0751ef940602848f789ff2d56236c50956aba3de27fcb558a050ed244d4504813b26ca565c1ef8a032dc251bc8a689c10f462724a2489991e524de49f591392222135a8a6d1ef13fe1da489a8a090276565c501921b090245348f18a1aa8df4d943c98a06ad5744d4504813b26ca5b847918793140d42764f3909ca26b1e6c9b251efa6ca47bc89a96ab142627c450191dd02a605644fd95971412284cb709247034251bcad4890d26755776509815913f6054c8ee95dd238e5ab446c90732266283ca5f8f34a6772824b708a030276426ca6d92472b2e0f7cb3c89bf0f26286c5038f23267654d48ce8414ab535b84acb8a13121a282409d95a9140e3c8c7ca546fadc2280c486813b265e02841d2946f2b52405450387a326f15aae3cd9364a26b284c4f891ef14065b8489a8a13141204ec11d95970902486c0ac89fb02a64774b558a0723c63c8c50d8a0512ba51248ba91db0ed6581a89ac79b26c947be8f79134a33b280c1f983fb265147beacb8a0323de467450988db13e2440292bd2572411467650180a1026a4672904c7a9241146768f78a032b2e1204245921b26ca0f7cb70919d14125754509909b2cd244148fc8a1b24ce25748a689eb140a236484a8f23141e281ca7e960313f65aac85c879124bd47e68f78a1313e2280cacb96e126ca1204245921b07be47e450794fd07ee537c971519da3de565c9b283df1426280c240848b2436467450796931436524450292a30f16281a92fd2e324be4262b49d693140642c4111878b140d46764fb91f8a3df284c4f891ef14125b84501813b2136491c86e9365212a46743b58a051e465a6450355dd94264d4c95c922b2172471c839859f1e69479680493dead33284c09d959707be280cb7080a12d32087412591e5141e2364aee9353232e48ac20a87911ea14676b708a03141204ec84d95970902425492390dd1426080c90d936507be56bc0508a0f21622364aee944926a60e648ce8a0524563fac50896d905261054aad96d6a3df) (ReplayFast.packedGroup 6 0x4f5c93882670f2a281ab1aca0329de282409d963514254546501959714321204243848524365b84a778a090276505c86e909b2baa45445008a132b0a281c8f08a1b13d240cc8ee823b046a05640d187a313f6498450885a528ca556499b94b7260e0e5c1d593a3141e4e0c7815559ab2e53bc504813b2dc23d1caac54b7ab2e5b8450c8a0329de282409d94172066068c9059585140e478450d909b243612048a895d51402284ca5d8a052cf6477486e815913f6121c11d87a324c228442d2946513d252dc0d094db26d20f3c99b93072b6649ec91590ab28b63cb47ba92971f324e3a93dca11142649ec9f287ed2d6956cea778a0902765b847d595b2a4c3565ca778a0902765b841ee8f4724c140ce50180a12b2e2864b708a0329de282409d941721ba12045099585140e478450d89e92436454484d95d5140252ec3d1903314224c3450294db216252dc9f7822304ce4b9ca0092252cf6482c9b490ab20e649ac92a93e524f64d4c8059005205e4ce47db9464a067280ca778a092dc204ec84d80a120655616a778a092dc204ecaea8793140156ce50885a52b6552eea5d8a08a9df280c05094eea66f4da41ee9337139953be09a94eea7ff565c50c8a03093e12749ff92c8a9df284ca77959714325b8450191bd23ba56144ff871123265824b1692050f362802ac2d4ef237a280c0a9879b140153bea778a0514265614acb8a192dc2280c90d8485090227d43cd8a011ece27fc3888761207a47740a7816313f655fc94191fb25ae3ff4507904b223223f41d5902d2a8a53d4aae8a1aa07b284c501959714321204ac289f5216240f484a93891e42512a7b3ca032b2e28642409585142627d43cd8a0102a642c481e938904e61e34503503da60e486c81e8f66a9df284ca77951b237a565c50c96e11ec227fc38891932c124842a8dd6e12b0a565c50c94ef29923cbc964951b245628049b891772bbd53beacb8a1914265b843cd8a0129de45cc4ff87110eee0ec4b26920d2422463c3c68a06ac9b280cacb8a19090227d490d9585260e1e6c50094ef22e627fc3bb8711090e5b84254964d2422237c5078f551422242c3ce878d139a281c9b48f291f9159368c7964cab0b56144fa8a12a5cf0e5c1d18fc8abbf565cb7095dea327565c50c96e114060ec48c94f4794320e5c9058f47082d4d9650195971432121cb7083b1279e4d92ac2c1352b0a1e6c500562dadc2565c50c89ff2c12280c1d8962d265a464c97389faab0b561450995d321a9483e7448a132b2e3a7c72483d907be4b24acc8ea91eee51ea86ad62d21a9582646f9609241d58b64ff959714325b8450180a12bbe0ec48de957f22ee464c8ee962caba75614ae9530da2ee111c9865585826a280c050878d140e284c501959714321204ac2871113fe43743858a0125c2054c38c8707090e486cb7090b12566088c50295af2c621d8c3eb87d50f8e1e74a7994831f9251c44fd8a1120863cac1cb9073229e5004a808417295a099c07a96891e8e52c4830920b25fe283c8bb87e128c6548484f913b249221bc7ff853f0a8640da8a7ca11140627fc970959714324da485593e50fc2283c223914eab5f280cacb8a191402054c858822325c256bc9b09189141e27ec9b483dd2156459450894710fc25332ac2c79b026a2804ac28f0b29721e7450991891406565c50c9257212a1e3450389ff0ec2121cb7092891e524abc4fd51899406565c50c84872dc202841d880e3082e57643ce9400a4af1e3450389ff0ec2280cacb8a19090e284cb7092570f3a4a2479489fb23124abe957857b23f6494c1cb83ab2ab2283c11b823b223a5a2a929c411082e48ac93694f51435495e50195971432121cb7080a10762038c20b92572bb2494aa5cccd9190e3c2c628958513fe4ac4b5496bb19d21d845008a032b2e2864240921b14264724b709369079e0f74a5c8a110f3a1e3467894d717aa281c68d9399141e36a4a9e956f27564ec41d594c718f24ebc94c90f11886339462d91cd18ea4f04b5f905719c252249e693c720aa36846da90d723664e8496492331b3654149e293bf1a9e4f243e5931523a65b2c85f80a129c24fbc8589593240a43348bb914b1fee540c50d54e1ab2e2864501848113fe535c50783ab2436284c48589cd090e5b84a70917722f64d4c777901d24564bd483c915b0c0a47ecb3754e194320eac7fb920b29c2286c89c80352a0627ec9929078a743281c50195971432121c796809b044603bc94b93a121615416acb8a19141e0eac5098a0309020f74508890b1d52121c74f8e492dc256649648f772d4a3fdc90c9504a367280cacb8a190902486c3c68a070f3a0f7450883cf0ec2121cb70932d014246cc8bb938d24c64b2494b922503a64dd2785d5971432280c243878d140e284c5008f0b21321e740509558a133280c0a9959714321214b709099072e48ac20b90f91e8e482a785d585142628043c68a071e161d8ca518a0302a6565c50c8481090a486cb709369079e0f74508879d1216490c11b93ef044651849649111215608143e5903921f20b24a3892d9143659ec932907313f64bd49f287eb251d490e1e78a071406054cacb8a19090a5b84921809b021a4ca488890ab286a43e490a9124a8c3280cacb8a1914260f74508890b079e280478587632dc24fbc11192c92222)) (q (ReplayFast.packedGroup 6 0x1044509851b22ee3ef49b9512dab2e28641d8959729de2824b5b91bd2dc204eca0b9459034644b2888d1a51406565c50c94ef14125adc8de910d27de477409d96e12136536ca0b90dd079e0f64888936728b244e41269177034628144ff939321f62a5430292f4a223280488882231f3944b64ff959729de2824b5b910d2dc204eca0b90dd21364d9c9b1824d225a28128d2d597143253bc50496b7237a477409d96e1282e4374aea91a503b227fc50989fb2c1255fc9c98a051e4653247978a07259255e2b5bca0301425adcb1a8a032b2e2864a778a0902764f5cae384872dc2505c86e95d9141e0eac2088a13245627a43c993530f46281c8bb9558abb3565c50c83b12bb2284ca778a0902764f5cb70909b29763eac50255d9ad6e53bc504813b2dc2105c501959714324f5c24380e32bb21e8ca0056b79406028450993d72b2e2864b708a0329de282409d94172d6e42c40ee915113fe3e3c24095c72c6a486c3c98a071e462814b3c83dd14224da484d94db21ba27a499b94b1260e4e043b396832832283cabf83b10b0a15cc4fd803b29a245dc46688d50d7a59ecaa0944d0c0617dc2f3928f27b24f7c999934ea9a3280ca778a0922a227fcacb8a1927ae5adc7c796e10276505c86e84812b8e58d490d8793140e3c8c50289e9266e4c1c9c09683141e59e49b4909b29b61d9ca0c957f13f600ec85881510762540c0ee83dd14220f3c243848526e65074209914929a20b648f691ab08763d14ab1902d252e20947cc9464ad6f53bc6a893d7141204ec3c98d1b2dc2281c7918cf119b2454462887a317aa54f4a63929913fe28149588c4318b6426ca0b826704ca489463581e118ea3214b5f8ce1279a4f1c9e28a1329de35449eb8a032b2e28642408a09027658d43c98d1b2dc2281c7918cf119b2454462887a317aa54f4a63929921ce27fc50292b11886316c63d96b719d24e649d8939d23924eac9de909b04ca31ac63a90f519ca47349e096c31b4252146ce8db721ae0f3c11191112cf227a48d8920f1f5745444ff87672c6a27a4a778a0902764f5cae396e1282e437446f8fab26c65a0c9a889430d0e47a2b1ad4ef141204ec50d96e12cf24f5e8a889ff1406565c50c96e129de282409d941721ba426c50093d723ba08ec0ec816313f655fcb1a92b5023e4f6c3ca8a05140e4e4c9d191771e8d58d6501959714321204a778a01142658d450d89e927ae058c4fd915113fe486c1ee933714224c1c9929011270158d68a889ff1406565c50c94ef141204ec9eb823b1402058c4fd957f029e5b84a0b81cd03b64774b1a8a13090a426c78790dd1f1628149419393141e45dc46a83ab2aba482c7aa902d0a2a146428d904b28d6104ca7e906b1e2e48ac9b492f106364a029ebca0301424f5a808ca032b2e286424089e922a227fc2bd921b2dc253bc504813b282e437484d9369266e540c9ee906b14094f5e9eb8a111406565c50c84812c6a53bc504813b1402284c8a889ff090e5b8484d94db282e437485893ef202227a4a6b8a0f075659dc20b8411251a4dcc48c9177241a23547a39139049a4b8c83c8a050f2a1d9c8408a06acef45444ff959714325b8450194ef141204eca0b90dd09024fbcb1a8a132436426ca6d9369266e59dc98393dd140e4e0450282230ece53849645011ab2e28641d88a0329de282409d95971432286cb7091e1140e121c808841707ee1e549715011943653bc5049597143242c4500813b2dc240444fd806925d2283c8568ef52592419c7fb82fb05fe4fda974d2e91402286c80889fb00d25b84a778a0902764f3c5019597143242c48a889ff090e4d8c79b96a7215a3fdcb6a4f37ab2e2864b708a0329de282409d941721ba45445008a1313fe237c50d8f8b140a1d9ca0989fb00d2478450390b127de4f5c79b8ef30f2a489279bca0329de282409d95971432286c7c58a0522a227fc35086a30d4a58d4b70941721ba280450988df1e6e4fd49b491e1140e28441058487090a426ca6d92c920ce49b48218ff7093e3db4a1893070f2a4fe480d8ffb0fbe50bc9f98fd3124e24aca5e90c105f20bdca39501b9426237c9fa8a071422452480d901f28be50bc31586291e114ba65008a1b202227ec03496e129de282409d93cf1aa2280cacb8a1923c234647c58cf119b2321c8a88c5113fe281495896a92d7633a49cc93b1273a47249d593bd140e12047548e9f25d24c1484d8299238a4f5c6e98e89282e082c24384851e1e39245d0936501c64dd49f19577018a5acc86c8ff71e9a369c8718d8f2912310c6cf8c5b1b6a31ec86b90f119ca47349e096c31b3636c46e690a71eda3a0486796b91c9a1e5486893f92d9a371cad68dbc9edb3db478d9473a8e641a4a558452a0234da450194ef141204ecacb8a191f16281485893d7142258d4509915113fe121490d96e1282e4374abf93252022283caae901520d6412c9ff902d241a089c964906724325ac4b08506b93fe1d9c8359526a02b5b84a778a0902764f3c5019597143242c42439365202a4dd4abb82ff1fed404650194ef1412565c50c813b142645444ff93d71422486c992957f26d23e2c50290b127de58d4b70909b29b6505c86e88df1e6e4a0c9fa92810cfe407c8179527229240443b3944726ca032c07153d79406280405094ef141204ecb70909b2162) (q (ReplayFast.packedGroup 6 0x594056959929f656fcb0f90c31baa418ab3eca1313d2266c48c927f25722864b04921b09025aea9dbd4dd14123d0450389fd0f42280c550957d21ba54cc500820513f64edcb3e9001140a04fc79153b793fa27eca6e8a092a662804abe820521ba1e845018aa11e82281c9db9001140a04fc7915517aa2e28629dbd4dd1aa23d0468d9533190e2804503956f20e227f43d08cd919d22824abe820518a2284c48288fd2b825aa463c90f119ca4edc9d8939d13963aa44858dd5142226e499f904113f627a44ff820104164374a3f9313277a2f4c5d09381027e4784a0a8f2329b60a2c1378a0519e22ee480c957b2576473494c8e9f0cfe43349e08c432d4a4a0c85f96c318b6283c6d496cb2ada31d4a4491d329025afc86b931519c24f2c9e393c51b3a58fc8298dcd1b92429c98591d12a9e48cc5c395cd2b2a43f299fc9fb29ba2824a998a012afa284c4f4820518a227fc86e8d511e82346c6438a072ade41c4a3f89fd0f4233646749313277a280c5e9933f174204fc8f094151e46536c5028cf1256240649cc96a925324ec463c8c43273a43c462d8ce518ea4734b5f93c119c25b0c9e6956d1b424f1ca4293c521ae3674b1f8dcd2af6286474f83b12cfa242c48288fd139626e45088dd525763aa49c090a70cfe4334b52826f25062ee45078da9217e5b2ca4090531b924c2caa7937f015a121c1ea93fcacfb537450487a114063d04503813f1e462814abd8a190762284c4f489ff15423b9c8bb96092cf64b6c240967c9dcf04fc4ff8a1326a64ae491589191dce3f2c9c9557b827e284c4f489ff11b61da4ada957b26a64ae434e922b23d23b9c8fd533f93f653745049533140255f410290dd13fa1e845018aa11e82281c8008a05027e3c8a8bdca03090a059492d548d940a1294a46500193fe15ec50989e90ece47ec835900111fa266c48c966724fe4ae48bd8a0f14320eacb04967b25b555f6a6e957d267d4b06501809d25814cfea6e8f41140e4cfc5028a0926fa257450c853722fd4df6a6e8a0926fa286429b917ea6fb5374504813f1e82281ca6e89fd0f424cfc9be89e7140a1da49ee941722fe28143b489e714063d0450395331402537450495671426236c98793e9213a486c8a4905d289a180ca069268a7bb282409f917f282e5084509853527ba595a9bec9e713fa53747a08a07267e2814a998a01141227fc9be813f22fe505cafe8a130a6a4f749c0923125994df6a6e8a091e82281c99f8a050ed604fc4fe87a11406537450489ff2a6628040a98f41140e4cfc50294172bfa4df4aea4f418f2a1e3c7a055338f461e7c7a05417941214dca0b537da6fa284c93493e92a664fbca74965caafb2824a6d957d14ba507a99fca09050e4cfc52e9420a5b7486c987848113993d4e50182192b2550e63fc9438a9f753ec5dd4f599eb23d4c20b53dd94262e849be8a6914360adc6a882b3056a536c9688bd313fa3aa49c0930727ba392429b92db2ace3a2450c8e9d123a51ec4a48945128e25745018cd9257656ec4ff8c531f223e5c0a98f6124d2025c05693ef049e09a49bf8fb51f1233c45038d191b4e321ca4996c12b153e5e4fe87a3140156ee66c8a03143227f43b495bb1f2e49a488680ad014e47149bf89fb2ba21e8c50055d1a292236c3b495c117422f4c4fe940d02a605942c095d118a23d0c88a825b0e1233c49a18c8720194f764fe8a05050e1e54503537d942614dc9be921b14d2286ca6d82b725a227f450c895d0a6a4b3498393dd27021daca72910527d221c4a3c530f94321da4b2b52cd94d2286c50c92d129b64b3448e891905660ad415b96bb120a24b498793552b2240fc3af938114061da44858a11120a58644ff95c7140242340a9805f284e3e14b1d8f132aa653fc85e56bb954227329bec9fd26fa2812831d4c7253242fc86f90632d7633a49cc93b1273a47249d593bd2396317463d90f119ca47349e096c31b425214ab68c51212e4eccb5f947d19c246549e693a5209d56365dd958d17714786504813f0a5e4782ae4ca03012e572286cd0d92532310c62d8c75275a55bcb6596cf140d4f56502829f017e46ba8c6d48120a548e650883d506aa0b2c91c563f9b6636c4b1f8d96a38b47148c68a1aa01b346cb6254dda9ba1e744fe4f979f2e2862a40ca071a3655bca4056d19eea4af2adfd18d2d8b436494c90e718f243c467291cd27825b0c6218c5b18ea5afc67093cd278e4f146ce907119d24e649d8939d23924c4c9de8da1290a55b486b8f772d8a56fcb6854fba9f62ee2985ce4926153d06b5b89fcab63242c48695b1190e3d02861ca111122430ab0ac3cd2c2958368489412a1fb371cb6690fd1b865664b06563d942648ac1aa963d22a54bde500806f25ed5706ae0900d140a4f544ff5641ab6259040669028aadb3684ab65141ac3224344858a0114224494037945ca077037c81d80e0a443038491080dea80b15ec01d89faac3f20f4b0f50918af6161c4fd8a0f00764242884d10923d153763cb96b6a5e75adc03492f329b9532e03494caac5345dc9159352a2c34584b1454e5a9ca2862883c2d9220d532ea6583cf01e65012a65c06929964502b35d66b26d55ade50180a12d6d599e50989e92ccd5adeb5b94ef141204ecb7095971432426ca0b91a514024444ae3912d141e0eac91f94fd28b2) (ReplayFast.packedGroup 6 0x280c7a08a070432537450482870efa27a4a998a0126aa48a491790a9139e550cb5d912509fa4b92823ca0f13fe411c24282d71eca420ca0291ecaa5354cc50094dd141255f410289ff283a1df480089fd0f42280c9db8163142627a45508a0526aa257429b8999076621c44398a0f2a52411caaa91b7090a1104508950324d2135c90394b122924fbc9479112aa535074a6e8a092a662804abe8a1313d2400410289ff0efa28144ae899910e6283c43883b326aa14dc4fe87a114064edc0b18201041643747a08a0728264ae49b989252a524494aa384c125824c7c93491bd205a4fbc05a95872d764c6496e961528ba51ac8148017003601648d58f1d1e8a0bb4b218412aa8f537450487a1140628144ae9533140208144ff877d02c6284c4f48f41140e4af496d93ef0442561cb5d91ad25ba551ca2e5587940a274c4ce9586a5b754cc50094dd141208144ff8a130f42280c5508f4124d242c496d930725ca50d4158841308223d149115529a9ba54cc50089fd0f422824abe820513fe28145078537140625743be93b7142627a4550843b257a3dd426b92db13a62674947952927de564aa09d5331402280c0b189ff1e82281c48591df22822844a09843b21215076a998a0113fa1e8450193b702c65374504957d040a27fc50990dd1e82281c50c941d121628448ef917b140a1d9ca0985870762283c8489555087645028bdd53314023d047a98a06a3bf53745048a032a6628040b18f41140e477c5028287043245eca469140a83b537450489fd0f42280c50c90012a6628049db81632afa284c4f4820521ba3d04503941d2cfa4e4ca018a05050e08648bd9049291a579ab3ed533140227f43d093b71e82281c7a9941d13fa1e84501957d21ba53745049533140208144ff8a190a6e59f450989e925724d4c80093b702c63d045038a050ece504c8a4900923d2283ca6b8a1100de4bd4b5d8481209253e41ed945d04e6142a97ac9fd0f422a84a998a0113a626744e78a051406564c9f792f520b64a3c30393dea3d354cc50094dd141228644fe93b70f42280c0b18f41140e0eac9158537140647a4243813f2b9200d48ad90e8a3d3280c05391bca83b53745049533140255f450989e921ba4ae44908a190a6e27f43d08a0320024edc0b1820513fe2a847a08a07152a161c1d88a0f2b222814a0e86b923d25aec2409049236e59d498f945926ce4fbc21d9139222649ac892902d25ba17f4a6d934d09ba5364a338623281547a650289d3133a273c7dd944d23d2416c30191e5251d5646a6e8a090f42280c50c8f41140e54cc5008287043245eca8b90492bcf4494af396baa83b54cc50094dd141255f410289ff152a4374a0e8587141e501450c8a1313d227f43d08a030a6e59f495c9001276e430c0b18a052292564424096bb13a626744e780a7140a280c858956b27de2844b0992f4ab23280c0b180a723794006a998a0113fa1e8450193b702c6486c05391bca187284c4f489ff218615ec80088db0efa56444e19536a003430ca998a010f42280c0b189ff14262a847a08a0729ba282450c853720022814143821924b645ec8c7921b090e0274ac8917711be4a745079029075651a4a8b9124ab231e845018aa11e82281ca998a0129ba28247a98a052186400429b9590a1873d04503953314021e847a98a05140653745049593027e284c4f489ff28a6283c86192830cfe1a44b33961913964bdc1399380a76f53745049533140255f450989e9040a31444ff90dd13fa1e845018bd31e82346c5038c871aa227ec9db853514ba14bc29b82b31d52286474e88db2d4a3f2cb0c890b120a23f44e195b52b82281410c96a9141e56e4a3a937523ba07640e6923928d24f848d791612cd94dd668d8a072ade33646798a0525da2e8450783ad140608648589375015a566472496c4a8eb283c5028a11140655bc0b282cd24b6123c7b29474ab7327fc50c88db0af63e82a3aca051422283c1aa8cf32b82282429b8c5113fe33646a892ed075a5724a3a959921062e8472496c4ad5353746a88f411a3654cc6438a01140e55bc83889fd0f4233646748a092afa081486e8a13276e14dc50c89fb1f9656d4679939927624e74a3f9313277a314447e89052b825aa463c90f119ca47349e096c31b4252145018a050432242c6ea8a11138614d4754852f1d3a5a944ff88db056627a4100820b17a61604adc908317424bb486c96bf19c24f349e393c5205e424ca4f91af2316030cb1f913902ca492c92d886d091e39248e29640ac7f53746a88f411a3633cc4fe87a119b254cc6438a01140e55bc504820518a25704b548c7921e233948e693c12d862f4c50292ed21b25afc67093cd278e4f146ce963f140608644ff909327aa080410591af018643b46e396cd20e233a49cc93b1273a55b46e690a728fe4c4c9de8da1290a435c5098a1911b64c04925886d2b1a4f4cb65918d27a140be4ff85811426286446d94030cfe47a481791532b022564a1c53d1940a424c8d793d5018643b47248dc327a23b527e5d4dd14124edc29a8ea92a662804abe852f0a6e3a74b52820513fe284c50c88db13f627a462890dd13fa1e8466c8a0317a63d04503956f1a36321c6a8927f12323f2c9018ba1270248c472496bb2436251c4a295c123d256ac8668a0519e64bb492d930327f6)))) (q (q (ReplayFast.packedGroup 5 0x4ef49198da9290e531c94c8c5121ce31e48788ceb27324ec49ce8d9f1b6a435c4ff92b11886316c63a96bf19ce47349e096c31b361d747968f252b3239247bb93c5278e4f346708ce319ae4c5439f91d325ae5b2ca0290bf206a039c1a9915aaadb027cabe508ba9ba3544a998c8714023d04503956f20e251fc68d8a09050e33c49d593bd1426281480b957d00d23a7c50c96b70f422f54a9e94c72532422c4ff8c512562439c6218c7918b643c463a8ceb2d7e4e6467393b1239a4e749e096c32ada3684a4290d70276532caed945d1e4a3cb49198da919ae56646cd8ce11b624f346e693c7278a365c6d6809f141204ec14691f707be3aa4b528e492bed51765008069015e058c912826b28b9405e5098a19141e576ea6e8a092afa5adc3d08f41140e54cc500813b0a6e532c88d94151e460e5c86e8205051a2814aed89ff14361d7446f936313d2405a987ca1912ba4c3a8fdc9ff0af61d9c8fd906aaafb53747a08a072afa478450d557d93fa1e845018f41140e54cc50094dd141255f41028a1313fe27a49db8163200204fc7a99593014e514c50291bd141e486c46f91ad14321da49aa51ad941204fc29b91ad21025052800d533140227f43d08a03276e058ca6e8a092afa284c4f4820513fe4374550900122ee236c46f88d51432283c29b83ab2c12482cb2c8485090244e4a81914b2b2228143b3914922825aecb1e89d31f7651343029410ac7b5374a998f411402281c4fe87a12afa43745048205142627a4501900113fe237c46d8a190a6e58242439177141e0eac905913909022a84b2c9503229623549db84852b2228148a4816322825aecb1e899d260e1d9c861928d1e964af47ba91252c6641e49f792daac6728143b3913913fa281c50494db2c665054972946727de08dc88992452c02416ca0593df01ba441ab1eca092c7a536c09f9414ac7b27fc50287671f7651343019410a283284c46d8a1911be283c1d591771e82281c485892d22822844b1e96d0ab2354cc50087a11406058c7a08a072b22545c8a05001aa6628044fe87a114064edc0b194dd141255f450989e9040a27fc100820b21ba3d045039001283a1df4a9482870432496c8588f3d013a4d4cb0c890b11fa2844b0783b310e6283c8ff83550796411c8149413228212c49aa9650ac1f242c50889ff0efa27a4b07958f0986477cb065353aa6628043d08a0302c63d04503925b13fe1df450989e926a64ae49159229133244044e796baa4532464a998a010f42280c0b18f41140e5374504925b04320a1c4f489ff076621cc5079047245214dc82484c11e465aec95e8131260e409497252298f42) (ReplayFast.packedGroup 4 0x54f4a6392991412422c89f9421040a31448738c7921e233ac7ac915f25a22abc4ff8a130a5e286c9878cf327324ec49ce947f26264ef45d08a0525da4f4c86f8c5b18ea5afc67391cd27825b0c6d094850a6a4e0491893371d123a74754947b1c92236c3b990dd2cd64cb4910903b19ae38ec20c95b126e53d66845957d2d6e5374504853722bd422eabe96b71e82281ca998a0129ba282450c908b13f63d644e089cb0a6604cc8f594151e46478c86e82051426536c5028a1b13fe1a2c3ae9283141e0ed41ef8ee7256e45dc46a928d2cf644227accf591432537450485372afa04ec84589fb2d6e3d04503953314020ec488d94151e46284c86e820529b60a3450291fb265627fc50d8919133648344f492c69eb32864a6e8a090a6e55f409d908b13f65adc55787a11e82281ca998a010762446ca0a8f2314264374102828d140a27fc50d868b13d24a0c9c08a0f24623d641378f55266e5004508933523ea242cb148f46a11755f4a6e8a090276422c50c94dd141214dca0a508ba116284c7a08a0729ba28241468a1b13d20a1c6788a0505120a2c80b9533140255f40348e9f14325adc3d08bd5155e54f4ab78d1b190e354409d85372996446caed83ab21ba082c102956d23ee48949b4850904de540c75493812d4a47ec838947f2756)) (q (ReplayFast.packedGroup 2 0x236cabe96b70ee643749688aaf0a6e14bc90e8a1b0c324d6c7d0932724fd4706abe96b7211654cc50094dd14123d04503913f284208144ff87731426457c8e092d1155e1e8429a938124624cdcab78a0f25e64d8c8fb935b0e72447aab7d4dd1aa23d0468d9533190e2804503956f20e255f4b5b87a117aa) (q (ReplayFast.packedGroup 1 0x457ca1092d1142608144ff877311b6470426383b3243947068e0908b1e82281cabe96b729ba282489f942122be422c509953314025374504820513fe) (ReplayFast.packedGroup 0 0xabe94dd141204ec7a08a072afa5adca6e8a09211644fc55795331402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000100000000200000000000000000010002000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000100000000200000000000000000010002000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000100000000200000000000000000010002000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 97, 112, 189, 224, 253] 0x2000000100000000200000000000000000010002000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
