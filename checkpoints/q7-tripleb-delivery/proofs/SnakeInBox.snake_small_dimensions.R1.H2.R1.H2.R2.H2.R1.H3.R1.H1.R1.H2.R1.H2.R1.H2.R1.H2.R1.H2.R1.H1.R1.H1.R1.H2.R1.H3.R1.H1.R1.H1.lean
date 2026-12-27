import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c64869)) (.fork (leaf 0xea19422825) (leaf 0x146685286))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xe2dbe37a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x14227c4e89b)) (.fork (leaf 0x19623c45883) (leaf 0x63e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x113e2043e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2102202402803004)) (.fork (leaf 0xe21bc3582f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12f82e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc8589310)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12f65727a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d21c434867) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xeedd63aa)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xb8569236)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x139842)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xda19416825)) (.fork (leaf 0x1021e43a869) (leaf 0x152874))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10960b264)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x124898)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13ae6e4da)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce1dc33847) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe7dc8250)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738e3)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x118e2a26c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x102dfe3fa)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x122894)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13f8ce)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7)) (.fork (leaf 0xf61bc35863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12d8aa)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc157b2f4)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x126e4648a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xf61cc2d853)) (.fork (leaf 0x20220430841) (leaf 0x15687c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e615266)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdd5b3364)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14167b284)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 15 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 33 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 12 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023c4778b1)) (.fork (leaf 0xd219c31847) (leaf 0x14968b288))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1288a0)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1368bc)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14620c11803)) (.fork (leaf 0x1de1bc3584f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xffdf83ee)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x121812)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13365f27c)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21a432829) (leaf 0x1498e2))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12c828)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xbd5732e4)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13a8c4)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1622bc1882f)) (.fork (leaf 0x104a07) (leaf 0x154878))) (.fork (.fork (leaf 0x103145) (leaf 0x1338b6)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xdb5af24a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13de74282)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 22 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 37 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 26 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 40 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xeb5cf252)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb4561234)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x11c63126e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf21d42a835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x105e04262)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x123896)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13866927e)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x6604c)) (.fork (leaf 0xda1ac3282d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xfadee25c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc4d82302)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13c848)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15224444809) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110e1a432)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe05b924c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x143856)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 2 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 30 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 24 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3345686d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x148689288))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe3dc037e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de39c578a7)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x114e22442)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xde1ac3384f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xfedf63ea)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xca58d240)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x104159) (leaf 0x13165b27a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ee39c6b877)) (.fork (leaf 0xe21a432849) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xf0dda256)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba56d236)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x101153) (leaf 0x12263d272)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xee19c1b827)) (.fork (leaf 0xfa1ec3585b) (leaf 0x153876))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10a60d264)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd95ab248)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13be704de)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 28 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 36 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 32 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 25 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe95cb252)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb255d2b8)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11a62d26e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea1d439865) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x103e003fe)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd1d9c336)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13766727e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x5602c)) (.fork (leaf 0xe21b435865) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf8dea25a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc357f23c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x128e4a276)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023c440871)) (.fork (leaf 0x14624c41803) (leaf 0x15787e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10fe18268)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdf5b724c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14267d284)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 30 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 23 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ce1a433847) (leaf 0x14585a))) (.fork (.fork (leaf 0x720d412815) (leaf 0xe6dc6250)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c6b8c7)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x117e2826c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x15222414809)) (.fork (leaf 0x1021c434851) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x101dfc260)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xce595242)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13466127c)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c460881)) (.fork (leaf 0xf61bc3686b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf4de2258)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbf57723a)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x125e44274)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xba15426845)) (.fork (leaf 0x2022043e841) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10d613266)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdc5b1360)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13f677282)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 15 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 29 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 26 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 12 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xd219c32829) (leaf 0x1478de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xed5d3254)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb6565234)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e635270)) (leaf 0x3943a86d0ce1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea1d432835) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x107607262)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd5da4246)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x139e6c280)) (leaf 0x1101d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x72064)) (.fork (leaf 0xe21b43282d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xfbdf03de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc6d8623e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12ce52278)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2d44e895)) (.fork (leaf 0x1922a444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x111e1c436)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12781e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x145683286)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 31 4 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 39 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 27 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x144858))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe35bf37c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec4f89b)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114621440)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2402803004003004)) (.fork (leaf 0xe21bc3382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xfe5f525e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x120890)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x13065927a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf21a433829) (leaf 0x1488e0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12b8a6)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb956b236)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12163b272)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xea1941a825)) (.fork (leaf 0x1021e434859) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x109e0c264)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xd85a9248)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13b66f4dc)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 14 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 36 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 2 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 32 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 25 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x129822)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb155b2b4)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13783e)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xbe13c0f80f)) (.fork (leaf 0xea1cc32855) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1035ff3fc)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd159b244)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e6627e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x4e01c)) (.fork (leaf 0xf61ac3182b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf7de825a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11e88c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13b8c6)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xd219c32863)) (.fork (leaf 0x14622c41803) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x134838)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12689c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x141e7c284)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 23 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xee1a433847) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xe65c5250)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5b8b3)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11762726c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12222408809)) (.fork (leaf 0xde19c2782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x130830)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xcd593242)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x133e6027c)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023f47c881)) (.fork (leaf 0x1d21a432849) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf3de0258)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11d80a)) (leaf 0x3283505a09c13025442014)) (.fork (.fork (leaf 0xea15429815) (leaf 0x125643274)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ce12266)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xdbdb035e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13e675282)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 37 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 74 [76, 78, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 33 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a875)) (.fork (leaf 0xf21a433865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x12a8a4)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb5563234)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xe214427811) (leaf 0x1388c0)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x4207c0e81b)) (.fork (leaf 0xea1942a835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x106605262)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd4da2246)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x140850)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x6a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfb5ef3dc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11f88e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12be50278)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x15226444809) (leaf 0x2b5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11161b434)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xe0dba24c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x144e82286)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 27 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0xe45c1380)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec568ab)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x115623444)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x11620c05803)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xff5f73ec)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcb58f240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13e8cc)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x110a1f)) (.fork (leaf 0x1d21c434865) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf1ddc256)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc5712e0)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb215429815) (leaf 0x12363f272)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xde1ac1782b)) (.fork (leaf 0xf61cc3585b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ae0e264)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12581a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1418d2)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 28 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 32 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 25 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea5cd252)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb355f2bc)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b62f26e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a2540e815)) (.fork (leaf 0xf21d432855) (leaf 0x150870))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1318b2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd2d9e33a)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e6827e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x5a034)) (.fork (leaf 0xfa1b435865) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12e82c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc3d802fe)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x129e4c276)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023f44087d)) (.fork (leaf 0x18628c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd212422809) (leaf 0x110619430)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdfdb824c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x142e7e284)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 30 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce1bc33863) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe75c7250)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11862926c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1025fd3f8)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xcf597242)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x134e6227c)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x5)) (.fork (leaf 0xf61b435863) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf5de4258)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc05792f0)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x126645274)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xea1942a845)) (.fork (leaf 0x2022043c841) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x10de14266)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdcdb2362)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1428d4)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 15 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 29 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 4 5 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 26 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 12 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21a433849) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xee5d5254)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x11b806)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f637270)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1328b4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd65a5348)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13a66d4d8)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7506a)) (.fork (leaf 0xe21bc35867) (leaf 0x14c868))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xfcdf225c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc758730c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12de54278)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x13623445883) (leaf 0x2bd))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11361f26a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe25bd24e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x145e84286)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 10 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 28 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c54869)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x146685508))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xe35bf24e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17a2ec4e89b)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11462126a)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x610a212422843084)) (.fork (leaf 0xe21bc3384f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12f8ae)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x120810)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12fe5827a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21a433849) (leaf 0x148860))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12b826)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xb8d6a236)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1398c2)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x1021e43a839) (leaf 0x1528f4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10960b414)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd7da8248)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13b66f280)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 25 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce19c23827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe7dc838e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb0d5a2b2)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x118e2a452)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xda1341680d)) (.fork (leaf 0x1e61cc31833) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1035ff260)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xd0d9a244)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13666527e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x87)) (.fork (leaf 0xf61bc3582b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf75e725a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11e80c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13b846)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x20238440861)) (.fork (leaf 0x12622c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10e615428)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12681c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14167b4f4)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 29 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 41 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce1bc34867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe5dc4250)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc5a8b3)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x116e2626c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18620c21803)) (.fork (leaf 0xfe1bc3384f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1005f93f0)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x121892)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f4bc)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d21e434865) (leaf 0x159eac292))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12c8a8)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xbdd742e6)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124e42274)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x720dc1a833)) (.fork (leaf 0x1021f43d86d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10c611266)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xdbdb024a)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13de744e6)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 29 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 22 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 37 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 33 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 26 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 40 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xe21a433865) (leaf 0x15069928c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x12a824)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb4d62234)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x138840)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13e25c0f817)) (.fork (leaf 0xfa1d432835) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x105e04406)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd45a1246)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1386694d0)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x6704e)) (.fork (leaf 0x1da1b435865) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xfb5ef25c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11f80e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13c8c8)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x19224444809) (leaf 0x2b3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11161b268)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe05b9370)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x144681286)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 1 3 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23bc738af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x148689510))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe45c124e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1622bc568ab)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11562326a)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xde1ac3382f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xff5f725e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xcad8e240)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x108159) (leaf 0x13e84c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023e47a8d9)) (.fork (leaf 0xe21a432829) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf15db256)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbbd702de)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb215429845) (leaf 0x122e3e272)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10a60d418)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xd9dac248)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x141852)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 28 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 37 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 32 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 25 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14685c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe9dcc252)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xb2d5e2ba)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x11ae2e26e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba1540e815)) (.fork (leaf 0xea1cc2a835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x131832)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xd259d338)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1376674cc)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x5702e)) (.fork (leaf 0xe21b43584d) (leaf 0x14b866))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf95eb25a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc357f2fc)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12964b276)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023e440879)) (.fork (leaf 0x18624c41803) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x110619268)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdf5b736c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xd219431845) (leaf 0x14267d4f8)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 30 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce1a433827) (leaf 0x1458da))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xe6dc638a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a8d3)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x117e2844e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19222424809)) (.fork (leaf 0x1021c428831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1025fd260)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xced96242)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x20238460881)) (.fork (leaf 0xde1b43582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf55e3258)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbfd782ee)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x125e44486)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xda19426845)) (.fork (leaf 0x2022043c871) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x10d613424)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdcdb224a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x142854)) (leaf 0x3c43a8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 29 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 33 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 12 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d21a433865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xeddd4254)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb6d66234)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11ee36270)) (leaf 0x10f1cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1422741081d)) (.fork (leaf 0xf21dc33837) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0x132834)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd5da4346)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13a66d280)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x73066)) (.fork (leaf 0xda1942682d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xfc5f13e0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc758723e)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d653278)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3544e895)) (.fork (leaf 0x11e23445883) (leaf 0x2bb))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13583a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12789e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219422825) (leaf 0x145683504)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1448d8))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe3dc024e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2d4568a5)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x114e2226a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1bc35867) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xfedf625e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc9d8c240)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x130e5a27a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d21e434867) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf05d9256)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb9d6c236)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x121e3c272)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xca15426845) (leaf 0x109e0c416)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd8daa248)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13be70280)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 2 6 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 32 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1298a2)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb1d5c2b6)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1378be)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xde13c1780f)) (.fork (leaf 0xea1cc32835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x103e00260)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd1d9c244)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x136e664ca)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x4f01e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf85e925a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc2d7e23c)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x128649276)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xda1ac32863)) (.fork (leaf 0x18622c41803) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1348b8)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdedb624c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x141e7c4f6)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 30 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 23 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xe65c5388)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba354668c5)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11762744c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1322240c809)) (.fork (leaf 0x108a0f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1308b0)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcdd94242)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x133e604be)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023e460881)) (.fork (leaf 0x1d21a432829) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf45e1258)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11d88a)) (leaf 0x10f195)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x125643484)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x20230440841)) (.fork (leaf 0x2022043f841) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10ce12422)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdc5b124a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13ee76282)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 15 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 29 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 37 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xd219c32849) (leaf 0x14785e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xecdd2254)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb5d64234)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11de34270)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea1d432855) (leaf 0x151872))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x106e06262)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd55a3246)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1408d0)) (leaf 0x3b03e0700d91a83204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x6d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xfbdf025c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc658523e)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12c651278)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x19226444809) (leaf 0x2b7))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x111e1c268)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe0dba372)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x144e82502)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 31 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 27 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x128820)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13683c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12620c09803)) (.fork (leaf 0xde1ac2782f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xffdf825e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xcbd9031e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x132e5e27c)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21a432849) (leaf 0x149862))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf25dd256)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbcd722e2)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x13a844)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1622b41882d)) (.fork (leaf 0x102a03) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x102145) (leaf 0x10ae0e41a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x12589a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13d673282)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 25 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xeadce252)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11a804)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11be3026e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xea1541a815)) (.fork (leaf 0xf21d432835) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x105603262)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x123816)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x137e684ce)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x5d03a)) (.fork (leaf 0xda1ac3284d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12e8ac)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc4581300)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a64d276)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x13224444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x110e1a268)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdfdb836e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xea19431845) (leaf 0x142e7e4fa)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 30 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce19c31827) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe75c738c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x118629450)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xba1340e80d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x102dfe260)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x122814)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e624c2)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x85)) (.fork (leaf 0xf61b43582b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12d82a)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xc0d7a2f2)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xea1742a815) (leaf 0x126e46274)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xde19c27847)) (.fork (leaf 0x20220438841) (leaf 0x185703604))) (.fork (.fork (leaf 0x101147) (leaf 0x10de14426)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdd5b324a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x140e7a284)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 15 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 29 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21a433829) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xee5d53a8)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb7d68236)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x11fe38270)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0d416825)) (.fork (leaf 0x1021e43b859) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x108e0a264)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x124818)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13ae6e280)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x79072)) (.fork (leaf 0xe21bc3584f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfcdf23e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc7d8830e)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13d84a)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be35c4f897)) (.fork (leaf 0x13623c45883) (leaf 0x2bf))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x113e2026a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe2dbe24e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda19422825) (leaf 0x145e84506)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 31 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ade7338a469cb339645184eb59cb228ba759ce5914593ac672c8a2a9d5f39645144ead9cf62882755ce6513913aa673289c69d4f39944e24ea59cca270a751ce71134d39ae73589969d4339ac4ca4e6d9cda2622730ce6d130d39d64bc8e751cc225aa74fce7512cd3a7643187249d37218416e4e9990c2018a74bc85d008d3a561d688769d270b2443c4e9190ca010c0774e8f90d61224248887b1d1b17bc31f4e8b8c86179c3144e898212219a743cb630e462d92742cb411c822d0a741ca330bd228d2740c1d710d539fe43381051a46042a73ec1ad0c55374643883011a5a0c2272ec99f1342395e2a7855110da026c43a4e59944a38fc5134e6794862914731ce630bf205c443d4e6382de21aa72fca33118628d272dca511c8e294a734c57710dd39e65088a0f13c622ec4f24dcf93f203f44fd4e7b9cf6282c4fc89fb1cde39ec7398e651416373c4dc89c913b639ec7328e711416373c50689f113e6278c4f289d7138e39e44db4e6f939a22e44e74dcf93f627e44d788b3136139ee73d8dcf1cca272c73989bd1cde26b4735899d1cd2396c72f8e631cce396472b8cff19fa24b272bce571275396672c89489ccf399c4a94e639cc6258272fce5f12e1396e72d89809cd339a44c74dcf9cca39cc7388e6b1cda277c4f089cd139e27244dc89bb135e26c44d489971312373c7308e5d12d225ac4b289591ba2255a6e7c97912e625d40818dce9cf739947398e7113ea27dc4f189e51cee276c4e489bb1cf3269c4cf88ad134139de4f289e3139a22dc4e74e759cea255471d89569ceb39744ac4dcf8b4e219a732c9bf1c8a2702739ce711cde26aa738ce711ce639947308e5d12f625f44ba896912d625944ac8dcf12ad39ce736898a9ce339ac4cc4e6f9cde39b4734898c9cdf39ac4cd4e6d9306390c4c24e6b932238f44c94e699cb639944bf4e5b9cbe396c4b74e5f9cc6397c4af4e639cce398c4a84e679cce39a467e8cfb125539a672b89389ccf39644a34e659cb639844b64e5b9cbe396c4ae4e5f9cc6397c4a74e639cc6399467d8cf91251399672b89369cc739644a24e619cb639744ad4e5b9cbe396c4a64e5f9cbe398467c8cf7124d398672b89349cbf39644a14e5d9cb6252c72e8e5f19ea33cc4914e5f9cae24c272ece59127d396e72d8e5d19ee33d44924e5d9cae24ca72dc9411cb3218449e4e5790ba24ba72ac00911de002a729c00911da002a728c00911d6002a727c00911d2002a726c00911c6002a725c00911ae002a724c0051136001a723c0051132001a722c005112e001a721c005112a001a720c0011126000a71fc0011122000a71ec001111e000a71dc001111a000a71cc86310be221a71bc86110ba221271ac85f10c6220a719c85d10c22202718c00b10b60022717c00b10b20022716c00b10ae0022715c00b10aa0022714c00b10a60022713c84b00153896409800a9c4720440054e21901e002a70fc7d3001538763e8800a9c371cd40034e198e66001a70bc731000d385639780069c271cb40034e118e56001a707c729000d383638a80029c171c4c0014e098e22000a703c70d00153816385800a9c07180c0034e018c02001a6ffc5ff000d37f62fe80069bf717ec0034df98bbe000a6fbc5dd000537d62ed80029be717640014df18ada001a6f7c56b000d37b62b480069bd714ec0014de98a72000a6f3c5370005379629a80029bc714cc0034de18a62001a6efc52f000d377629680069bb714ac0034dd98a52001a6ebc5030005375628080029ba713fc0014dd189fa000a6e7c4fb0005373600384f90009372e00384f70009372600384f50009371e00384f30009371600384f10009370e00384ef0009370600184ed000136fe00184eb000136f600184e9000136ee00184e7000136e600184e5000136de00184e3000136d600484e1001536ce00484df001536c600484dd001536be00484db001536b600484d9001536ae00484d7001536a626a80089b4f134c0044da5898a00226d1c4c30011368626080089b3f12fc0044d9d893600226cdc499001136661e880089b2f0f3c0044d95879a00226c9c3cb001136461e480089b1f0bcc0024d8d85e200126c5c2ef0009362617680049b0f0bac0024d8585d200126c1c2e70009360617280049aff0b8c0024d7d85c200126bdc2b5000135e615980009aef0ac40004d75855e00026b9c2ad000135c615480089adf0a9c0044d6d830a00126b5c183000935a60c080049acf05fc0024d6582fa00126b1c17b000935860bc80049abf05dc0024d5d82ea00126adc173000935660a280009aaf050c0004d55828200026a9c13f0001354609e80009a9f02e40024d4d816e00126a5c0b50009352605980049a8f02c40024d45815e00126a1c0ad0009350605580049a7f02a40024d3d814e001269dc081000134e603f80009a6f01f40004d3580f60002699c077000934c603a80049a5f01cc0024d2d80e20012695c06f000934a603680049a4f01ac0024d2580d20012691c0670009348601580009a3f00a40004d1d804e000268dc025000134660028023000d345e0028021000d3456002801f000d344e002801d000d3446002801b000d343e0028019000d343600080170005342e00080150005342600080130005341e000801100053416000800f0005340e000800d0005) (q (ReplayFast.packedGroup 6 0x33c2be88649b9f269c4dd8dcf139e27345088a0f135e26c407d859910cd373e4e489b7138e27744f88dcf140d3aa675489d71d5a39e44f64eab9d5a39e475589f1141239ec5114e5fa01e29aa80cca7f14fa40645368e5f14dd406675a8a3d1d7a3b14736d00f14d13ad675a8e6d1cd6282480c8eab13e539b650f8e6b140627e44fd8a1d142222f45074e6ba03227bc4f68e77203b3a9c4e950199d4e3aa44ec4ea79d4e406480e8e6b1cda406c73a501da022269280cd0091369406e439901b2032219c4ba852712e5406e435897500c225ca80cc9731f4625d280bcb331c962cd280acb711c922dca809c8772026219c61b83c51871404e61b87cf18713f9643c8c991f52326a79dc8791e76330c7f28cc09e773cec43f4ea399c2394c6714e5d99d239546754eab9d52277475590091ce626e2754cea91cba40447514e5da01226da808c99f2022267c72e8865012e2682808c86d134239747838864a01f297c8078a5f10de183c530500f90d229840c9887c9d0f21cc5b28b631d0e0b6c43d500d90f20f54782500b95ca0a1c5735009935e3d6c4d85007941e2844802c5d70ba238e2801c08d01054006284858c9abb21ac0eb8d5d03b53ffe7228e369ffb143c3154ffb8bde18f27fcc7bf0f76222a7c1c865075a0e8c7c18ee69fef31f42268c7e9feb31f42208c7e9fe7378c71c4ff190ea3fc448e878c9fe31e1443a4fef840622226fdc86b1f4a37ec31d4fed90d61c1c2f88fa49fd721fc40d891d10453fa64368d3d1a8208927f3c86d1a9e35241124fe5895221e27f1c6fd0b693f864398ed31c6e014c78a4fdf8c4a21a27eec60f10dd3f6e2e08e389fb308141038e329fab21c41848dd110f210342028d8d1fa93f5e76d803b01e13f566b38e369fa71ba414888689fa311ac23a88889f9f1b7c36e86e310ca21a401f80f09f9b164c4324fcb84ce05541154fc981e603e43728fc7807e21a27e2c86d096209ac1134fc3840e020a7e0c87908e20f742024fbf880e3ef621b84391c6d3eee4398319063a22943e788669f731d5c3af8e389f6f3b4c1814fb58f0e21d27d9c25904be357c7d8c2691c6d3ebe04a80ee9f5b0a543654fab90da089445482289f5311cc43e4fa782ae3c7a7d2c63710d53e8e02f88729f432f6c3ba8bdc9f3f150c2c64f9d8cce198c4454f9b8cca19ac4454f9990d621cc7a9848f1e860c540eb8d7f1aba38da68dc86f0c161a2c3654f93907a3c0c43d4d1d806200bc4328d1d10d23e4c7c6c86f0dca3e327c9c87d10d63e4c6968d1b1ea53cee6608cc31e7620c443a4f678d761ae44454d1d9a3a346c6948f931eea219c45881089e2f21bc3728f169f27346c68f8d2b005e00c44348f9310ca21bc3728f8d1ece21ca7cbc63f11ee18f27cac86f0df61a143674f9390ce21dc1df88729f231b943654f8f8f5a1ea471c4f8d90de18242b886fd0d993e2e25a83689f13231c0ee4f878ae21b3a7c2cf2d10353e0e2a488749f030c5c4394f7f95362ac27becae504da2b9a7bdc83d0eda3de63908f778f3623fc3ca4f75821a219a7b9c86f0c121b4a7b8c78f10e9379e2b08de71de93dbe22988889d1f123c7474f6d87aa21e27b5c87b107a3bb43fb4f69995a393c6574f6790d63d9c46381dd091e21f27b3cf4310f93d9663e8c7f1002200c71c4f6390ce0a7c0874f61821e219a7afce390e361e3a7aec867116204227adc0a50ace219a7accbd917d93d5e6218e4d18893d466668f509eab3b8c3ca4f5390e6123c18b4e519ca2335a7a8ce5119a93d167a288749e43181c2f98efe9c1b38347904f4f90ca1b942b8858e9c1f21c47078e110e9d3d3616588789bfb21a43128dfd0c453d2e43d87f512421fe27a4c56f0a793d1e439848f06313d161b688dd06dd3d0e435848f1ddd3d06322864911153cf67278f3c9e7f31f421d8c7e9e7b11a4219847d09393cee66084b7198539466688e5119a53ce62fb87f29e6f122443d4f358d1a1a2c71a4f339dda206a796c76f1e593c9e79388649e63219437285710b193c5e3048f169e5f133443b4f2d8eda38d2795c1e110d53ca631b890b0c713c9e2c689010b153a6e74d8f258e4621ea6f8cdf11c713c8e434862312161882790cdf51c693c7e20488dd08153c763cc891f0f253c6e0b6848b03c53c664048f0910f13b9677288749e2f1a143684f1590e63c4c46f83169e270c6c4394f118d0a21fa787ce51098d3c360af88789e1739441c084c69e130f542334f078132154c43a4f0590f210142068d67086e38da781c86b02da122c7404f0190d2144c323862a9c271e4470987969dff38fc33e85e50bc13bf60b684249df7058c1314ef98cba198c7714ef78e421e4277ac79912321e5a779c83d0ec61e42778c6071dbd3bbe0ed886a9ddb1f5c3ec8e349dd70d0419e87911dd320f443f4ee78b222192771c79f1dc53b9670a878b1dc71e8c71c4ee18b2a219276fc5f30fb2178276ec86b0c82242431d4edb8226045471b4ed984c6232412f4ed78756219270ac8750f0e38543c54ed5867e0cec7194ed386420c9c71b4ed19c7a0d8c1a980829d9f33c46804e859d0a2d32766ce8516953b2e7428b489d933a145a34ec79d0a2d1272dce5b14b93b1672d8a5a9d87396c52c4ec19cb6295a75fce5b14a9399e7338a4e9d7b399c5264ebb9cce292a75cce671491) (ReplayFast.packedGroup 6 0x2afc8adcaaf22b32a64757ca851d6f403c5384ebf942a4022807cfe5201e3afc75b8a3714263aba807d00f14c53f964fe8ea393a2279a752c9651d4939764b18ea49d9f3b3c72e8ea319cd397672e8cee9d9f3b3c7f28ea319c93f9672e8cec9ed33da46558fe519413da67b48cb4a037406c6548fe5193d406e7b48cb29d3f3a7c6538fe519393a7e7b48cb09cc339848098c409cc33d5c6264ea19d42404c61f4ea19eae312a808d011202630ea808cf57188d3ac675890111d0e2dba808d01516f93ac65bf8b889d733ae47588e8716d93ac680a8b7a9d732dfc5c34ebb9d763ae47438b6a9d7340545bc4ebb96fe2e12761cec31d763a1c5b44ebba02a2dda761cb7f17053a167428ec3206e2cc2761d017167d3b367668ec3206e2cba761d01716793b2e7658ec3206e2cb2761d01716753b267648ec3206e2caa761d01716713b067608ec31d6628ec75d4ec1a01e299a804d0091d823ae47588a38a013403c5324ea59d4a40248088ea11cc23a7c80d51579e1a21b28aac517209a21928a9c3e110f14546651902b19493a566168e951855453e3e78867078e21ca73bc4a7097212d473b4f879ce23e1a7e1ce3d01463f0a8a6ce3f032a05a40a3514b9c7a14fc29e4ffb90d6190c7fd51499c7a0224041502790f220cc417902708193ff643486471ff9451e71e80bd0146020a7e5cfcb10d9451671e8fc29f4f21e421c8fa69f3f21942b98f9ea28738f47a44efd907a21ec4218efc9d173a2c4344edf9c7e3b7a778ce3f1de1450632881fd1422283c2e485c7207604c4432513f90ca163c47d8ee0a27b21e46c28d8d081144ee43481b5117e06da7aecf5d1ee93c7e78f88789e431f6479051398d9a21ba89bce45017544d631d886aa26719044355131884a21ea897c6a910d9392e725870ea25b18f4435512b8c7e21aa894c62b10d1449e1b48874a24b390438b51238fea21ea890c7fb10f5447e3fb887aa23b392439b511b8fe621ea88cc0f310c9445e1cd8876a22b163443251138b162192888c58f10c9443e367886ea21b1b2c437510b8f1a21d2884c78910e9441e72082b6a20b1e2c43a51039c9a1f52880c22510d943fe2028878a1fb38fc0a350fb844621b287cc36710e943de1b58874a1eb0db443a50f386e221d2878ce4d07a543be7238604a1db38f404150eb81da2192874c0f710c9439e0778864a1cb03c443250e381ea2192870c30110e1437e71d802ca1bb392417a50db881a21e286cc40310f1435e2048878a1ab101c43c50d3881621e2868c42710f5433e217887aa19b10b443d50cb885621ea864ce47030d431e727849ca18b076443550c3837621a2860c1b510d142fe7218078a17b06c443450bb836e21a285cc1b910d142de233887ca16b38fc2f050b39c960aaa858c22110d942be115886ca15b08a443650ab844e21b2854c30910e1429e1838870a14b0c0c43850a38c4e21a2850c62110d1427e3148868a13b1d3c438509b8c4621a284cc75110e1394e729884ea12f1d544385095863a21ca849c31510e5424640f887ea11f208c43f4e559caa2142846c81b10fd422e368886ea1131a9c4365087904a21fa842c82110fd420e40e887ea103041c433507f820a219a83ec5b910cd41ee71e853ca0f316f443350778b6a219a83ac5bb10cd41ce369886ea0df16dc43350718d9a21ba80ec6c910dd39be21e844311114136021804110e2146c4344eb39d66413450c8a1b1422283c73c8e6f209a286473c8a0f1422286c2e389fb13fe27a480e89cd1cd2273a737c865023627e44ff89e9203a27344e78e6b819221da826d04d1cd627ec4fc8e6f1cd627e4838904d20de40744f589d11d4a40248088ea11cc2406c74f896311422592838ce6b13f2413443289e513d241bc80e4e6f93c627a4737901ca0df273406189cea0db30147c78c06a0d721bc365890f0d9d41a643786e51a35419e0d98868a0cb21fc41f86851fd5418e06680cb1c6541864348fdf1bfa417e3348ee2a0bb21ac0ca81691d01416e43285151e9d416654a864b152d415e1ef8e329e3734cc6938f1aa0ab042c4334e8d90d6190c7464dfb90d63b746fd86471c71414e3d887b511154146233887ca037406c4bb4e6b9cd6280a79dcf3b198d413e79d8cc4a09b39ac5025011a022268a804d0091365412e3a98870a09321b411388c50455411e2498483111141165da8329176d400e71e833f2005410e57286b715cd410660287a5180d40fe43b8ed5074e0e6a81ec86b0dfa1484320503b8cb2080471c90399c9238da81bcb271ce22c9281acaf315ea2b945738ad911aa2b42819c30510e140c6421883d10f60b5c217502f8dfa1b22816c6dd0d9540ae2488872a05321c4184889f0609409e1638874a04b098412c842d1a823ef2811c1df10d5408673886f90df621ac433849500ba3a0280fc879105e20cc43a82c708093f8643983bf1fc139d643c82c7096a1012756c7a10f3a222a6e7c86501ee227c0794e77904239963b188749ce709941304e7190de39c4152870110d539c638288669cf70efc1e088670aca16d2754c86d1e1a3eaa755c37d0f4a21d272cc31910e5399e214887a9cb738ec2824e5f976a0ce45db5019a032397c72d8e671d6a290472c8eab1d5239ec7388e731cca28845078a23139a39dc6e789cf139a2844507899f1342))) (q (ReplayFast.packedGroup 6 0x2e545d45295952a198454b5293a23234a48735291952a07b454b528f9dc63ddc77a871f0ab638e2786ca351e1a28ca733c87b1cce237c866528d90d2179c330909ea5171e8c2ad8796a513317c6385287811e3ef2942c8751d262174166528390da023c13d9048a5032a5432c8a96a4ff1f3493ec7cb111549ee55e8ac4a4f3056c87d5277826638da93ac15b21a549ce7b88def1f6949c60509136a4df2a543288a96a4db2d3c7a68b50a4d720f425e887aa3a330ac8e88c2ca4d32d3c7498b50a49b10d4926526795ca1af457352658bc642d2931ca11141e04c409b8e36a4c342d471a525f83ee431a92ecbe924b72ff46085259810a43b28f9c05b23e5495e16c91069bbb426c6ee909ea4ab241c7ef525398c631d464252518aca219a927ceab1c6d49362198888a4971ad471c5249a49221ea84bcac515b1428633490a0a097412c48b90969be3219c2b287971c2637c483e524988661214866506f8a8241ea72dc5071cb541e683c88ff20dd3d7e43a8ee51dc6152c7af52479dc638e438d910aa48b219c2df855b20f9490e2b0907aa48321943e0851510ca15343769114a4631b949184f83897221e28eec83523ba21d276bced7075616fc7c1523f8dba3dca91ec0c5018e38ca91dc6dd243a1b5291cc87108ee00fc870523784ba231c12f52359c6a488472d52338dba48c630486d4a3fb12948fe522f90d2430446090c2a45b1a3490e921b1e6948ae09d8139111148a630a901ca44f4074486910ea44b21a423b815b244a0644833522590d211dc0ad82bd243e419a911cfd3221d488630986111c69487e0c78e32a43b18343058e34a437143472d521987b20f5c719521780663eba90ac865018a47ba909d0a511b6429a908c8650a9216fc773520fa3ba1294842520d9a5634bc871520b9c663f648a6514b8ab2452a904c18b10d23f747c8520787aa21e2902c86b23f23c0a901ce5710c94806738910ea3ff21a40f4803d22753e264358f891ddd47f68ee9082a3f7031c8ea505787ba415a7d7c865051a3eba8fcc299054222228fbc87902b611ec1638e7511ca43628fac6f70db244e28f9c033018e062486f51f182ae42e28f7c865051a022487351ed90e200dc8f051eb8dee1b5c88751e9831a40728f3d0bd1196419a8f2c1e503d238da8f1c095224d478643882c708f643828efc0892289477625b8878a3b70a447ca51d990d20a340a69066a3af11bc43c51d5806a065c86f51d38af241ea8e8c3b70f8621d2749ce930e3a21c28e7c86f0c121b7484551cd8eae0ca443851cb90ca43a445590e4a02f11bc85b4ecb9d92461457891b51d0a2c0c765901523162b7480b8b97236e46445798ebb178246ec7ac8b0717aa2f9c8b28eb917322eb45e18bd717d2465c5ff919d1822467c61191a31d4246ac62b8e5118c63b1463a8ecf190a3d44809917aa393024488c51c798ba31ca8e2cc5d18dd40466298c2f2021470e6048c1ca38345c45fd51bf97c22fea8decbe117e946ee5dd8bd0a37345a45d251b797222e9275dcb911755405e80b8ebaa02b405c80a51b595d62bfa8adcaeb1609458e8ac8ad49d932b0456a4ec795822b6a757ceaf1561403e8078a8c9d8729cc5465161a01e2a1a8b9ca73150d45de8ba9177181545d68b8917517ed45c68b8917317c545c68b7917117a545be8b6916f177945b68b4916d174d45a68b491611d863b1c5ab5169a2d22e4a8b0d1611d92458c58b5161a2be4584580515fa2ba457c576515da2b2457456b5159a2b2456c56151599d5e45645594eaf9d6e3abc54e4eb7a01e3adc544500f9d7e403c53a502d90de062c0cc902d10d13f5e6898d1110ca03047eb51b39c7601640164f199e3221f281dc65103fa40ea8d8c86f0c261bf42bd86c89e931dbc2a08e3d0cfe15847a451af909a1ee28d6c84d0e4d3cee24b80649d4713441c44fe5899e0b3a753c4cf00913af675e8ea6a0133af44ff90091fca285a75fcebd1d7e3a8c5004f699ed23cea8bcd1791e7545f67b4917ca35745e48be51a998f6322a8d3cc791915469663d8c88a34731e464451a198b231a28cfcc5918cd46766138e60a337300c60b51999802305a8cbcc03182946566008c14a3272f645f7519197622f1a8c7cbb3178d46365d98bc8a3173ac45ce516ba2d62e72742cb0b1d0946265868e84a2cf2c348b3518795c62bda8c2cae115ed460e5718af89d6b2ae45665019a0322aa2759d019154d3a9e4ff8ebe9d7b3af475389d49d7b27444f54ecf99b23b3a762ccd919b946068c08a909cdb46045475019a30240645494ec19d8229da8c0d1811cda3b1475e8eb31d6a28fa8c0cec114f545fe7608a789d9f336c7674e51999e394279dccbf1e7545f665e8f3aa09f32ec827517b9972413a7b4cc971ed145e664a8f68a037324c80d50139922406a74fcc8f1d3d398661a8e609d4330cc7504f5798623d5c8098c3c9eaf3d5c624517797e645d65ef9173979e45c65dc916f974645b68b48b8e9d632d7c758516b96c23ac275ccb5d1d713aee5ad8eba9d0f2d6475d501596aa3b0a8b4cec722d240545a98e8716cd405680a8b74a2d32dfc5c04e8596423a128b3cb231d093b3658f8ecca2cb2c747664ecb96363b2a81bcb191d95405e58a8ec89d8f458c7639017162640dc5945017a02e2cda8b1cafd22c32ba48afcad322bb) (q (ReplayFast.packedGroup 6 0x4e5e22388889e4b05340de4f6f98fa31fc7fb8f6ea6332b9498c8ae6a6634cc4792539590e240cc46c90a4a7271e947874fb790e211bc7db50eb9a5a34c4875534ba69617a44345391817a02fc71953698876115443d8e3710024da29c7d32918c54e36434818f26dd4e2e2478e80a71303ac07290faa70f152471c5385891e405a9c1c87b091644c29c0c87b091643329bfd07f116a42029bec64b1db94dee33c936ca6e336141988e369f2321bc90e8f909b6f36ec6db937110dd4de602e8f52a24321ec8908909223d4d7e435935f26ef21cc4358055091e3e046998f42a6eb11c487f537380a63d72901c6df0a9a4452783cf0724054dbe434847726dd4dc636e921d22194dbe01f90669f6f3edc438536d90da05241338faaa6d7054c0a7815110d221b436e8679105e42229b4ce431c714d9e4388879058e3f529b2c72122494d8e13088b104b94d8614690faa6bf01747cc535d9fba42da9adc86f0cf21b74835535990da0a5487d5357807638da9a8d35110dd4d562848f34a6a70a7c74053518df2473a9a7c09321e94d367448d3f20fd4d2e0ae8878a693133443b534790ce41547ae80a100a63ef29a2d0e71a8a43929a1ca95152e07f41008e369fb716fc7ed534190e20b1c23790e0a183419c6b190c09acb43ec6b290aaa67f045c08c8888a67b363c71b533b88de21e2919c6fd24654ce60308872a66f21e42378e74a66b0b0c86c53339a9635148584f3390fe20fc799533185b621ca808c21b043243fa8cecebd1d7e4b444fc5179990a404c8bd51098f7a1f1c44552c790ea20bc96352c590ea4b1488450738ae241ca760cea5150621ac4348a6f25223b045458a9ea2a345448bc4e959d2a4672786cf0d1d2a404274fd1511d3d3d5e74a8f56a2ff3a948bf5015a4d240528b4cea524d249b48b48baa9d0f49a4743515f9d4a49b48af8b049d7349a475c518ba4d2462a736cea51cd94cbe7528ec0a01f49b4752900ea3033a948c05171a4da49a4752917117e945b6752926924da45b28dcd26d1d4a49a48dc51639d4a49b48b1515d9d4a49b48ae5175a4da49a47529174a2df49b4752926922de2f428b0d26d1d4a4582996d26d1d4a457c57f4eaf9d4a49b47574eb79d4a49b475b4ebf9d4a49b475f4ebd9d4a49b475e4ecb9e1a49a48a88e951d954566752926d22b22b6a75aceb31d694706752926924da47028d5d15123553da68a88f68a2fb45448be501ba2a2406a809d1512025468678691a0a33f3c348cf4ea19d2a3a82730ce9518523982995cf0d18a94ca67868c56a64f15cc2ba8e349e9b1f1c7294e939d263d3443a532582d643f2991c8791c6e3ef416290d49a57419c69590b8a05f40bc437532190ca0eac949531f90f605b4130531d90ea38d498987191f694c6e57990351efa2aec56253198d7e1af471c5317a1c6227488c5315a212245c88253138ed21dac71a531190ce030482a530f9b0e38da970d0c5119a3caa8b5c871006a484a8b3cae5050a2b9a853c871064e00ec8534ecda4d23a54786915115a23df47648aef22b62c2476691671d7245ac5cc9191175a3d645e1919517ae46745f4919f17fa468c60891ab1846394475092e118ae3d44631917b18ea32148094f079e0e025c436530d90ea025425a90f8a61721fc342884121194c2643a83a71e894c1e50885c7141d4c16437868510de3e5437d890d0d914c0e9368ea51d6e3dfc757905915054c0685292ff86460c9444452fd9da60b5484a4e579d260d8c72b8fb4a5f7025404b8fb4a5f3219487288a921c54bde43e8477031642da97ac86d011e09a485752ef82b64bba979c865007e0ecc7d752f182da408a93cc86d096a49e2977c03f08f606f2976c86f20e2422c2bd8f34a5d72e844398bc3178a4ba682292e797524b965c58b94a3a33c3474a8c5b10f22e844398b9717522f145eb8be917fa30446118ea118ae318c80c8c5f18aa3d5c60f8c0d17f22f945ea929b977e2f048228b8b236d40668a88c77254a46a48be901325bf39448bd8f5125c1397637286dd10ca02544364eb39d4a3acc72e8a811d064b7c80c4e5d9cda4062741d29114d93c3643e8c4f22a63142752c879146628d47528f0d1d0621b2752c15d10d145468a8887ca4db49b475291551cb949b6434926d1d4a4a6c43285191cb949b64388e5d008a3a92934d26924da21d274acc2d18564b8c74a91d110e14b8e95c8864a5c3337c76752df9d824602923d24710e94b7682c8a6ea5b7122489852d990d200cc23892d782b6419a96ac04f1a3a437a969cba1175147c60f291f0a5a3284408d8a0ea59f01649664e179c2e38443cd52cd8066437a83bc75f1e2941f683e8dd920ed4b2e47c9110a593170c2e2888aa58f21d4749854d1f694b1647d8f70a587347402690dea583157c8a14fa99f5221e295fc2bf257b0b5c88352bb9c2e38443ca52b9a5721f241da8870a5731f1443a52b7806e437a95acd8f070638da794cf2910d54ace6b58e36a56320f494752af865e38da956c8690c86179c74588f52251496604f9258a55711a444452a98c8638e2953c8410aca1e42952cc85190e3cfc6358c70a4f321b404a9278a54731c464052a1952a07e454b5009a0b22a0c8b94e79895a3c3a75ecebd1cf2402294fd04d0a2a439a94ec1f5026642ca94dce5d209a3a9294ccbbf252f) (ReplayFast.packedGroup 6 0x3afc75e930713f549468a783bf24a23c72694cd291a6240caa05c39f2815349643480391a4a42f2a4dc8791c6e0b14782549990de1b7c835549790de19e48355495a06e2bbc581548da91a4232a49c14f21fd35268938d4921e5523e43a854d291d3d5e8c08f571d4a49a49369177184140de8c09036a02b460480a5165a30245928c4d18123113a168c08e84a2db46048b651b9a30246e28b7d18122dd3b2e8c08ecaa92321e425a815b21b2239487f548f90ea20bc7da548d9226421a90cc87924323ef478f548b9e0e025483d867f10d95226066805721bd472e43280392395521e43e83d5290b11c485b548384a609447405481848a08dc824547f90ca1f0428a9114a12321fc4178763212151f65d792eaa8f721e40ac843921a549ee5799035208649eaa3cc86d096a43ea8a9d15310f951de54a8669152d499e9338f7d10d951d65778af11efa2aec764547398d6104c63654718e0e17dc358546f9906316c8e2543d98fa31fc401943ca55f2ed45db8e5f255d455e89488f5213d4d2e9a59156a8db371c6e59246a8d71b64373888aa70f4e1c43a54699c9238e2a33c87b25b61224a32cd61219d518e06b80dd21c1518613390aca8bf42b48808fd31e0e4452a2ecd6721b54e1e9c38ee4a85b21bc342942ca4e3023c93852dba5b621ea6a5cd4b04bd3d1e4398ed31e8d516e43d816d2705516613582651111515e0508f60a8ab099c0b39362a8a721cc84a88a51cb1514636b86f521154a8e62f92a2a89f2ed47dc8bb6a89b21cc24a805d2125512e43281131b9d51262fa90b4a88f21fc3b8908ca88b4774252908ea88717342e98f64a883219c1df805921be035c744518196223f4c58751a1a3424604a1f8a8aa3034604551543f952a2a5c54188d1150150f663e936918fd50ee0ad886d0cf220bc2a6934b0dbe4222a1cc5c90b9638e26b7d0fb1ade4402a1bc2c521b150d610283e7264950ce4368095051a50c687d942f91a642c2a16c86f0df2185480e542b8cf2133443f52cf83224b3aa14c20b0cf621b2a13c5790af638d2a12c87300ba0efc849542383d6079c44454218a8641eaa0fc79112361e4a69ece371f62024c6a2cd4527ae34f489b541d90e20e8c1638dd09a47348c69790c4a8372fa46428bfd18ea30449fa938ea83329bc7618869153e2a849488a8122e5505e3b68ef6a82b4f6c7d1d04118193db67b6887aa6734ce47d18866a8274cc484954119dc638e438f879aa81f1494849540d8a4a3e02a05c3a91111502643285490b7e3f32743d0ad115e42ba994cae505022b9a8c1c6fb2039461e8c3918315ca2b9c56e88d515a137b68888ded222941d6735910c9bb72ed45db90450eba21c26f0cde11bb641d2980c8711fa24c02812d02510f53a5674a93289cc33984994519f9cc2467a81bd0371d0d39b67368aa2a34346045525329a6524682a03d32918c93ac67ab8c0918413ae675c92691d622e7aa02ceb917354cae75c8b989eaf3d5c9954ea1984a3a8273ed1551cf93f4e7e9829110da1bc414b88649fa721a4377886d052a1bcc432523ba43a48ec36a8fd310d93e669bb8f98a74f0fcc1fb93a6a57f0cec95f5385a70a21f28f1c875096a478a839c86f0dfa41ca98fc841107a49ac98f51f1a3e221a2977c28d25dd4b3e05f92cea47f48fc43751eba3d621ba9cbc6770a8a474a8fad1f510dd405e80b887ca7c7015c9f14ff598fa31fc7fa9396a6d3115c9b45315a62a21d2970d2e110d5412e8258870a44f489c43754038cea179430590b4a427484c43854019e0e217c2aa4ec3a2fe3b0a8e4d1c910c9415643380a120a94ffe41e9086a7fb20bc84253fb908242129fcc3e71c654fde33c9082a57b0f9495e53f598463a829f9c7650ac23bd29f8c05b21bd4fbe432803521c54fb63b188410f2d4fae28a915521c14fa63b1887ea7cf4bfc85451438a86450a7bac0591ee939a62f592649cd739ac7348864a7cb3a548cf53e3817e062496653e1a78a4f0c4444d419d6e3abc7bf929115014f3e9e7904110e94ce699c852710d53d864339055114a3d8269ecd3d1a8242aa6e7c865011e373a9efd2ff1f754f7660693dba656307c7ab4f9b952a3e6c54b53d98242171c43353d79a92353c8554d459a8a352c85553d590ca3b9c4788fcca553191c954505f952a2a5c94a905ea7a71a0c3408e34a7a33e7471c52719a2e34546878fb124e14f3e6028383180d4f3668b8d151422283c931812110ca4c1c43353b59a8a4ed29e5c6fb10cd4f26838891522194f1e79f8f6510f54f0e5da93c3176d4f165db8bb5066621ca9e1c33710e5470e8e18f0ca78321bc30493bf8df2422a9dcc87d08ee4ee29decbb7208a1cfc43853bb971a1d1c5c553b9a16e4bdc30a886aa76f316c62f53b59a964402861c8692186228c85c53b3874621d29d8c86f203a240c8454f838236174443251dda3ba3e0c43653af90f610e40b38e66a75b19c42b1906ea62f4c5c43253aba49a04bc09a8fbca753362c71b53a79f7a351e87d8d4721594ad660292b5180d4e9656c8aeea74712d404a822ca33b21944f2919ca4a7404c9949252a2f331d48bc53a182b621b2938cedb24e13ec61338fb0a73f44c46c190cca42f21941d38865018e485a810c16b20414e7601a90e0a73721e425a82c520194e6608b81191cde3b6a955c46d2555)))) (q (q (ReplayFast.packedGroup 6 0x4c6413b827520715726a038c74ab8f56348da55c5971a21c44398ba1208a556aae1d2811efd57064019368ab7f29bc434886b15064a44acf55bd97525692addca110276283aabcd579203156e6adc80c1279556e6735901cab6f3df457755b59cd64072a7ec869007e53f2ad9ca971efd56c609993aaab5f391c71b51419efe53a48a08a949ce70a6473955ad960e4592a39cc6d28e61074a7355ab8cda1b7c88755a9953e546aad3d03b152d56965df951eab47023c85855a19c8e50e2acfd1731efd567614c90b2a2f32ff47288c111d8a4fd4767938f22f23d42acdcbe517f1566619090dcab2f234c12d5595aada31faac9d101117e42aaac8cf7f158d563e0b18451219156367bf8ec89bb72ed45db8ddb0eb2222aac5d04f1ea15336a6691baab132e5c5d455879d92532aac2cbf92b072efca8f8be4ab032ed41978bb6a5374a6ca8f557f8dbe525aabeca95152e4d0c722952caaf73924803557998be55de5fc93dcaaeb2c0c81b55739efe2b1c56c5571a7ea468c9c78c75190a404c96f513b82562222696c86903d234b489d556f8966222274cd3391d314f9e9f38870a5334a64a8f556d88aa115c71b5287a5f2219401c9287262d475602b80bf23a949de0969276a29715e48a5556b853a3a22ab4c03521bd559e36e886caacb0c4c96653978ac24e5aab1c6fd205e244483851b9a37245bc8dd9561a08a2e2aaafc8fd1ebd55769f0955ba36e46eaaacc71926c9555e3d19314a1c321c41d590e0aa43548443c537fa6fe219a9fbc87f105e4fdaaaacedb1eb9554e572827715cd448e43d871f2245395637f8e54aaa321bc34293c09f3b3e7432f8e38aa9f028471b554d906e421aaa5c15121f9545628785c1227d502e135826510e2502ca8a55498d0e42d62f890b4a9cf539c43c55479eb6507aaa2ce8d10d638e42908dfaaa870e8c9b35089a1b6435c8ee9088a247200489155418e3e3ddaa9fcfdb227d50863419420aa7b21a4323850f1fbd4476400911caa6b2a04a9a886aa5332e844398871171a411494c54218ac65082a9ad1612a6954ee80d92dea3a7150c2b091d2aa7309dc71b55379a9a38daa9acf7f25ba53a294dcba110e62e5c5d4929aaa671f3472a553184ca098a960c543258154be92b8f76aa5b194432c8e38aa570534a1a5177a2ee53b443854eb95ca53ac57355299eb6098aa93cae515dd44d60a690fc9bb337646ef9134aa4b391471c552382ce4322a90c82f2742529a766ce25111545de89f94c72a1b53b4a868ee69d4b1f0498e53d5a7aa3f3428c9066aa273474a89526da37246ea934c7fd0ffe222a786cbe717f14a8e60692a29eaf283c9e68d291c6d51be6358c7128dd45ee8bd8f509a83123497f54a7a3ba43faa74d4e9294e3502a79d4f329d2529c7ab5181a9e6529ca7491811e1a49a49368ea522ee3072a7ad4f329ea3b3280cd4f520314746a7a94f323a14c0ea7494a7260546eea7991baa2d353a4a53918122d1457ea5394e922bd464ea7991929eb353cc7ac500fa94e403a8b8d4f3294e53a48c09170a2db529ca74916ca373529ca7491b8a2c7529ca749162a2bb529ca74915ca2eb53cca7494a7230245d28b0d4a722c14cb6a5394e926593abea5394e91d5d3adea538eb69d7b529c75e4ecba9ea53cc7654f7fa9d23dfa8acd4e9294e456275ad4e91d693acea748eb315722b3a8e0d4f329d2529c8c091c09ca353d47284f51a9ea3d42a8fd4f317a95476a748ab6aa3753a455a5519a9e62f5aa8bd1dd094e420aa8ad0a91ba236347d855138096437aa88c5711fb6165a9f3d40b27cd492e359924aaa1f0284840550da5724382a85c14f21f946ce01b80cd2365542601b9488a1134d2c84455078536047482a550582c243f26d0d0ff1b42435aa81c871075648e28b7d4e929e6529c5d0916ea5bf53d48be92deaa0353a4a5391611efe3a0c75754ff84fa222272dc51d1cb5456e8ad9036a9fb11ec83354fb90da0544a3c54f99b1e35b471b53a99a9a34c49d454f790da056ca3c54f5a9ea21ec6648849199553d666484bd199553ce43b8bcb29e62f2c3b38bcca9e721d41a08bcca9e32b7c81a5379a6f221caa77ce71221d47f6252887f23ba47f44909084a9db3b9c4798ee0a9d70a141408e36a9d32aaca148aaca6372b4456e931aa39b2ed48e68bb6a9cf436c46290d6a9cb049c84054e39f624122a70cd2f1c6d537e43b83ab2969537681d8edca9b709a4a6cc08f2091535e37e92eca72b00f41939394a4a7304492954d5a71e31d2a69d4c721c14e761d9939ca9a30ecc70c54cf8322487aa66d1b7299746d480a54c990e238dc01d8fb6a98f45540228868a547406c9ed92a2a98b0b1c8544e1980760c2a708ce111c324482a61cae504ea2b9aa5fcd0f1f6209dc55d8ae7297d53064368abd1efa52fe56293a4a97721b40ad94baa97b0f6c2539274a97721b414692f4a9734bd471b54b790f61c7c8908e1b1eed52d643b83bf0182445aa59d4a710ce27ec9688eb6a963133443e54af8f2a3d6c83f53b38ee21d8c9d99116a95b05448a654ab90e6123c84954a9a94e219c4fc93071d6d46767d882629d7f529c75f919ca94f273473589cea94b2b1c56c9474a85350a443754a3a6562eb2929d3f524a549d643c847124e95286436815b2865527e769827b25fd52760ac91009d7f) (q (ReplayFast.packedGroup 6 0x506ea0d917aad67046487856b1991a404ab57c16527015ab60f992e0ad57023c87456a99fca0b7ab53ce7120e14f4e9e99182a5a70c345da92d2ad4b35f46c28e589a8b023c6a256a3ad36532aa06c2f9281a486ab50cfd30dca439ab4fd3311cb15a760ac8e36ad374c0c76453a5958a4e94aba50099d8656a4804951aad3335f46c29094ad2f3bb49b2560b90ce5a3cb05569590f205647d58d6d21a55a4e433968f2aa95a469988790ad1f35f46c2831ea8af219c0899456ad1b21ec0b284391ccd5a0e1339682a4cb17b4932568b9afa3614a295681ad02424ab43c16d04c25a1c7815603ac0631f2b44cd7d1f615a1e02a8fb0ac13219c0cb81951c66418cb045685832a38cab41c1591f5547ee02d91faad0335cc71981971f3159fe9f9857923ea3ab2b3ec46d08d20ffca2c8faaacf719e436e9672acf342144909082acef219c0899054aceb54745fe8c1127ea4e3c80c8c7518be46a49ed91ab181a39445fc917b17ca404cad28c85175231f463f8b9708aa115c931932cace74434482908aace32bbc8b25615a32a5474b0a56059422283c0939604abc33af475f89fb2be62792b02d3cd2c0a5782b37cec9294a55d4a028bad178654745fe8c1127ea4e3c80c8c7518be46a49ed91ab181a39445fc917b17ca404cad28c85175256545cb916729954976995938f175a4972b36c8650a221704888520390ca15d4901566b9a8e38dab34c1271c6d596e75f965aaccf00fc1d590e4accb51f4a8e5663838e3a22815d02b10f9598643289e52965597e5e19518acbb532c8219474acb73b0cad4536f90d20a349b75659a55e3914a275653aca64e1ab2bd2af25064f82adec87317424114ade56559dc6195c75656538e364b1296bc28d25ad59469939498a91f1f04a474ecf8dc2422a8a0c86713f24502728ce511d9d42ce13890b2ac87590c43755e1abc228428afc7c1221557a623b95e8abb3456caec915eabd300fcaf455578a96555ab27cc0d1d4157de43586fd2bed5936a028baca4bb2f0c92e564b981e3a82aeed5dd289d49869109260a26b063c89a510b8a92442aac9d59310d954ae0c7952aac933ee484e5527974221cc5cb8eb917522e2c82295a4ab87570ca935439942250e450756478c9a193c4455645ab6e55d2901c8650f82142c90156439d7a3afc4fd89e520e71b7c83956419d7a45cab1fcbc32a3958f65f891bcac77028c8765639807e0eac873522b942248ac5075637a99658d65ed91d0ac67532c8e8563197163ae2a0ad1bf28294b9e97395a4ac5f014c85f55b7957a2b144368ec72b6d58b65ff8c10a5a74b4cad25193952a07fc54b4eb99d76547c5d091b6a8eb2af48ae886d1efa532aaf2d1dd2589527ea4f827925fd3ece0508fb2ab872b44ae195e528e953fe6e48dc3270d50862b99420a0172b94573900b29fd569ead38a94a837506c809552d952a54b454b5441818e51028c4d1891d713a167428eb8a31746248c54ec59d0a462a728ce511d895466a8c9192ac5754645f5551daa322fa2736ce6d2a3946868d0951ca2cb2c248b2551b9542546a765ceb51d954f569ea8864a2ef45dc4324d3d9a7a21b28c1d18310dd4226a7390889f933f4c7e455abab5621baa8ad51510c9558eab1886ea72b4e54438539da73a21c2a36cdcd28d958a62668876ac4f0efc43b539b9a2e344c9cd537ba8524dea80ad1530fb557ceaf9886ea8e751cc63554bf9a2e52faa76d4ed10c953be73594eea97b52f443c4e698c0e39a273ed34b1cf94afe1eb92be9d3b4cc474e54f99a9e53e28dad1b52029494e5fe9252ac4b113c2288edaac474f6c8df8c0cac434f948e8556b90ce4cfcab58888ac3f1e94878561d90ce4cfc988537390ce04549b9561b8d3e1a7498a5619814638ca8a3c089228d575e5088a0f2bae498ab0bc3b928b14016432911328da4012b0acbfd2ae149a69348c7eac27014c0938e88ac2346dc8dd8be6ac1f30445f88bfcac1b0b4c883560b9db63a22afacbff17f2304460693f52be95826051907eac0f028c0884fc3811a3f0a996d32d202954260c49508ac0b11442278e36ab2b565463e56038ffa31faa87c5a30e06167c7568ef4aae34f946089570a7b3219c9ec950eac032becaba4e55908a3952affcaef22b5541ea838866abd757aca5255fd97e22fe281bcf5b1de9506ea8c941aa2bf457c81b5203a40621928a1c5612285557eaaf946caa671c24a99510b8f46442aafdcf7f1d8d57d69ed95f4a36b458c99691b52bf33df455d557997ce55e2afbc5231f49413e809904ea4bb546492e93f4a17742e444e90ba9d833b04a8d5419a832546aa8fcbc12a3d57d662f9407203157ce2b886fb2b553f3e7e7908aabe339c484555ef8df24ec2af6c29b249957aeaec8aeeabd30eac18555e78746445aaf2cf7f1c9252fc9a14f519422049c50751419efe450454b55a19422283cad09262a09f3da474f8e51209e3b147a88eceabc721e486d88c121a9460ea139182abc3283c89dc1292275577e417887eabbb391c95755dba59253b2aecd04315a14506537914110d1571eae390149fff31f463f8f6508ae11547ff55d79c9250e2aead007237154e65728ae704ea54e2ae9c9e310ca29bc434886713f24c1ca7455d1853e41faae1cad115de51d4ae19318ab9f115486d55cda02a46d4ae5cae515ce) (ReplayFast.packedGroup 6 0x56b4995918f10f63cfc6368c1b10fe1d8c8208bf1196e123c5ed92851eb23f948ca834927ca468c8d689f900ba0a7c06094b50222028c1a351ad95f621b47be8abd1d7e45fc8d08ac915ba2bccad6932b10f6403cb5b94c12aea2e54a3e91ad1d72532c76493031c2e29b2ad1c48f2dc221ecb62887f0ec621dcb3986dd10da3f4c26584c910f2421473b87731eee4cc4b6a83fb0872568cb7656ef90f605b4b62887f0ec659cc36e886d1fa621e474996ef10f605b424796e110e25b1443f88772ce61b7443686e513ca1b643738fd310f2316c65b91dd104e3b2c4208efd24d620ec5688d732d1a399c9248ddb24c60fec80a8e9d13f2017414f80c11db6044405180a12d0a56bc9054ecb891e5b8443d88712d8a21fc3b188772ce61b744368e931d9627e402e83bf20ee144c78d4ecbad8a21fc413887910f63cfc24796e118da21c43b1887715f62e2cb3986dd157a3ad437289e51d7e45fc8d08ac9230e3b144368f7d0db21b9c62d8c1b20822fc465b8ecb295a4d14b748bdb2dce36e46dd857b2362460c9138a83191a385c5d08ad10e062a2c5368add1bb65adc8b98af3158a56b456c932b29ea5baca3b8f7eadcf21e443896c510fe1d8c43b96730dba21b476594ad268a5ba45ed8feb104e21ec79f848f2dc231b457d8b8b157a3ad437289e51d7e45fc8d08ac9230e3b1436c86e718b6306c65b8e93191a385c5369009158a2b7c81a95ad26565b9c28996eaadcf2e2c36e8abd0dca279475f917f23422b248048ac515be40d4ad6932b191a209c6368eb5230e3b1436c86e7183621c43b1909d2dce5bac3e587cd0eb651aab77d08525f649ac73383fb07f2387ab6cd603190956ce436904117e258ac5fe8c1127ea4e3c63a90192352317c8d593db1ca230348bd8bf920262f946428bdb18fa3fdc1b183fb28b242c2712cb8b22fe46845648add15e656b49958b95175e509c646887120822fc43f78e171eee29b43b9877b0efa3ab48b9924317b638d428691d1213a532c71295b31d91568e1dc886d091e52ac84a805526e23ec4ad156ed886a10cc21c886d249a51648fc90b1011e4a7694e8e369c3f50bc9ac4e9d95f62e2c55e8eb51d7e45fc8d08ac9230e3b144368f7d15ba2bccad6932b231e21ec79f8c6d183641045f8900f2d6e5304aba8b9528fa54648ca93e5234646b4ad28ba1175146b643d8f3f18da306c8208bf12c562ff460893f5271e31d464292df191a404a80ac16d10da132c26483b9072e4934a2c8e732162081c7ec808f2d0a56be96a8e369e37030414f942526f24cc46b98f770f4a3b8c9388e471db638dc0888f1b01465a1283bc3bf00ba21c4247909d284a4de483b933106723ddc3d28ee324e256ba70bc18b290d4d1676596c51fd621fc41391dd10f221ec79f848f2dc231b4438876310ee59cc36e8abd1d6a1b944f28ebf22fe4684564918710da1b643738fd318b6306c57d84cb09922e2c8208bf1196e3a4c8a783b9071a0e5c945967d268a51ec84c909d24c62e847058e17201e3234b7390b72d6e36e42bd91b103162b148c19015244e2a0c5368adf206a2b443ee87031d5e2b648d68ddb29ea3a745ed877d1eed3b2eb62887f104e21c4b3986dd10da123c43c8c5b1d263b2c70f8e3b0af614347ec9227213a35cc38196ed2129387e43c88712d8a21fc3b188772ce61b744368205091e316c76596e917b63fac413887b1e7e5b846368afb17162af475a86e513ca3afc8bf91a11592461c76286d90dce306c65b8c8d1c3e144c30f8a6d20122b1456f90352b5a4cacb754e1fad8a21fc41386dd10da1b944f28871196e3a4c247909d2dce387c3e6946b0eba3d4cb6c9094addb1d643ae946aa8373944a3e941aadd741045f88ba1175a4634b0a8ebf20122f0c97591cd1bb655d43e695b725164c0c71c8e4724c558567ac9614add30d4c1ae82bf248f48f488b4ecbad8a3fac43f882710f63cfc24796e118da21c43b188772ce61b7455e86e513ca3afc8bf91a1159221b47be86d90dce3f4c60d8afb099613245c59041196e3a4c8a783b9071a0e5c945934521322e847058c8d2dce36e471d857b2362460c7ec922715062b446b982bf0e062a2cb6a8bdb1bb65adc21c8ac524c62b64a808ecaa68b21ec0b6851322aa4a7c9a292f91e0e02549238e471c6e34bc0998d311e7a4eaca948888adcf32343b1928b18da2e2c55e8eb51d7e45fc8d08ac9230e3b144368f7d183621c48208bf1213242745d08e0b1c2e1ce439d91ad1d3a3ddc953877d15a22f6c56e8af32b5a4cac5d6918d1eb246549f291a3235639448bd9013190a31d49c793f518222ff4a8e8bc325d6513caba8e472982498cb72d00f2d6d5b666b996d8adc712ecb04956b03e2078aa94c4bb270137867218de11f6254a2b70cd891afa5b52b6fc7a1100e20144454e539056394a7b6c83d1ed9538ea71886cadbb5304aba56db90da2224a2c828b21555b6602d8fd8adaf359c85856d590f605b486556d3abe241fa6c9c87b1ae635d418f90cb222e364c92656d1a6623ddab67c6e50ae244e2b66cd7321255b2e79f8c80ad9338dc76996c780aa0c7ab62c4cd10ed5b0e14f8f02a90b062ca4256c187f2433ab42c1972d095afe7d490b6ad7b398c3198e80ad770bec17f92f8ad730a0c13f8e36ad6f4024b5ace832b515a06b4081951f31))) (q (ReplayFast.packedGroup 6 0x37847654e9d98d63a746f195af1b120aec8698e33269602248a2909b1eb6143477b8f34a5775ba4b4c8abd15a221b47be96c510fe1d8c43b8afb191a2f6c247887918b641045f88b8b290a29b499791a115922b7457995ad26563ad48c28ec517422eb48c68f59232a4f9465b8e93107a4aec4f28ebf20125304aba91d129963b248ee968324c65aa46468879091e385c5c596c510fe1d8c43b8afb10da3df45688abd14da4cbc8d08ac915ba2bccad6932b02da21e48ee9683107a3ad48c28ec5091e316c265904117e232dc749907724164024a609575172a51f45d7951d231a2ff4a8c919b18224f949fa938f2032317c9ed8c0d17f22f9475c94cb1d923b3402e80c1053e20f43b18edb0222028471b8e431e353b365368827105621c44fc930313ca1b943e085152d9e378484e8fdf0dee1c0c3e58eccad534c0c4fc94251ae65aa474d54d9a10e3bb464694851c761434536932f23422b2456e8af32b5a4cac5d6918d29b22e2c4368f7d157a29b499791a115922b7457995ad26563ad48c28ec517422eb48c68c8d107a316c438876310ee41045f8914f077e0ee41c9838d072e27e475e9009298255d45ca92eb175254648ca93e5250a20f43b1928b14da32348208bf10fde1f846358c7f234646ac728917b2026321463a938f27ea30445fe951d2c562f6cad28361289e5a0c74e8dfca50b507c9428f5b05764524719528598b641045f88b8b14da4cbc8d08ac915ba2bccad6932b1d6a46147628ba1175a46349759519232a4f947498f77283e1e7c7ad91491c660afc5ed92bb23a22794a6592851d915366b748bdb25763d644f291951d7e4f9480494c12aea2e549758ba92a3a2ff460893f5271e406462f93db181a2fe45f295a5176a2edc9e293c31cbe1d7ca2c8fff234a46ac728917b2026321463a8c6b0fde3ddc7718e471bfa4abc7e994d8a50b568498156a9ad524a1295dc8710dca1f0428a910b1bc642747ef8dfd11fe4aec7f95683ad0621b2905c86d2b76498cb3e947aab5f27948208bf110da3df455e8ebd22fe46845648add15e656b49959009298255d45ca947d1d6a46147628baf231a54648ca93e524c63b2c981828b1d923dbca6591a31d7245e68d5962b22f1378e43887c10a2a42747ef8dfd1bc6504274ed04117e221b47be8abd1d7a45fc8d08ac915ba2bccad6932b20125304aba8b9528fa3ad48c28ec5175e4634a8c919527ca3f4c37295b31d965604ad28ba1175151e67ad91449bc320f43b1928b10e21f0428a96cf0ae242746fe8e711bc250426bec86d1fa61b947658d891afa0aec2188e330112451411d90489d9727948208bf110da3df455e8ebd22fe46845648add15e656b49959009298255d45ca947d1d6a46147628baf231a54648ca93e524c64c0c76494cb1d7258ac5fe8c1127ea4e3c80c8c5f27b630345fc8be517b60d8c751d2931a793f9643c96ef28525b1443f867910da52b4342887709961324247887b2dc205b47f28efd24d635ccb468e671ce60fec21a83f9275649347d583b9074209a4b749371250a43c416887a51d460e127f2c87b091e5b8443c96ef28525b1443f867910da52b43428ad118b6306c3b1887715f62e2c8208bf1196e3a4c7f290771d963a4cb62887f0ec621dcb77867910da21ec24796e120ee21e4a1494ad0d0a2b4462d8c1b15f62e2c8208bf1196e51e4b7491ac9d97421c80a8bdb2dd221e415f8361091e21ec70b96e12d8a21fc33c886d285221c42658763229e0ee41cb967d28f642dcb428ed11eb6027c3cb941f1c6e38247218f351dc614346fe51ad97b6405283bc8711d7a3afc4fc89e50f82145483b5479a3ba50a4b62887f0cf221b4a56868515a2316c3b1887715f6132c5c5904117e232dc247914f077e0ee41cb89f92cfa3af480a90b717b6065c15f877d1c661e5cb51cf5b1da13f9624788792dde50a4b62887f0cf221b4a56868515a2316c60d887715f62e2c8208bf1196e3f4c37289e51d7e3f9475f848f2dc231b443d96c510fe1a145688679285221e462d887715f6132c2648b8b20822fc465b83bf077227e46468e17202a29b45ed836110da3df455e8ebf22fe46845648add15e656b49958eb5230a3b1462d904117e259f4a3d9263201e5adca609575172a51f45d7918d2a3246549f295b32d463ae27f2d6e917b640564368f7d157a45fc8d08ac915ba2bccad6932b10f63cfc6368eb5230a3b146468e1714da4024ad1d4c12aea55c65ca947d175e54748c68bfd2a32466cab856d9adaa0fecb7656ef891e5b14438887918b6306c43f876310ee2bec26584c9171641045f88cb71d2659cc37286dd0dce1b644f2886d157a3afc7be8eb522fe468456491871d8a5bbc41e96791fd639dc4138c8d0fb21f5c8c1942715a240bc9138add15061c0c5798a8b1bb656b4b5b932b2982463caba8b9528fa54648ca93e51c4a31acb6c95a517422ea2b6cc6dd1fa641045f8962b2b662ff47268c1128d64fd49c78c75235246ac728917b2db2404ab77c8712d8a21fc43b96730dba21b437289e50db21b9c7e9848f10f2316c26584c910f65b840b696ef0f86568c4208efd24d620e441d8ad11ae65a34733924924c60fec1fc96ed202a36d49d58fe506c651e410296e89fcb2bec5c58abd1d6a3afc8bf91a11592461c76288711bb621b47be8add15e6) (q (ReplayFast.packedGroup 6 0x2b248c28add191a27e454595011d8a2bccb5b95b71d9256b4aba94cb26562e5475c947d175e58ac8c68bfd2a32466c60888791e7e316c8cf91a3235639448bd9013190a31d49c78c1b27e95bbe5c596c510fe1d8c43c96ef1fca20f49fe960a9fcb5bbc7f28878ac1727ec75e8867053e017424788770992132c06083bf15f6515c9bf968f1eba4dccb0581630232045c4368fb102b24e4c25783f92dc64cfa9c9d17f23423acc55e8ac9230e3b144368f7d1eb6565460d887718b621fc41e876320822fc465b968328520814126824b1fd65ba45688c8d290a2f6c56e8a6d15e64024ad694c1265655d45ca947d175e54748c68bfd1eb2466c60893e527ea4e3c8d291ab1ca245ec8098c8518ea31ac7de947b0fde4aac9c98794a7fb21fc33c93fcadc707c486456cd90f605b4433829f00ba123c26484cb01820efc7ae960b2d9a0464b71968c9fcb21ec0b68867053e017424788770992132c06083bf1eba582c08b81192d1a364cb7156ef90e25b1443f876310ee132c2648879171641045f88cb71d26123c60d96ef1f525afc403880511ea065c0c58195191a29b47f294290cf21a2c346868510da2b446f0883d281e20f45368c1b15f61d8c43b904117e24774413968325a65ba45ed96d8a81f421c3eb8eed284e47d4a078afb10da3df499791a1157a2b2456e8af32b5a4cac75991851d8a2e845d6918d107a316c43b904117e2453c1df83b9071a0e5c4fc8ebd20125304aba92eb2a3246549f28ed10ec63a4c3e096cf0e063ab47b88ef5057e587a768ced1058a5a945ed81d5038647445418a95299645ccac64ed19da2058c0ac82672d2a12bc1fc967c9da3279462d904117e221b47be932f23422af45648add15e656b49958eb3230a3b145d08bad231a3af480494c12aea4baca8c919527ca498c9818ec9299647445ed8361057e56bc7198c6b1da21fbcaa3540fadd22f6ca0787a30f423ab4b6c87030f9a391c13392ed28223f4c72d90490e864beaa07c68b284e3dc47bb87432662503a6f0d6c510fe3f943428ad10cf221c4b778c5b091e5afc0ca8805100e306c3b1887715f621e45c5904117e232dc7498de12d8a21fc7f2868515a219e443896ef18b6123cb5f8195100a201c60d876310ee2bec43c8b8b20822fc465b88152cfe21e47f294292d8a21fc33c91dd2d06209c43d816d091e5b84636868515a221c4b7796bf031629b46468c5b032a065c47a8805100e306c43b8afb099613245c5904117e232dc1df83b907260e341cb89f92b5e3af46be87c12d9e15c480a870317b64b243c18596acff5ba45ed90151d7a3afc4fc89e52d9e1bdc38185b30b6259fa6f0cde1091e5b8463696c510fe3f943428ad10cf250a443896ef2d7e062c5368c8d18b606540cb8805100e306c3b1887715f6132c2648879171641045f88cb7229e0efc1dc838d072e27e475e901517b60d8415f96832b5e38ccb678ed10dee1c0c7ad8ead2b661e5a6f0d6e917b6405475f89e52d9e4b1437b87031d593a76b4290b6a81f503c916567da1924aee0f894d983de2222b0fcf5b200638cab6cd69918b62bec4368f7d265e468455e8ac915ba2bccad6932b1d6646147628ba1175a46347ac919527ca498cb0c89f91d7a4024a609575172a4bac8e88ba92a3a532c5fe8ec918224c0c9fa89e5271e5b3c80c86f70e06317c6ed96a3a7b65614606561980ba0a7c06094251db635ccb0c8110a5a74774b41886d1efa29b499791a1157a2b2456e8af32b5a4cac75991851d8a2e845d6918d18b641045f8914f077e0ee41cb928b13f23af480494c12aea2e549758ba92a3246549f292d3057e1df471996a31de94b4e5ed951d23a22ff4a658c111d924fd49c7901918be4f6c6068bf917ca56949e191cd255e5964a2c808f252a41247548f7f1fa644a48b992a9150556ce3cc93311df959fe75687969fcb123c43896ef2d7e062c5368195032e20144038fa92d8a21fc3b1887715f6132c2648879171632dcb398fd30dca1b7436c89e51fca20f4b3c8feb104e1f643eb9427244e1c0ca878ead28d63fe43e591031dea59fc39e85af24363bb27f2c86d10f605b47f28e7707f249ac9c04fe590f605b424796e11d7e21b46468c5b18361d8c8208bf128f6498c7f296e118da21ec99791a1157a2b2475f9009158a2b7c81a95ad26563acc8c38ec520822fc41df83b913f24c0cadb9575172a51f45d7918d2a3246549f295b325a65b627f2d6e917b6405456888411fca093c7ec8d7328b53f967f2823f04ca09a4135945b1cce49249d5888926620e849b8961f1eed3f964369049215a02241fd8e331ae65b52b77cc1b10e25b1443f876310ee2bec26584c910f22e2c8208bf1196e3a4c2478c5b2dde50a433c868d0d0a21b455e8ad11efa52b475a91851d8a3f9441e8ba129b25b1443f96ef1fca21e4a14867910da52b43428c1b10ee123c95d8e932d8a21c443f876310ee32348ee883d10f250a433c886d295a1a14568848f18b62bec26584c9171632dc8a783bf07720e4c1c68397251627e4b3e9695216e065c0c58a6d1d3a29b4a14867910da5a544fc868515a2316c57d8b8b10e205b46be8de1107a19e4436828b11524934869934b2136143479a8e41282e51e47194de19bc2362415d90d31c664d2c044929f2135378653689f915a221b457d8b8b1d26) (ReplayFast.packedGroup 6 0xec2868ee31ea65a846fe914f25da1d14a0f85af24594f7e25d842127bd503641e92372d263d6ca0b5693a0925a4c1305383a60a05b44368089107a123c25d8421228a41249c18fd3282e41c47ad8e7104c54e0e436808920925a3c1458293013e4bfc9c18e36a28b123c1348fb11da6015472c538380aa3962b47d04904c65a4e7e98e7125d94c8643696731f5a1b9482493211f614fe691b8d7784d63ec4a4f80551f01485690a8dfcad9b5b3443b56e19d52426ab66d6ef2d9a21ecb7083d510f15b3643c887b23f6219c14f805d077e4dfc05196cd1aee4fe2b70d6c510fe59ecb62887f2dde21e41638bdb057a123cb7091fb07565a4c43d816d0ec641045f88cb710da3f64a568e33247a5a3c43682bd23f63f64a568e330112123cb70887b09960eac0b6876323ba5a0ca64809f04d241247d58fd305160a4c1fd96732daa4e0440a933109763ddc97f87a52706484ab47cc5b2d1e4e0425d84bd210a1a14264914515a221b457d887b09960eac5c6816d091e306c88b90151a723af475f953113f2279497f805d053e044406d9212ad1f21b41fd843907f23eac84ec26929914e0e06b9136ad7709a47d55531853254c2b49d6ef05f25a4c43d96bb07aa21e2b5dd6c510fe21dcb3d886d09961324b7791fb05fe0bec17c82fd10f605b43b1848f2dc221e415e8fd9295a38cc91e80892d4259cc34296bb2d8a21fcb7788772cf621b443c82bd23f63f64a568e3305fe0bec91e80892d4259cc34584cb09921d8c749848f23ba205440b96832706445c69c909d26624e14b478745224a5032b47d6830d0a123cb70886d05fe0be417e887b02da3a4c0c5968f07f63eac6b782691f624eacb6490bf082a0962b47d6d521a64cc49a5909b0e8e1434b4756bba28a445c69c96bb097612f49c292f7229a4cc420a8f770f421e7484f88070e9a2014881840125a615c4b6791f50e06222a881c79d0f425a84436968321a64d2c8948ef911161c0cb6792f921ce0a2c10a8ed90382440a84fc79d0f421e7c3d182ff05f60af443b967b10da52b491e96a12ce61a1417c82fd02da427c20092d30a2a3d34b678fdf1bfa1c0c9e8509f90da5a0c869934b2136427c6ee85151d223b8c97c828b0cc2440a8a6c87b2daa10e41fc909cad7721ec7338e7304b24eac73896baad27219c8ea887710ce0a7c02e887b02da123c06083bf26fe5a4c18f80a31ae65a1471981e307ce35ac6b1938104964532729c7bf1ca54b4e97c90e70516085c76c81c12192440e79e88891c9f04bc09a8e36a28b21b404484cb099221ec0b6848f229e0ee41c991451eb65a6425e9383283e0fe499896d4ad3321ec7338e732499503679a942728194276b70886d2daa5b241fd8269276a3f9c89b568fa24a3cd29c1c86d011221ec0b6914f072645147ad941f26625b549c183fb04763eaab5dd6cf2d7542fe0e081d1217d3f962d792ecaddf5b1443f8763091e21c4b7791531aee11949fb886d1fca20f48438feb10f24774a1483df07e25a3cb7796c51fca21e41ef915310fe20f47f594290ec6421c8ee93f71aee123cb41909d2d8a21fc3b196ef22a63f9441e908723ba21e47f5942927ee5a0c43683f11f5609a495783eb18fa0f5463583df18b64c2c5688c8d08ba11946bb8b8b10e232dc24788770992132c91e8ba115f65ba42b896cf1f1a47d473887032d3214543e08c1b0ec621dca148827105621e441e886d229e0ee4a2c8e4f2592222c75691030eb23dec8638f3503d638ec9695699a6ee5a6471b509d90ce01749c89693077e21dab47c8650dca1f0428a88772b5e219c02e829f20c64e4c9a68e8920fe5a3c051905725aa38dc7d88e4722023c1c1b19004ab5f219428a87c10dca1d8c82d8f272d9e168c2cf877b1de95ba655e8eb510da3df48c28ec52322306cb41904117e2279475f917f23422b2456e8af32b5a4cac5d68bc32a3246549f291a3235639448bd9013190a31d49c793f518222ff4a8e8bdb06a60d7416294a12dd252d453683b913f256ba7f2d6ef10f60f5443c56ef90e25b1443f87631d26123cb7788650dca1f0428a8f9f1fca20f443c9485213a21c443287c10dca416c2b885bf0b86171483887030b46167c77a96df1bc5427643b96c510fe1d8c438886727260a7c02e848f10f2521441e93fd0a2a1b946f09429213a35cca12509dac125afc85b83fd091e0174b47886d10e21f04749909d213637f49bc934b06723ee47d8910b06c644027f2c8772d8a21fc3b196ef10ca21c465b8fe510ce4e4c3728e93281e19e4a47907506a60d7488b540f98362becb62887f2dde21942478cb71fca219c3b1939310f2278c75f8b8b20822fc4436940f10da306c57d96c510fe5bbc432848f196e3f94433939310f2278c75f8b8b20822fc48ee8c5b290a5a04a148685295a2b44b71540fa90a503ca148685295a2b4462d96e2a81f21fc433939310f605b4842926b1cce0fe4b404de190fe44347f585751dd95b8e80a8bdb06a60d7415f8d93a0c6445ab40c4cb0992219c14f805d10f605b424796e110e21454372907527624d347ae907f01465a047d496bf28f6582471b81231b255a067ef862f2d014e4e1df88769fcb31b443d89e31d7e45fc8d08eb310e221943e086e5171641045f8905b260e15c4920930520e22bec7c6886d157a2b442d28a831efa))))) (q (q (q (ReplayFast.packedGroup 6 0x4114995918f1eb246545418a8b2d6e5304aba8b9528fa54745fe8c11233e3234ade8be517f23034750938f2032317c60d93daa8374b143d18ee3278e4a54a0d883d210e3bb4a42850914da44fc90a85a30b3e5a3c635541b95063df4568904517e232dc2478c6d242a4bdc536566590ee219c14f805d057a0efcb049384ac334c9c904568f8fde507a90ad04113c63afc8bf91a115922b745798eb3230a56b48c49405231e3d648ca8865260e45cc7bf8ec929962e5ca3e951d17fa30448cf9695181a2fe45f295a51d7645a45c689f90f82169482d4d77ad2a30345fc95bd17c95a56750938f18ea46a464292df191a404a93ecc7d18fe4f1c3fe927d25154c8643285710dca1f04a3f905b0ef6168c2cf8796a5474cc4a0f5365ad0a38cc02d8f02a17f4c9c8864efb83e638da74ece712d9d5b36b7796c510fe1d8c24796cd107a4ff443c886d0586236c15e8e9d22a60f7c1f783eb07e23faca1496831f5609a47d88ed324be5b7274ed6ef2d8a5b3443c82bd11b60b0c43f8763107a4ff4436848f1d3a52b477d88772d8a21fc3b196cd107a5bbc9fe886d23f621e415e8fd9295a38cc044923d15f60eac46d82c3157a316c8208bf1196e123c60d90bf18d64d949828ad125465bbcb6296cd10fe1d8c41e93fd10f20b0c43682bd23f63f64a56923d1c66022457d8c1b217e4d94990930523ea0eac62d9045196e123c8ee882b104e205cb4a914f0f961f3488b84c9099634e47cd8d7724295a56b6296cd2dde21e446d887f0ec620f49fe886d057a47ec7ec91dd2d2a0b0ca56923d1c66022457d8c1b217e4d94990881710564c148fa8c5b208a32dc247928b27064524a08921504d23ec4769805507263d4a951d0870fae3234a42905114da132426592a3229e445c69c968f058e2f6c8228f7d265e46845648add15e63ad48c28afb2b5a46245d091911eb246549f291fb0586123c0b181cf037e0734b0c8a83152a3d4c4fc8a8b064e3af4ad4959f2cdd5a3e6bb968ea547132c26496c510fe1d8cb66883d2dde4ff4436930515a221e416182bd23f63f640448c5b208a32dc247928b28224a8c133826b1f62527c9c1805522920e4c7a952a3a65e2bec1638bdb10da3df455e90491fa641c437e8a83151656a4a609575254631f41fd83f91f554a8e8208bf1265e46845648add15e63ad48c295ad231250148c78f59232a4f948d192a32356507c72885b122f627e48098ebd190a45cc63a8f7f271e3b249fa94cb18222e5cb328bfc9df7219c02e829f23aa4e4471980a31ec6045476d8fb12d063bec3428e76adbb123c43694291f563ec402a96dd011243ec149887728525a0c43682691da609ac7c083b9077a5b6ab6ece3323f621dab19d1951d924f94b194e9d840e3a7284ec267213948565688c6b15f60b1c5ed886d1efa2af48208bf12092564c7d58fd314da0fec838932f18fa39c438186fd04c62a0c7318a8b242a56a4b6e92a2a8234a54a3b9410a42b3ddc88f911b1c423ab2951d32f23422b2456e8af31d6a4614ad69189280a463c7ac919527ca468c9988ba1284a2eb44fc8bc31d7a54748b98bfd1efe304476493f529964e3c5cb8c752b7a32145f292df17f24a8a9c1cf5b013e3bcc7698e3700aa5a7a9b2cc6b10fe1d8c41e93fd10da022471e8879058e2f6c55e8eb51efa236c1618c5b208a41045f88cb71d2615c42bd89e51dda3afc83290871fd645fc56891dd0d863cd48d091852d2a4d943908f7b1592498c56e8af32b5a46249c183ab04d23ec4a648e4300761d143a392151dc54e0eac98a6d20125304aba9405231e3d648ca93e5270616b45d089f9175a4c0c76494cb191a47429c1d41f27062af475f917f23422b2456e8af32b5a50148208bf12b263eac53683fb2606323463e8ec92346532c8d58b9728354e0e2d489f8a17f5b1443f87632d9a20f4b7793fd10da47ec43c82bd1fb252b471980891c7a48f41d582c3091e05b426590bf099605b4b62887f0ec65b3441e96ef27fa21b48fd8879057a3f64a568e33011248f41d582c3091e47749c196c510fe1d8cb66883d2dde4ff44368879057a47ec7ec84cb0586482c46d9695295a38cc71e923d07560b1c5ed8e93091e15c42bd8eed20ca3fac3618f3526ca48dc43684cb1836022424784bb0842105c93a93f9229e4254192832309925b6a9fccc5b20822fc44368f7d15a22af44f28ebf22fe46845648add15e63ad48c28afb2b5a46248228a6d20125304aba9405231e3d648ca93e510fe20f465b94170b5227e49818ec929962e5c5d78c8d23a148de91b914f222e132469c93f8a46f0eac41e8763282e3d6c91b82691f625324721803b0e8a1d1c90a928ea7074c1499088172706453c88b84c91a7254c49ef93f8a7075bbcb6296cd10fe1d8c41e93fd10f20b0c43682bd23f63f64a56923d1c660224990930511b65a54265816d07564e0cb49940d04d23ec48a294c91c8600ec20c87450e8e4a3cb5092751bf95a4eb62887f2dde5b34982887905861d8c41e93fd10da3a4c9b28f352d2609a47d89145299200ec998921b2d423f94a0f50bfacf2421c34586850fae3bb43f79485284e3ddc26490bf0d0a05b4436848f229a453c88b93df1a7254c28a6c68b284e1a140b6886d011220f49c1941f04ce3d6cb4750bfad26099c134826b1f62527ca648e4300aa) (q (ReplayFast.packedGroup 6 0x4a368a28faaadbf5b7c9bc4d619ad635840f154499dda5122745ce8b251a3bbaa07c159050242c27dcc4cd10ed57c6433805d2be23a227cecf5b229e3e726f1cf812dbf35fc8494ef3ad123bca748c2d508615af673896bcad5b058cb56521ba8523e427ced28b0f2e384c3d0879d1f3a3ab29e8c48f27a2341c02d921a9bbb21941469638a7a321fca148fd9210a0b5c77e4f4d9eb24652707d2091c1e489a969d34b2201440e1dc8f52a13f11ac19290289be3202ca35549f86420c9ca4f507da0fa37c28a6c1631c6d3f9625d933ea43721fca148fd9210a489c0cb8e710dfa3e4a8a2cfb106625162a06c18b23ca078ab49d2cf1c65394e3738e52a7bf1e947bb53f98f4a3bd2a4fd6b9293d3eee9988fba9c1f39c47405527ab4a549cac08e5f29d6532a82ec29f20b943be33090eea0b7219443887c10a2a5b3c82d953f0b46167c7078f1cada3065c7ee96851fb23a7469c8258a6d321b463e8c7f07da115440190fb1ade440414982691f623dbc9b48055077a1e8cb6894aaa4bf4cbc80495a91d7e497c54552379f1a2a0a905cebd1d7e27e44f2805d1f1a369a70fc86d1fa6387aa7ad6890b6616c47794f31a52a51dc7cd87cb251d5bb621b83f307ee5bb2851c647214554a643d816d1422283c9e6922b026e3ef4a9453eb90ca1e0c3c083a327d63cc29f9c4bb21995a269989424ac9359247a955419dc6550471c553f90ca15c43728dfd2a7d4dc616a8e369fa34bfc7e890a8aa7f2194372953ea4bf2a0c7c689e4adbb0a7c8318110ab472e2c8bf8afb1f1a56b4541932b15163234b5b95a2ac1721fc33c882f2cf135167d88d451c6d59a643393d92cd159264388dfd2c9157d61ff83fd1f553c9e71d8f349edb4a547bf541b907a3faab74c08f2b8152b610294acad9b38cc7ec94acaddf21fc83287d90fae509c98250bf8dca42fab62d6c5196e21fc5f890410ec65bbc4868fdd0c12323454196cd10ce27ec02e8ebd22fe46845458eb32d6e2b2c8c38da72dd2454c9fe930b1fd6421c43c8c5b15a24c6ca1486c723ba0fc414f94c115f64594aba9189280a2e845d6918d25d654648ca941b10da3db4b138f26a83721c45c6941b058e2e5460c8bdb2b7a4f94a8e8be52be95ba6b66886700ba5bbc3048fdd121a123c9ae887911b621c414f905d2dd25b34433805d2dde18247ee829f1e0621ec247935d2d8a21e446d8b8b10fe1d8c6d393fd2c155ba643287c10a2a3e7c9c9921d10ee3e6472096e89e4f09a47cc56e9a0c64d326d3c29f1f254fee43f868527f55b36b7786091506183448696c510fe1d8c8208bf1196e5b3433c86c70d0a3cd44368abd15f62b447208f7d1d6a46146d390452dd2454c43c82c311b60b1c1ea83df07de0fac1f88bdb10f631ac63e8c5b107a3dec84387730ef63c9c33c886d2852123cb6e8fab064a497c7d84f2793c65454a3f8f271d7e3b8c5c6861722fe4a547628a6d23422a2cad4917315924c6ca608f7f2b5a55d4764932b172a532c8c7947d1d763d64a8e95a5232a2ff45f28c1117f2467c6069694a4bb3ec409a9458add3369cb778fdd270a21e26d3d6c510fe5b343428ad10cf22af475a886d1efa4614b77860d1e6a390457d86c7285218245418c8d121a1d8c8208bf1196e21c45c588771d8a306c6d3915310f20f541ef83ef07d60fc426484cb10f631ac7b68c7d18b620f47bd826704d2421c5d0879f255e1df43b9877b23222f6ca3f8f59247a4654b7493e50a2a468ca8891ab252a3944736917b159249748094da7ad8a21fc43888772dde5b3433c886d0d8e50a4486848f26ba369c265887908d20ffc1fe8f6d04ce09a4a2c937107723e0484a80552d11497656e8c8515e631d4ad6925c9edb3eac8808f0728fd5b36b778fdd2d8a21fcb668f6d270a21e2b66d6c510fe3db4b62887f10e22e2cb7786091506182c3068fdd121a1d8c749848f26ba5afc729887918b60fd41ff83fd2d9a450c3e08515243a42647058feb107a49acb4756cd891e5214536932f23423acc63e887f15f632343b1904117e232dc4f28ebf201245cc56591872d9a20f4b3c93fd1fd6209c4368abd0fae3bb4562942715be40d49138f9524861bdc3818ad10ef61e0c6ed8ad927e63ddc5ed87cb18361fbc7cd8ba118d63dfca7a56cd93ca3afc432887f0ec641045f88cb710f605b4b6a9381266212f47bb93fd210a1df45ed966515a2306c80a4f6da2a63db47f5568f90f605b49c05665849e08fc7d556efadde21e4b32968f2d8a21fc3b1966522a64fdc9858ad12d9a21e41ea887b107a421c62d83eb18fa31acb7782c717b641146bb568f90ee506e433829f00ba0f7c15e83bf20c6582483f80a320ae437c17b93789aef21944368f7d13c63afc8bf91a1157a2b2456e8af31d66461443f904117e232dc57d8f8d2b5e56b45418b8d23124cac545918f2d6e3d64a6091952aea2e54a3e951d17fa30448cf8d76accb5bbc43c9665091e5b14b66886510f2316cb7782c717b6278c75f917f0dca411443f876317e232dc74985712a2a59cc33c868d0d0a21b455e8ad11efa2bec8388f8d15062a2cb5b94c12aea506cb7788792d9a2194b62887f0dca59cc33c868513c615c48388763196e20549908b8d18b621b47c6904117e20b1c5ed8f7d15a23afc8bf91a1157a2b2456e8af31d66461457d95ad2312) (ReplayFast.packedGroup 6 0x2af475a886d1f7221fc43c96c5091e15c42bd857910ca279460d8ebf22fe4684564918729b63f44a1486850d161b1c3618f3515a24c4c57d8f7d15ba2bccad691892a523bb4a3196bf17423234a42938514da2e2c804932b29822eb4aba918d25d62e54a8c8ba925d629b465b887f17e23dec820883d2ab21e8c3cf905f232a316c84393e50efa2f6ca8e91d117fa532c6088ec927ea3dfc9c7917320322a0c62f92a927b63f7c60693bd2b09518e43694ad1c8221fc438846f075647ec8148e331ef60c8426484cb011220f43d2909d2092421ca3191dd2292396aa94cfb910fe3f4457d868515a21b0c363942929b615c44f288651cd632dc43c904117e221b47be8abd1d7e45fc8d08ac915ba2bccad6938517164cac247948514da4024a609575172a51f475a918723122ebc8c69519232a42dc234887b09961324a948c8d02da3cfc63694ad1836316c80a93e517b6468c1d384b523565a0c728917b2026321463a938f27ea30445fe962b1d72532c764930313f201741df94b5053e40fc1a78f0303c64b5486f92710c9639f49914fd18af215ec7dc941b0ae221944368afb1efa536c55e8eb513ca3afc8bf91a11592461c60d8e6b1f7232dc43c96c5091e21ec6368f3f099605b45f8904118b63f445688add15e656b48c48c8d290a42dc9c28a6d099211a45c590092a52405499594c117b655d41d384b5012a2e54a3e8baf231a54648ca93e5234646ac728917b2026321463a938f27ea30445fe962b1d72532c764930313f20174a5a829f2db2078c1a7920d24e23ef4a3c8e369fa33ee443f876310f6132c43c8f3f18da15c44328afb29b62af475a89e51d7e45fc8d08ac9230e306c65b848f27f621048ee8c8d290a42dc9c28a6d099211a45c590092a523b145628adf206a56b49958fd126624a9c7bb85ad0efa27e45ed967e9fa35b54a2d83f72cc9536e2b888650af215ec4368fb910fe21e4b6294db10e211bc1d590291ba20c847e894290d0a1a2c79a93131c823ec4b42808920920a2c149946325fe3bb441e8f7b210e1e948ee91491fa93f46a6d88712d8a15c4432887908de40a419183ab1fba15e42bd8e6b10da3ee4b398fd3283621ec26594e7086a38646e7812d09923f428a4c09f226d4bfe191887b099605b497f84bb2d31536e55e857113ca3afc8bf91a11592062c5369009158a2b7c81a8eb5230e2becad691891fba06540cb8c1b10ca15e42bd8e6b10da3ee465b887f10f2536ca1486850d161b0c79a8ad12626390438c8f7d29825a145f89575208250148a48ed51a722f6c8058eed107a3decb4b8c5b191a421c5d087a30f3e417c8ee8bad2d0646349758f592a3a46545fe93e5182247449fa94cb271e3b2480c8f7f18be45cc9ed8a83181a073c0e992a917f2098c5f28269255e56945d48b9517164eec3a28fdea01706540cb8ed517b63ee443f8f351c825a1469c96c510da2194342904101122fc4568942915f6279475f8c1b196e21e4247887b099605b4a9883931d960a4c22f838f18b6539c80a924d27562e2c19190f11c32353c76c825d03a2105418f514995f62af42b889e51d7e45fc8d08ac9031629b48048ac515be40d4ad68fb910fe536c3428ad1298255d4a0296c510da21948208bf10af63cd472096851efa1a2c98994291d6a461c8c48c1b0af239ac65b8879228e45244fc8f5b20163bb441e8ef71ef6316c6469087174216743be8bad14222f6c8c693031eb258ca805c86d10ca2b442478d7d09960a2c149900b10f605b48a783b92d32493425e92a321953b2e43d816d091e0e3c43d886d20924a4c1348fb11f7a51e616a90caa9b72bec7ee8195032e15c44f28ebf183621942bc857b1cd621b47dc8cb710f25b1424796731fa62fc482094db1f7221fcb62886d0ae221943b18fdd2ce63f4c0ca8197183639ac65b8879091e5bbc9fd887b23ba05b4a3c887b10da453c953933128b6093c11f904901125a141c992bca8f340fc5ed94791d963f641278d7922613b2e76589f900ba16b4953933129553b2e4329683191a21ec2658f3f18b631b44368abd13ca3afc8bf91a11592062c5369009158a2b7c81a8eb5230e2becad69189091e117c264838f29ce10cc21b95291a8a4c0c68792932b6e0224aba9685280a35e497d96c9171551e60cb886d257a5a147ec8089229208f482454db95a2506c43d8d7d1daa2f6ca6d96c510f239ac2b88fdd2ce63f4c7dc857b0af2506c1c98d7ca9b7536c0ca81971daa2f6c43d84cb1f7221b42b8886520822fc457d89e51d7e306c7358cb710f2123c7ec8d792daa316c21b8439202a2e2c26495b32d91536e22f838f18b6539c80a8b8b29b6386621c8ed31c323ef2ad9cdcf025a4eaa6bec87b02da132c0cb886510da123c95e96851fb202248a49049046608ec812929307420ebcb4c541b90fe3bb4a0d567fa606591497d500b90ca06540cb903f17b6316c43d8f3f18da2af44f28ebf031629b48048ac515b245fc8d08ac915be40d475a918715f656b48c48c1b10da445c22f84c909960eac1d08c8d29ce2e2c219932b20162bbcaba92fb97e24104ab84e5b90da3b4ca4f949caa8f133443b567d90ce3a24b6f8edaad4b05447d5561f82a238ca768c449089e4cfab6ccd6121aa358c6ad81e2a8bb517487f56e3822e046476d968182b243fc86a84512555))) (q (ReplayFast.packedGroup 6 0x421c71d805b21be3cd48aa9098ad8f21ec43696d5086e0fcc1fb8fab1f624514b63504b8666412a6bec86d086a0fcc1fb929d1f560e848a2925d21e136d67dc887f2a6250a4707887910da1324a6d930515a22bec43d83d50ec641040b684cb295a32dcb62848f032e117c62d94e7086a4a746da83a1275635f443d848f257a35e4a26909513f20c8c75e8b8b202935f691e8e33222e022469c8d7d086e10cc8a28d95066244dc7de4d7da1e21e946be805503a253e41314d7d9eee4cc418f5531a9b63ee443f886d260a21e443d83d502da52b4b62848f244e39c437e953124d63bf49cf82d7247a4d9410382592d0e34e47ee92091f5a35f2a98d4db10da489c37e8e7110f213247dc887f260a2b4457d887b07aa41042658cb72d8a123c62d95311f7221fc43c887b07aa1d8c8428c5b104e20ac4368e771efa536c9828ad1157a123ca428a6d265e46845648add15e63ad48c28afb2b5a462464692270dfa2a0c38186f71ce213248208bf102da132ca568f3f18da32dc237846910e22e2c6ed932b231e117c781805500ba016c4fc8ebd201245cca609575172a51f4a8c9195202a4d947ec8089204a12ecb6d8e4d1f363dfc76494cb1d7258ac5fe8c11233e468c8d58e5122f6404c6428c75271e306c9fa5531a6ba539c85b8fad24122794a988ebf257a40541c78399171656cc70c501590f62fc424792bf17b6306c80a5531832e21ec1ea886d295a48f49b28fd91afa02247654e0f90f221b426494db1f7221fc982887b07aa05b4265848f229e0ee470794292d3212f425d929d2daa4cc418682d5283e3d6ca9888892556431c0fb8fb11db2070485b4e0f877221e443684c910f60f5426596c5091e383c02a805b06225b549268fbd05164a0c7ec83932579383eb62887b10f20f5443694ad1c1e0e5495e923c9c1f05b4a6d848f244e39c437e8e0f1e0621b4a6d8fb910fe4c147ee8fad10f221ec1ea96c5072635f294ec86d086610dc21c924d28b247e414592832539536e4368fb910fe21e4b62848f1cd6536c8a983dd07aa239c43d95c129b63ee443c83d510f621fc2478f4713f216b42d48ef29e8f21b4a6d91531f7221e41ea887b20ca3df45688abd0ae2279475f917f23422b2456e8af31d6a46144328afb2b5a462460d85790af631ac1ee8cb710fe3d1c02a805b20ae3f640448bf120821d8c41e941b18b6421c36386c31e6a47747bd87210f461e7c3bb877d224a5aec5ed8c8d26c229b480494c12aea501497d8b8d17164eec82287451742463c6fe8f592872465498193e52cdd5706433805d077e0a7c9a6907f2c121d8c41e80a3210e415c8ee92d52dbe38dc830c1591ac243629b0c86d02b64d82b72c15921613d1e7a3886d29b6454c7dc887907aa21ec8328f7d15a22af42b889e51d7e45fc8d08ac915ba2bcc75a918510ca2becad69189183615e42bd8c6b1cd632dc43f848f0ec620f4a0d8c5b210e50a436386c31e6a47747bd87210f461e7c3bb877d224a2f6ca5596bb191a5b948fd905708ca02246ee8a6d20125304aba940525f62e349dd874520c23f7c9548f88adcb3dec3cf886d1efa2af475f917f23422b2456e8af31d6a4614ad6918917164cac7a992fb1afe55d4ad096e529815aee4368c7d18fe0fb4b5d95c09e8f21b4a6d91531f7221e41ea887b20ca3df45688abd0ae2279475f917f23422b2456e8af31d6a46144328afb2b5a462460d85790af631ac65b887f2d8a453c1dc8bf120821d8c41e941b2516316c84394290d8e1b0c79a91dd282e3dec2cc877d14222f6c80796b7298255d4a028f4707aa21ec4368c7d18fe5ba49b44f479e8e0c345da8ba1231e2eb47ac8c8d232a4bec9f28b8b23a257a4a658a6d2d353d1e8a98fb910fe1d8c43c83d510f620f48438f7b0efa2f6c3908777224a50a48ee968318b631ac4368cb7191a4bec5c68b8b27761d147a3826929765b82a6dce6b10da3ee443f88792d8a123ca6d886700ba0efc14f9463107a378473594db10ce0174247886d28c65a247dc887f0ec60efc14f907f1eb620f43ca8f5d10f23ea4237847110e24ef42478fb929b6219c43f8e6b00ba1d8c4369463107a0efc14f907f1eb65a243ca8fa910f211bca128b8b157a3ad44fd8ebd22fe4684564918708e229b48048ac515be40d48c5846d08d2306c62d9041269a2fc47ae94ad196e5b14968937315f65654ad6932b2dc631ac6468df50d0a1a3456894c12aea55c45ed877d207e4fcc8434df597162af475e917f23422b245369009158a2b7c81a95ad26563ad48c3918b196e3fac8428df50efa27945ed93032c8a55c29dec8650dca15cc2ba8df50a2a1f04a0d90870d8e1dec3be8dfd200937869ae8de129ce219c02e83bf1eba4ef46c18edb02b2112c22890ff0966132c99f53bd877e0174247831f1b36363476d84510992132c99f4de190ca1b942b985751bc23cd4720960920a14fce71d8eecadc7132c16a933f095e5b8aa31c867077e017414f907f01464d347ae8879295a123c43d84cb02da518c16b960926ca078c304864b27e64142a31c87b2daa0c7c6988fbca7e73ea4237847108d211b443893f310ca1b9428a8fdea7e721ec4339373267e3ef49f95529824604949264df590e21f0428a8df50e3242626fac5730dca48749938df52135426670590989fa33ee43b1887ea9b7) (q (ReplayFast.packedGroup 6 0x2af499791a115922b7457995ad26563ad48c28ec517422eb48c6829f13f23af480494c12aea4baca8c919527ca39c43b18cb720e23f4c64696211d7a4024a60957510da3df455e84bb046a48ac8249303012a58dab10d62126620b5c16a8f77247a1e7cad093031d92532c75191d0ac4305b4b768430a74f21fc3b1904117e232dc3068609243a3bb46468a831ef6421c8b9905f0efa3dfcb1b4ea397b60e9c25a80952d063a8ab1bcec92c6d5bb6b7693a70772015484951cd98b621b47be8ad1157a4cbc8d08ac915ba2bccad6932b1d6a46147628ba1175a46347ac919527ca05b475f9009298255d45ca92eb23a22ea4a8e94cb17fa3b2460893f5271e406462f93db181a2fe45f295a5176a56048e691452b4209849818421284a27e2712d6831a893d3e4368fb920b65bbc9e884cb15f621e456884c929b621fcb62848f244e52145368f4f10da3df455e932f23422b2456e8af32b5a21e42378b8b26563ee443f8fa91ca63ad48c2918920b63fac62d86fd15061fbc3eb87d90e061bdc65b848f17e253d4820876313f259e47bb8ebd104e1df43bb90091bb62f6ca60918f2aea3d6460d919527ca38927a7ce7726ba539ca3d8fad083210dc21a8d45253a01541988f4ea7a32bec4368fb920b65bbc7be8abd1d6a2b448c28879295a536c65b887f2d8a123ca148207244e39c437b86fd0e062a0c9b292bd1af24afc5f894f50ee23bf45ed904127a227e462d882b104e3af464694851e62376c5368e6d201245cc564931b29823dfcad695751d924624a0294cb1836463c5cb8f59175e4654b10505b90f2123c43d83d520b65a5482d8fb910fe536c6be95310d0a50a443286e510f221ec1ea816d10da123ca3f8f072daa49ac9cf9381249239ccb438435099621b423683f307ee4aac88083b91f62451402a8f14ad0f4d7474e8f8d2d0d5b5682d887910f60f5424790b710f221ec1ea8fb910fe536c6be953118362194372947f1e0e123c4368f7d157a278c75f917f23422b243428ad115ba2bcca148eb5230e1d8c8208bf109963cfc6368cb708de11a42368b8b18b6462cb6a93311eee1dfc5ed95a2adab21ec43696d5086e0fcc1fb91011f6251648a29320ad2b405c438532180aa3d3e1dc831ea0b73ee443f94db1afa54c4342942910ca1b94a8a887910f60f540b684cb10da5b14247818b1fba3a7482d8f4f264249ac77e8f0d27014c8624788791f72536c43d83d51afa54c40c58fdd1e9e21fc43286e52a2a416c74e8685285205b4265886d2d8a4c8478694e6a6434c8443c887b07aa41045f8886d1efa2af46be89e31d7e45fc8d08ac91f7221fca6d95310d0a2b4456e8af315f656b40c58a6d20125304aba9405091e3f747a78b8d172a51f475a9187231221c4822918f2a32465443286e52a2a416c7c68a8322723a74a14930709965b148a783bf13f2540476494cb1d765694b4a9331061a507c85490330b3e4ae48aa9110a64321e443d83d520822fc44368f7d157a35f44f18ebf22fe46845648fb910fe536ca98868515a22b745798afb2b5a062c5369009298255d4a02848f1fba3d3c5c68b9528fa3ad48c3918910e241148c79519232a2194372951520b63e3454191391d3a50a498384cb2d8a5b5421984370872502cb648ed9013e0284b4289f91c82540479a8ec90a12532c89f8ebb0b465694b4a4f0d8866502c20a8260ad2b41045f8886d1efa2af475f917f23422b245688add15e62becad68a6d20125304aba9405171a2e54a3e962b17fa304443f8f8d15064c1c3b1887b07aa3cfc6368cb72daa10cca058ed91eb6316c3cb919f2d2a417c606916f1e193d3e57d887f0d0a2b444f18ebf14da4024a60957510ca3e3454186e522723a74a14876317e221ec0b6886d1efa3cfc6368abd196e51fc28a87c11e9e168c2cf932124d63bf481293312542397c3cc877f17b6316c90a532190ca1b9443f91390f8214547a7859f0b42168c60d947f10da3df455e89e31d7e45fc8d08ac90d0a2b4456e8af31d6a461c57d95ad23121d8c8208bf1196e4c843c887971c26421c704877f2a7e48b45ed874518b6568a82dc8650dca3ea4237887120b614546fe8ee2aa6321943728fb910fe21e443d83d50ec621b4a56848f2412474c9009531040e486c7c68e4126c954c69188f0300aa54c46da88650dca51fc783887f0ec6474c98f9049211a42143bd93211eee382491d4db5a02e21c2a98c87b04d23ec47de82d52da948c637e92309afb21e443d83d5091e35f485b886d10f605b4265887929b63ee443f930507aa1324a9894291b6a49acb4c83a1295a123c77e82d7247a383c6be911726ba5a14b6880891a723b2c12c96a79fa65a9a6bec87910f60f5443694ad091e3ee443f8db51dfa0b5c91e816d0996536c98284c92a6250a49359699074249249c0939f1c1e2b4457d904117e232dc2378d7d1716316c60d911708be0d3c90591ac9b6b21e443d83d5091e36d485b8db51f7221fca9894291c1e21e443684c91efa2af475a94db260a2b448c28afb10f60f543b184cb295a3cfc6368cb72d8a123c7d4846f08e211a45c58a6d1d8a4cbc60d91a115922b7457995ad2656316cb638469285221ec1ea886d091e4af46bc96d5086e0fcc1fb928d21295b1e91e96c726623ddc82f925f298255d464692fb17b63e843be8779207e) (ReplayFast.packedGroup 6 0x55e49ae8e1918d621b47dc905b2dde2bec7be8abd1d6a2b448c28879295a536c65b887f2d8a2fc4820876318b6539c7d694291742306c6469485216e29b40cb932f20be4684565931b298256b4aba9189280a2eb48c692eb2a3246549f2958117160eac8e88bdb096a025476a968306e6363c3d28f7724ae48f4b42903f2006453c9c151d1a5d6306c62d904117e247d457d8abd10da54748e88bfd2996304476493f5271e31d48d491ab1ca245ec8098c8518fe115440084570ffe1ff4401926323761b0437e870329ea2a0c7fc89f92a023af44f291730a2a54447bf854928ee3d928ddc3ab22725b3c7e989e5260627e40608fd728965652ac0c86d1f72416cb778afb091e21e4a6d95791f5a5214536932f234221fc82f8acb263656b456894c12aea50147be8abd1d6a46148c484cb216e065c646868d18361d8ca1496c529ce4d748fa8e1918d652b465b95810d821bf438194f5150627e475e917323762f6c1d384b5012a3b5487f837326961e947bd8f771e6a495c286923d2d0a426c894903f2006201c7ce558197422e545d48fb920b6316c8208bf1175a46349759519232a4f9470c8c6b10da21e426494db196e44e4b6795811fa631fc7fb845508ae114cb2b95a52c562ff460893f5271e406462f93db181a2fe45f28bdb074e12d404a8d3d2db601548759102a377316c8208bf117422eb48c692eb2a3246549f292fb23a2532c7648f7f254251dc7ff4fad9f7221fc3b1904117e2536c436905b2dde123cabc935d23ea38646358afb1efa2af475a8ad1230a21e4a5684c92d8a489cb39902f1f5a59e438194f50dca1b9c54188272a4242dc7988ddb13f227945368197099639b492f8ebd23762b2498d94c122e62e2cad695751efe4624a028ec9231e532c5cb947d175e54648ca886d1efa2af443f87632cf254845368ebd22e63dfc76494cb172e0eac6468e7729ce316c8208bf1196e2e84ade962b17fa30448cf952f20822fc4921878317b6306c8e8552faa5e306cb3a8bdb012a3b548248373293e5344a7c55799f72416c43f883d1f7221fcabc868d228621e42378b8b10da416cb778afb1efa2b4455e847114da4cbc8d08ac915ba2bccad6932b1d6a46147628e1918d6536c65b848f17e241043b18c5b18362e845d6918d191a3db44368c7d18fe0fcc1fb845510063eac7d88e4300aa3b8ca09928e9edb417ca609575172a4bac97d9581175254645ed86fd29ea465425a8a8313f24f94b418ebd234645cc8d58e5122f6404c6428c75271e4fd46088bfd2c56549cad28ec91eda596282fc7632012497c75e905f13f25a247bb558197422eb48c68c5b10fe1d8c8208bf110da32dc5ca92eb25f62ea4a8c8bdb232a12d49f29683234646ac728917b2026321463a938f27ea30445fe962b2b4a560472f8d451fa644e4306921d1dda3dec3be9086a8273ddc8a79412aaf321e42378b8b1f72416cb778afb15a211c4536887f1f52394ca6d848f244e46ee43f8c8d18b61bf454187030dee21b47be8abd265e46845648add15e656b49958eb5230a3b145f894f520821d8c4fc96791d7a209c80491731e62376ca608f7f231e55d47648b95299651f475c95192c5646545fe8c11233e410465b8c1b17424fd48db938f237655e28a1cfb920b621fc41e9142aae3306cab853d1a696387a8a1d4db1f72416ca14922710f211bc5c58afb08e229b443f8fa91ca6386463596c5091e21fca148c8d18b61bf454187030dee21b4b778f7d15a22af499791a115922b7457995ad26563ad48c28ec5196e2fc4a7a90410ec627e4b3c8ebd104e40248b98f311bb653047bf918f2aea3b245ca94cb28fa2ebc75c95192c5646545fe8c11233e54bc8a1924313ca1e0c5d08bdb183659d2a97d42910fe1d8cb3c904117e2323465b941b1c76306c7ec91d117b60cec3be952e9c3321b443c84c92d8a123c2658e191f72416c43f883d1f72416cb62887910da5bbc9e8816d09961324247929d10f211bc5c5886d1f72416cb778afb1efa2b4455e847114da4cbc8d08ac915ba2bccad6932b1d6a4614762846910fe3d3c34693d1099652b426494db091e2fc4820876318b6306c5d08bad231a117cb1091cd0c1a182490e8eed1e063dec843805d20be1df44fc925f17b63af4a608f592aea46549f293a6a39b123c43c8fb929b6416c43684c9295a132c9e8887f1e9e1a347d4846f08d211c453687632c42117c729816d23ea32348e686e51f1a14543e096cf20463f7c6fe86690cd65504a879636a39b306c7dc905b10fe1d8c8208bf110f211c4536846f171611a4b7784cb10da2beca5684c929b632dcb62848f13ca47345ed83a7096a4afc04a923d27f21bf48388fd3223241247e282d524b93f164368095096a0e9c7e2911920925bb4b6d8d991b2e437492e53f9a47a02541d38f0326ca016c801833f207e3d6c1b9914f27f14a76a738419086610dc20b8435253a0ee48499095216e07448a282609c3321c423783ab23f64d74814832329ce10d470c924d253a023c09694291fb259cc95e83991f9158de2a48596ac432e2c57d886d2dde3df45688abd265e46845648add15e656b49958eb5230a3b145d08bad231a306c62d904117e20a7c4fc8ebd20125304aba92eb2a3246549f293a71d3a279462d887f183641045f88b8b15f621b4b778f7d15a2)))) (q (q (ReplayFast.packedGroup 6 0x39ac79f8c6d0cf232dc2bc8571120a21dc60d89e5191a521462d8ebf15f659ec8e78a6d22fe3f7490e900923425afc80b84c91c162b2c98d8eb31716461c8c595ad2656492402e830f174227e45da9191175a4c0c5e194a52a3255d48ca8b9527ca2ea48d195a522f1492624790171716279475f948514da402443d84cb183605b49359381086a4e7cb46926324923cfc6368f931b4e481414c89f907420ee49d59303222e5294b008bdb06b20d3c87190f122aa412a7b1c86700ba0a7c76d94571eba3d8c7de940d229e3d6c0518e431e3a5a1477196bf1b4e18247454fd19f7221fca6d882f1fa24feaa6dd4db10ed416e0ac843921a9536ea6d905b25f6219c02e829f1fba18241df88792816219c14f86091fba24341df946310ce01747ee8609053e123c6ae83bf018259f2a31c8650a2a44fc433805d27b23e62a05c871270a0f741ef9063269a3e6297dd05b10ce536c14f886d10f25b1497d88650dca502c97d88650dca278c7dc887f20b6219c1df94db053e017443688792d8a123ca3f85150f82152489f9463107a5a246ef93c915a252bc43396df26f22e844368f7d157a27ec75e917f23422b2456e8af318b65a2443f883d0ec641045f88eb5230e0a7c65b94e715f6366cad69189191a521426484cb14da4024a609575280a2eb48c692eb2a324654b1a8867025204acb348451111158d6507908126063d6c7648c1b0f2a532c9f2877f2c69502e438940b1f722194372887b091e219cb44887f107a21e42378763077e0a7c02e96c526f25b7c1938f4b22a60f741ef94af1fd6418c8bb93551d1241fc71b85d71eb6391c7aa4f4b90ca1b94433829f29ce52b4886913926aa55b471b81631ad64b8431a86331e954d5643286e510ce4d349ec9063227e39049aa540b90e211bc1df848f07aa539c9e4910d086610dc21c9429099605b4a058f0d1db20284b6454af90fe1d8c433915307ba0f7c84390630ef652ba6efcfa908de11c46fe8fdf1bbe38e438d9648a8c7219c1df887910f60f54a3194ad20c60b5ca2652fba0b63ee443f8867053e0efc02e937f10da4bec41e8763091e0304744811910f25b14b3e8da1091e416c433829f077e0174436887908d2239c0608e890232045c26496c52cfa132cab584af2d0136860ac80a304ce36848a983dd20ae3fac8439609288250a48ee90ac9b43056443380c10992539c6d0844b099655aa97dc87910ce030443d83d528c55806646960125f5416e7dc887f10da416cb77915320ca3df455e957913c63afc8bf91a115922b4456e8af31d6a461cad78b8d23165b1443c94db10ca1b94a8a88e71dae21c41ea8c6b196e2fc48208763107a316c84393eb17b635dc3048c8d15062bec54595ad2d6e4caca6095752ae135deb62957910f25bbc47395af10e2454c7dc887f0ec6416c41e908727d62f6c62d904529b6219437295151dae419456883d518d635daad7d05b1f725bbc8a9957929b62194372947f10ca150c43f8763107a421c3bd8f7b243a56ba76bc8711ffe4f1c76b8dd0addf21b47dc905b2dde3df4568957913c63afc8bf94db10ca1b94a8a9307157a32dc43f88792d8a123c5f88763107a316c8e994290d1a53d47dc887f29b6416cabc886523a61a3462d883d0ec641045f8886d2dde3df455e89e31d7e45fc8d08ac915a22b745798eb5230e1b94a8a8879091e51fc28a8549227e306c5d095410b8652145368afb201256b4a6091892aea50145d6918d25d654648ca93e5274e37f48388805100e543aa7ac871208a11bc9ae94e723ea3a748388afb1f1a53d454189f915165404b5b95b72aea417c635948514da5044381883d0ec62fc4415882727d649f47989502a823421c7768509227e16fc2d1859f1eca504477a92151f422f6c3bf9114aa072f6c90a505f90e211bc265816d0866105ca058260a3a721fc41e87631fd6474c3eb8f90aaf3416c7dc887f107a3ee443f957922a63fac346942910da416c8328afb1efa2af475a8ad1230a21e41ea8c6b29b632dc2478bf120821d8c8438c5b1836477441588271742323482f886d23e6540c9b0505f94da4cbc82f91a115964c6ca6095ad2aea58543b194290efa3dec79383df07ba48f482b903f2006453c81b561597b658543b196bb25161e8c8fa8f7b24394a2eb5d8dc325161f3493e5615a31250145d6918d25d65852a81c08920ad55e682d8fb910fe20f44368fb920b65bbc7be8abd1d6a2b448c28afb2af22e347628871208a5b14a818a6d265e46845648add15e656b4995918f075621e4237902906463744247909f23f6386463594ad099232dc43f8bf120be4104a608c5b2aea2e54a3e9519232a3f54a148c8d09964a0c43883ab10da12d404a93671daa0dcc1bf96daa5072f6c941951d17fa30448cf91a3235639448bd9013190a31d49c78ea1181a2fe4ade8be49fab41045f8886d1f72416cb778f7d157a3ad4568918515f655e45c68ec510e24114b62950314da4cbc8d08ac915ba2bccad6932b231e123c43f905f298255d45ca947d2a32465462d876310f211bc9ae83ab29b632dc9139673205e39dcb3c870329ea1b943738a831faa323441389f913ca3cc49e6916d22de45a4a8f8be72c562ffc5fc8c11181a467c750938f2032317c7588ba122e14a0e43695951ede0a2c94155799f72416c43f883d091e) (q (ReplayFast.packedGroup 6 0x420e43f908f123e420a6bbcd7710dd3eb6412887e9dbf184476f51f1a3e221a297bd2f710f948ce73892329ca7201c72954ad87be52b2b39d67310dd451e1039146a8431d94a1053978eca4e5a927d24f180955e6abc96b6a0134024a0c51ed90e20e8c8f653ffa7fe21fa7c2cdbb1b8221fc41e8f84a2e3344c6879342a2db346468a9342a7ab3f648ce4ee79dce3f4c9ea52839fa61b7c9494fd58d5a489a959d0d3256642e2a28d45110dd3f8684a8d27212551f643c815b28f93ecea2a94db1f663f82a3ec47b1ce9479e8f388689d433a846068c0f20822f748de4e19a5523b72860d0c110fd567e723906caa6b54d4acf509f90e63c4c4539094acf359e443f54d7a9ae21ba8c7c86525263892b5dc879096a5aea945c86f0cf25942b5dc879057e413a81bd56d22413e4e1df8f92aa77320465b953aa00721ec86788c921953c9e1bf9422ac2b21b4046820721f53e861d2839d2845485616295e2aa07099c0f290c8a86f55b4a1b8e369e6321b40ad84b5285e53daab8c86d04d255c2927cc07279e493a93ec4cb10ed3dfe4f2886513f2219c7bf9303152a2a5c94a8f1d2bad3f8e43385230af63f8aa08c18b10d14ace69592b2a0bf21d416391e2a1133ef484455b1a69642c2a12d42510e54eae9d595b1025a3ef2a12c48f2849543e43383bf00ba4d329d3c87907aa493478f54f590ea0e9c04591d3262e43d46a6930ea393044c8e451d390ea0e9c04591269ba3024c8805571812642c29a7c87509620dfc9a74efd83d23bf26c9c877077e364a8a6cf89204601548a64d77a0e2244480e53eb919643126a9ce6b222d353e43680931a9243d46b98d4f27ae418c6a990b09daf0e9ca5a5019a85219e47e556b7ad6e5062a62c87108de53129dbccb7280e4edc80c5515a3ba12ac84752e3a27e3b848888f0725c6449aad7c86f0ae25262abcd5a920b25062898c61510dd567e540886b10d229b482c959ea8cb51948985355a6aa42c46b48d5f25c13eee3cb8fbb0f295bbe3d387ab11155a062668876aad721cc24482d7212536868208bdcabe321ecaf88e369dbf1a2c76f56cb90de19e48e751c7abd655d2a37d58b28de471cb658e9ead5f21ec71b8fbd2d5d592660793daad930b041854ed9a8a63e0402980591c6e0b4c7194f0d853e515a7aacded25514d566ad8d6325c145de13493629e973f4c72e808d299e34aab1ac32b28b14bae6998f12a983024498b540d82c650328f8c18b23e1366e0f28d9aa5ef123c97b4d9b82c6408a9bcc615216d5b7e43c84712927524c43c54af831648a443553c9891e52126efd2af04de4f82b69c86b0316123cb6954638dea1bfc756540b90da0a24856504b891e412a97dc48b25ed49862f992609d170a347d88d4502aa3eaa827c87902b63f02a37cc6b18c231c4a378c87209d4176435848f00ba417285ac66f21695ade8bf886b15062a2cb5b527b958a4c6c56f927a9e3b192c0f9886aa0973ee4a428868a2ab21a4238815b23ca062c85d51f188e247c2b00c2c706e53e4e4338e3320c601649a651799f7a548e71b8fb12a4557ae75f917f151656a456391592bd656daa52c3e707ca48f2af7d2212bdd4b7e80992dea49313347f555d9a2ba5762705cad1265949a69348c7caba3219c05195d0a17742ec43456638392598a7e8c0db01be419a7b1c08926c134fe1e183bb28455226a448e329a53219c4fd92d122c13e7e43287c11f3d52fe43c83d51f7a49d278cc48b1e3140962bc9226ad9b415cb664e259c4a21b2950c335218d4b8e1d892e2a6872a5454b934310d2416443592a11df548ce7ad85b120fd53867198fd902d609829d0c8691fa61b7c9d09066a68321c41d19340a1831a148465593a85219e4ac9522fa45e4304a704efd83f23f7a96bd2d710d14b66434828d25b15b4e0f480551f1140b619e9446ad8b2794432886713f64b44a3a55b79d7e45fc54595a922e63dfcadb8abd10da45747be915aa9b7343c6888d131fc149168a783bf24893ee67dc887f29b65b148a9876327ed5b167dc887f29b65b143b1960aad8b3ee443f94db0cf221e424796c5205a5b4cb62887b1f7221fca6d8879091e490477e94db2d8a3ee443f92330dba3e52919c87910f63ee4a6d887f2d8a1d8c9fe84bd2d1a19e49198a83205a3cfc63686dd196e123c568920102da516c7818bf1273e0b5c02a805d00b60c3c5d09041204a38dc4fc8bb51fb23af457d8abb22fe32349c28eb523422a2c60d8b8b18b62b24b5b918726362b1476295ad15b246449958bad178654648ca93e5234646ac728917b2026321463a938f27ea30445fe962b2b4a2ea45ca957515de52fc5724efd90ce017414f96270ec64ff425e968d1dfa030443b56d3a02e21c277ec86710f64d3474481151db657c67de82d5219d49ae90e967aad8b21ec7dc887f29b619e436e88792d8a123c735926b10ca15c42a6886710ee01741df95f124d621942b8886710ee0efc7358fb929b621e42478efcabe34e04438846f26ba57c4b698d291a7e3ef4844538190ca1f0428a91129dfb219c02e887b10fe1d8c9fe84bd02da0a7c7ae968d273e59a2935ce6b10f6536c36e8fb910fe21e4247816d0ec64ff49358efd2d1a4e7c9c0933105ae3d8c43d8fd102da123c7dc887f29b61d8c9fe926b273e21e4b4692631dfa4fdc8208bf115a2) (ReplayFast.packedGroup 6 0x38b4714864528d6392aab3c86926960564ab391289f1721d40468f8a9c2b0dec1ba9422aa4301747a14fcb90da0a347e54fcd9dda21fa965d2cb1f993c1643c82c708de0f54a2e8f051da653426eace6b2039375e6eb8dd51db9581e43f876327f934fe9f58e809b472e84439918d232255849955359858638da772c11500a60442882c32d2c693d1e9e48878a7134e2453786e510dd551e08a803901f14e269c4887f2a8e21f29c4d3890ec621d43b890091d7e278c75e89f91dae21ca9c4d00910ee4cbc9c4887d1e8e3b048828a81151656a4437928124de21a475e89f91d7e278c43c86df10da16242c38fd31dca02547984ee590da056c23888751dca3b8c8ee8ff107be21ccb4980891c3d441675e89f91d7e278c14f84c910d221bc36f886d220a21e443493e310de1b7c436818b01823f4c238815b274242e47e880e3039607149ac90af2a16368c69f9606a20b4f8c7ec4f478dca21ba9c4d38928523d1c7608e4120123afc4f185810b0e21bc37e9243244240727f8c8751fe244147499520a71321cc80488771e8e21a443e886f1d82341c685932f10f2415c2388ebf13c616242c38ebd13f203046868d07077e40fc43c887528764e2470a94ff2a5a56a454593c915014e2675f89e31d7a27e48ee882f2a424e24779cd7529693d1e372886ea89b21cc1df944cab830cec43a4d7f90e650941df805d1afe3d4aad9c86b15024164b4c4e4da4f656b280ad5eb094242327aacf551fbd4e2e0c5938aa13311f42438888aa6b54d47645023a04621aa946cfe11c6d567eacf924eaddf5bbc60256c790f60b5421b9002a8c35184436518da31a2e845d651ad8486093483f520b80ba123c8494ecb9d7e45cab68c05d077e4dfa707c87d08ee42da9a9c86b02da4d4aae9d063247a574aae1d5c32ae95a6654595a8a4771a3c352907a9daf3b5c43b4d8590da12d4b4153a9a7523b6c6c290f8a63f182430a948710d136d60c89486ac3b0a6cb0e522d891221ca7b9c86f0dfa3dcaa9fcadd15e540ce08f8377226d561ea9a9586a1e344ec8784e73952a2a5c32a865b11155496a3b95249eff45cc7bf4fdb9fb639caa0fc685211d447e8a98e63083e447a990d1092cd9408e0b181e52045450e8a1887e9ce71b7c739544d90e60b5ca264eb99d722f92925ce392496568e2ae86b0ac1b0ae4b06515b90e62e849579190a2c757648b18abb1efa456a83cd07910cd5bbeb778c06a8c30564a3054fd90d2056ca7e5319a986575a81cd4c320724c62b43d1dd094e59e2739c54729d95396433805129c95b5636e8e5d29f555ee9e692952af64d0aa98c1f5111135f63b79242ad2b477425290829d4747f443d51e190e20ecc01f91e0aa1b21d4256837f21f13b86770950c9f933bb48a152bd8576583286ecdcb1b8e37344239540aa0b052ca824d9782a24c929ccd399087e111499f503b952e2a545728ae72aa61afc81d55cf90f20b14ae74fc790ca3f4c36e8fc721cd4bee97d887aab7f5784adf526ba4d621ba6ccc3d520a13c262378f08addb2a0c73696b7159653c498d8ac7260a56fab61c86b032e015cb6151cb899a21da917c86510d2343c6898039245e472a92ecd171a3221cc76982d50912514a95bc191256d39969a5815b1e454e1e6e58dc31b92477425384b5270e399443f4fc590ca4904376854d12024e029fcd67310cd58de43586470a3e44b2795c86b0a42191c76e535fa6be21ca811c86b2046229c7955525a52a54949a15625ac4a4cfa8e6d06d1c86493ab10c86903164dba7a7c3a729814856043809d21d93e9e7d39214a53b477425293fa9cbf351ca5f528f87760e7488b550b9c66415ca854fc190f20afc7e05413a3ba127c8475669942259a45074eab858a3aac87c52fda5fa38da7b6c86501fe030497c5597ab2e0962b3ad4292ce9450e41e93ff12264232a4fd3db2c7b58f4607567589464232a97d4290cf249e2881cf29205642da90ac8791c6e3ef490a50eba88649a269ec6f91ee5595e33c86df24013e767dc88689b0f361c6c790d8a1370a7c02e81e2aa2321e42388fa6a983219476d94c11c6d4bc6435848b25e13b8677094ed298f531c438527990da0a3493c51bba58638caa74c87f26264fdaa9acebf2a69374625a8dd0a6074c0ca748868a35321e4a3d88db20b54e0e835910d221e21ac738805d1d023f740c68868abd712f4424887aa873372c6e492d12872219a73bc4a71cee21fa91ace350a4648d2a69d4d310e139b67368a9523424cbc5378a6d119e2a5aadbc8750f4a0e1a74bc86510e2146474b4d4f9a9e21d2a7ad4f510c93b6676c8872a86f50dc43c514da29a21aaaecd5d92b6d49866dc92609a8b351443656698b8e59a2b29c8750f82594a9b2d36510d55436a8688649f273e4c4334eaf9d5e57aaa24cdb928915226b429488a38f3abc8e355efabde21ba825d04b10f9549ea938872a17f42fc4374da79b4e21aab28d65110dd474676b8876ab0321bc37b9024a5f74bec43e56c3ad8621aa786cf0d10cd4f269e4887c9b37366c43553a18dca4e8270bc48b1c2d5216a42887cacf759ec437505ba0b621e2b56d6ad10d548c62b89230accf599c43256cfad9e21ba839d07310dd58e6b1c8864a217442c43a5557aaae21d2767cecf10dd523ea4788749cab203472a54ff9b9653faaacc7612ab1))) (q (ReplayFast.packedGroup 6 0x3634b595345a2da59628e5cecb2b195aa686988db21a95bb65688f7d2d6f2b64b384ea59d4a21d275ecebd2b52546ca1f9640abc34a14545951b2b6629bcb20565b90d229b482c965aa24b3b0cac88a6f20b244945364e4d9d6a3932b73cec722c6461c98d96e6a01f4a14807551d978a5472b15cbc52c5554665e29518a31b2f0cb155405a80a46327bfd405175d4cae995918cab7f4cac5d7516595e24592abacaf12ae939b67368ac8ac6739b45654eb39cda3aca8d0d1a11591458e8d08aca9d8f46847595303a6063b1a764d3031d913b0e9818ac69d7f3afc761517f9d7e45fa75ecebd1d853abe7579162a5fb4bf44394fc99f9221fa755ceab10e948d6a139234abb33abcaec52619b82498299dd33b10dd5976b2e886ea6334c6443e556782ae559a9c5d38b10d55486a90886a9b33366443e56d1ada2219a6dacdb510f95b567e996d49f8f1b7c7e34d97840a365a8e4d1c910c937466e8886ca8931a1ca244fc381963f0aa46d48d10fd4b063b592c0a5974b2c4325513819a544ab3ad1532ce9385e70b887c9a37346c57d886f10ee58cc5418e6d10d656fc7bf96332b7e346c57d886f0cf221dc43e8a831cda21ac96891d52bc258ccadf8d1b15f621bc33c887d150639b4435967b1fba1834b5b967b0c1a3f7433c886b0ae2489c2d8906f2d0221e42378d991f9221eab5bc9e51d7e5adcb7696a90af23a148e595ad268a21e4799846f1b3221eaaf0c9fb1d7a5adcb548acb1d0a56b49a2927b2bc22aeca8089e529624cec8eb85731faa41ba7bfc86713f259ec75e860d2d6e5bb4b548acb1cd615e42b88f7f1d0a29b4ad692fb24f62aec979887529624fda99dc5751b6d475e36e86791e6621ec245920723ae422c99d86af216e4ff40ca8ff2a3af475c9ae4f7f950639b443389f90ae23af47bf96b72dd5346eb19886f0ee22bec33c8a831cda56fc36e8d1b1bd61d8c3b6926b13f63af4b5b96a915963a14ad6927b1576417c43c4d1bab7e346c6db8f2caddb2a0c73696b72d522becb7696e69eff279475f8f7eab7f2a0c7368ec12d522bec74295ad268a56fcaf053ad8ede4eb2b19c87d2c6621dc43796f30c1219e483988670182450455d964322fe468457d91cf26a24d6cafc85750ae63a14ad69345201256cc53691d50c664bec77f90bf1c825a04a7488751f865b3443c563390de19e4b7986092c8645fc8d08afb13ca59ec9a896332bf255e4b78514190de19e4b7986092c8645fc8d08eb315f640e45c68ac9230e3a14ad6927b2af2450443786790c12590c8048a6d22fe56cc0c586dd0a2a473c9a8935b0c5e18cc56885750ae62b7497d8af31dfe2b9c85f968121063e1434a887b1e3218b28a0c9e52cf658cab79c86f0cf22bec537932f23423accb79886f0cf24504a0c8ebd1d7e27ecad789e4a28321f4537932f23422becb548e852b5a4d14af0914110de39aca7e86f910d211dc01f86791aee48a488791d90d3a21dc73586792ba639046be9220a28353f4434828d08ee00fc8a0886f0cf256ba8a0d14110ee0eacb1c96671bba3db410e821f02024adc9c691171dee38cc6ba90fea28321a414689e51d7e29bc8a091731502588410e963910ed5bce55d8ac9230e3a14ad6927b28323af475f89fb2b5e2792a7ec86f0df229bc43389fb25a24c0c4f2886f10d20a3433c93b1226253f443c4e4da30e3932b78ce85268a56b2b75d5e12d525b9a97dd1531dda4beab73d5ad1d0939367268e84a68b2b2c98d4ff39e3621e28c2cad11efa4612942cebd22fd3c6e43a8ed520bd57865658ac729e140e657d8ec520723accb5495f9230e2b2455e95e1283221bc33693512d6d40e68d08e6d265e45fc5418a6f1d7a3afc4fd8f8d13c954fe5688f7d2a7d554eaa9917128ee40e2766c565108e51c283bc66d1b7a182c2f29448a0530b0c81455f995a23acc8c391852bf22b22b54ceb31596461a951cf2d261558ce43389fb25a2403a77bd05710f15a5e76d80f8a01721ec1ea96c6a5ff4874a428868acff47742538faca8233ee4a0851e79fa6479aa3ccd271c6d39f67e99672acbb1844817515da2ba59727e1c33f1f85455e8ab8868aba3219c1df95d09cb7399486c564591ce591482b5149ad0221f287bc2c51b0e43daac2cd8921a5382e7229594a417482c4394e318dea38c2b2ed65d1c15591643882c727395746433805d2ba13d8e7b1886ca8df35b47d54f6990f2316c62f92a520263da4a378e509e031a5478052b39bea4aca7d1d1bf1f45542ea67950aa7e739c4b654df59b1243fab71d6812c1540d67389226a77b0e0c87c4de1a8ba38dab70c86f244241ca9f5c86b092a05b49a9829f00ba4faa7bcc7611ef15a6e2658876a6d339ac89c56e990d24aa430486dd255a38e42898f012cdf3f7c9a58fa921fd4fbe43293911db602449f7531988e2062c828526782b23ec49d1532da9964cb49339318ac7b2f748df963ca20f219c29186fd20f15b06b609106a77721bc2b893049bdb219428a8dec9e073f743048f02a24b4a444354e879d0e21b26ccc48b1b3153fe30a90509c9721cc19690949a4f349c6988f5ca36f1dc443f551faa3e2e848db505f90ea0ecc82f535390d6017424a9352a8d734747194e2990ea1d8c9634e2d9f1e4942717c86f1f1a3ee44354ddd90ca02246ee52c18d124b02718ce311c5e) (q (ReplayFast.packedGroup 6 0x5e1ea038c76a71f4e3c8d25635a71e31dab78cbff182546665fe9198a30f2ff46094ec79d8e461a759ceb3230d3ad675a9186a35732dc8d5517d996e45f28bdccb722f541ee783907aa78f4f1c43251d9a3b221f2a74c1a929d14fbe68393eeaea31b1cba857078dfa5c1aa5ed4bd2de14f2e9e5886ea4cf34449335777aeee21ba87bd0f710f15cc6b98887ea5474a8c43f56478f3a591a82fd05f10fd579eaf38876aeff5dfc4374d3d9a7a21baba5d74b10f955ee75e957a9dff3bfc4365105a20a58d26dfcdbf10dd3ce679c887aa4c336f493051599d864562800d00110c95e16266887ead535aa443c52dba5b621ea9a8d35110dd4c0e76193029b2f0f646cb54499b7a5122b9fd73f10e53b0e75f8ec2a19b3ea478f5691ad224332a34d469238d56a63258fdea01f403cad457838f525682bc0cf59232d5c5623d9714a29b47e48a6577f8e06443ab48d5eb2d22400a760ca6f1d7a3afc76089fb13ca3d24b70577d90fe2104b0356c986425b22915d22b087e498a850c8690a264282bbdc09f2339510e6e2959ea1d743ac2e79442a73b21c4163939caef345b4ac652dfad0232dc64692dea457498c222922aa30b3acc8c39185157639b2bbbd221205d5dd63b196e29df738d490e850d1dfa3bec7ef577393ca34a2ba4ce712bf15d2e2378d98ad6b45fc54596b522c25d2cba45771a92a45847a8976f2b9551a694a947728d13f6e43285711b923f6a9c6d38d2c553d3e68b8d151a1e21940608f4eaedf28442eb8a0ea1c300fc23d82bd21c15d8656c8ec32ec25642adecb972b795db66e2955aaed7346468b92ae9b8b370c6e2944eaed3372c6e6944eaecf343c68892aeaecb21f424583d526315ad6b5a8ebea8d351a49a15763971658c475d962aaec345b4aeb575fae962b62baec719264d5bd64348a6d252a5bd2848c87f107a4242badc4cd2e9a443abacd5fb2e355d5ea658eb8aeab547c5f256f395165bcaba9d4c729113f6e6e58fdaaea33e1490e574f900a3f7aba6c67910fd5c76568971cae973b0c7419590a01321c41939008ae5f4a148eb972d252221a45368ec32e5d5036a068e36ae5b5644b96574995b2554aba3c86720c65744719507790fe3bb483b905eae8b2f74b1f5743ab4a58aaba0ce37257a418aafcd5f910e54596735910cae5b2b4456c96ed2e5a4592b9fd64d2a395cf66028381180d554ea4a95532e353bfe5688efeae772e54990557bab2255ec7615531980a301cacf838106f254c2b8ed5912e395ce6ac895faad6f2b14b5b57379c8e4aba990cf7f1ded3bfe55d90971dfd4f1e63e8c7f2c064f1c3ff9320ae6b3cb47e4573390fe4c4cb0557319dda4192b97cad115b259c48b296ed2aa65cb655d958c9dff3bfcaa994949d3f21f41ed93c8ab17562c6468e9ea1ef43dc43a572b90d238cca6792d8ae5321aca089352ac0312d4b00572781c6039c824572590f23ef4a7350019b7236ec80054fd950221acaf0916129f940f64358647207951e69a69478ab8f2b447be95c6a887510c9e385d524d15c8eb2097218dfa27eaa8ed63f25d254729d2cf7d27495c7e405912aae3b2b64b8dceff2e333df4a4a53dba696455a9adc86d157a4d6a7d1cfa327b5352e43380a11a955c5eaf593aeae2b0b1c1855713ab7a58c2805c87b0912402ab55c86502265aaa8cdcb9717424a6c5d48be52c562ffc8cd919f20823042b88d47b29355c3e7959540ae1b0d0443b570b8dba387ab84cb952b7d3e7699c8f9cae0f39c437c8d4b9a963d827c1c8651f06151c8895643ac8621d2b82c86f0cf241ca7edcfdb10c958f65cb8eba9e7320fc79c523f90de19e491f4fa39f4658f2b81cfb923e621a2b6bcd6d2dad5c06764958d279a569aaa7d54f233944c60cc913110d534ae43484711a5547fe434818b08ee47faa27d44f10e2411443952afa55e21cab7fc87f0eda4c2ab7ed38d2a3148c62b8920910d61bf491894af10d1508e43a94231f420ddc87a56fb90e238dc7699008adf33afcad98a6ea0130eac80456f7a0b25bd6b20958ca93b5274436562190da3014927834d293b099ca4e5173acfe3d8aaf0ca812bc13bdea8e938d97422ea27b6c867077e4dcab1cd5eb2cfd574e23f90c6a05321c419090289cf309cc2288e78aa8b21ac37e86092a8947662648888a453219c0668f74a9fb564496e8ec29b7f36f46df868d217d3ebe43283a71f5d50667389070aadf12bcab754e790f20f54a7356f190f211c40ad94e721b2454c1ea91dd27fe21eaabccfd3051a4452a74d1e503460b146c690d89e8f454c7a3543fab2a047c7b754c78a32531aa8dd4291ce24072a80cd8f2a013afe75f95a92a3650fc7654d3f9a7e21aa77fcabb10da5254aba904315a256329a8c66d26a1402601d9212abf3219c1df886710e621aca87935ea6b757ec7be9494ac870e9c8f1514190ce27e49839160ade756a47418ebca0bf3cb48a155dbabb621926f5d58d1d063b22b75d1e51c6e07cc8ab5247a48e21da7f9c86d096a50ca96dc3e505ae4b6a97dc87b0912400a92fcebd24be27eab2ad22710d13e7602e8fa4a5ef21f497b8f9cac8f1e84b239654abef21ac30995f6a0034c9c3729000a7974e0c9e5910eac6b58d419a8fb09fab21bc435860920e2186c8955145ab5a368ab1ad6352289414e82992a8a3af458c98d55019cde) (ReplayFast.packedGroup 6 0x54d4bb793591c8e594a877c86914da41648e554cdaa6a5332a48d49106c653da850c5431af94bc68df96f127ea41048cb93dd25e15e2e62f978aa5e34f949db535990f211bc9e68f5126b25c92b29cee32ca53dce4368c7d287a0fb46e8c2691ba13da67a8915c9feb21e41ea84b51d96458453693cd1ea211c4b884f9b93c621947cd958caa773214a9d51879422283c8c381290256496c9fa8ff4a30321b47be8ad1157a278c43295c729963e6e9378ec92e02372c8035159ab1a3df4a65578798c25e1a70ed5c72ab5461e7a8976f2b3d5e2ebc394072f153bfeb8c975925ba4c0ab24d0071d9140ce2659032ac6b46645fc93e52de24fd49c791ab1ca245ec8098c852c6a317c9ee964927c74f8cacf526990ca49a487587bd22214dde30486f927613e2e43a833f1f1548ee265903390da132443c8471273654acb5d815b096a3f0ca678e332a2652fc7d880a1012655c41449033274d5e3e83691cd2a7a3ea4a3d56f9a2fe5be2ac0c87f108256027fac87b18da3fd4bc75201ac664c6aac0c763210954ee9c7953aa91721fc4208f2d2919534619394d0af13465cad293e523462f948d5962d2f113efe43389fb25a24c0a721d06d1c863efabbcca6d2c8221cc94d96f52ef2532a7dfcc05279e0d2c7df5795a7ca2f948d195a523565d9c6e28e512b3e494ab81c2d721954d5e92d97899ca24fd4bc451a5a35646928e0d1c127b9373e97c8dcf26ad5c362d589f8a9b3536475f578386fa5e0aaccd5992cfb0dd41bd8888adeb4a6cad294cb2dea59629f1d76d23793a7e43f88392c0d3db643380c11ed94f6eaf193db21a95e365fc91ab2c9e5e32813c46f204d5e165f89792af23465cb16919f2f215e3e8d1978eaf1746acbc551a5a34a3942a6cce832d3154c6a988e4329b1403e75e8e83201d50ae43e942b2f0a3a7c3b196e29d3f21f443b84cd10fd5e16a15887d10ee21e443a83a72f0a19e441e88731d3e21e443b887315f621f4247942b10ea5e1441e8679074e2f749f18c8d1836316c36e967d067a5c3419d833f17e25a1426584c907265c0cb3d9795241e59e48a987d70fb23d1c304921d26ba2b444168829270a509c5368ba1150615847a4924329165604234887117165dfcbad9201230a48ec4f286971d8a376c9bb8abb1d963afc57391911cda49ec77f8f592b5a5cec5ca919917524f94ad28be517f2461c9fa8e1d0fc21fbc63f91589c3b3ddc3c88e1d1d5616cc2d18f9b24d245344fc8a1123024e3c9ee8f68acfb21f443b978527c650acb3e87d71ee61dbc9354f7390f221dca1593e310fa21d4bc286790dba59f45d08bf110e63d1c5368ed713f21f5c3ec94271ee62a0cb208ebd2efe454c9428afb091e20f41d38bdd191a306c62d84cd1e1a5e54907967924d648048f59051270a475cb73882d10521584921948b1f5221c45c595ad1bb648ec35086971e8a449c6d194a31dfe0fd47ac963f172a31f45d495a517ca5e4c63587f10fca4bc43f790a11eee43bc7c74e9f90d23d1c74f818b08e247cc9e484c909960f7c1ee9057288e5a54923808b23a60ee47a282c507e242ec79391e49ed35b1c7b4567d90fa21dca1593e32f0a19e4b81c83d10fa13347c297030ede49aab81c87d099a42329f1c87d10ee21e443380c110e657449f1904b2e06415a9f1c86710ee030443983bf00ba3d7408b8119053e5b447ad942b10fa123cb44887910ea0e9cb1497851dae5a6c33c883d09925c3419d93e3288e47f43ca96090dba454c7a3938520a221c47d492ab070257e4b3e86092d965b6473c862f06a2092c7ef929f2a0a5104ba350b3a16644bab31c35306ae5b7c76a5789a9aa5e22bcac87f260a59ecbca85790fae5d429f1c87d10ee219c43493e310f211c40c580c1207e0f7c0a7948521763c7c24096252cc54b7e5f29792a2b331acbc955f3a0da3d9492d9790a9270d541a89492a4a7494c8bd4fe5a34e4e3c79f8c6aad8f317cb1a542b90fa21e443d976510d250ac43a8fb910e53c367ee9672a85721dc43c887b2eca29b499788690dba3cfc43e848b07aa31b460d8c5b285621cc7dc8bdd15f63c3426584c92ce6182c7ee935d08d213343068609270a5e14b638a8326a62e2c5f88f2d13f23af4b2091631d8e3b149028fe520863e54af992a32f2a4fec4f28e09105a20a45d092a70f9a1f2c2ce8f9b142256448e3915929e22e54b388f7f1dee2ea4995925b2a324fd48ca94d527ca32148d392de9fcb21f443d887310ee21e41ea92bf09961324bb288691e1a50ac36e96731fba122c9ae84690c125b1c9028afb270a2e2c536932f26a627e475e91631d8e3b14541964117e23ee45ee8f3f18da306c62d91d72b5a4cac7ac919527ca468c96f8c8529aa4fd492d973b1dfe5c747f29343040e031419f92589fcb2b4454196411d7a1b7443c8eff2e3a554ca56916d15b24d949318ec31f0e2792902c48b180a301c8a6838106f20154902514d980a301c9e794d907020de48a64f0d90ee21ec43c8873257e21f424583d510ce03041df805d1dae5a6c19f84c92d0a36642348f6d2d8e3c347ae8fe52d5d53666028c07249e0e041bc94d8af2b1b747ca857924d55e4e8cc8bf927ca461cbc8d1a327ea5e3e8d5978da9aa5e2e7289789990a4696809917aa9e745d460794f29d63303475851c5a38a320aa03d4072349)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d4b408c6b18b621e4439886d25a631f463f84571006200422a91cd2cb255f48cb95c727ca466c6f692e717c94b4e6468a8113c63d2c5378ecb10ea2f7488a887d10ee5a04635917f157a4684b7c927b15f656b462d907b2f0a4b9c5f24ded98b621e4b1691bf24374fd49ee91a5a9aa317c952d1a7254a46928cdc865200e3d2c5378875222a21f443b886d15f621cc55e8a8113c62e84911cf7d2372556c4fc8b8b1f8646ca973cad110da3df457d8873157a21ac5d0929b2996571c94f916d24de3f0cb2c91b325cd41ee5ee8ba12e7d3a1e796886d0d0a3ccc743857320f6488c7984f4b97ba278c8bf8abd23425be457d8e4d24f656b4436887310d621bc43d887d10ea44544328f8d10ce21dc7e191b317164cac7ac8f7d158a1b94aa88ad115b25254b9d8879183632344fd90590992132cb408c6b18b62a047a58b9515a25cda7a5cbe52f0a31f463f8ff708ae200cb0291cd2cb245848cb962d2b8e4f949fa94d5234e46ac728917b20264a9462f93dd237e2e84aad5115957a278cb7c8ac5150229b47658afb10d621a482c975922fe468493d95ad10da21bc43286e52aa2571c5cb911517b64c847a590411c9a50147bf96fd15a221f443b8c8d1f1a27ec43384c909965a046358f7d18b621e44398ba12536466c5f28c1b2f2258b463e8ff727ea58149db91b92c4544564328f4b0f82278c8bf8abd23425be493d8afb2b5a39345628a8114da3b2c435886920b25d64a02886d10de1b94aa895c7172e3dfcb7e8ad10c1236fc43d887d10ee32347c689fb10ce1454b408c6b1efa316c43c8873096a3f0c60d91151b7638ec2ba90012436415c5d0929b1bda3c1c9c692d3293a5e145f391b926525e8c9e68b8b1c6e0b1c7249268a22b21ac439887b10de21f443b8f4b18361d8c41e88691ca621943e089e322fe2af48d096f924f62becad68e4d158a2a045368ecb20b25d64a02886d0dca5544ae38b971efe5bf45688f8d10ce0efc3048dbf191a27ec28a84c909965a046358f7d18b621e4776941b1e6a4ffcaac872117424a6c3c19121271a444c88a8e6b0d8a376443c886d096a2bec4398abd150221ac4f191b926525e8c9e68b8b2ada11bc16387451cb537665f3978518fa3fdc8758453101a44ec6ec8f5d00a63ffa934d2a92cdd3d2e43d886f10d22194435887918b631ac43e9681157a278cb7c8ac5150229b47658afb20b25d64646886d0dca5544ae3917f234249ecad68e4d280a2e5c7bf96fd17ba4c8460d8f4b10ca21bc43486e50c1214542ba929b20e22f9437f86f52f0a49a463f8e2b10ca21a428a8c7d2c0649a44009109100e3d527a5c87b107a21cc43c886b10de21f443b886910ca182460d8abd13c65be45628a8114da3b2c57d90592eb245fc8d0927b2b5a21b437295512b8e2e5c5ee932110ea3934a028f7f2dfa36fc646968118d6316c7768f4b1e6a1c8489097a517ca5e1463e8457100647348cb962d27ca4fd4a6a91a7235639448bd9013254a317c9ee8bf117f15e965cb97129e9721ec41e8f8d10ce0efc646886f0dca182443e84c909965a04635906b20ea40b494d8d5317ca0e74bc28f6f18fa31fca83956d00a6048c7ae4e879e5a158c79956138912521a697cd2f2179566e5ca925b17524fd4ad2959b2f154bf6b27978aa4a746ac7288bf124a5536e43c8875096a46a4a6d82c71a924bf2978cad1174221b455e89e322fe4684b7c927b158a2a0476595fb23a65cec7639189280a2e547bf96fd18b621e443995c72e9e4ca4978505b90f221b425a905b06c65272a48c879292221b2693c86700a6349c7c0569d8e42448296fcc6b10f6316c43c8c05180e4f3c82087ad287a2f7496f4dbd9b7a1a1c799566facde455aae7c8792ada12d478f95cf2d39415682a96131c6d4b4e4368f65287a3ff413492d2a9ef3f4c238886d02b650a4a7b8e871e963ec2aa7cbe72f22382e7058f72a3675aeca67887928fa46cc82b55e590ea391c8d48ee32bc93ece43c8fb329b657ac464967f2352553a82ac86702424152aeace9329794ca655e886d13c62194aad94eb2ed2391c99495d4ae9f2e54b9b575d90ca1b9443a910b2eba37b2b9bcba117525cda7a0cf412e9e222a88ec87b18d65c62708c87b0e3e384488e579b957a21b4b18979b2b495c6662d8bdb10da2af44f196f9158a45fc8d0927b2dda3b1c8c4886b10d22b4456c8a8114de3b2cb8c94051eb221d48208ba12e7e465c9f28f7d10f221cc432918125362f94b16979127ea31f463f93b708aa200440193dd2afa401c8dc91beaf4745c47a891b8af375dacbb4979aaa9b209caa657a1a79a50f2bced5c5200e561aa75cabd10da556cbb59767255e53acbce551dac7e5474bb5976729d652527cece711f3943be54090ef10d54a7e4f1929f10c95636540886b13c621a45378ecb2b195e7e01e9714af17465c9ee93e52f155cde55e886d13c62194ad295272ed254d480393cd2e6d5e769e6916ea5e32f94978579baafa571a8a0c9e322822192bccca11141e4f342e895dca2b3456494095c6a3ef21e425a91f6af2f106c20f90d29f37556c8accabd10da3ffc8b89158a5cb597cb7e904525c95636ac692dd1f355abe4368f7d15f65252897d76b2ed255f294fc86713f24c1ca9a4e1d9b8a4a0470e4e79aafa3872793c4cd10f9474e7be96709f1f) (q (ReplayFast.packedGroup 6 0x21e4b36967f1dda142c34587d7264e21ac910887d2d0232343e0938715f63df455e89e32df22b14a108ad115b252548bf91a124f656b4b5d8bdb17425cfc72694051eb241046358c5b1f1a1b9472989fb20e244fc37f90eb2f222f94ba78b8b17e25e8291aca6f2e323b2c4fd86fd29ae48d437586db1bae38743a08f712c8e1f3472a4e1d97162e5470e8ba92f362f92b36cafb10da3df455e89e32df22b14432886b10de21ec43e8f4b28422b4456c949522fe468493d95ad2d762f6c8508ba12e7e50a472694051eb21d8c820883d0f8221e488a847102b65a046358c5b150249d487f8e931b12442cb368f4b0ec62194b5d87c110f221b488a815b10d621bc43d887d08e243fc749910b24ea2e8443b942115a241045ed84c909965a046358f7d15f62af44f18f8d10ce27ec646960517162fc4bd0566d94de3b2cb368c8d2e3227ec2b88d472f222f94ade95c7250249bc70888172ca559b6820887b10fa5a046358b8b172a2ea4bcd8be5191a3872708d28124de55f47718e109a8f50f47b28d471fa659b270ecc5b232e4f9455e886d2f2237b470e8f64af43316c8bf91a12df249ecad68e4d158a2b64a4a94051eb24104b9f919727ca21e492d93f529aa4edc8d393dd23562fe47288be522f656f480994cb190a5e84a9a4dfba67237eab02cc5b13c645fc55e91a12df249ec57d95ad1c9a2b1456c9495280a3d645d0973f232e4f9443c974f17ca5e446f68ff71eca58146e294cca1435aec57d886510d621bc43d887d10ee3d2ca10883d2d0231ac92487d70fb23234993906b0dca42844fd9718a1434284bbb56bb98365aea843cfd30dca42e2b5dc86d10d621bc43d887d222a21e425a8f4b08e2056c43988772d0231ac7be89e322fe2af48d096f924f62becad68e4d18b62b145408865107a41043b1942115a22b64a4a9405191a5aec822947d058e0e8c8a984612cea43647f590871ba21e0c8008ba114de593476592e525ce46348cb93e517e2496c9fa94d5234e46ac728917b20263214bcf8e0aad772bec4368f7d157a278cb7c8ac510ca21ac437887b10fa21dc7a5942115a22b64a4a8763107a4454b5d887902b65a048bf91a124f656b45c58b951efe377c9e29763271a532c94f8fc3299e3cc48a9967520ae3fac6e88e3b2a263cd4ab6969ca78b377c4f1917f157a4684b7c927b15f656b4726886d1efa2b14432886b10de21ec43e88771e9650845688ad9292a50145c58b951efe5bf44399115191a1d8c820883d10f2056cb408c6b18b62a048cb93e5278a454c23096751fd6421c3c18ba11ba240045378ecb25ce2fc492d93f529aa4edc8d393dd23562fe47288be722f6404c6428f731c16370c7cd579f864e5e7aaacc50b0e8e556479a4f3195f621b47be8abd13c65be45628ad115b2525443c84b51e9621ac43e911508e2056c4398877150243fc1a9835b06c60d74798959314de3b2c9734f9baece3e6a800c86510de21ec41e87c11f1a1b94800947f10ce3cd473583bf0e42349c81b4dd19ba221b29e2ca8113c621ac436887310f621bc43e8877222a21e42388f4b096a056c87f835306b60d8c1ae8f312b2629bc76582891bbe362462d917f157a4684b7c927b15f656b47268f7d158a2194a108ad115b25254a028b8b172a3dfcb7e9041232e4f9464684c909965a046358ba125ce2fc492d93f529aa4edc8d393dd23562fe47288be722f6404c6428c7f1ede20049e28e78ab273f4c437887d0992132c4328f8d0a2a067c4339051077e11fc6a9906b227e564c135910521e251626efc9e322fe2af48d096f924f62becad68e4d10da3df4562886510d621bc43d887d10ee3d2ca108ad115b25254a028b8b172a3dfcb7e8763107a21e425a911508e2056c26484cb10e65a046358a8124ea43646ef88651f1a219cb5d8879096a11c40ad927521b20f7c1a9835d1b25377eb3a82c506c629bc8808ecb04d209ac6ef8ba125ce4d0c8c695c72c224b4aa10d6810d0a41eca10861328353d2e435886f10f621f488a887517ba21dcb408c6b13c645fc55e91a12df249ec57d95ad1c9a2b1454088651e9629bc76597a30c262e846d1907b1eb22b4456c96af25ce2f946468c1b13c645fc55e91a12df249ec57d95ad17ba2b145688ad92d5e5cfc80392d2af472f74bd1886b222a21bc43e8877157a278cb7c8ac510ca3a1c83d8ad115b23d2c5378a811d965abc9738874af472f9460d97a310de21ec435887d222a323443b88651d0e41ec7a58a6f2d0231ac5d0900797ba278c8bf8abd23425be493d8afb2b5a39344358ac515a22b645408ecb2d5e50147ac887518b621e4439886d10ca5cfcbc2919b18fe200c400845508ae401cabe96592b8e488abd1cbdd13c645fc55e91a12df249ec57d95ad1c9a21ac88a886f10fa21dc56288651d0e41ec5688ad91e9629bc5408ecb2d5e50147ac887910da21d425a847102b65a0463590d9058e2e2cb9d92d325ce2f928cdcbdd18b621e4bc28c7f1006115c8e6919727ca37b2969cc5b18fa3234bc2507b8d0a1be49d84e8793c621e443a8bdd222a21ac437887b10fa5a048bf8abd23425be493d8afb2b5a393456288650c22243c7438ad115b25abca028f59183621ac57d89e322fe2af48d096f924f656b443d887d222a2a047a58a6f1d9621dc5628ad115b25abc83d8c8d17ba) (ReplayFast.packedGroup 6 0x56b4726886d1efa2b1456c9495280a3d64820919527ca5a043b188792d763cfc4328ba12e7e496c9fa94d52a7631c462f93dd17f22f9494d974f29963e3c5c550fb90f221b40ad90d321f644042198435035e069c8828fb1227658baa0cc86f10ee21947c68867077e1324265860920f636fc372886d2a5621e40ad84892d021d8c41e94e1290e50a40cf94191cd615d46938eed2cfe397aa0cd42910ca1b94436947f28323c1c857901904d2441476c8f1528a6028c02982d508464672b9bc9e322fe2af48d096f924f62becad68e4d158a2a045368ecb10d621a482c9759280a21b4432886f0c1241ecae38b971efe5bf4b18904110f25cdc5f8919518da5a04b5d8f3f18b65c4c9c6925b233e468c60d93f529aa32148be8e5122f63234809573793c645fc55e91a12df249ec57d95ad1c9a2b145408a6d1d9621ac43490592eb25014436886510de182483d95c7172e3dfcb7e8ad11f1a27ec4338dbf2d0258c43b1904110f25aec79f8f7d18b621cc41e8c8d17425cdc432886b2c6221bcb4088690dca18246df94e1174250a464689e322fe2af48d096f924f62becad68e4d158a2a045368ecb20b25d64a02886d20f6571c5cb8f7f2dfa2b447c689fb10ce410443c96bb1e7e3df462d88732e26306c9c6905b17e2496c9fa978b17f22f9c8dc932926b22e2ab9bd73717b64e345f2962d29ee15d460d8eed25e24fd4b3f8b8b2f1646a493654f797b62194435886f2d0221a437286091b7e5384a14883d0ec65aec43c886d28fe3c1ca7b8e47293a4774b3f96530fe21fa4b1b8eeca9ef2194434886f20822af44f196f9158a2a045368ecb15f621ac82c975922fe468493d95ad10da182483d95c7172e3dfc5688f8d13f65a04b9b938d17ca58b45d08c8d1c9a5014b7e887310ce5aec43c8f3f1efa316c60d92f127ea2e2cbc5926da08a4d6493691bea9c321bc8358575283558c643e963110ea5aec437887910e621ac432900b091221dc95f931f29c23e342b886fd205e21a4a7b9070a9c32194435886f2d7621d4b18887910e6122443b931f20f65a04636886d17ba3cfc4f1917f157a4684b7c927b15f656b47268c5b158a2a0443389fb1fea48ec43490592eb2571c60d9405172e3d64990971317ca3234bc2563190ea5aec437887910e621b4435886510fa1224b188877257e4c7ca708f8d0ae21bf4434907108e24e6ca7b54e193c62af457d886d1efa21bcb18868515a25aec439887d091221dca14968110ea219c91d90ef2996306c6468bf129c239ac57d886d1efa2af44f196f9158a2b64a4a917f234249ecad68bdd172e4c844398867077e27ec72694051eb221e443a84b51e7e316c5d097371a4e2f945fc96352de22e2c9fa83a329b65884bc554e190d621b4439887910de5aec43a887d2c6250a434288650d1a21dc433923b10d21b945f88afb1efa2af44f196f9158a2b4456c949522fe468493d95ad17ba43bca658b972642323460d83bf13f63934a028f5909124c7cb408f3f18b65064a70925d0fe21fa477696372e6e349c5f2959f25f9497643996bb10ea21ac437887d2c6250a4342886510ee219c91d88690dca21e4244931f283253844368bf1191a306c57d8f7d13c62af456890ef29962f7457d886d1efa2af44f196f9158a2b4456c949522fe468493d95ad172e4c844398867077e27ec72694051eb21224b4088791e7e316c5d097371a4e2f94b1a8b8b24ba4ecc7d952fd97f2496c97e54e190da3f0c1df8879257e13242658489096a418c0668151286a374422f921921a6014c20c8417063e4414a705631ad7621cc435886f10fa122443c88652c6215c498f902eac635aec439886b10fa21b443a89e322fe2af48d096f924f62becad68e4d158a2a0443389fb1fea58c48198876ac63219c437887d2d0220f443c886d10ea12d45ee8f3f15f6316c55e886510d2416430486e510ee4ddcbac95c71b7e41ac83a83bf183650145cb8575191a3d649908eed205a4234af38f2d2c6239a45f2978f2c5a4fd45f88bf92f155aee60d96baa2b340ac82852a595a2316c43c8abd10da496c9fa94d5234e4a948d58c5f1ca24f748bd8bf920262f94642915925355aeeb5d8bdb1e9621ac437887b10fa21e488a847110da056cb408c6b1efa278c55e96f915f62b145408865107a1d8ca108ad115b25254850915308ca3facb3f8c8d2e3221944358f4b10de21ec43e9681107a42848a98feb17421a2c646876310da21dca108ad120825aec5ed87c10992132c6358f7d15f62af44f18f8d2eba219c4fd960517162fc4bd0571994de5c6476589fb0ae23b9c88e8be52536571c940926f2a81447657d886d1efa2af44f196f9158a2194435886f10f621f47a5942115a22b64a4a917f234249ecad696bb17b62e84b9f94291c9a50147ac90410f8221e488a815b2d0231ac62d911d2f2227ec2b88d469dcf21943e085490b7e3b9ab02cafb157a278cb7c8ac515b252548bf91a124f656b45d0973f1c9a50147ac8c5b2e9e58145f28c7d2f214286b5d8bdb13c645fc55e91a12df249ec57d95ad1c9a21b47be8ac510ca21ac437887b10fa3d2ca108ad115b25254a028f590ec6410441e87c1222a5a04635887915024284346868b17425cfcb3691dd270e59fc3eb8eed191a4884285923510ca21ec43790a10d1a3d2c3b1883d10da))) (q (ReplayFast.packedGroup 6 0x323426584c907aa12249dc902f20e250a43468fd32082465cb16919f2f1a51fc72f91dd2319397e244887907aa21b40ad90ad1cbe49d2bc6cc6d23462fc4bc6518d8ec64ffa8f6d42d2c27584c43e53a190ca4a8c435887710e658c455e89e32df22b148bf91a124f62becad68a811f1a29bc7658871208a2e34a62918b17424644a51965f17422e34a518c8d10d63e34434886d10e221ec9d091ed1e4e411457d8ad115b23df4a4a9299231a31ac43c847b18b62af43b19041107a465c60d93e524a631f463f8455100255f4ae395c517ce37b45ed947d272a59d47055253991a21c45688ad910da3df4a4a929918b6494a8f6c87110f221b443a91ed283a21f29d0c8791f1a21a423d886f0ae23e54a168685274221f48d88037099a50749609730a83b21e443a82c7074651f47c59056a4a7306c822918d232e4f948d19252a6f34b7c95252a3a54621f2aa1d54310e153168d08ec6a54758c443992a310da21dc26584c9298a2f6cb18887110f211bc95183d510da2194435886f10e612249bc887720f6316c4f1917f157a4684b7c927b1d8e2e348c58afb2b5a4cac7be8ac515a22b64a4a8b951efe5bf4a0e9041208a58fc8cb89fb10ce1d8c26584c9298a5dbca9a94cb1d7656945f2962d233e5a046468bf117f2593c9db8eb12b8a46f2bb7c87907aa11bc9e6976f1ea24d64b928e932bc9531643c83d510e211bc43384b5058e4cdc95f83a31f8653149b394e702a20c8caf68f92a83b58c4438887310f211bc95183d510ce21b443a84b5058e4cdca738151086610d443b84cb09924afca0e8fc327ce403414d8f92a15321c423782c3064242a2951c86d10ca21ac437887b254621dca108f7d15a246cc5ed84c909964104b408c8d1836316c4f1917f157a4684b7c927b1d8e58c45c6918b15f656b49958ac515b252545ca8f7f2dfa21cc43890452c7e465c9f28c6b10f627ec4338865253258145f28dc91b965e746f651b390e621e443792a310ee2194435887b284221b4b18887108de219c7e191b310d2182437296811b7e5384a148c1b15f63df44f18abd15a243bca65941d191a21b47be8abd13c65be45628ad9292a45fc8d0927b2b5a58c45c68b951efe21cc43890451d7656949c68ec723164cacb7e904118d621ec62d88792b8a553c62d88732c6221c482289e322fe2af48d096f924f63b1c5c6918b2b5a4cac5d094a32cbe41045628ad9292a2e5494c938d232e4f94635887b13f6219c43c886d150221ac432947d266e21a453690ef2696416430486e529963ff4ae28be72c5a5e449fa8fff276e3d448e052a3991a2194437886d2c6221c443a886b254621e47be8ad115f611bcb4089fb157a278c60d917f23425be493d95ad17ba2e345628ad9292a5cec763918b26563d64438887910ea0b1c635887b18b64a645f2978518fa31fc8cd845708aa57147ab9586a5475a0434286f926ee4ec443486130c2251f48a992a2ac6358c443f8877099a21f2b18d6312d7621e41ea887cac6321f4b18904110f25aec79f89e322fe2af48d096f924f62becad68e4d10de316c4398ac5150221ac432968109125cdc238941914de3b2c43b94ff20f62b4456c96af280a5e2c6368bf12f2e15c443389fb183648ec8c08bdb172e3d64990919524b64f949fa91a329aa32148be8e5122f63234809579790f221ccbc58bf118da278c8bf8abd23425be493d8afb2b5a39344359737158a21bcb5d963110ca122423894ff20f62b4456c96af280a410479f8c5b2f2e1bf4817907128523f4ca488bdb18363d648ca93e52346306cb40904117425cfc92d93f529aa32148be8e5122f63234809579790ca21acb5d8873091221bc43c973708e22af44f196f9158a45fc8d08afb1c9a49ecad696312d0250645408a6f1d9621dca7f978b18da3cfc62d8bf1208241ec5688ad92d5e5014433923b17b63d648ca89fb23022e5c990925b233e468c94d8be517f2593ca6a8c8522fa39448bd8c8d20255e2e432886b10de21ccb5d96312d025cdc43b848910f211c4a7f907b10da056c3b1883d2f1615c473585750ae6219c776941b077e59fca148d2721a65e5ca5f841722ed5e2e41e886b2d7621cc244886f10f25cdc238963110ee53fc26484cb10da056c3b1978b0dfa40bc83894290d1a3f4ca3f967f21a6397c856578b90d65cdc55e89e32df22b14439886f22fe468457d8e4d24f656b4b5d96312d0250645408a6f1d9621dc432848910f211c4a7f907b15a22b64b5789fb23022e5c433923b17b64c84a028f59191a410479f8c5b25362f94b168c1b27ea5e2c5f88bf89cbf397c2199616a8ff1fc43f495f71dd9397e43c847110da056c8698e5f08323f8272fc87910da056c72f5419ae6e5a04b188763208221943e088792d763cfc4368f7d13c645fc55e91a12df249ec57d95ad1c9a21bc62d8873158a21ac7c685150c121b9443b886713f641ec91d8ad117b62b64a4a94051eb25064636900b17e24654a3f8c1b27ca4444a6595351422283c9e68f510afa38dc7239004a223468c5cb932124b64fd4a6a8c8522fa39448bd8c8d202551fe43c887310d65aecb18973728322fc48058c6d10ca21bc43b860920f62b447c688672476132426589fb0dca145423887c128fe41ac8888f07285243ec8ee8c1b18b62f6c4f1917f157a4684b7c927b15f6) (q (ReplayFast.packedGroup 6 0x3f0cb4496bf0d1a15843b792270b661e42b5fc86510da21e495188732d7a21c4434886f10f621f460d8ba117162af44f18a6d1d7e2b142b88877260a2b4456c8afb1efa52545ca8ba917ba45fc8d0927b2b5a528ca8e94c52316368c7ac94ad1f1a2a0c5f89681191a1b9428a8875096a31ac62d96bf2262065cb42913923ea3b5415f870325c616fc2d293c713f25e4cbbc8be4ad7f316c5ee8b8b13c645fc55e94c5234229b475f927b23162becad68da31eb22fc443688731742528c5628ad92a3a46649f28f7d292a2e545d492a310f252b454184c90996123c43a887110ca5af49838c6b10f65afc683805b1d360efc1cb89f925863b24bbc94cb17ca4b7c6f64e9b90e6123c7c48ba11716278c5368ebf158a2b64a4a8b9517522f748bf94c5234249ec8c595ad1b463d64541887510e252ac7a98de31d3634cc6ce82df229a3a9c74b948913f23b24bbc94cb1a795afea56886510d21b942b88515096a5b3476a90571c820afcb5f92ff25c637f42df85c12be5573e62d917f298a46845368ebf24f6462cad68da31eb246649f28ba1158a2b64a4a8b95175231ac764977929962f9496f95cf1bd934b643980551a5a3d4aae7d7672b9d502655e886d2b4a5c4cbb593432b8d5da6ad297132ed65da4a9294749a8f21943e092a310f231f46a383e928124844a6391e6aaeb2e84aba92972a4d4cd643692af27c209e4a0556bdad7a21fc43b84cd10f9360e43c8e371b064cd2b00ced52c015af6b5e887c9b0721cc7698e371b06427ab5ec86d254621e4a568873091e5af443390610316383c1ee88772a125d1a830d2a310da5af44378879295a11bc4398867053e01744348fb910ea0b1c25a9061032e21dc1df83a32c1235fc76a8f5307ba35241938de0a0c321e4436887325465af443788691f7221d425a82c7295a123c2378867053e01749c283dd20c221dc1df8d7f20c651e47a95061a0c221e26c3c8751b0e21e2b5ed6bd2546219c14f887300ba21e4436887d091e52b443b83bf263235fc1ee90632a1e349ca064d3d97ca37b2b5ec8692d7a3f745d08b8b10da34f44f1917f157a4684a9f89fb14da3af456296ed294653148c5932b15a22b64432886f0dca21c428a8d312546219c14f8f7d10e601746358c5b10f221f4646848f295a50440cb887517ba2bec25a8f592a3a21dc1df96091afe3b541ee82bf1f022fc4b3791992d5a39aca3c845f28b95ab64338d7f10e60efc5d089fb14da3af45628ad915f652545ca8ba910ca21a428a829f00ba278c83892e30c5e4f6454196ad26864abcb7a966923722f948ba91bf2de253cc8cf964b23495af65d08b8b10da34f44f1917f157a4684a9f89fb14da3af456296ed294653148c5932b15a22b64434886f1a624a8c433829f1efa21cc02e8c6b18b621e4432887d191a123c7dc8bdd1eb221dc1df8d7f15f63e04a4a951d172a2ea460d8bf12d7a39aca878d2728f25654723979317ca5694a9397692c915af643d92a310e634f443e886d10d221bc7dc88711a622e845c589e322fe2af48d0953f13f629b475e8ac52dda528c64694c523164cac5ee8f5910ee20f460d8ad115b22beca8e886520d25af469e887110d221cc951886f10fa3ee443c8d3117422e2c43689e322fe2af48d0953f13f629b475e8ac52dda528c64694c523164cac5ee8f5910ee306c5688ad91efa2beca4a8b951752219c02e83bf091e3e0426584c9220a54746bf88650dca145414f887b22a61f5cb5f8d6115a22af44fd8ebd158a2b644368f7d292a219c9518d7f10e60efc43c8875096a2f74a56848f053e0174635887b18b6278c432906307220e6415f8d4917e25b649af9199255e59a49f295a51d6e4de26b0d50f2bf251e43048e651ac2058c6df8efb21915af69518867284a4cc457d887310d23ee424788650dca0a7c02e96bd15a22af44fd8a6d1d7a2b1456c886d1efa52549518867284a4cc46bf887310f252b41df8875096a2f74247886510d2145414f805d18d621ec62d89e320c60e441cc83dd057e3524b5f8bf12db24d7c79191992cd244846ff93e51d6e473495256bdabf2182483896bd0c6a446a698d68110f9579e1df95e69a7b4a8c69e8d31031621f2698cd31254621bc433887b10ca21f4b1385750ae621dc776942526623ce414f95f8ac4f34f469892a310e621bc342886d10ce2194b13829f10e621e40ad886700ba4d3443b887d08e2219cafc8d7f20d647948434f39a0f618c479c4d879b0e0b148794ded98b6465c9f28c6b10f621e4bc88ded2eda3ffaae7d55b1bd934c669e886710e64a8c43c887d091e21dc06580cd20ae4c62744d68110f934f669e886510d221bc3728685254621cc433805d10da21f47dc887510ee0efca1293c126623d4c14f950f1d1257e4698846508be3f7490495cf1b7e4ec42ba86ab1ed534f6439886510d221bc37286851cd621e469e92a310ce0174436887d1f7221d425a94ef2c4e48247a1887726be132c1c88399284a024c7a98d4f269e3d146ce8d711b2a4762951d2a310fe21dc266887ca5474a8c439963110e241145c689e322fe2af4a6291a12df249ec8c58ac510d621e443688651742464443b886f15f63e342b895ad10d2528cb2f93a123ee2f6cb1f91ed15a23df47938ad9292a4a645f2886d23ee21d443c8f3f10d621bc37e8c5b10fa) (ReplayFast.packedGroup 6 0x21cc43a92bf092a219c1df90631a4d4a860fb92a0a89b21b4b5e8875289a21e41638873254621dc95f83a31f163a7643e96852e955136a268877281321fc266887ca89b21e4b5e92a32eca2194a2688691f1a21bc37294091a2e5af443a887910e621dc95f92a310da21f49dd816d295a3a744328879254621ccb5e940910fa513443493bb17422e2c57d886d22ce2af491b8ac515a22b64a4a8b951752278c8bf91a124f656b4a518bdd2a3a2fc4b408c8d1f1a2a0c53694c51d8a368c7ac93071e7e316c7ee935313f23b24bb494cb17ca306cb1a4e9dace63a74a14977b26c9502695188792d7a5d9453689e310ca51344348f8d15063b2c43c96bd10ea21cc5ee917f157a53145c58afb1d8a4684951923724f656b46d18f591742528c562930710da12d479f8c5b10fa32341ea971127762b447be968115b22fc4a4a951d172a2ea4a048be508be4d4c4fc8ec92996306cb1a559bae7e566a78ecd191e3a548aa26c87910da21d425a88732546219c02e944d058e21dc1d183bf269a024c87c8d4d1a860a7c840534d90da5af443a944d10f20b1c43e8d7f90f211bcb92544da546219c14f887310ee21f4b5e887907aa219c1df92a3289a21bc438805d10da21d425a88651afe0654831934d08be5c426bfd76510d21454372886710fa35fc43983bf289a017424a8f1923d24d34afc8e370c1205947ef81f303c547a643e80cb019a5b32748cfbd1d2238da8edc86f260a476c34286fb23d2430ab5ed2a32d7a21ccae7886d10ca5e7cb7694a910f64a8c43994b110fe573c43b8f472f3e21e4436815b107a1d8cb3f8feb2852502c23d945f215a3ec46c184c910f948de4f1917f10ca3afca6c923714dd5bb643e96ed23fd517e43d95cf296221fc43c886d2952056c951887310ee3d1c43788652d7a15c4bcf883d1fd61d8cb3f906508f650a4a05828f1b063ec4a2f89e322fe2af48d0953f298a2becad691891b463df4568918d208a2e8464696ed14de3afc5628ad9292a5934b2f929908f60b1c1d187810f0655e4aac94d2a5332f6cb9f929917e2306c96f545fa85221943e0955928bd360e43c82c31b064362bcfd2a310e652a4ae788772f3e21b26c1c87310f2346468b8449089e360c1dc83bd11115e7e43c887507465e7c23d84b502b60b1c86c887d091e5074264805b006e4adcb8a8399064a0c8c1908d4921e650346d291f8a953219443996bd10d252a4b76ce2f10f952a653689e310d22194a5896bd1f1a2a0c7658ba117ba21b455e8ebf158a45fc8d0927b29525bb45688ad91efa2beca4a973f10ee53148c48da31eb24c1c635887b2546316c43e8c8d17e2466460d92df27ca4a6ca6595c71d924a54a3b89f92be635fc6e59524a9532194b5e94b110fe4eec434521b957a29b49818e88a5bf316c8cc93e518d621e496f8be524b62fe490d54b1a96221da744c86d1efa5252a21d7672885573eae7887f10fa133443b540ba81621b2ae7c86d10e64a8c43c887715f62e8443795cf10fa5a0443d8e891e8e41945688abd13c62194b5e8e2f14de3afc5628ad9171645fc8d0953f2b5a528ca548bdb2a3a3df4a4a8b95175253147628da325ca21c40ad8471031615c4773848f26320f741ef8c8d260e31ac62d883d0ec64104b3f96751836351cbc88be52aea569476495dd13f23fa49da805d077e5b72a54c87910da12d45d08b8b254621cc43b8afb10de573c43e968110f63a247a390651efa2b4455e89e310ca5af47178a6f1d7e2b1456c9495172a2ea48bf94c51d8a4684a9f95ad1b46528c972887102b611c40c585711dce123c98c9291191a31ac62d883d0ec659d460d8d471ba25774ad2938d2f0a2f9caad95c7295201741df8d7f053e34b4a064e8990fa2194ae796bd10e638bc434540b84ca502aae7c87710ca5af4437857110f221b4ae7815b10ea12d45ee8b8b10f62e8443992a318b6278c8bf8abd298a468443e8c8d1d12123c2388fc10992132c57d93191e8e3b1499a8a6f1d7e2b1493d95ad1b46528c7ac8bf1107a3df4922887310f221b443a84b502b63f040c584710d0a476ca23961523e234ac85c90672ae25b3471b94e900b6361c1c68f52a48b2b4456c951d292a2e545d48c1b248a382c70e8fd31e8e132c43a886d099221e425a815b1f82062c238848f0ae22f7462d8e0b28523f641078f8720d6511c02d90f71dde50340d2942327e20e449a74e1da8523f648f89571288e016c71b8de3071a361a922cba1171621b47be8abd13c629bc75f8ac515a22b64a4a8b95175221cc8bf91a124f656b4a51951d298a3b146d18f592546062c43c847110ca5af42b88c6b10f65d9cb698d2d2b4a1bf41df924525be52a470e533593c645fc55e94c517164a8c439887710f22bec76295cf10fa123c98c84cb10ea21b426484b502b63f047448c8d10ca5af4437857117ba21ec5d08c5b23423e34982906915062b44a9f94d91efa5b4cad68ac51b46528c56c8f592a3a52545ca8ba9107a306c7058fd92cea38ec7964e0b90da056c25a8c6b10f63744705978517ca56945da976b255e4cd488291e52b1d573e5ee8875171621c443296bd260e21ec5d088732546278c8bf8abd234221b44348a6d1d7e2b1493d886f0ae221f4646848f2d022fc441e887715f63e3498295ad15062b44a518f7d15b2547460d95cf13f2)))) (q (q (ReplayFast.packedGroup 6 0x21fc43792a30cf2219436f88670ae21bec887557b8ae21b7c43f86790df6443a897c86510de4a8c43c96f110e244bcabd87c11b4e490443f8879287611c44178877077e19e436f87632c0e420cb0595eb22a621ec244931f099658ec839916527624b1c73890d71a9613249a395291f7955ee64688652de221fc43792a3225e21d4abd8f192c7621ec43b8679293215d42b98eed2b5e27ec57d8c1b107a417c3088f21276229bc5d092df17e25e62920c86510d2490473586df0a2a3e7c2a693811b4e3f149018877077e21fc9f9905590fe20bc33c941b2c0e420c80595eb22a64ebc82a4da790fe21aca08805d0ec6369c9fe563b90f211c443b83bf0cf21b7c24483d5257e4c7ca88907322ca4ec473894871b6a063ca678ed52c76364c1af92149e3355ec43488652de221bc9518f1910f621fc79086090cf221fc99d8dbf2e693c6643288712de221fc43792a3225e21dc43a957b191a2f744f1917f15f6596cb738b8b23ae56b49958f5910d23e3430490590a2a29b456886790dbe316c43c8c1b1e7e4afc265960915023b2cb8e8b952e763ae6432887f1f1a27ec82c8afb267636fc2648eb91e425cd275cd64b27ca2e2c4f1886518da461c75c9784ac1321a41df829f00ba582478c8f02aaf744bc43b88752de221fc43792a30cf221e4438886510d64174247829f00ba55ec23893eb2da6062c69f93c910f654846d38e6322a60f7488f96892236420cb4a902d20c6364c710882d10524ae491b90630cf2219436f85712efe576c9648f07259658ecba95237a46e50dc0d193f0aaf7219443896f110fe21bc43b92a3225e21d41df8c8d17ba278c8bf8afb10d62a0ca6c96e717164804ad6932b1eb2017414f848f15a219e436f8c5b10f2306c4348a6d0a2a3b2c9a9887b18d655ec43f867910ca15c47a4557b93f655ec56c95532e76592c9f2933b2eb639ac2b98f5d1f923bb45f887711e5a5d446a985e52806499495c91291cc63e0c86286692be55d6e432887f0cf24cec435805d053e123c82e83bf0dbe5d6c9c1906902c6417c79691531dda150483794ed1eb648cc9ec94e507325d029a9d05d10d64d4c95f96c32e8d44beb78887f10de4a8c33c88650dbe21e44338571225e36dc37e910e9b6f21fc417867910d6420c8a9904aa25f2194437886725465bc443f912f0ae21b7c33c86fd221d44be5ee92a310e221bc4338fdb10ca15c498389f915a25bc443f86790dbe316c43c8c1b1716278c4358a83201e46148b09201224a5cbc8c58ad926563d64897887b18d636dcb69818b25223d1cb2b9083204620b44148c8d249e2becbbf8f4923d65c6c53793c71bb65e226dbd12f10f6219443392a310de15c4b78887f0cf23d244345789972a46d47bf8ebb9d765e227a4c87f1e9241a49358db70fae417a897c86b10f25d9443496f110fe4a8c432886710de3d2433c912f24d61f5c7c2512f97e22194434886b10f23cfc5ee8b8b150646144fc89e310ce4c1c807920123164a8c8b0972f26563d64b788ad118b6306c6368c8d15f65ad45d09794aa07058ca81518797e2461a9a2d2bf1b6a38ca96fc635091e18ccb44911aa81321ac14f8fc320ba4d929a9c86524624d4abb3d76b2ecd5e665ee89e322fe5be4b738b8b15024804ad6932b1eb2528c62d8ad118d621c4765979928124b7c56c95c3172a5e545d48c7d18fe200c9a2575993c65be454097589ed327ec43391711ed15e665c5887113c62194b1f979922fe3afc8b18ec329e256b4b9d963f225e471abaccac528123fd67fa8abaaee3278c43297712eb15c4e7618ad8af2b2f745ca973b1752592cbca9784a68b56949a29712af1358fcbc44da1a7ba3684a4f4eb9a36a3ae274ed03b299537166e2906ca497211c2fb86f924953e2e89893b0a813278cb7c886529fa56445088a0f279a1744ad353e195b2570a88fc86b053e0174b44911ea42b219c05192151cfe526ab89c9e310ca5694b89979923695bc643e84cd10ed527e8df949eabfb57f4b78564b97e24662a81c1552a054f8eb2793e32c955ae67dc8a6e9ecf202c7b34ef79d6e571aadfd5bf1ded3be677c8eacaecf5d9cb5c93e0a1371a343b7908cab530e8c76a91169e070174434848b02da0a7c9a98f032b52426a6c4c87908f243fc8698d89089638da91bc48f2e8e0f74a42544d9e6a506aa1bc867053e062c43d8879091e543ca068d19058a50dc87f9121223f447c74056bda79a4c0a951d2a32d7a5134bb28878a89b21bca2692a310e621a47dc887ca89b5af49518873092a513402a9237064e5024436887510f20b1c43b83a31f163a72a04c87305ae396291bd237281221da91bd2a310f25af491b8bdd289a5d9c5d089e322fe2af4a628b8b10ca21e495196bd10de2bec76291911eb21b94438851510e6015479f8c5b234221f4646976514da2fc475f8ac524f656b49029131032a349c2b88f8d27765b3c8fa8ad11ce21c0c0b6968115b24b847448efd100a201cb779166a40b219443c92a32d7a513443b886f15f6278c8bf8abd23425d945368ebf24f656b4562887310fa2fc46468bdd2ece2e84a628b8b1d8a46447ac8d1310ea3cfc62d886d1b32132c264968108d2481443e8151286948166938571260a3e345688f7d240a2b64a4a8c1b2b3548debb28868a2cf306cacd4d2790ee513495196bd10f2) (q (ReplayFast.packedGroup 6 0x5536aa6887e9bd737aca9a50e1a1c221c2892d00f224957ee8078a8322c2449443595fb1d064c0a707d4cf1c1d464e54a8a9723263fba9e6d2a310ee21f443993cd17b62bec4f1917f10fe21d49018f2f2402596cb7391d72b5a21bc43486091ebe2e349958f592d9639c482c8a6d0ec64fdc4328c8d2afe15d42b98e6b0cf256bc4fd8867183621ec43c8f3f18b6454c568904118da4c6482283bf25ee41545408a111d5e5e22900c87315f6278c43d8f2f10fe4f3443a876310de219443c97652df2480c54092012b5a45fcb738c8d2afe15d42b98e6b0cf256bc4fd88672632306c79f8c5b15a215348208bdb0dbe31b498f83bf27622fc47389055142253f48b08ad92b8650147ac919527ca468c8d58e5122f6404c64294d527ea496cb9d8b8d291e1f043a59112a79b21dc439886510f621fc43786790dbe3cbc43e957f263221e416383d508de56bc43393cd15f64ddc4f1917f1f16596c8eb95ad10d25b9c82c8a6d1cd62fc44fd8c1b18b6323456892bf0912579c80b833f2d0a2a04765971d280a46d45cb8f7f2dfa56f29e6c87914224f347a8857d21113e2e98c887f10ca3cbc43786792b5e219cabf8e6b10f221ec7c58872ab7b21ec79f8c6d172e56f49c6964b2f0a4f945f291a317ba46ac82093569f1721f41ea92bf0912579c707833f299d4dde432887f10de19e4797887d26ee21a443d931910f20f5437c8f8b08ee414424488729e5f21bc43d931910d621e443e83d51e5e21ac70b886910ca21f443f886f0cf24c6443c846f10f6122c1ea88771b3248c49ae88670dbe41d40cb81951daa579c4394f2f90ea4bdc4394e1790d621e470b887aab330b04acc4f5f90ca21a4376882f0ec61f049568f5f1e5e54f2901c87f105e19ccac053e1a9fa45849f04f2fa63221943a4948ea0a719143249052a01f403cb7c5319a63221ca8e5c86b1506472a98cd3191e5e21f298cc87126324a8c90188691f8a219c437887d248221e2901d20310fa133443b5203a632410443892a310de480c43286df0a9a1f04b7894291716278c8bf887f105e1d8cbbe90832c162bec568887918b6454c43d8c6d2eca3cfc43e8c8d10d62a04b7c8471091221dcad7949724025b9c5f890511836219c4fd8e6b0ae656b40c88f8b27264cac738905514224e0488994fd22c2144456c95c3172a3dfcb7e919527ca468c8d58e5122f6404c64294d527ea496cadf976317b6563495f8fd915753da6540916ea6334c6443e578590f631b479f9784a6333cbc98c558d94de27ec4f18a812b1a3da4ae6531990ee21fc95196f12852219460d886f15f61b7c98c94972b5e15cc2ba886713f657bc98c886525465bc4a14887f2b5e219c265886f0dbe2bec60d8c5b10f22f7443a8b8b10e2278c8bf8f3f257e4c7c83d8ad12c12219443796f128524c6443c931f276239c443f8875257e0f5424492a32b5e219c1df86df292e15d42b98e6b0992132c23894871b6a355ca678ed51a6e4a3c73f9759107a3bb482f94131f4e3b7abaccc1b18b62194437931910fe21e498f907b13c645fc57d97652df25b9c5c58a81240256b499592a310ea5bc4a1495af13f6219cbac8b951efe4b945ee95bf2c964f941df93b11ce21b7ca4b8e6b257e1224a4394cf1a6e39fc6da8fd9157632345688f3f0992132c636900b230e5e14a9c95352ead58264348a6d2cb6145482c8c8d23ae5b9cb0495ad15024cac7658f592e3a2e54b9d8eb8abdf21ec41e8eed1f0a417c64695ef24423c849d88ba110d229bc96f8bf12f313e9e7d3934b2a0e4e9a98cc865254621bc36f887910fe21d4b78942910e221ac247931910d24cecbad8a8313c64c645368ecb10ca21a457d8b8b22fe21aca6c91631d8e3b14951886f1836316c43c8bdd10ea5bc4a148f3f26a6219c4fc93070ae255ec7a4972f15a23234636932b17e25ad47ac8ba12f295d6e43d8d5910ce0efc02e829f2eb639ac2b98f5d2ba2543c83f8fc91dda09143b88f2d2ea23a049708d23280637cc23296852c1a5baa6acc86f0ae23d2298cc86b091e306c62d887910fe2f7443a96f128525b4c0c584cb09924c6443c976510d54c6643d8c6b107a3d1c8169413263235641ee929100ba0a7c88f8d931f124e2c7d08247045e114c7878e1506fe5032948c87f254621ac43796f128523d1c8418829105a20f46468f8521364a440c596d315f62e2c4f1917f150653648b18ec71d8a123c43286df10e2219c4fc9141260e3e1c9358fdb0ae255ec8f5971d2e5e366c537977f15a24f1c6ed8b952656493c8da8f7f2dfa3aea9add35b2522486a8e5d29123955bc6b78887caeb32b44bac8ad9292a40ec568975915b2278cb7c8a812b863fd4bb856f190e621e4b78887f10de4a8c897963b1b4e11c479b8864ae67184498f973310f54c7e244931e9e6f1be443f867927621844309928b2916454c3eb8f3729fd369e33c886526ee21a2b1dc8772c760efc89796f110de4a8c432887910d6123c02e957b1b4e062cad58e6b2905369eb78886f25462194b1d8da710ee21d443c912f2af621a443f867926764eb42b9907726a621eaa41c86b053e520c83f55ab90d621fc43b83bf10ca1b7cabd805d091e19e4ad593cb1ce252141ef83dd20c6094c83f53ad90fe19e499d886b275a56ac9048f9120ee390443d902120c65d22b1dd12f2de2) (ReplayFast.packedGroup 6 0x44047e9828d2cea59cc434860d0c163cb2866cebd10d62a0482c90cc9dff4f0443456b79d7a5adab0cc875057e590a6b4cd69216145a655e92852342578493d8a8110d621b44348a6d20b259048b45385a4365c6c8b69262aae73afc84b9573157a4e147654da99f722a02697c869051a00e469792f8aa5b1ebc3d8952cadf35be46d495e09ab3023c0899118a897512c6bf52d790d211c496b506b81820e9c88c54b390ce4b44a5989fb224a471c9c2d42b150147be01f91ef2449364676596411b532794b6789faad7b29bcb5e8868a8df359ca3752a3ad624a8aa15d42b10dd367e6cf8da91b215ac643996b110fa133443b56b190de21e4b58931910ee0e8c432938510ce15c4163887d08de21fc33c86df279a20f4835886b091e581c9188d592c32132c2648eff10d25114a2396d31b3643cc6a491271da638dc70a8f072e2a361c6c78d81218e3b840d5934b02b656642e390b2a0d74e14433887f10ca1b7c33c857120d54e16b58887f0cf2219436f93cd107a4c6443e887707460efc9c2848f2c325234a238f8521364ecc6a98f91019603348b2886920ae4ee29c2c877077e21ac43f867910ca1b7c9e6931920d639ac2b9857527663f22b0cc87d279a4c6443291530fb21f5cb0c9384ad6321fc9e6887d10ea1d8cb714ec190de19e443596f92bc227944fd8f8d1d814896434828d007e4892746d4f11d1a5ac2b7dd4cf20cd4786a8d9456ab175624ab04dc7a6e631fc7ff95950fbe371a7a0cba12e7d5586ba195612a3d49564348c05180e41b43d387ab24aa144c4038f40a5d346549749518adef2a04b7b886aa77f19b49df5349a692562c43f877110de19e443e8871285621ac43991e110f211bc81496e327fa4fdcb99887b2bd6454c24493af10ee0eac1cc96fb2bce21a48708e0f1a7234ec69a97071f8e422aaf3c86f285621acb65967b2bcd4786438887d10e64d24ac5887f0ee221bc33c942b10d621d41d9887908de4784163939d10d2429c30486dd20ea5b2cb3d8e7128ae532443b833f1daa59140a5954324323a8aac5d58b2691371e6e38dc310ce044ca2b8f5d1ce237eaac5c8e110ed557e01f955ea2a357248a85055a35641528a8d4f125124544640958b1ca14d2643e93492dfa537c43f977510dd537e2668876adfb21ec43b8871075621bca15886b2dfa21fc43994df10ce1bf49bb8869007e11dc852956310ee0eac43f886f285621aca6f88670dfa4ddc434887b091249f433c8e6b222e1324186920725f64ee443c93ab1f9d558e4379563263e21e282ad0551ca15bf62668876aec321bca158a8114de27e4b2095e110d221ac57d9760abcf39c4a2b4eafa7ca3aba7c5d52b228e5caa9a4d34910f95d865689760a6934d24437942b10d621cc43a8ed710ce1bf49bb886923c221e29a4d34910fd4dde437942b2d9621aa889d58920275d54ab09582aabf21e487390e506ca0d8c9d595e2a6fb06f499c937ca65b21d4996955ea9fb056c85e57899cc63e5ab48c1672d214cb63dd8e72ae1f21ac30486fd2e1d371692d8dc52c5536466c88888a5bb49bcaaf537190f6399c97d816726e149ce7499272adef21a453696f6ad7b5254b5e92dd29293a765689701150221ac74e932ca5bb5c6c96e9302a4ab21a4289864724aa428a866d6412e354ace43c847102b64acc93a556790f221a4304906d239a144c32395671fbe10e486655f1a75e57c2851d0a310d14a367688edaae275be4540886b22c25c4abb0d7612b8536366c6928ca5bb50e4ad35099a132400ab89d71325ba55cab80ca812c8254d4a1c9700aec35d849379572a147144c85156b386565acaaafd2812abe54b2757d3f525ed58b6820962c9e133c2443e555d84f25d9abb0c9f91d7a5d844334d899b125892b9ed7552bfa2fe49fa8e6125ee4f746d0973d2ab9406e16b9692a2fb415ca679504a8d751aca445199a332469c8be901b1ca14bdeae491a723564bdc7285055a9e245ea97bd17b238b5ac462d9288a03745ec80d8c5b238955fe9fa8f5fa9aa53c2759d2011d655b9e7368eb2acb758cc7595201a9b258ca797d6f32c653c760ac8d151a223ef478e571bae725c6a750cbf11d4158ae92d95fd208258aa750d5a52bfa2fe47504f979f2e21aabaad63d2ea93fbe5d09588a32f41048cb4e839ce61ed4a96509d97424a5a746cf3f18d64a227fdcffb11ee3a329e6d3cd10fa133443b503b9dc6194cb23531ba2fe403c8b1931b15a23adcb89972d207659c2b15cbdd2b055d7e807975e9b7b37aca655169ae72474aa34d17f201e458c7638ec3231656b49958f4d1eb2301460393cf2e761eb4a345125957a4492aecd5d922ba2e5c8b44f1d9a22345478e53ef9a2a34149f74db990fe36e46de54d9a2fe5364b7c56f3abc24a14b79517d990e45f2b58cc872d61406e643901aa9e33214b58519998c231c27bfcb971efd46ae64691aaa2a332348a8565facbe46627accf5923314656b2f9194aa3354648ca5197aa32465a761cec329e15646ac894f0aa3f547cb1551cbaa3e2f9aad2d5a517cd44367e9910c9dff15c473886cea37346e443957338c265cca7a0cf4110d144968928efe9c87390c43c524b8cda492aa26d44d10fd5c06b8091caa15342a484e535ba24a4d6aad4d5a910ed499e68c9266a99342a4a64509ba13621fa8c6d18d10fd))) (q (ReplayFast.packedGroup 6 0x21a414692b2a21b4a8c43c80d701a20464721d459209138b692f8a8110d62bec43790cd2e3627ec37e8d90a14721ac82e829f26c94c3e9878f5c9c1b20f44069532a1ab21c41d594c89b7b2b446de53ffad8e4152776c87f1dda4ffaa33cf3510fd5a9643682052d493ab621b93ab1b9d5c7e435879f20a65c7c7564e8b9d1621b271ad1071c694c2e0c892d4a5d71a142af9776ac3b21b40ad828d2a8e3ec4a094db190da09a404794129b6736cc6d8961ca17b42f469292eaa0fb59048b08a6f1c5e2792b14c86d23ba056c96c8e1f20ae58a2b40d2171fb2499ab2ec86d02b63fca966c191018e4b329e6c237262137c64358df12a8939ce43c8e77297d5a26a1482092cf149ce93996889d074b6c7ec4df590f211c40ad8df524e9403e43389fb25a2403aa96d52d1d061ecc73954338aca3b8c9f65273891e21ca86bcf1f21a6435c8ee9272a827412485891dd28524212741d52d1d054c3e6f18edaa7af416443550f5a1ea4a4c9eb930e9deb1e743e58ef49ab721e4436946f02b25aa2a80ce6f07765402860c87f10824302a0fd41f10fd58a604792b2aa933b6c0298f5cad6f21b47be8ad1157a4a148d0953f2d6d507e420941ea18f192c8634d63a54621f485a886d0d0a21046b181552a92219cb148d5b282650cab14d629216a4f3442086851ac65524433886b236259747965629ac5239ac4208685216a358caa48867279a21ac37c96810d0a210498294af2182454c6ae562990821a1485a8d632a92219c43b83a7279a21ac37c8e472c52159483e88410d0a42d46b1954910ce21dc19f833b299e1a14420902d22a6356c9828d5ca0fb445c8a7907d1ab64c2aaa4c86d051a025443b8ed7205a59548a996d724e9358e43b90b510da02549e6886b0df21a1442088691ac64f3443588690c1221dc85a886d012a1be434288412a923b5c3b8901d205a46c477f96550af216b42d491531dda5b5c3c8933128cd55269e6886b10d2182437c8685203a27e49e6886b10d242d4304886d012a1a14420857b2c525524735857b0af24f3443588690c1242d4436809510ee0e9c72391531dda21ec43c843902b212d478f96a91f5221c4a33933121aa1dc43b18e0d222e43d48518e2ca1ab1a1473591530af215ec776887b10f210e4a33933115f642d455e93cd150239b443586f910d21824b7c927b2b5a45b45368d912e3621b425a81592d522e2cb8490d510ee1324636856517e20e9cb4d96291f1a27947269405012a306c72388410f222e848a7859d222e2844721835322ba4ba45ee8eff2b164434b9e5549aa9242326b1c8671dae5a6c78b902d1dfe59548a9887920d6358c6af96d702b2045c08c90d3219209fc955554990da210479694132a923bfc13395b0a21b09e4858546790f612248659466a16b4f3443590b5221a21f48478d5b10ce443473593cd10d6423c43e887722a64b3c1df903f26a23f7285ad35110d1356e8a985790af63bb46ad510da79a21ac37c908f10fa21dc8a9923f10d244349e6886b0d0a42d48d8965d1e5942d69e6886b0df248fc434908f0aca4f34435887d2d02454c34288412169443643392cf077e030481f8fdd831e3576434887908e2055c85d8d6b1e3d356ea88887aa16b1be488790852a221a4ca38887aa11f423cb40887ca11f21dc9e6886b0d0a2104816908f23623b5c433508fa79a21ac84786112915432e12a90caa11f2104342908f0df2422c34c90b529153bfe7e9828d1dfd357e6af8d5b216150aea1596b0a6ab4d546ae8fdd22194f36951942b10821a149e6886710fa21dc98c84cd10da59544fd9285157a46847638afb183645b468c8d151a22391c9688ed7012a1dc48168bf122a6475443c8c5b171656540ac91551d8a3ee45ee96651b721f5c7a3932714da27947618fbf2436474ca02973b1eb24f949e0963d2eaa37145fc93f5271e46ac728917b29e25354b638c6b1c864f72b32c86d10f20564b32968ca7832becb628a831c3e4f0298cc87d279a219c43b805d0d0a346468a848f26324f344338685108247549515319a63250ac8e8886d067e0cecb42887922aa489c14f86f91ab9475643b83bf285603048ea91d110da56a4816814922a64cda9e6d3cd2d6221b4432857126324c14434815503ca476ab2ac4b510f14f369e686fb0d0a5954a15886d012a4f3437d8685108254549e8942b10da02549e686fb0d0a2104a8a9465229215e4a81828d1ad221a42bd85791dda5d42a81d7512dae540c43453d1a29259cc80e8f85284e4f44a2456558fae1f647a394272ca95196a15886d012a35a491396d72a0621a29e6c6fb0d0a45b443d8c6d279a50ac4368abd183651947e98293051a0a2c4348a6d15f6497c43e8fb9265e2f748d08e4d24f656b46b496731e1a4eecaa8857913ca2a0cb14969b243a3b2c5f8876d2dfe3824b8d8ba11b464a9c43c973f0b5a1674ba58f5913f228445c5915d2e7951969e6942b10da519425a8878a8cb4f34a15886d012a51941278d649ad33f4c8874d639ac635a2a32d46510fa5294b468878a94b21dc9e683a710824cc443d942b10da02540b284950d0a454c20894a507c65454816969b222e3fac87a83b9061a0c4492884c908ca11741c092bb218e078c14c8888a8cb4f34a15887b02ca1254a3290d11ada359c8a9886d012a1a1442095152dae) (q (ReplayFast.packedGroup 6 0x21a481e927f286550b61a1915127f5394643e88671ca235ec19d887522a20d0c4398879209621ac68586fb1e22348488796e3210a3f4c982942d2c5221a2728c8670df60d0c19d88751af235ec43d88730912394499c8e7b20f242547f090cb2406433c098886d25b6345c04795411b2a0cec43a8d171af235ec68392fb1b4a56dc1c58f3b1d323ee4a2d8869049e52ec43c55419f6244da867cfbd10f1432e86590cea5b7094c12b92da9ca321ec1c9956aa58321bc37d92c1243a5b3a866ca6d219944964368a8110d64584892517ba2f639428a8c345236d5896788826d1d995aa655d886d28562a04b735479957621b4a158a811cd94d269a496b0a2f7357c8bd514b90fe1a348a54ef19de221fa79acf3510fd50cea19887e9ac7358c43f4e0d9c1a21fa85ad0b510fd3486420887e9d833b0443f50c78ec621fa91fd23f10fd36fe6df887eaa5f54bc43f4ea59d4a21fa960d2c110fd38a6714887ea02b405443f4ff19fe221fa6becd7d10fd59d6b3a887ea9af535c43f4edf9dbe21fa980c76310fd394e729887eaaa3554443f543ba87621faa16d42d10fd505ea0b887ea7db4fb443f536ba6d621fa9bdd37b10fd4c4e989887ea60b4c1443f52eda5da21fa98ed31d10fd40c6818887ea03f407c43f4f7b9ef621fa7cacf9510fd3c86790887e9e5b3cb443f4daf8fae21fa8dfc82910fd44a640b887ea427209c43f516b8ec621faaddc76f10fd3ede416887e9d5f20ac43f53e7907621fa97ac81910fd3fde346887eac5b1da443f50098fb221fa8e9c68b10fd560eac19576ab8b21fc346876b2cf140e69a4886d096a2f6c43a84a710fe477457d886f1efa2af45c6903910fa21dc60d92250ec63ee44358a811cda57149a4886d094e21fc25a887510ee1d8c8ee91d314da5a2487051d3a6922af4437886d096a21d443e8877244a3ee45408e6d10d64164b4d84a710fe1d8c60d8bdb171a40e4716925f2e4649ecb9c91d326565c24b9d9009269221b425a8bdb10de21d443e8877244a3ee44359059157a129c43f8e2d171a2a04736925f24f65c8cb9c91d32e765c2481c932b0ec6306c57d8f3f2d0e1a14ae3963d2eaa465cb1693e527ea4e3c8d58e5122f653c4abb96c6a01331ac43e922510de4d2443684b510ea3ee4435905920122f6c253887f095e231425991dd15f62af4438846f171a5a1cb4486852b8e58f4baa91972c5a4f949fa94d51fca46ac728917b29e231f4aca8ff707f24bd414593e6ab8b21ec6368f3f17e241049fd8ad12a7e56b49958f4d27ca468c8d58e5122f653c4a6a93f524b65ceca4a90972df25c84af054c990fa532462d934910da129c43f91dd157a21bc9128871058e21d47dc8a811cda21ac82c8bdb15f644c45c690391c7606443b18a6d183638b492f972324f65ce48e9932b2e7657149a4886d094e21fc8ee886f2d0e1a3477655c598da2fc482093fb1eb2496cae28eaea99321bc43e922510e20b1c43a8fb910e20af49a4886d10fa0eac85496a5247a0b1c43a922510d621bc898900908de40a426484cd0996118c23294c910fa132c43882bd10d644c4912934910da0eac85484c908de3f4c146828b1f6e21c4163887517b621f4912886b20b24d2455e84cd10fe21b41468a6d1c5a2e3457d8a811cda3f4caa8953f2b5a5cecb9195c72eaa58b481c94052c7a5c248cb8ad107560af485487631efa56ec191916b24263f6482680e72d063aa47d589e521aa44a41fd8bf11c8a4f3c323864318b631f48df4fb79f6e36bc192930122d641347ec8ea91f5644a41fd90c69f6f21c4163887517b621f4912886b20b244c49a48abd099a21fc436828d14da38b45c68afb150239b47e995512a7e56b4b9d97232b8e5d54b169039280a58f4b84919715a20a2c1d582bd21521d8c26584c91efa22247b78fb7209a00d407380d71fb2279450796831d5243548948bf11c8a4f3c323864318b646fa7dbc87d099a21c415e934910da0eac85496a5247a11bc81492131f6e3f4c23282bd226250a47ec820d2ce6422c69088671ce20efca3c84512d513edeb418fb7279e316c60d919f27ea4e3c8d58e5122f653c4b6393dd17e22fe2a64ce2528523f6471d803522d6348419294c90422056487393911c5e219aa64d0b1011e5324b12902f0af251eca0d887aac4b0af491e8867077e3d74b1296a8a37f2fe460d919f2c9e4f748df938f22a245bc63689fb107a5502b91c86f2e463642870d00910fa21c42379029269221b426483ab051a438491c803f29763a2ca719213299212bc1f780891c1e533c6a081fb25dd4896804887108de40a41d5934910da21a41469239244a022410394e2a37f46fca0a962d2c9e4bdcb638c6b1fca3cfc82a55339742444a958c55b1de93bc6435860929ae40bc77894269e6b1d8c43586090dfa3cd42918edd0c92535c36c86e72bee3fec7958d5f256220f4a998ee30f963ddc44587ed2a993bc677885f30c323e5aa82c2052a09552682b8df49a23344c688886701825522991c4b52645357e6af887cab8b21c4439904517422e344368f7d292a4a5cac18abd2b8e57148209622aaef2fc48209576a7234e44b4b53ef90da345c9f7961f1fcd373e1d58dce9abf133443b4f139b1636047894d1d9db638dc68e90e2a11b21e42349710a1eb21a40c792b29acb359487a52b3a546) (ReplayFast.packedGroup 6 0x5e2498952edaf124bb298ed78926394196bc49064a0635e24818501faf12407a7f5d7891fd53deebc48f7a9e2f5e2478b887e9f2b5e247ca4f21af123c82796d7891e593b8ebc494669b5f5e246d74fcdaf123f328dfd789237d44a6bc49128abbf5e24aef516baf1245aaaddd7892b753edebc48fb69d5f5e2475753e7af124f9a97ad78925e93c46bc48f109fef5e247fb53e9af124fa2842d7892109474ebc491d2ae9b5d34bc4d78910ed43e6aad96bca9f353e487c4f7990ea2f6cb9d960eab07560c43a51c597e258aa854d0a910d9465e8cb91aaa88739848d34da9957a21b45688f7d1b555dcebb98864a9f353e420751cba7ea3984abb91a69ed321a47dc90ccacb32e2cb2c8f69239534a643392d113f63adc6948da914dd58aeb15944324b55af68e596bca34f57248d391c522f53d66a8e8f58ad735784b5c8ebcaf0f5e1ca784f75817e3dd2aaed55d255d503ea07886cacb32e2cbaa8bdd1f7221ca754cf4123555d9e436828d10d221bc304828b05263f4cbb38fab1d5205648ab86432cb14dce9b98fb0af13133443e53e195a24f826c6cd8d21295616b338b8a9dcb03041df8ee4aaab219c1df9554adbf21e423896df029e5612866d0cd10d1438e68b8d13099603041df8e6f80b24dc49cc8f5caa0354041d08e6ea09b413428a90e29b773ba495190912cfe50bab16c86b259a58b46dd8e3d1a16340c30492a32cf63f647b191dd1dd94b3643b815b10fa11c4951828d10d61bf430492cd10d61bf43048e4125da186c30e8edd1dbe148ca139467244d4b36a678e33259a21aa792cd0d1a1221ac1468477007e533c79291350c965e22a5bcee921363be2909d3e91dd23eb49098eaf296e383437e86091e563de43908ee30f461e7482991210bde37c476e8e032e3e44e42cd8e309df3513479ac6fd0c124bb436c86e71c1a4fa477491b10a463cd476e880b0c863be4b878f7725621f9caa6888aa6fb27e48dc563990da0974b1c96a4a60b3c448329305236215e47e656f990ce01649bf572190d6182454096f32e425be2814c87108de40a2966d2cd00664df27f2d3e91dd24ff44368879254621f4898860924424b6496b88691c7a571482b889d02b6477485892b2a15342a4b5256c798b621e4b638fe51d1a45ea9ebd3d71c595b86ba694baac1f4104b0752dd97424ba2b2fcbf12cbd50be436815b051a50bc9b050b190da023c8585389a6e631fcaca87e31f3b044ca2b8f9d1eb959ae4368095058e5344a71546fa8de59aa872c28d02b608b2bc0d0412f01560e5ed9582aecb21a4bb288789c9f0e8472790e49d7f3afc9c489e4aae721a40c592b2a92b41645688afb157a21b4a4a93a52ae63af44f28f8d13f5346e57d8ec51a362e2aac0c8752bbe21bcba68afb27d2581c74f95812aae4f9c996971c9ebf21bca15886b0dfe5b2aa47c87528562a049a48ec129b21c64a4753e195f650ac54093e110d54cb6a15886b24de4cb274ad3f51d29523ea4789e49d2b3a547af532d90ea50ac4359349265a1efc96e539790de5d3443a942b150221ac9a496411d9627ec4f29397291e1c64b7056bd97f23682821d7432c555ac64fc942b150229bc7658afb10d65ac4bb090432d79597e8ca965f20825d127afcc5b10f221ec6368f3f1ebd46ae5ee8bf11eb1357e4348a6d0c125c8a9d2cad1274936ae84b8daa9b6750ac9a8886aad4721d419d9618a39b59648e696a29acb3f4c6b253bfa8564efc4355547aa8e21ba9fcd4572be1551e941954727f136ae57d9494a3c34784a5d518f9fa6463a78dcfd91ac947ee8fd8f1aa16309a4858509990f613241ea9098ab3b50ac43682652b39449e9f2957e9ebf468c7af557fa34655fa7afcf5f22f555feabf917a9acb35948934e9dad6250ac74e5255a6924ab492a52dda5ba21d268ec865017e34726d6cdad1b5636ca760d42b1d8145ee8bd8d5f23555ba6b749348a21b4434436530fa61e219a6e7cdcf10c934be69788649c1f383c43e5377ad624ddc43f5701ae0243ba98dd31b2d6d41ee266907b10fd3c1678292a29ab7356c9514d5d9aba4a8a835d06b10c94ba697488729ff73fec435535ba6b64492945d28b10fd5d86bb096b0aebf5d7cb895705ae0a21fa7c2cdaf1f095b2eb65887eacf759ec43f5557aaae4d22a47d349291e21fab0dd61b2691525ea4b887ea55b4ab49a45013a02621caac5d58b10e5444e88988729a375ac468d887eac030eac04a96009af343046dc93051b5e509a728c87d1ca235e46ba942510d535d643e8afb067621d41a19203157a39046ba886d10de413c536886925824cbc8d0927b2b5a393462d887907320e4c9518f1118360e3c728904117b62fc46bc90591dfe554437289e51ab2482c1a1887d10de3c446ba833b10ea480c4369151209e21a430486f9203a43047288e41230616ac6fb8d7aa41752cca028f4d27ca21cc5d0920b1a225cfc540959524b65b149fa9113271e55dc9ff504f90f23484827886f1e2239da8a2d27b1c9a4512960cebd1d7e27ec96089e49ca321bc9518867068635e47208e51284e21f47f690091bf237dc43d922d1af64ce41c990929fdb0d0c43e833b10ea3c4469092489af735ec19d8875068621e4439904b0df621f42b28d211e221ac472094271aea3fb48998e011c0e388ca1691dd1d5e484caef886d209e))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc9f493d320565b5c43585f710de21f47888d212dc6118c23090851f0a53fc7578fe51dea3ca489595b510ce3db499c9047077e46b2721ce4310d953fe951886910da0a340ad96871b624aca9e9c87327d25b5c435886f1e224f4ca7f8e3d23623ccaa7fd3e910d621bca7f8db8a7a721dc951886f2dae21ac43e93d329fe2a044fd8f2f2bc2219c1df80c125a24fa462d85f71e222bec69090652c1642149d8908b203a21b455e91dd13ca3f4c726927b224a56b4a02973118364a8c8ee886d20822fc443585f71c76374c7d28ba10fbe1fa4b268c7f18d64ba49f291a322f653c4a6a93f52c1e3d045ed80950f0640fc70f978926d55cc6b988de90d6209b4b52940f23de01648d69683261d3bd69f485651dea21ac7888ecd1c1a4374690970f1ece55128f7d2a310ee219c1df8f6d1c6647bc7288e25296a090c12680d32621503e951887710da09b4b528867077e4124a078243049a4c44b7c91ef1db54f4e43b92a32dae3db49f4886b10de3c4471e8f330c264a8c71e8d0b1a065b5c4378f111a42582c7999085203a21b46e991dd1fb23b747b1904710d136e64378f1120ca46c46dc8daf27a553fe43e86090c22184ca7f93132dc621b2823d2a310de21b4b6b886b1e223bfc9548e491c4a4c04b4354ffa54621a4238913129fe4b6482b56d790fa5b5c4395385a5462af49c256d790de3ee4b6b52bd9ca24af299fd2a310e63b6c08b933f05aa411c72551ef9c663944999578797e22f6c7bc8f4d1d29547e8208bf12c7a547ca8c9786aab72e84aad56b3ad664a8a999d057257a38caaadd55b23795b5e43788691e2234847a38feaa9fb4a8c434828d08e253f2697d2a310d221b443c815b08e20a341d38095096a3c7c69793172dae37d49998e369faf4a8c43c8869051a0eac7eb91ef2895515669093fca08755dcb635337a66e21e2838cfd320e14dd643c815b26e9597e5f8965f2086449a741c87b02ce3a0ca2a51999cc24662682d2a31a06341468392cf2e564b344334db5891236d2a8bd2a310da056c14694bb216250a4a8b570389120f54436917d02ce10e4b814e1b9cda4cbcb4c927b2b5a3dfc5688e4d280a576470d91972c1e3a528e4d2a310da12d404a91c92526528c71b5787ac1e3a528e1d2bf1f8638caa03c86920b22af44368afb1abe571a8ded0131f4646f4a0391c32f0e45ea70dd56110e53a868dc8ea0a35f2f7443a925b2bfa4f3cbaa88732bf73c145c554018c121bf4a14901ca6cb50ac4369429040e489c81a9364a9473ec4b724def9bde2af494291a115065bcc93d95ad29462f7443a89e5280257ec2ab8f59235e31fca1e8e1b07061eda7acc86d26b654747ac929727ca58acabf4ef9a4b63a548d58fb910e547ee951942b10da3ee48fd559da54650ac436828b03ea04ccace53658dfa4d926bfcd171a2621e41618d7ea3df4a8c8f78868a66f05441ef9336a2fb4a8c7ec8fcb011245f471950bf9f0a42faa21c86f0dca182489c4ea197ba444cac495fd1f463a84a215199a37a470c8cc562dae86465a9dec87501264ef2966d78910d64b3471e962d1df136eebc48dbaa32b3dfc8ca93e5234645eca7894d527ea496c5d0958aa02f5e2443990171f72454c1ea9213296d405e80b8c5b20822bec4398fb915025c84b1986092cf62af48a28f8d13ca45fc98291d72b5a2e8443693a52c9a4114b2f8bf120b211bc6848d0d07be05447078e751abe2f6cae3963f2226496c5fc919f2c9e5b1c60d9576a02f21cc7dc8609202e38c47208f35289a519c2bc902e9c631824b3d886d1f1a4a8c91e8e311bba533a718d2a3247a316c8208afb10e63ee454097212c661824b3d8abd228a3e344f2917f260a475cad68ba110da4e94b2690452cbe2fc47be8ad120b211bc1d58a6d1abe571cac5925b233e38c45d0958913ca21cc822846f006a4be460d93f52d8e55dc80995a517b612d416396c928ba3b6c931937c9c6338cc7ec8e3110da12d476a82c72c02361486d925929a24cf2718cbdb22262fe4b2796c7183655dab8fd7891df13f96bc48fe4adc35e24b70514baf12452aae2d7892b8935e6bc48d789dd35e247745301af124c027afd7891ebd346ebc48d1aa91f5e24a475625af1258929cbd789272d4026bc49008ab035e24ac04ef1af123bc26d8d7891b61358ebc48d62a83f5e24a0f4eedaf123bb2975d78910de4bac43f4e0daf123832a09d78928255876bc4961ca16b5e2485a4d21af123482760d7891d814ddebc49376a3335e248cc573daf125cf2901d78924055ccebc49732a1375e2484d518daf1246326dcd7891b71380ebc4944ca18f5e24863553baf1254eaa45d7892915409ebc4902710fd3a7ebc48e9ea1235e248485731af125cc291fd789247d5c16bc497049b7f5e246df552faf1254baa46d78929193a96bc48ea49c535e247145607af12581a80ad78920293f26bc48fc89fe35e247f84d7daf1235f2b3ad7892ce94306bc490c09f0b5e247c254d7af12535a945d7892515420ebc490829f5b5e247d64edfaf123b7ab65d7892d95394ebc48e52a7fb5e249fe541baf12506a890d7892cf54feebc493faac175e24b055679af1259e29fbd78927ed5546bc49550a92f5e24a4b543baf1250eaa23d789288d505ebc49416a7db5e249f64f33af123cca9bdd78926f546debc491b6a627) (q (ReplayFast.packedGroup 6 0x21dc9518f6d10ce0304a2b95952cba2f6c436815b10fa3ee42388afb2e422a04b198abd24f656b4726940518b6461485b819d17425934a8e912718d645e415d97249ca745f4a678fd92a16435471b90511cc6394c3e08e4920564dfc99c912d2552414c2a493011fe14dfe43b92a310ce03047ae937f01aa52028c2c48918d6449c5d0973ea24f306cbc0960f224d507e5ed941f15022af4736953f15f656b48c28e852e424e94a028e472e765e04435905910fa3fecae394071c7a11c468292cd20ae063c8ac4ffb98362f6cbaa95fd27ea39848215159a2b221ac5408d5f0c123fec7c689e510fa1bf495183df031e0814a8291352bae398c8b08fa52e1a3f52821cc1b2085391e5ed941f15022af4736953f15f656b48c28e852e424e94a02886b10fa2e2c7238e2f202e21dc951886b0c1221f49668ddd1a1a0f7c1028e0f20563c9280bd4071e825e0480b8bdb18d654ccabb4e4797b62af4a0f8afb2e424e9443590591502391c43b92a31fc60a34435887d1a0a3db45c68609288636fc3e085750afe4ec4771942923a63904684931d22fa415c8ee8df51a89391ebb98e472b8e2e848894e479836507c5408abd1cda54fc57d95ad230a3a14b9093a5280a3d04bc095fd27ea39847235017891221dc435901710f955de60d95fd27ea3984abb91a69c8f306cabb96c69fc72a04435941f280e2af457d9721274a340c60d8bdb283e2a0455e8e6d2a7e2becad691851d0a5c849d294051e825e04afe93f51cc2306cabb96c69a072f6c5d091129a13306ca0f8a81157a39b4a9f887515f656b48c28e852e424e94a028bdb17e241047a68c5b27ca38f47a0960f27ea5b1cabb8ba1222538f695193e91dd2081c71e8d0910d6416457d8abd1502571ca0392cd1ec65dccb3f94430aea3f329edd2a310ee21ac04a93db1a0634241038fc3067e43b481f886713f23d6c8a7886f1fc63cb472353db90ee4a8cb2e886910d621f41d3969b096a0254264886f0c124f6c951965d10d221ac43e886f0c12507c5409185157a39b4a9f8f7d15a229b499790592d32425cb3891891c763cb4a1e886713f25bdcaff94052e1e3cac5ee8afb280e3e344f28f4123563d946e686431dba3a3c5d093392cde5a7cad0566f9836444c434905914da57648dc91c51f464fd473096c6a7b73f64719905721525b54b529139289e219c7b68fb11c920b1495493db2cde3b44826544fa54621dc2bd94271e5a1c8472389f91dae16b42d48eea9ecb21dc9518c1b1eca2f747748bf1074e513c8368e3924b61c7c9fa8f771cc21ea498682c7171658f4aad4e4790ee4a8c60d8f7d283e2a0455e8e6d2a7e2b44b2e8a6d265e21ac43490592d32425cb38918523125bdcaff94052e1e2f74a038f4123563e344f28afb0c123cac7b28ee917e20e9c6c28e471b9a1c7c83695d71eee496caec87a927ea4c3473082c7171645bc8de4e4798364a8c6c28f7d283e2a0455e8e6d2a7e2b44b2e8a6d265e21ac43490592d32425cb38918523125bdcaff940510fa5c3c5ee8f41235627943048f2b17e24aa471c8ba11dba3a3cac49113267247145fc93f51cc25a7c93191b91b425b1ab4fc87725463ba425a8095074e0b14755930d1eee362cb4f570f90ee306c8208ee910d65974434905917e229b443e8a81283e2b44304970f2d9e2beca038c5b1c8e190c4f28f7f1d1e2e8480b95892b164ba45c591c527ca53ac9fa96bd2d8d50f695188771836507c5409185157a39b4a9f8f7d15a25974536932f10d621a482c9699212e59c48c4887d10de0efc02c8609280e52547bf9405216a345cbb582c5287a2e846f18c5b2b121164a39965ea16b21dc9518059074e21bc71d8ee9012a42d443b92a32cba21a49d896cf28523614aaa50b5a3923f4c84594291dc6361439095551a3a3ddc1c19270a83f4a8c43b886f1e2221f49e98875074e21e4a0f91531b5e402485a8db310da025425a8e51244e39aca13932710ce3f0c439969b077e3c4c43b8867077e21b4264848f00ba5b34b4290b721be46b47ae846922193c4e43595511dfe387c8e48151058a38cc98680591e25394695188771ca2586285ad2a310ee507c8048daf22a621e49e98bdd10ea21bc43e8f1115f63484434965d285621cc85a886b23a217dc8db833b067e0e64945929d2cf23b3443b92a3183621a4b2e8ec114de4cbc8b1887d06760cfca6790e5157649ecad689e528562a04b2d8d1b08e2414481588732c2631ac26483a72d362fc4435814f29265b7c85d901f1e3e4c5c931920d17164ad489192771db64cacabe89f92d623d345d0915d2e7e5cf2766d69310ce509c7668693221d474643b92a310de21f443c886908e2507c8048daf22a64f4c43a83a71e2234848e88f4710ce21aca138f95295e5ddc97590511c7a51c47f992a310ee21d48e888672c3221b43488d7c9fe73fcc0a78e33248e48f4ab24ff3a54621a47f986911af943969518869012a4b649598fd904d24392b2ed65d2545507e437941f10ee4a8c9e98879294221a48ee8875074e21bc7888d21288e36cc913909b10da39ac8f197892ea1478e04a91e32762422c7a282c51fa6387c88c929302b254daa50d2a323ba21d44378f111a425284a15887310d640b44338ecd0d2a4984a15886b10de3c448d8948aa05b4a8c43b902d23a14f4e43c88732546) (ReplayFast.packedGroup 6 0x2b44842920f280a3d34b7b90271d2a532c5c5973b235d5ae643b92a310ce0304a2b8f6d2b2a27ec94283bf2d7221a45368ebd22c63b1c6d6887b18d621f42648afb1fbe416430495d115025904ac895ad23124c4495188771b5a21ec43e88670182038457d89fb250a5ae45368ebd22c621a47ef90592ba22a04b2095912b5a182483d971d077e445c8db945726825b8ca038c6b01aa037c7639189280a5b945ed8f411eda565462d9126a6233d7498880591eb6028c82b8ee92b2e21d41d38095096a3b5c19d903f2d3646dc7ec8e3f02a242fcba6937b2d4a38dc11b91051d560b14aa58fbb08b653e2acbd2a310ee306c54088690c12416457d887d09920efc06093e918b641ec26596e32b2e5c74a03955d280a3dfc7f7559790ee4a8c62d93e910d2182482c8afb10fa41ecb71971d280a46545ed84b52d4a40fa7f7cfef2cbd46567a09126adcb4a8c43b8c1b1eda565425a834f2dca2fc4602976b18b646529a0c877254621f443380e12d36045c06f80d501b621a47ef860909921b9443a84b526821454acb96e52862346476882c5269639949d4930d22ae3ea4b3e864b2ba55746951887710ce0efc06095d100ba3ee4a5695c09fbf4a8c43b8867077e0304435905d2ba201747dc95c19eba21d406d8ed7067652226d6d2a310ee5ae443488670182515c1df8dad01465704951887710d21b947b686091fbe21f4951887718363db468c924f10d218245f889fb250a29b475e916320162becacb8abd24f63934ad69481012a21d45ed8fb91ed241ec5408c5b1afe5014a038b8b1e9a3de4baa93e52131520643b92a310ce402cacb8ee90996122426482d51a3221a43048f6d0dca0efc0609481051603ac06f91171eba46dc02c90291c9640248e99446a9030f5424494811d2208ec12590489fbf38dc78e887d07aa3f7c43b92a307aa05643048f6d1f7a3ea48d48807100a51ec78f94e723ba21d474990c70f824b147da94630afe510a8d4c3d523513f7e7ef851523515706435805d1eba038443e92a310ee21ac1df80c121463ee4ae091169b5b21dc95196b910d21b9443380c128ae0efcb688dad2df241fc7b0886b2672038406a80df0232182480a93d510fa13242659117201646dc6d787eb20121fa43f89029251644b4a1894130c9655bc8828f3ca3534a8c4388c5b207246a284cd3f52085392e30490bf28524254725832b220a55bc880559790d25d3479096519f0a59429eac87d254621dc43380c128ae3db471b816702b20efc9b9901522a65ae443496d110d618247b080df01aa0384b7c8fbd0912445c8db907b27aa0cec81888752c0e504a80ad2a310ee5ae443496d110d6182443380c11ec2037c06a80e1077e5be4a2b8f6d202a4a8c43b886701823d8408c83bf1b5a515c7b68fbd096a12bc43a90c72cfe57ac690959702ce38dc16a8ee9213221f280ad01507aa21f280ac87d222e46dc83d901510ee4a8c43486090dca3db468c902928624fdc9918874a02b38dcb7281672e9a4054acb5029a54621dc43490290a2a39247b6886726960544732915723863ea4b9292a910ea3a4c8af56e590ee4a8c43383bf01823db49b996e51c6d5ae643e887725465ae49a48ef3096a21d43e0886708e20304a2b8f6d27d238a4b9296e310f53bce43b92a310ce0efc96796b91de650ac435974d293221dc9518867077e4b3cb5c8ef30182515c951887726921f04ba68f6d27d252fc9d1887b22a64242a4cc8751f863b5ca4c9057236e160c9d1c8772546056c1468867077e03046fa937526e64e8cbc492c710fd3bce43b92a32692219c0608207040a084c82b903f10ea1f047149374ad7321dc9518867259e0304a2b8f6d2cba461443a96b92852081c7ec905727d25a1c951942f26ea039477956b990ee4a8c60d886715f62af44fd92852342597443a96b924f656b47268bdb1eda0304a2b92cf230a55247dc886b21c21be46858877254621f443684c9157a3ee4435905915025c8457d8e710df21bf437f8ad1274a501cae388671eda5dcc84b828d0182394c10380890146451ca7190491ec246dc08c969b28b23b4423f968b2979342e9d294051e825e04b0793f51cc2410c5d09112a1c34a8c43b8867259e1824b2e88751f724384951887710ce510c2c1857f2cba4b3c14680c128ae0efc7b68d0b040e022405191471ec645f4a71907f236e43549c3946d20164ce470c50e1a0ae510c2bf85750ae60304a2b8f6d21c24ec470191d31c823a948be8e3323ba5b7c71b554990ee4a8c43380c128ae4b3c1df8a6f244a395caa492a310ee11c40ad83df031e44d496b8fd1279a5c9aaa4d54910ee4a8cb2e88751eda219c0609457259e316c68c87c115f62af44fd928523425ae493d95ad17b61324aca83bf095e4af49c396932e8e028c4358a811ec2569cb208ba1228a0464b8d97392c9a5474b4d933f227955267b19548a27b31ac89352bd90ee4a8c4338afb157a27ec94291a12cba21d4b5c927b2b5a39345ed8f6d0182515c238815b2b2a0f7495e82bb274a501462d913d2e4a57a46358b8b2e76449a72bc8772546597443a92250f82219c14683bf01823db49b98e3729c63894b9391dd29fa4c0472b8d6b2979461643d900b2e0638da729c8772546219c0609457077e21b4146965d10fa3ee468284711eda21ac30490571ca6))) (q (ReplayFast.packedGroup 6 0x27ec9429163157649ec57d95ad28562a044358ec71a364d241df92d11eda21a453690cd0c123d7c36e90591b66371c8ae940528a2376c5688f7f2cbe57645738f012b95450ebc49142a2db21b443a93012c1554e69518c1b1e7e21f4436942b10d64c7cb5c89e5201e27ec9429163157649ec57d95ad15025dcc7638d1b2e9a219c96894512a7234548b694c32e362fc4a02971710ea2f7476b8d63236e2b44a9a94cb1e8246ac90791fd18b654448d78f0527ca21a453693f517163d7c36e95d922de49548de520f9836530c57d942b2a6a532c8db8bdd10ea2fc421c916d1e7e2a0463693af2bd642149078c5b2a2246bc81393e514da4fd45c594d52eaa45bca9d8fa3251154e69518877183621b4a15886b10fa4c7cba6945109125ae44f2900f13f64a148b18abb24f62becad68a811d8e346c9a48867077e03049688f6d2a7221dc9518c1b1e7e21f424496b913ca403c4fd928522c62aec93d886d15f656b4a158a8110d65d3443383bf25a23db476b91b717e2493c68b88772546219c43e8ed7236e0efc06083a7285621acb5c8f6d27fa5b8caf5900b298257c268bcbdd2886345c724900b086e0b148fe95e318b65ba4782886914da43346e18b8b20b236cca34973b2b96457456893e524b645bcb1e93f5237954e643a8bdb218e4ff4b0595eb1a4231b480595f115a22fc476d95391c8a4f3cb3b8dab1d3e4f9c9968e71280a5b2c8458ecf1e9a21a45378fd31bb63d04b3395d92c1e2e2cac193f522de57248cc5717a18e4ff4b059716a88721dc95183a7285621ac43380c11c6e5306a60967710d239c4b6556b990fa219cb5c829f10d639c443c94432876594443b92a310ce0efc06094431dae0cfc19d88792d7222c41518f6d28525d344368095096a42ac7d88231058a43f443b92a3099221e443383bf24523f24768845f08ca436a87ed03f20ae054487e845f21fd59469d88609263e21a443d96512cb950ee30891d32761510e43c88672d720a7c4358e71288650ec304933923a64ec299cc8672d720a7c43594431ce221e4a1d8609267250a49d85339a54621dc43396b9288615cc2ba857f053e21ac73888792876182443a93391d4a4c9c72093131e4221b478b85831162527468492a310ee306c62d88752082219cb5c8afb13f60a7c5408f2f10d639c443c944328764164af096e11abe5644ad6965b231215cc2ba857f26723c8455e90cd280a2f6c5f88f4d27ca21b4304858304d243549d892a310ee21d49f48bf110ce5ae414f8afb13f62af4866886d15023cbc43590592bc2357cac895ad17b639c40608f6d1e223b8ca0387191a062e848858f4117f2410cafe8e4727c534268558d091c8a442c38c90d49d4b4a8c62d887923ba3a9481c50aba54621dc43383bf2d4a42ac71980df24513c8679088752692577c752533990ce5ae414f886b1ce221e4a21943b2d9621d443c887b1e7e31b44fd88672d720a7caf08a812cb63cbc4358e71288650ec82c96e11abe564457d95ad23122f6c62d8abd219a50148ca4f1790ee4a8c4fd88672d720a7caf08a812cb63cbc4358e7110f2510ca1d90592dc2357cac88afb2b5a46245ed887518b63db478b96cb1b5221b4a02808f2b2a4ce443b92a310ce5ae445883bf01aa3dd407294b51a6a510c2ba8e71053e21ac43c943b0c124ec47718e411c665b2c436942920ae3c5c43a93010ae63db47e6932508c6117c6aa96391f625a2c8085325a54621dc43396b91ce20a7c4358879288650ec07296cb10da22c41df80d51eea52d469a85750c124ec47718e411c6605447b6808f2b2a50a482b89fb2bc22a04b2d8f2f20b25b846af959115f656b48c48875264a31acacb533998da4652b70c8772546219cb5c829f10d639c443c9443287618242bf85750ae60efc06092cf08e25b8406a80e51eba52d499c8d352762415ca148ee31c82533ca858e6322055b869518877276250a4ba691d32dc23f2c9b090d523ba3a92a1dc87725464894a1d861123a64ec2a1dd2a310d211c443a943b0afe15d42b993271d4a39048ee95df285e21b4454808901c65bea6ddcdbb212221b2a21d6b910ce0a7c43594430dbe525aa21c8772546306c43383bf018221e4b5c8e71053e21aca21886908e221d4a1d8fd110ee4a8c43c88752d7239c4433829f10d6510c434943b05460a6c8f08877254621e4b5c8e7110ce0a7c435944310d211c496788b101823db41c780e901ca03ac8339131031e546c6bb94e321da4cca8f0d3e9244a1f0423883bf018244c423293712a3635dc8f08ff110da395c3d28df52d664774ab78fb5089257527e8cfd11eba4ce485d904127d248943e089fb15023cbcaf08afb10da2af496b936f24f639340718b8b2b5a50bc99591dd270e4fec6d494dd0c265e1cae28eeca9bb21dc9518867259e0a7c4358e7101823db48f094dd23094dc695185870afe44e2b5cd6b910f13f2643b92a310ce0efc06080591eba036c86f56b990ee4a8cb5c886d2856219c060945715765aa468d8afb28f227ecaf0927b2b5a3f249b8887d27d25b8a9b8d2a310ee577cba68f6d10f6431c43e848907aa57c4af590849f934a8c43b8c1b15f650ac43586df2e9a4d244338f6d13f621d45ee887d1dae2fc4a4b91b70ae615d47e4887b20163ef41ea931f1c6e54e49b89511255a4efcaf590cd2ace) (q (ReplayFast.packedGroup 6 0x4a8cb5c942b10d61bf4ba6887901820e9c76b833f06765a6cad791cf099221a49678471299e5a4c82b8d5d2926053c98b928d1e3d3afe75f9138a1eb4a8c43c886921ea3d8cb4955399f725d92b5cc8792d725d3443e953907aa21ec8a988671dd242448168874ad7321dc951887d2a720f5443d8afb18d6454c4fd92852d722794807916310ce0efc06092d11eda21b455e8f7d099249ec72695ad099611948a38a6d24365984a02974700b255a486f8f5d1716045c08c80d9287e034406b9709222e46dc8608ad11bd6532cb1e8c1b1dd259d472193c318b6597aba3c8772546306c43e953907aa21ec57d96b913ca403c4fd928522c62af493d95ad1c9a219c968914724365014536886910da3df41ef83dd22a60efc060903f2e8e21d45ed886b15022fc4832905920823d34568940718b657647bf93e52ac247148099098a28f4a8c436887d2a720f5443d83df07ba454c43392cf2d263f648a38f63236e3ba4b3f517da54621b4967815b22fa3f64a5c5539a54621f44fd92852d72279480791631d8e219c96895391efa45b443d8c6d269221d45ed8d2910f2316c79f92fb15a2475cbaf96712312431c6d494052329431e43b92a310fa45b443c887b10ce4d2443a9729263e402c8639539077e03047b6974d2e2e38dcb3b92711ce21e94b0d908aa5f721f48b68879269221d486395391a423c4497d92a31e22219c8b6887b10fa4d2443a97291dfe54e297dd3fd254621dc43d848925f621dc951886701823db4127824327f14bee690900b1eda39dc7125349a2da54e443e96b9269221dc951886701820efc97d937310f63b5c19d9409074e132c43c8d2f096a4724b528fd30516470caa880591f863d74aaa84bb02324aaca3d52fb90ee4a8c264809510f6132c16a92fb27325404145906a9f8721dc9518867077e03042648ed706763f0c43d848921c621dc951886710f6132c1df80c11eda34547378e82a1c7438c7198fd902d64e7c9b99362a1c74a8c43b887b10ce030402c90e32aa94d2695188772e9a4d24433953910fa45b443d8ed7067650248db96b9077e3db443c84b520164c7cb66944310d24ebc78e86dd2bd6455c3519084a2db21dc951953910fa27ec94296b913ca403c8b18ec710ce0efc06092d11eda2bec8b6887517ba3b5c19d91b717e23ba4a20942b2e9a346ca46886b150259e4b2a88792ee61a7cb66886914da3d7c9a896cb0c1241647618ad12e3a39c437a8dc72b5a5014a2b8c1b18b650ac540886b14da49548da8f4d27ca3d0492d93f5271e5b1c8bd93dd29e22fe4a6a97552bf631aaa20c87d10ce45b443a95392d725104a59860920b24a8c60d887d15f65ae44f2900f13f64a148b18abd24f656b4726916d17ba21d4a9c886725a221e462d965d24365014b688a812d8a3aa49f256c5a54621dc60d96b913ca219c9688afb13f645b443a88792cba486c5369539096a403c9429163157a49ecad68bf11dae2f747be8f6d2d8a3d046b193f51f3a50a4788962115a257648098bf927ba5b1a7cec87718364a8ca9c8f7d10fa2bec8b68875157a21e4b2e8a6d2d72279480789fb250a458c93d95ad10ce4b4490d8bdd2d8a3d046b193f501823ba476b83bf288e3e7463f87df27113e769518c1b10ee219c9688afb13f621e4b2e921b14da12d462d8abd077e03042648bf12d363df47b696c7271e45eca7894d518d61fa43f88f9d211a5c44782845f1716365cb1e96bd238645bc02c90df15a23d748d6910ca96721acb688878a88321dc95180c11a5d5b36951887710f20a34b408df528855b46951887710ea12d443380c11dd23b5c8db833b012a3f0c1d3829f2da249ccb66968528823d6c8e48eab0f29358e43b92a310ce2fc4b5c89e525a23db44fd91c524b657649278d6315a145b643b92a3183621f457d89fb2d72279443392d1250a403c8b1916d14da3b0cad68ec7231221a47dc886b2a724164a59940515023df48b58bdb1dae3f0c04a834f06ae4c045f88c0524e2582c55e96c518b63dfcb2c92a310f23ba443e8f111dfe1be42fb93d3281e568ab2ccad12bb25964a8c93e4acb321dc9518c1b1eda21f443388792b2a2bec4fd96b913ca4b44942900f22c63b0cad68f7f18b63b5c1ab8ec7231250147dc886b20b22a04aec9561238a4fd48219659208a3c14b31516ba546306c43e8afb13f65ae44f2886725a24a14807916322da29b476195ad1d8e46244348fb910d654e482c94b3280a2a0462d916b2d8a3d04bc093e52c1e4fd48218ba12225598e635965ea2d745acb05516da5465ae44f2887d1a522bec807886725a227ec8b688772546219c43e92cf2cc63b5a8b6cbdb22da4d6c9f0942b10d61be49e98dc91b86372c925516d90f24a8c43b8f6d22da3ba49f49539051a056c43e8afb2d72279480789fb250a458c55e927b2b5a3934a028c5b1b625654b2e8d2910ce03049688f7917163774739847109125c9415e8e0e9ce731ac8ca4f799836316c8208bf11e9a4f947748f7d1ef246549fa8c6b208639ccbaa8f111b7945b6aef974d260259e2a9cc87910ee4a8c436974d10fa5ae443380c11eda54e443d8c6b22da0e9c76b969b236e0cec19f84c923fa46fc2388f4f2d26524c0a793171b123c7a8dfc8772546306c436886722da3b5c8db8c5b2e9a59e48df8fb70182450cb5c89e5201e) (ReplayFast.packedGroup 6 0x65cb428fd924b2477c6b78f0d29363d6c1fd8f1123a6567495094171b3e516472194272d4e0982785cc6b1e1642dc6c28f6f10ee4a8cb49886910fa123c43796b9285621b47dc8875012a21e425a96a32c8652b491883a72d363d1492383b91e1642dc16284c907e20fac7d58ed71f613dbe82896851e1a49647888e37255e4e94ace97091ede4274b2f50b7a5463ba4437942b10da50a41038f852d0a42dc8a983f121365c2c90e96729e1721dc951914f285621b425a84c9012a21bc23483f507fe239ca2c94312e1657d414594291fb2367c4448f852ce638ec785860b25fe3cb4a138de7248548c643b92a3285621b443e8879295a5a4c434886f1f7221d41d396a3248e0ee404a8f452c8648f4b4d84b50992123c43d83d5246221dc951887b07aa50ac43684c908d20fd41ff8ef72d1d48c6a3d8d99032e5a147ec92591ade526c1fd959d2542367cb474f0d90ee4a8ca15886d10ea02541d3886f1e1a48c46b24d6fa54621b404a8d6f274d3bdea18828b1b3d5a8e95196a310ed57f699791a11d7a49ecad6973f24b657f46028c0722263bdcbc192a2ad2721f4a15969310ea21e47a39517254621dc437969310ea3ee47a391f32eca21ec43c942b10da4fa4774967f22e655caa8bd3e92a2d5a4ea15965d10f13b5e9509458a04b3fdc81252dd97e24b72b71cba122255156951887710fa0efc06096b910f25154b718ed7067e0cecb4991b72cba21a492f8ee9207e4a8c92f8ee92dc621e443e96932cba21a4a2a80952d72417410286fd0c125b54a7d907129ae16b42d49416a07f40fcb3a8e3b00b235e422c8fb924e651aca44969f1eee3ec49de9429205a3e148048fcd284e35f46f292270b663baa9dec877254612d404a83a71b0a57d4b9393bcaceb21dc951925f1dd25b8c43c887d2d2659744348ed7236e515425a809506760cfc06083a7077e5ae481f80591af2123c7dc92732d0a51aca44969f1eee42dc7d8967522025c9c6c283f1277b4ef468e4d7990ee4a8c60d80c110fa5b8c57d94552d262af443c965d14da4cbc8d096b910d23b5c8db925f1af254fcad68ec72312525443b92a310f25a4cb2e88691dae46dc1d383bf01825ae4237933723f640fc43580350dfa1824b6490b4a92b2e2c995949510ee4a8c43e887907aa5b8c76b833b0912497cb499455096a0efc060936d10ee4a8cb5c887d2dc63b5c19f833b21461bf443c931f091203041df9693236e497ca2a80591bc642d29b6d03f1fb2365c6a8936d08be3c7c6e884191b1952566358f7d18b621ac54086fd0c125254a03943d216a5c24b1e8e451a265dacaca965ea4bf4a8c60d887710fa5b8cb498abd10f25974536932f234221a40608afb1dae0e9cb4d9455096a0cec19f8f7d18b65ae443d8c6d2016428c98f8f3f0dfa41647c6925f239249ec7268fd32b5a422caa89429292a3614a028edb25f24a5c951887710f212d476b833b067e0e9c7829337006a4fbcb00529790e22e2cbb397092cbe2e8494b56e3adc62af443e8875282221eca9c8a811cda515443c9729263e5ae437e8db1259e29b499795b324f63cfc6368bdb18b62bec9eb8e4d2b5a50148ca52cf90ee4a8cb71887d10ea504443d96b92e5221e4244900b28aa0efc06092cf051a056ca4397031f1a06840ce8edb2d5643a48bc808900a655aca674db1a54621dc43e887910f60f54244900b10ea4fa40608869259e0a340ad97031db636c4af58d21230a343ca8b90b122fa4bd416b903127625b041c79286a30b306c43b92a3157a5b9c736953f10fa21a457d95ad231229bc997887b2a564b3c43c9703051a1224805887520820efc8c2934300a600e4b4c94fd274a34cca029787063e2e2c16b901b075602249c84db190ee4a8c43d88692a56056c14692cf0912402c1df80c11b624614029803929fa34cc18f82d720363e2c044838f2c39504695196e310ea4fa4a2a887910fa3ba4a0892a310ee5b8c43a93e928aa21e443e80c12d721bf49128fb9283e452c3d18f7b2e3d489643b92a318365ae470686fd1dd25b8c55e887520824fa45ed945518b621e443e8bf110d229bc91292cf08e20a340ad932f15f636c48d0917327922a047f58daf20123f94a138db929ae40bc75f953f22523b8c72693a52b5a148ca028ba11dba3d34b9f8e0527ca583c9fa904322264dc44f28ecb2b8e2a5493795a720762f6c43a8c5b10f245c49408fff1f7a44f281dc65b2076435c7158ff89fd721dc951887927d23ba443492cf22e60a340ad8db108e20efc7f5918d2cfe50a4a538df521ea35cc7458039217950464358fb92822412c43492d922e54dc6702887527d24dc43759647262945ce95191532cea45cc82b572ba5460f7c1ee915327d221a4b9580891b7540ee70686fd1dd24fa42918edd20763ddc3f387ed2bed5b8e43a93e910fa5b8c9518877183650ac540887527d2523cb2d8d1b2d7221ac37e96332bbe555c57d974d2082515443c887d018221ec98f9705239e480c9fe8e9f14de3f5ca9f93e7265a4e5c5c595ad2e3a4cacbc35455ad7221b4a15886b0dfa5b2c60d92a310ee21b457d8abb28f221f4b49887527d2523c93d95ad2d52346c4348a6f272e5ae4a2a942b10d62b4484b95c3280a4104ba6887901825b8cad793f72e66402cbc391531cfa5c5c76d9584a1233f34848569390ee)))) (q (q (ReplayFast.packedGroup 6 0x21a4436815b051a1bf443e90b1295e3e1479588692cba21d4b5c8579283552bea5792b29f0b5d34b5c942b10d61bf47c2901d244256ec2bc92432cf21a6c887501dae9a5ae4a15886b0dfa40742bd85791f9a59cc84197890d323b7abc4d78920bd3caeb5c942b10d61bf479588751ef650ac43596b91e5621d437e90252e9a48fc2bd857921213dee436974d247e15ec2bc9090a04b40947958875285621ac30496b90dfa3dec70687a30f421e7c3ce941f1be24da2812cf2b10ea50ac43596b90dfa4094b8f4f2b90ee4a8cb5c942b10d61bf443e83a71e560f7419d82bf26ee495c774886d012a12d4b51837327d24f7a795c8772d7221f47958ee91c7e15ec2bc94271f9a474c9244e3f90ee4a8ca15886b10fa3cac71f923d28aa27e49f48a812e4258cc57d96b91c5e0e9c30486fd247e44e44368abd2cba45a47e98e5d096a39348669431223250149a5970f1dbe1e8c8a585c91ef638d271fd42b10d61824b5c86fd1c7e509c91f913910da0814b6a5427ad7215ec2bc942726263f347bd877d1dd23eb2795c8772546306c1d396b9285621ac37e86091e56416443e8a8117ba4b5457d8f8d13ca3c6cb908eb3240238fc0c78d571aa229b46af96d52b2244e4ad68d972d26513c8c48bf128aa12d455e90a92d4a36146e88dc9287227e4866962522b641b4a3a8ba12bfa3d34ac493f5239a3984b634f1ba54621dcb5c942b10d64b547c683a70c121bf491e8d97012a12d4b498f1b25465ae4a15886b1b2e12d404a86fd0c124f5c6e08edf26965c2c97653d790ee306c9518bdd25aa48f4b498abd2cba29b4a15886b0c124f5c57d96b90ae22794540887d28aa27e4b7990592c825ce48b48d97096a02545f883a72d361bf4795942727b63dec6e494390f5a41b4a3a9309261a3dfc76a82c717425474a648d1f22263e1492d90e717f250a49fa93dd2ece316c60d928523423ad45c595e124f6462c8c88f4d27ca5b1a78dd1391fa65a8468f8ed51e35365eb49886ca5ab4b5443b92a3285621ac6cb923d1f720e9c30496b90dfa025425a8e25254612d404a8d971f725ae4a15886b2d263914a8294272e164d2c76f5505ad7250ac4358d971f72182437e8e4525d9389689c92a3247e18247e986e525263894a14901ca5ab5a4c4364e4590ee4a8c04a942b10d648f4b5c86fd1b823dec9ed87ad1c8a4c2476a92d51f0a38dca148d849b2f4a8c43b8c1b1f7250ac435860920b25ae443e8a8107be365cb5c942b10d61bf49bb4d9790da2af4b2e8f7d096a365c10281512a0a39b453696a518d6552c6e892632e464f5c57d8f8d2e423ec411b823904624abcac8972d1c9a27947728ad1280e50144fc95d91efe58b4ba18ba11d413ee6a15886b0c125ae437e8fb9205621dc9518e3f074e025425a82051d565b547bd9427227140ae890886c9f734a8c43b82c5074e50ac43586092d723ee4815969310da025425a96431d563b547bd8e3b1dc63bc27dccfb9254621dc16283a72c864c346c08d8b072642527dcd12110d95a4ea15886b0c124484b5c542ba54621dca15886d2d2621a443e848f10de5ae47dc887510f252b426496a3247a5a6c7a291b7067e3b54b4291bb00b6491c23495f510ee306c951942b10da21f4b49886910de3ee443c96a310ea3d1419f9685295a48f476a93f100b638ec8db8c5b15f62af4536932f234251544fc8ebd24f656b472691fb17164cac25a80952d72123c5f8942911a65a3c774969f07265a247c2944720123f34a1392430ac22e84a55903526ca5004998935518d62a0c7408f991dd63ddc9319641048a0e0c3e58e27226e036c6f7568fa54621dc60d887d10f2491c4738469285621b4a56969310d221bc7dc88751e8a3b5402d96a3067e5a1491e91bb2d362bec55e8a6d265e4684a2a89f91d7a49ecad68e4d23f62e2c99584c917ba5ae42478bf110f6402c0b693650ae22794b4788772546306c43d8afb28562af4536932f23423af493d95ad1c9a4cac264886f10d210e491592b524365cec77c568fad1e093c12093a503c65ceca988ef8abeb57d4b4f900aabeb21dc95188751b0a21b425a8095074e3ec471b95f5261a54341bb96daa48f21dca15886d10fa21e4b49886910de3ee443a8f452d460cfcb42848f248e50a4828915307aa21ec7749446a48f21dc9518c1b285621b443e969310d221bc7dc88792d4621d47a2833f2d0a52b491e8ed527e2016c8dd91b718b62bec55e8a6d265e4684a2a89f91d7a49ecad68e4d23f62e2c99584b5012a2f74b5c848f17e2361492383d510f631acb4f8fb124c64404b9383ed13ca31f490d8eb726065c245d08f58a48f21dca15886d10fa5a4c434886f1f7221e4b5188751e8a0cfcb42848f20a13d1643b92a31836316c43e969310d221bc7dc8875074e50ac4368879295a5a8c91e969b15f62af4536932f234251544fc8ebd24f656b472691fb17164cac25a84c9012a5ae424796431e8a491c16283b924623c2c43b92a3246250ac436887d10f252b4b49886910de3ee443a83a72d46491c1dc96432d3612d426480952d72123c1ea914f08d20ffca2c970b2bea50a49b28f852ce615e497f514f90ee4a8c43e887907aa05b4b49886910de50ac43694ad1f7221d4b51923d24623ba41d392470772453c04a8f452c865a6c25a84c92d72123ca3d8d9926ba) (q (ReplayFast.packedGroup 5 0xa3489c886914da357c2b8905913ca471c951942b10de51544fc886b2c260a3443496b90dfa3cac43d931f1fa644e48058f3f2d96501a79fcc1b25462beca158a8110de51544fc8f2f10d6584c146886920b25bcc6af95912b5a596c8c494052d721bf4795887b263e3f4c89c857113ca29b482083d520163df479f8c6d1efe4b7462d951f1d2a46545c5960f17b64114ba184b52aa244846ad8ad1157a498caec5691a54621ec50892630b3a166421c9690a38f4a8cb7991c72e3a2844ad08d210aca16747095407a54621bc2b889e510d621a482c8a6d15f62a04a3a9407142256842b2859d0f3e4fb2b09d2a328562a04437945513f23cbcb798f2b10f62bec9f483d51e7e31b4b099267275e2f6caf59607157a518493d8e4d23ba56b49fd93a5280a316c8ca5613a54621dca158a8110de51544fc96f32cb63cac43d886b263e5ae437e8afb27d2402c79f92632c26343cba697051d9e346cb6592032c0e56d4b3989e510d229bcbb08ad127ce4c6ca0292f3236a2a54a96819b1f5e586a979cc1b18b631b47bf951f232a2e2c9798bda9a1f4a8c437945513f250ac54096b91e56402c931907d1e5e5bcc43d886b15f63cfc6368abd1a1e49ec72693432b5a5c6ca0292af1f1a21a493c8bdb18b64652957c87725462beca158a8110de51544fc96f3157a5ae4795900b24c641f468793432e364abcb09845f099621ec435931f22ba4a8c60d886f28562bec540945513f25bcc7978abd24f656b4726940520823cac8058c6d1efe4b74b1e8b8b2cd62f6c7a0960f2dc6472ab1ecc1b20824b745f88c6d2c7a5d0c8e293f51cc2469c5d090f8a2bb4a8c43b89e51a1e38dc9a18abd24c62bec43784c907aa4574ae38a6d1a423c44adc815b007239dc72790d328164932b09d2a318363cac805926328562a04437945513f25bccb2d887b10d64c7cb5c8afb0912584c784886914da2e2c82c8f8d22423b144f29169243651d499597092a3d343e9518d0f011e538a795c86f254650ac43e8f2b10d23e14436965d10ea34148d883dd20ae3f647b18e6d2e5546c68d894bb1cdb3cac4348f852cba2f6c43a8abd10da29bcb5c942b28aa39b2a5dd2a310ee3cac4348f8510fa132c8d89429297621b40ad828d099211c48568f63256649d46fa9375220a533c231946f1ae6349472c4e6da546306c62d8bf120822bec5408e6d1e2254fcad696e7231227e4b7993a5280a3d349f293e91dd22b447fb8f7d10d64774b3f8eed1b5e15ec309910729ae2e842c2973f13ca583cb8093f52996444c82151b1a3623cac7c2886910da597443a93e92d0d46c6951942b10d65ae47958f852362) (ReplayFast.packedGroup 4 0x53d2805cf2b201621bca2a89f9285621ac37e8afb15022794a6c886914da3b2cb65938510ee4a8c434961310ea12d404a83a72d463cac43d848907aa402c7be942b10d621bc37e931f2d964804a148fd92ce637547e996a11c3e4a4c88c8d1f02b238dc6a6905107fe4c32900c877254650ac435886910de1bf4b658abd28aa27e454089e5240229b476594d920b25644ad68eb32312501443a83a717ba527493194751e8246ac8c78c1b28562a049008a6d1d965364435886920b25644ad68f4128aa27e45f88f2b18da3c4456895d9238a404c9fa8bf91cc2469c6d08ba12371463eb398dd5231d584e43b92a31836584c1028207285250ac540886f28aa27e4b79965b1e5e3cac43d886b263e5ae437e8afb20824fa4264848907aa402cb3993b11baa40bc7e989e52d2241f426591c71b6a4d1471982d7200610d421c93ab1b9e4a1c5c583a11d8a464cac895ad26565e1cac0935aa38f306c43b92a315f621bcb5c8f2b10f650ac435931f28aa27e4b099429205e1bf49d889e51502402c1ea848927d25a4483e84cb2ce63f4c6ea8f2f2de613247be886914da416489091c7157a45a4a3a8e4d1efe386ca02951f049e09245c593af1cce0eac7565613a54650ac540886f28aa27e4795887b10d64c7cb5c86fd15f64fa480596131fa6))) (q (ReplayFast.packedGroup 3 0x487a7a6cf4d183621dc951961310da21bcb5c942b10d62f745ed83a715f62aeca3c8a8128aa27e4b79927b2b5a21f4795887b263e5c144f283d52e9a1bf4b548d1b22423754b39920310d229bcb58969b1fa63a74a028f7f2a3e1324aaf8b8a9e9b306c5f8961310da2bec55d947928562a04437945513f25bcc93d95ad2d52346cb5c886b10fa3cac43d931f2e0a279489096b1280a3d3474a8f4124b5584e43e92a31e5621eca15886b2c2621d4437931f2d721bf4b5193b12d9e54bc43456a3a54621dcb098875096a02541d396a31e5621eca15886b10de4c7c805828d2a5654bcb2e92172d0248f4aa38e331daa) (q (ReplayFast.packedGroup 1 0x4a8c795887b285621acb09886d10de5ae437e974d10fa0f5498f97051e9a410443a83a7257e44846ea967310d23f4c2389511249e4a0c985922f0116) (ReplayFast.packedGroup 0 0x439887910ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400041004804000000000000000000008000000004004000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400041004804000000000000000000008000000004004000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400041004804000000000000000000008000000004004000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 74, 86, 123, 206, 215, 218, 228, 234, 250] 0x400041004804000000000000000000008000000004004000480000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
