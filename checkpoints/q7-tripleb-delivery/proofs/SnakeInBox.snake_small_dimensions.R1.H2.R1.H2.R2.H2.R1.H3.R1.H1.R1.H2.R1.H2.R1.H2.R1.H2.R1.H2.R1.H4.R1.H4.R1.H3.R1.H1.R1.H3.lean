import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12589a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbcd722e2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2844e88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c828)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c668cb)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1288a0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f89d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdfdb836e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x20220430841) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4581300)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x85)) (.fork (leaf 0x17627c4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xeb5cf252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20230440841)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x105e04406)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c63857)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d8aa)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac728e3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe7dc8250)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x122814)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c48821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 15 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1181d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xeedd63aa)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x109e0c264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x102a03) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf4de2258)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe6dc6250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc658523e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e27c4d897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfbdf03de)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xed5d3254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1328b4)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf8dea25a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62744d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe95cb252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x131832)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba354668c5)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb9d6c236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x79072)) (.fork (leaf 0x17a2744d81d) (leaf 0x149862))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10ae0e264)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x114a27)) (.fork (leaf 0x16625449883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1308b0)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11f80e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x87)) (.fork (leaf 0x17627c4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a8a4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x106e06262)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12681c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf7de825a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129822)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x103e00260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x117197) (leaf 0x14968b288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120810)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb8d6a236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x72064)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12b8a6)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x20238440861)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10a60d264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdcdb224a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021f43d875) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf5de4258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1be36c6b8d3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe75c7250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xced96242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844f891) (leaf 0x14e86c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc29833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc758723e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee5d5254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10960b264)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043e841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd259d338)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x16629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x105603262)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe45c1380)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239464869)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xffdf825e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2844e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf1ddc256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x142854))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c8a8)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1131e9)) (.fork (leaf 0x15626c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x130830)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe05b924c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba572))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfb5ef25c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7)) (.fork (leaf 0x1b627c4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12a824)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xba15426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x17a2744681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf75e725a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe7dc838e)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12b826)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x109e0c416)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16626c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10a17b) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14620c11803)) (.fork (leaf 0x13a2544681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf55e3258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe6dc638a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xce595242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x1358ba))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc6d8623e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfc5f13e0)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5b036)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeddd4254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f841) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe9dcc252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd1d9c336)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1318b2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c124e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a472869)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba56d236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf15db256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c440871)) (.fork (leaf 0x16e2bc53827) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e41a)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16625c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d80a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac678cb)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe65c5388)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f899) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11f88e)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10915f) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xecdd2254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c428831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12689c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf85e925a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1298a2)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x120890)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb956b236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf05d9256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758af)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd85a9248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d82a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744888d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1141d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc758730c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xee5d53a8)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10960b414)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b45582b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdfdb824c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac71863)) (.fork (leaf 0x20220438841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc3d802fe)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeadce252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1662ac51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x105e04262)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x128820)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239454869)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbc5712e0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744a81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf25dd256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12581a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffe7ce8b769f373e6c5b04ffd9f362d7a7fdcf9b16b93fe67cd8b5a9fef3e6c5ac4ff59f7e2d427f9cfa915f53fc67d48af89fdf3ea457b4fed9f522bd27f5cfb515b13ebe7d78ac89fd33ebc5634fb19f622aea7d2cfb115713ee65558fb91f4a2a727f3cfb915313f964b287509fc725942994fe192be048a7efc74312e93f764228a4510913f6e3f28fd990f2210a7ebc667141a19927eac5690dd93f4e1878f769fa317342e789849f9f31a47c28c6a9f9b226c44e8f789f9725bc1728e5f05d93f264b48643140619027e3c2f9068e0ac419f4fc595a22b4c7e1c52100f225ca7d0c531011a25aa7cdcb551f062d5a7cecb7316ea3eae2fd896b027225da7d3cb6313822d927d1cb8f17223e7e0b0861512d13eb65c08f8b17053ef65a08b3f162a26ec58b4fc181c22caa7dfcfbf16762cac7d98fbf1f6e3ea459d8fc115d62bec5868fbf1f523ed459d8fc1167a2c8c5928b15162e2c2457c8fbd15d13ece57f89b716013f065958ae113562b8a7dfcfbf1f823ea457e8fb715de3ecc56f8faf159e3eb47cf8fa31f4e3eac7ce8f9b1c6a38cc52f4f9b9f3629b27cecf9d14f53eae7d58a849f4f3e9c5494fa39f462a8a7cfcf9f15653eb67d68ac09f833ea47db8fb51f5e3ec45888b1316022bec5758aed15c62b6c5648abb1f823e947d08a9b153a2a5c5458eef15113f0655585a7154d3efe7d48fb71f6a2c9c5948b15162e3eec5868afb15da3ef656c8ad113462b4a7ddcb17162a2bfc4d98b009f733ee45438f7f15113ee67d08a8a9f532bc47c48af29f6f3ed47d98adc9f6b3ed47db8fa91f4a3e845568aaf154e2a6c54e8a9715163bb45444fb79f622af27dacfaf15953ece7d98fb11f5a2afa7d9cfaf15993ec655a8f87156d3ebe5618f8115893eb67cf8fa915613e7e7d18f9f15413e8e7d38fa315213e9e7d58fa715053eae7d58fad1c6638c452e4fad9f3629aa7d5cf9d14f13ea67cf8fa5153d3e7e7d18f9f151d3e8e7d38fa315013e9e7d38fa91c6238bc52d4fa99f3629a27d3cf9d14ed3e967cf8fa115193e7e7d18f9f14fd3e8e7d18fa51c5e38b452c4fa59f36299a7d1cf9d14e93e867cf8a7d1f423e8c7158e2914a93e8e7cd8a629f433e745384f9f9f3e3e847168e2b14ad3e867cd8a649f3f29cc7cec96314dd3e6e4af8a609f330024500800a9f2f00244ff800a9f2b00244fe800a9f2700244fd800a9f2300244fa800a9f1f00244f0800a9f1b00144ca80069f1700144c980069f1300144c880069f0f00144c780069f0b00044c680029f0700044c580029f0300044c480029eff00044c380029efb25944b089809ef7258c4af897e9ef325844b2897c9eef257c4b1897a9eeb256c0054f7392b2002a7b8c95500153dbe4a9800a9edb25340054f6b9296002a7b4c94900153d9e4a3800a9ecb24240054f63920e002a7b0c88d00153d7e3b580069ebb1da40034f5b8ece001a7acc765000d3d5e3b180069eab1d840034f538ebe001a7a8c75d000d3d3e3ad80069e9b1d640034f4b8e56000a7a4c72900053d1e39380029e8b1c940014f438e46002a7a0c72100153cfe30480069e7b181c0034f3b8c0a001a79cc603000d3cde30080069e6b17fc0034f338bfa001a798c5e100053cbe2ef80029e5b17740014f2b8bb6000a794c549000d3c9e2a380069e4b15140034f238a86001a790c541000d3c7e29f80069e3b14f40034f1b8a76001a78cc539000d3c5e29b80069e2b143c0014f138a1a000a788c50b00053c3e28480029e1b141c0014f0b8a0a000a784c50300053c1e27f80069e0b13f40034f0389f6001a780c4f9000d3bfe27b80069dfb13d40034efb89e6001a77cc4f1000d3bde27780069deb130c0014ef38982000a778c4bf00053bbe25e80029ddb12ec0014eeb800e12e40024ee9800e12dc0024ee7800e12d40024ee5800e12cc0024ee3800e12c40024ee1800e12bc0024edf800612b40004edd800612ac0004edb800612a40004ed98006129c0004ed7800612940004ed58006128c0004ed3801212840054ed18012127c0054ecf801212740054ecd8012126c0054ecb892e0022764c49500113b1e24980089d8b12440044ec3891a0022760c46900113afe23380089d7b105c0044ebb875a002275cc3ab00113ade16680049d6b0b2c0024eb385920012758c2c700093abe16280049d5b0b0c0024eab85820012754c2bf00093a9e15e80049d4b0aec0024ea385460002750c2a100013a7e14f80009d3b0a6c0044e9b8532002274cc29700113a5e0a680049d2b052c0024e9382920012748c14700093a3e0a280049d1b050c0024e8b82820012744c13f00093a1e09e80049d0b04ec0024e83822a0002740c113000139fe08880009cfb043c0004e7b8142001273cc09f000939de04e80049ceb026c0024e7381320012738c097000939be04a80049cdb024c0024e6b81220012734c08f0009399e03080009ccb017c0024e6380ba0012730c05b0009397e02c80049cbb015c0024e5b80aa001272cc0530009395e01580009cab00a40004e53804e0002728c0250001393e0028023000d39360028021000d392e002801f000d3926002801d000d391e002801b000d39160028019000d390e0008017000539060008015000538fe0008013000538f60008011000538ee000800f000538e6000800d0005) (ReplayFast.packedGroup 6 0x467e46d8a4711a9467628d86a2a33723a446c519992ea3d747aa88a8a32f153c26484c4a32b25d44b8873d115e3d4c7ae87b2a3273eac7d086b5043546463b888e711b1463e3e2896ea31b25ac29285b11e4a1afa8c5cdaf07a636c28c3cf511e9a461a8c4c6611e663c1c7be518792e6460c5258804a30b25d44558a3d11593c9e78e8f270b61460e3fe8972a30306ec4c14f338cba3ccc330517f85ea0bc47bd517d8e3217e432e517b92de10247e5517992de010417a82e6a2ef25ac22f912d22eb25ac89580831ef544b64b5812f225945ce4bc89191496247a7e9c30b1fa545c6112896aa2df235451688dca2db45744ba516b886a25e28b4c56922cf1c542d75165866e3aa419e516392d2057c200818aa2c322444498f78a2bf18fc4b44f9f9f3e187c4b6515d925a11144bc515b8b663c648acc5bf1ef9455e0df81c11eed45567538f7aa2a70fe41fe8982a2a31bdc37a86fb12ce25a402180d6a29f16844b3514d934a08328a5c96902ae45264b4811f0346063a8a3c22b023e083a8a2c0d901be1bf40218968a28740b47bd803f01bd4506223822f041544fe09a821aa27b0704031513b845606fc08d820e9ee31e043c38f789e873d847a18f71130944e605780b31eed44de1e083bf1eed44d61fd83ff130544ce4b9873f10ae1f6449491309e3316cc78c85aea2631ffc4b9512f914e25d2896c22b044544ae10d82211d1244a61168f7aa24f1bf438089670722449603a80d4a24720a44158f7ca243234c44a8974a23f239c3bb88d4a23b08244cf820ca23725b4145911982a6412a88bc3d1138a0f2a88ac87510fe2612889c2b5069e0ce2858c457216144463f8856f108541a63f89068a21f25b430b869b0dc539463ba8f78a0e300c44b4803312de41c40178967006225a48808e51006625bc8558970a0e341c44b8510d8fde1dd4422510192da1bf4880510b8ab21fc442250f58d9e1b2c4c250c792da1c4434986e6a20325b430785510e2a1b92878c315061a154c8784e5192e223fc4b8803112d213ac728896b0e32440433585f70c2619a2880c97109d600cc4b7803112d223ac728896b0e3200bc4b38861006a4404863857511021dbc87a9108a18f00bc4b3803112d200d4019897112de23ac43090c70b7a154c2d05109a0861e82728ce5112e143de44190f6a1fb2f245ef5089982608c460a4e51805e00d47288967006625bc4308e53006225a484488eb21fa184c86151079102213a882c5250d7d440e50585b8a203259c4b7886121f943fe4038972a1fb25bc4b3876f0aa61e842ce85bd2085428e49d90a2a1ab218486a50fb84ae25b287cc6170bce178a87bc71d12b93e4e6ef8f931bc1422637e8707211243cc4b650d990c2436287acf171e3e16ea879c9db04ad43c63b7884aa1df34a41a68d2aa1db1bf44b68283211143ae17d8432a1d30bec21a50e79276250484650e59a02344a871cd6b1f2235b2870c8ff11bd434e70090d2a1bf0ec421750dd93da10da86dc6c312d543663b79094a1af410c3d250d58abe1dbc4234f959f2a382a869cf951c1143464458970a19f1de43cf50cd8872276421750c9a19216d2865c96d04b2275c83b50c9941216da863c96f20861dc43d050c58e8225d2861c9690c7e3ce431e50c1911613ac85350bf8a9a144285ec4432177070c21a50b9888610d285bc55f109142d63368671130942ce3dd8a0d0f7142c60e1843aa15f25bc3cf8a410f393e567028f951c0d42b64309094a0e323ac3099070a1571214430876f2129429627590a4a1531a7434d8f78a1331fb484c50a78b5e285c2d850a58e2a15442d750a392822612850c6990d2e3de2845d08b12cd427e3a78f78a0df12144b686fd0c1e41ba84ec76f20e5426e30988dea1331fac7bc509792d61b0c51b86baa12b154c849c881108d42460e58256a11f1974512865ea11b1efc3e08984a117166c50b8598a11325b4383904ca10f25a431e8a250c75421649c893f1309420e3a787b0a10304dc20881a0a0ff25c43d98a410f6141f639f8929114d41ee12c896ca0f3288483c5035a06a25ca83cc96f0bce3de43b687350f3d41de12a896ca0eb0f344f283cea0e71f9443c884ca0e323fc3b888d6a0df1a4c374506d8e2a1b92835c8ef12e941a63f78f78a0cf1a4c4bc50659f2a11aa831c5f112e941864b6828b04bd417e12f896ca0bb25a437e861d20b1416e2198978a0b325a426a88eb0c79415e4b88f7d20861d343dc503185b240c282ac96b12861ae2829c137078d4146497891aa09f25b413481cb04b541360de825ea097097c4ee8258a0930d2c1a38f7aa08f247c4bc504592ce01d413480d8a0871f0c3de8f7ca083167c4b3503f876240f622a842ea07721cc43d8984a07321644288984a06f0c5c18c8f76a06b3d5c40188251ef940ce2d18966a0630b447bb502f876225da816c0f501ee3dea815c457085d40a6217902786260c447bb502592d608944e38220a0471edc4b84f5792e61ffc7ab8802a0430aac172501f860a0c047bb501d92ce0e4480dc06b01a9406618483071eed3f663e78fd8a02f389c71b4fcf9f9e31d280acfcf18e5404e7e78c70a0233f3c637500f9f9e31b27d6cfad171940367d68b8aa0173eb45c450099f5a2e1a803cfad17093e767ce8b7ea00b3e745be50039f3a2dea800cf9d16f1)) (q (ReplayFast.packedGroup 6 0xcf44f2833ea36b02e47c0808705fa07248da53079cea39a419d53059cd639e419d5303868226a419d530192ce16745079032a5ff211450f884ca5fb25b487d89cd04b54bee4b4818b137e063297cc71d1f322404444895ca5ef25e421b89f308654bd64bc843913ba10ca859d0b312e14bce372896ca5e33e2405152ef886e25e2976c42f12f14bae21c8978a5d30f1c4bb52e78d8225aa972c6bd12d54b8e35f896aa5c31aec4b552df8c8a25a296ec32712e54b6e7c2872ca5b322a44ba52d78f6225c27cbcf97091d4b5606c8966a5a7166c4b352d18b3a259a967c6e712d94b36371896ca5973e242a552c9900225ca963cf8505493f8e7d08fe2a58b200c4b952c39f0e1402960c7a712dd4afe3d2896ea57b1eec4b852bb8f7225c295cc7b312e14ade3da8970a56b3e0c08b52b3864a25ca958c32912e54abe1958972a55b0cbc4b952ab9f220eba954c32d12e54a9e7c5860aa54b3e0403152a381a6259a950c0dd12cd4a7e06a8966a53b035c4b3529b81b6259a94cc2e512dd4a5e7bf802ca52b0b8c4b75293879225da948c3d112ed4a3e1e78976a51b0f344bb528b9f16053a944c19112d14a1e0c58968a50b061c4b45283831e25a2940cf830bc549fe10f896aa4fb08844b5527b843a25aa7c7cf8f053949e6111896aa4ef0bb44b7527585d625ba939c2e712dd49c64558974a4df22b44ba526d8c8225a2935c64312d149a63ce896ea4cf18f44b45265915e25d2931c79f12dd49867cb8956a4bf1e8c4b7525d923e25e292dcf9912b9496648c8978a4af1ba44b65255914a25d2929c92112f1494648e8978a49f246c4bc524d886225e2925c25b12d9492612e896ca097412c4b652479f021442922c6eb12d94906372896ca4871b844b64fb39f3212628edc9690c2623ac3205229808e01144b784db12d13fee7fd922916922d2c5a08b3f1f7a476c9148b49167e17145a051db92ce03f45958b2f1636476c7d7caff0ada2c02914d2291f5e2cac7d98faf1656490c914924123b62c745818fed23763f147f48fa523ae3f9c54a8999152d490e7d78b2b2452259c58b8b1b2482476a7d9cb1516363ecc8ed524195fe02b4580523f837a48f61428260a47725b43718a2b0dcd443e4b686fd221d48e60c48968a46f216c2af8fdca46b02fc05d8f76a467210c5218848a4632f0c3398bc4a0fb41f44ba508192e222043b787b89cb7399472d9080a45f259c05580fb01ad48b67318f7aa3af475c5544faf9f5e2cca8e5d1cb1bf548ae8e58df8a4533ebc59a4fc59f8a2b528ddd1bb15c9489e4b780411cca0b9a8f4c2d305ae47a4469522592d6022c14891c2a44725cc39f886d0ffd48863d0896ea43f030c0e49216a43b238447290a2a43725cc1c1838712de486639f8806a42f3e0418291b4a42b304c3648c14a42734a44138d2aa423304c3668c14a41f218488688450ef63de2906c4eb11f21972756c96f05ca3ab4173520b8cf206e4904cf7d1f1a3dea903cc4f23ba3132902cc211846304c60a8c0713be2ffa901ccdd0f8a337a900c6b912d547fe174896ea3fb259c06a89af01a547ee38a86e0a3f315a437051f78f1a210a8fac96f05da265c17451f391d2467a8f8c973209247be4b982f706fa0cba8d2d043234a3df28f6c0c1090609828f5c8ff1ee2234a8f4c8ff12e1479e411881f130940f681e8978a3cb259c06e899701b1478e22f91c2a3c325b40af826704b941564b5852f20a9477e30c86211ef1477638b896d05121c6c4b54fb992da09ac87d4ff583c2077c7bb4fc18a5e16ba866d0cd12f13eee0af90fa9f5325a4831826f03113ede31886331ef13ed61e589769f7f3dfc2624ff18c5a18947bc50638242418c4b44ff392de1dc447387a69f371f6c3eb8f789f3b239c44a916e9f5b0d241a289829f4f211c5248842a3b347647d38fad1f3a3ff45b88f9b1fe63fc47df8fb51f6e3ea45a88b3f16a62bfc7dd8fc116022bfc5a08b3f15a22b4c063857312cd3f0656c8aed1f822c045a085a515c53f0657d8ae915f22c3c5918fc1166d3fc67f88b091fea3ef458f4ff39fea3ef47f98b2316723efc5a94fa79f462e6a8eccbaf175a47645ce8fa7173d47667fe8b6d200a40347d8cfa317313ff67fe8fb11f5e2ce48ec8ff316493ec65a78faf16662cac5a68b41137a2cfa7d7d1d916422c7c7dd91db9fde2c128eccfef1fe22c2a7f7cfef23b2476c7d78fb123ae3ee28edcfc515ad47668dd8ae6a3af2a9c2768aa4a3ab316c7c78c5ca3a732547c68c96a3a3328c3c68ca4a39f35748688d5ea39b47344ba8dcf11e237328e6c96f239a25d46e688f31b9d47364b48dcd0812373a8e5c9751bee45746fa4feb9c2e3e5c70c51c99c3e3e647104ff39fe22c3c7f991bb1f6e2baa7f8cff123923f147f551c9a3762ba27e2cad11f8a259c03b8ad29f472e3c7d1896d0c6a2e428e3cc8912ee0ae464351c580e601bc4b9885b12cd470e10d896aa38341a47bc877f108546fe609823d182946f64bc90a120d224628ddcae11f422b8a8dccb3f168217642eb8f7ca36f335c6768cc719a146d60368062a36725cc17c82ab065d46c64b7877b10c2132c3cf51af92f2247c49087ef214146b64b784d510c242ba8d5cf7d1f123dea8d4c97912561a0c48f51a7899e19128d2c7390f4d468e43488671309468636386c52085) (ReplayFast.packedGroup 6 0x9bc89253e185564b1a9efc037016a055494b53dd856e4b1a73fce811cfe4bb285ed0bd12f14f6e96686ed03ae4f66388896aa7af25e422b92ed27ab07740ed8f76a7a7259c1378069253d4f468ee828324854f3e0d181a720914f361358279259d4f2e1dd83b91eed4a1694289c924714f260d181a71ef54f1e06093c587420de29e1c7990f3644ba9e0c28304d6054c1305117a22e25da9dfc08900d24c628aed15d12e94ef630e91f2a77725a413793b9823a48e29dbc9791252223c92753b5807205bc94b53b38ac2491a9d8c39710da25ca9d7c2dd05be3dda9d6ca0512ce48a49d18857253e01d44b953ab912e22647bc53a9912e4e9e3a792daa74b1e2c42153a3a74621741c98972a747218c4b753a190ba215c42d896f12ce10040219272a73f34d469b90ef1a3e340c686539d92e6215c898539b92da183c37a9256a73325b4313857124854e5e4b392a113424a729cac97708be04d4974539392ce041499dc07125a94d0e6c68da09f8b35fc6a98fc4a02334bc6a0500f9a12346a805cce319f147468e88ccca68332dc66651d3996e334a8ead1d523a5481e60c8c2ea68f306461a5349a672300a9a5cbed18054d365f68c089fef3fdc5ef4fa39f462eea9a7cba317754d467d18bb4a6a72e8c5da5345a68a36cc9a98d9ea68b473c9a98da2a39f473c9a293511b01473e8e78d8ea68b4d147e2934f1aa94d169a2934d1a854d169a2934b1a614d169a293491a394d169a293471a154d168e3934519f5471e8e3920719c9471e8e891c7199d47468e893412016403c63f51d1a3a232e29a0d34120224d0c6225341a67e4d04618533fa67a4cfc60d533da6724cf46025339a6724cec5f753399fee4ce45f04ff79ffe3fdc5e54fff9f463ffc5db4fa3a00e3e8c5d253919f0202bc03581d500c54e3e86883a4a3570bd43e387c905e246aa905c6750362482a85fc7ed0a2a3e04346852b217d43e67c188990d3643e29c6c71f0a694e2e48288c2a71325443aa51cb929e1d1a7f5c94f0f9947361d483a69fdf12240924ffd9ffa3fba8ddcffd165e46ec8e68b46a00f3ff48038feb16613e4e7c991caa6b73e4c9ad5357a6ae4d6a9c3cdab1b7d4e166d68dbca70736ac6de53819b0e366a9bfcd871b314df66a48fa4a6f7349c69d53799a4a34ea9bbcd271a714dd66928d38a6e7340468a537199b233ba9b7ccdb19e14db67fc8cc29f9f30e47e7536b98763f3a9b4cc1118494d9e6078c24a6cb3044613536397ce2fe28ecd1d917ad4d868ec8bd49fdf2cbc8034ffd9ffa3fbc5834ffd96062c7280bce0f202d3fee7069016a00b383c709500d9c1a384a9afd35f177d3ec69af8bbca3b34d7c8ec8bc0a01340245d3535fa6be3ec480690051ff63ff45b7535fa0122eaa9aed0091751405e70890169f2b380c7ca51cb9be6472a9adcdf1239548ae6f7922aa6b337b49154f939b963e4a9abcdc91f25475e6e391d6a6ab37148eb4fe79b863f9a9a9cd8b239f4d446be4fa59ab63e927f4cd591fd1438e6ab90e3239e3592871d0e31ae54d469a793511aa2473c6b05351a1c635ba9a7cd3f269b34b49a5cd192693341c9a3ccf7268b3384903cccb238f474465a4ff9990a3fe2800cc832001400e6409002a3a731f480551d1a01e47448e98c7b238e322a8e9d1d3193147468e88ca69f9f312c7e7501598924052809cc47202547566219010a01f4d0c80791d51882481c62851d5a3aa317a9a1cc2d2683305c99fcc01267b2fac99dcbdd26732f1c7fbcbb31fff3e8c5d05007968a46ea7d1d1cd1f46401c7ff8b6716863fda7d1cfa3172547365968feb96062c627f6ca971fd9472654a8feca02f405c8e48feb1c3947268e48e24a02f405c8e68feb1c3547368e48e229f273e4c6ee91cd1ba93e4e7c98de6a3af475c6ed91cd1ba5475e7c98de49fcf3f9c6ec91cd1ba13f9e7c98de29f4b3e948e78d689f4b438c6bb4fe99fd2473c6b34fe9a1c635d27e2cfc5239e358a7e2d0e31ae13fe67fc8fc5238e324a7e2d1d319413fe68e88caea00340047fc91c719213fe68e98c9ea00347446565003a00640048e38c8ea003474c64e5003a3a232aa805d00b2006471c6465003a3a6326a805d1d119513f3e7e7900b240e3162805d1d518cd405680a900b240e315a805d1d518c9404e809900b240e3152805d1d518c54046808900b240e314a805d1d518c14026804900b1ff62dac80150099f462e5a8ddd1bb201240047fc8b68a3773e8c5ca4fed9fda46ec7e28fe91f4a3f9c8eb533789ae48a44b35335876e25da999c8990bd21a2c94053319a9e35349988d4d0726353a998c85d12e545567c2896f05da3f2c8aa82a4a65f25bc4b3804301ae0354171899d22fd465e8ef8f711ef2139c8cb512ba25625aa814c97908a640a289ecf81010a44f2996cf8302ce04c408b532b92da057c7dc521b8702486a994c38112e624a490d53279f02144c28853259f0201a4031532392da1c548fc51a792d219bc8d353219f0202940428062a29b08ac08f914d228d4c7e7bf9196a63b23fc4b8531b9f02022403153199f0244f298bcf8100d60bf403153159f06059409981169f333e644ae50f79f3243da989cf81217d4c4616982db1fb625c2987c96d04d24132986c9791256225c48d503fa07e25e2985c67503622d0459f85cb0b8a482c0828966a613))) (q (q (ReplayFast.packedGroup 6 0x494aab6c96d04d6057c82f556b90f2213aab4c07500ee44c2ab3c77b2acb215c422529b92ce4a744cf929aaac701bc116820eaac3259c02183912249557e341868912d60764aaec28320bd55367ca935921a65532aadd2e1145e48027dec7110d223ef2aacc76d0ee63de2aabc0b704d2120c97e555587b225daaa9d24f0d5a494a8ecc8e711b9552e37e807512cd554639b912ea6c347249b0955117625294aa591d8aaa33ec48ec54a5a9962e72a6acd79281a35ea8e4cb6320c62d927f6c97111fe375aa54d4a91fda4cdc8e454a992d252a47f694d512ce13648e454a992de47240248feca91f523ca54896ea663353c6a6954f266252944b7554fa9e6259aaa6ce15202d552e804935eaa93158c2949246aa8f25c44409504aa8b159c2729410aa87259c059826b006e4a7aaa0d231173d3c4e7898f0f0b5d54fe6648cd0aa7b22fc45e8f7caa770e2c1ca8982aa7305ac0b688d4aa6f0e6c1bc5535a7460e0497f548592da02a4a42553392ce503ca5855319e66410aa97cfa10a5e0ceaa96cf791fe254a2a95d0d110fa0d02a94c56709ca3efaa93c41508222372a92c2b5068e4c0aa91cb4101fa2cfaa90c88112e1547e1c08378aa3b1cd4897551b8ac6159c7bc5519911e248aa8bc8ff25ad545601b9296aa27259c1c5810d25a93bb67778eed0b5d4fe64ba896f1efa4fe439d8f5d258154464bc894324a151d64b5852528e9543e2e085c3130954362de85250b71542e28f9130aa13283c87f55079efa13848ad550592e223fc2758ff12829540e2de85250b695406838804d252d53fe20883f6a62714a498954b9928252e2a4fc97111fe527aa7ec8eb213553ee4b6816b29f30a2c86554f791e225d2a7ac97111fe13ac96b4f55a4423d5493154f3a9e621c41c9896ea9e721bc4b954f180764a5aa77c52f214d524603e9490a9db17242e38984a93b5374a4e54eb92da09ac0af907aa9d34ba494782b51d2a3deaa73c66b0bee3f5aa72c96f20863df439d92c0a94352849604f2580f65242a46c96d0506523278dcf1b1e4a16c2a71c66b1ef9538616a82cf2965537e39792daa9bb3c7c78b85b0a377304c3688c14a20b25ac82191a122093ef629492009ffb3ff47de91baa9b701c49e454d9a452135494f54d785aa0b3ca5854d5a39248a47f654d399763342a68c5291ef1533e6d788bf1b61533696a8e5d253d532e5e181ab1789532669483511a55531e6c88da4a98b1b4c7be54c3978619e45e254c197d22fc2a5fc90f11a552f660986d31829448e69491231a553c8678e8f1725893ca67948f21258952ee0838f7a9e6b4b8c79a9200a97323ec7cc4f23a1fe3c8c89854b792ea223c39f88e71e7552d615b92e8a967074c0ea8f76a963071c0e48f76a95f01fc97854ad92e24adc51f9022a9572f0c33a8bc4a95331dc8628c78a94f118c4bb54a59a9a4ec46a754a392ea223c47385ed20f9445e88b8976a943281c95f549f92e2434427592b6a93b3c9c962549b807a3deaa4ccb41167e525e082810b1ef552569408f78a22f0adc88b54939a4234d2a48c065254946267728ee11df64622a47cc771fbe31e2a46c16b20ed3bde77e8ef70b61522e8ef88d4a913369c6dc5487a6ae4d547ca9359201a434c7fd5485a90a25b292dc8fd24b55216135911aa9071d3c39a889125b552063638f7ca8ff3eac974547d8c1a18447bc547b97e2301aa3cd2211472497aa3bc97109c623fc95b54758d8e4b8aa39c8850a5e13ac2d754718a2a491a79dd12f1e764992a37c96d20ee272c9254f0789a64884783915ea8db131c7df546b92d617dc36292e6a8d33cfc79b92e6a8cf16e450985b2a8cb25bc47394638e7e3c069318f01258151862de85270b69517e4bc81cb28bb110c926545b92de13544779262a8b314ac92354578c2618bc7dc8968a8ab25b4132827d2095514e4b6826504f6492aa28c6fd286d48964b5845f026e4892a27c973126e488aa26c0b1016a3ddaa25c6f528261bb27efcfdf055e25caa24c8f511c22372a23c96f0802010c94c5445a4fe270c93e54439ef2508c7df544188a6118492c543f83ae4fc2a1ecfa1010e16baa1dc2b910320cdaa1cc6f5286f183c376543592ce00f4085929ca86725a475693c9250d50c67d080e50b5d50be0b881731fa550b64bc8457219950ae494897922da070c8b55429a486289c96754278a4a16f42dd542589963efa9f2c96b045604ac9f254238c4e188c7bc542182b63ddaa0fcfa1011616baa0ec7310e964b6aa0dc3a101560de2a0cc8f90ce21982a0bc28304c1505696b92b71e9e4622a09c61b0c2e3de2a08c4cd1f7d503e01b9124a8033ddc8ab9400a81b227c4bc83bd12ed502e8ee8fa10b5d50264b5927f222608ac7bd5407911e43342298976a80b047409992b4a807259c05893d2a77f0c3c05893bea80304740a892b4a7ff18a447f88d2a7fb25ac116808324fd45ee4b98519126e4fea7e5cfcb22f623cc4b453c5a46a4f129fdc9730e7e4e729fcc97524ca49bc39d85ed1ef93d669378f59225d4fde39a92daa7eb1bd49f9c61d0dd946968d2896ea7e302dc9e053ef88ae119492c53ed84d202dc0de8260a66b4cd41d8897527d724ac9274fc39f86259a9f4c969034e010497d53e7934a4aa29f2c96b24f226b48b8515d8886457492753e38c3a23a446f512592ce) (ReplayFast.packedGroup 6 0x438e69995cfab9e351487156cfad8e490ab66c8b71b615116a22896aa29f39d473d820a9ce339c473b820aa2573934722896b050a44aa820c9672082280c8a754e38cde538ab65c61d0dfa5b1c37656c98e221bb2b63c6910d1e3de2a57ce4d1c96391489494aead8b393472594992afe259ab61d6b5108a216cb5956c18f06220442156bf92624982b5ed241146a4b32b5dc7832d115ae68b0873725b53f164b8920312dd40468088fc4ad6b1f74b5a56b79f4e5ad617d8972ad670bec4b94e518ef63942b58c979249a27c497756afa2fe5ab64b896ab91025aa627592b6ad4f22042d756a59102216c42756a392d24a244cd9282ad4325b49218a1924ad4b8e9718a2325c95a7eb3d8f790f12210ab4ec5590a2a1a04b3c569b82b205747bb56999fe2234ab4bc5ef11d244bab4ac2fb12e61f7491b569392d213543839266ad233acc7bd568f92d62ff490a8c07183958f64bb8411251a2794b1e568d9f5e42acaf3c967162e579ab45cfdb143641cab44c84d1436210aa85d50b12e53e6638e8f98a95f40b4a575129845644a2b43c967008609bc951568592ce02a4822568386065a06221843a9d574ba4755928eacff259c1c08967016a503ab3ec9750bd644ba97bc97908aa070c97b567b8fc61f9c7bc56798fce14b492352119826305490886d5130959b60b98e3905b200e4b36567780724a62b3ac5692ce14816611920517fa301ab39d249136241dab38c7e510fa48caab2c7d92ac959be1d993dcacdb3ddc89c9296acd713a4308966989923efab33d1bb297a3df2b32c3d51305598e42d8844a27f25ac22f913eacc304740c9565f81725952b2ecc2b04a630a2836d06d12d9596e4b4826b250d5886b108842acb325bc8ff89e324e5595e72f8e632545595604392a4aca702940538f76aca30e344c152279d5a489c7bd564fab9a3652b26c96902b658a2b25c6f911da4982b24d10d108a1dec854564780ea44cab22c2ad1ef5590e4f192aeac8314747be563f92ee1044974563d92ee1044947563b87ae25dab1cc5710ade3de2b1bc0751f864e72b1ad06324a958ce4a18922a607566c98150c58e6e3de27efcfdf218a25bab18c973255a2684958562f92e60e4403a92aeac5b1c449005627ac4e25d2b15c6fd023a25a27e1c0771f8558a64b484012c493e1ea9e8f871ef5584eb09896cac4f4b645109264ac4b010c91c5623809e3deab10c7852381586e44b961aabc725b4af192570d26587e4b59279134e49fab0ec11d04de081ab0dc77527ed58660d981b71f5953f63bc94fcac2f4774387961712d554764ba8f79275654729cdd39b12d9585e04591c2ac2b183c93556138e1e4e629cdc70f27355846094815b2569583e03992ae9eb7331c4b88ce719d2480c65993409e034b047808f5b1ef9583694f8e71253953ae4b68485016e53aab05c97903ae40aab04cbc3178a06c40dc8f7aa367022c19b53e785f20aac9f391b2a2b316f48ac5607925625d2b02d2391d1a4a1ab01c5b3142216dab00c76f2bff218442355fd840e3a3c10555fb92de0ab493b55f989d616caafbc0f901f6260aafac11b02524ad2af9c2f9056e4f82af8ceb71ef557be4b485ef11d2499aa1cc715287157b63c195dcabd700ecaf4c15d2471579e7fe90072a462caaaf2c5650c36139ca0855e3a3ba1c3c93c55e192de4a544f39274a56725cc95989eb25b9577e22192dcabbb22042b48842a0db15a483655db9f163df2aecd3ab27ed575e7ef896eabab4314aac92daaa1325cca8492c8aba725b42af923aa90f3fb4a4351cfa66253548e494a9291e473c6d0537da6624df27e2d4d526623f12871d33121c54d768e4935ca3ab523c8ea5003a91e400a99fd1c929524cfc61a5001a91e40029b6d48f26d93ec68e48fb0a01347248044fa3a95247247d1535fa3924d7a8e8d4a92392523c8e85349a39252a49a4533da39252a499e51c7a9524724a4791c719f14d46a5491c926a15746a5491c9267e30ba7fbd1c929523fda7ffd1c929523ffa803d1c92952401a7fed1c929523ff299cd1c929524ce46045363a6c24d8a9abcfed26ad3e4e7f68f92a6b73fb49ad51d79fda475a9aacfed26a94e06a6a9380a6ff53549bf4fe9a6623fa27d2d3311a963e92ae7d4d51b055736a6a8d84ab97155c2ad8f78ab93116c20783a3052a11e47d955c792ce03dc01e92a0ab8b04d495a55c392da0a1498755c18ac61fc442155bf9eee3f4c15b8336ab7b1bdcace55bb82ca05a47bb51fba3f625b2adcc967016e56de4b38383299956d64bb813724f156ce4b692491372417aad8c54f0c5a3efaad7c54f0c5a5092ad6c17102e63ddaad5c62f23d556a68448c20ab4f23844728984ab4b3b9426f915aa2bf25a48d384cf0cde457aad1c88112e156863c18970ab3f25a4135815f2471567638a86290dd9566e15c8976ab331f7c3f08f78ab2f3abc7bd515f9442457aacaccdd2356337aac9c8cf259956464b383832b1f00e494f550b90b6542aac6d1dd0e3249f2ac5cc1304763052ac4c2cf05aa3ddaac3c9790d2656164a19258ab071a4c4b5558192da09a497e50bb92f2115c85d557f9682171459f557d92d6117c09b927aaaf71214424557992da05ac1419248aaef36bca9e8db0aaeb25b414280a9249555cea5491c91ffe48c487e557190b61574422556f911e)) (q (ReplayFast.packedGroup 6 0x60062fc9332ad3323fcb4c57ff85fe1f744b957fd92da188c99157fb9eb23cfc7be56338fca58ca737c3411cde0cdabfcc45308c24972bfbc267282d41464bc87d920a15fd64b480432b3d5fce2a886f70dd95fc676f8edb09d65d9ab75c8932dd55fbe0e88313010e4c92a60cc21240a4854a6057ed91264ef28d2c96f208646942699478aaab45b44958206ac7758ecaaa8f7aafd74e8c1c18391108a1f644b957e9a2d60fa482d57e789ca5eaab72c4e32dc95f964b6957913625232bf1c4eb0e2a3ccabf0d08918393e1eaaa8f86a8e71c64a3957df88823e5a92ac7f90fee4952beec78509d24b5abedc40329ee25babecc8570ede21329cdc67d273549ae43e951b1ef21dec42552dfa5be281c93557d7a3ba199abeac4e30cde1982b20d64112e55f4e7c68f7ca8731a24a1c4f87ac763e1abe8c06f01bd5f3e4b5828524fa3a248e14e8b9d164a4281ac52b0b5d5906b209034a95f01bca57575792e62084bab57cd850a470abe5ced71db618342f385f92f5144ae03f912aaf9325dc09b963eaf8f08bc1148982af731e2cbdc57c58ef2215c97f57c392d608ac097961eaf83238c47b88deaf7f1a2c3468f78af7b4774387904eaca30e64b2855658ef25592839c78320e55eee4949518af73159cba54fd98f063f62bdbc9792eb24962bdac40912ea23a44b457b381160e8419b57b192f2223cba6535f987e575c61e5381a7024d7cbd78bb8a6bf4d7c5e857af97862f144e98bb0af5b33d467982ff0fba25cabd5c55b28495ea69d59494a3ff099c060815f247d3bce4b780491de647fc204840111a95e9e8b68929255d5e962e585d11ef93cbe7888f2f1ef15e8e8b6841924b95e860df83b52b895e7e4b6979d8c525a82bcdc07504de081c4ea8204af3325a4914826f25115e5e4b7925f275a4b02bcad15d2f27223c4ba5791a3ba098486581bd27b15e3e4b382692c195e361bc838506f6260abc5c96d0e1e18ac9214ea99d4a3aa49544eb79d6e3ac4954501b92ce3ddca26901aaf130acc963578792f22494ab7505392ee115482957858ef651b2bc1c9670722010c8fe578192ea4b6451d926eaeff15842b28f78aefb06a40d28982aef7223c8548922aef3145c92357779ef644a403997759ce2453c73492f0aee7237451488d2aee312140b58260a9972e7c9a78969179a2f3ca658bb126a55dbe4b680b704d643ce4b690f320f5598e7cd9662aedb0becb5a966312e55dae4b68267296243eabb4c56d20d2210abb3cff10cb9505e0de9416a7e71c442a893f2aecb1544376576391fe426abb0c96d04d244e487d575faeb243444f79688aebb25a433585eb24d55d0e7df94252e855d6e03a8206aeb30bfc3ec8972aeaf1cf4a84531f9db24c7abaac96d04d202dc87d56efa5a25bbaba9c3b3076a5bc2ba8c88529dd5d3e10689a5041d5d363ec9364ae971f9443e8842a63f477c98f5749982608dc60a574792e64aa44d292acae8b11247cb5743809225baba0d0d110fa4124984573f8f121e2c850573d92da43ec4da9248a6cb24a4b99548b91d2522a9b4d36926ca304c60a8c0b17fe277c5fe573b890244dc976573992ea24ac897573785fe0bdc91952d390ae1f644274f1f8f162352968d2d11e3e4b4ab9ac269039609827b4d12f1ed249c297bd16d12524bdab99c979249e28dc929555d92da05acaae500396563ebc7fe55cd9e0a3bec2db537da6fa57327d2cfa52b994dfe7d2937ea027404c8014fb19f622f429c0d35f17a55736ae693809ff357346cb5001a002523c7fc8cc4ae634004660572fa00232fab78c0c32de15cb64818970abaf09cc4b482770e0e259aa74d4e912ed5bee8b096faad733b74b5c55d59dbe226c7b895d52bae4b6aaeccedd2bb156f62a895bcab6b121413480b702d6505aa03d40d280d5a5618696949f3323f47cc562fa2da58bab08c1192c21529e4a1896b294e56d2aa2c6112a8955beab78978ab4b3b8cad2572b91fe25c2a41c7772905515e3149456ae53154438585c10b6550ee230943aa87f120ca1f53a98fd64ea29d9c6870a324ecaa02c15128094ed616c93b4ae4f259c1c09044ab5f1df4ad756d580a25b52af9c2d1076657cab0dc7ef2c3559966d78db123165992b39d67312d95c960ea80c3061e4c6a7decfbd12d551e6a3c896ea85350a44b64ea792ee3a9c75a83c8ae473f7c4b08744a69f4d749a7572185f20d0ab8fc85b0aa6212299dd33b12cd5b7e34096deadc75b8c4b5555baab625aab8ec78b0f123de2b8dc73f11ce498ab8cd10b1f995c5e4979250ae2b250c928571387660ed47bb57118d12493ab87d4230dd95c364bc913724995c2e4948978ae13157cb83c70f0d265142b82c3b112ed5c0e39f896e9fd3351c7f457019ee225c2b7fc4eb0cb95bf62038f96adf73de47f885f90cfe5baab7cc9790f165bde7e69258adeb25bc47584d524c55bce447892924a55bc60628f76addf3d547be56ed816e037aaf7c969099257bab75c5e9250156be27295aeab631394ad856e792e25b9ca7a56e992f2120c8b556e78e9e5412b72c66f0cc55b8e1429024a4c324d493056e189065a22b4bd69712e95b7e28c9678adbb030c95256db817202f47bb545b8e7e516ab6cd16122dd5b5e9be937eadab029c0aa9514ada73ffc7fb90fd29962ec2b68c85b109139a67348e6d0415) (q (ReplayFast.packedGroup 6 0x5ed48948f771ef6049c93f5845b0665a643f893ff12da61142b680c12d8161169ff896d050a23fc469862f2ee641344b456afaa365b02a4fc33713d60ce2826c96d04ce41327b2cf6524b160be8248f7b056a0ce2c24c96725364a849d19568af6b25a4020961925f556ae8249525067a02047bd584392da0a14c23c1bd2b6539d696e8e752559404e9af9012a3ab4d7c8ea5015a6be40529b5d35f26d53f3e9af8fcea3a34d7c8e851c7a6be471ac19c89b22de60cc4738974b06722043f7896f3066611c9d183833085611ec19984711fe226cbb9896912de01248b7897709d6220476e8edf2b564ffc3f78f851db253d43a797b50aa6213c2c198491f4216dc2dd808b305d61264408553109e2194b5289732b3625bca7b896912da23fcc24949f24e65abc1339604af6b60ccc2388ff11365dcc4b4896f009245bc44094f727fe25b476e8edf2b563b644b397b504d65754b2d897324725814c229063265d60be38c896ab067611c47f889b2ee625a44b7804922de2204a7b93ff12da3b7476f95ab0fde3b64bb49689303e259c135965b2472581494e960d20c639849978f7b308a60cc4b958479dbe3b6444d93ff12da22048b788ff2ee63b74ad59847305e259caea896904d653dc8f8923920c65814b2d932f113645bc4738974abab02dcbb4532f92de25b44b3826b29ee3e1499783832c1a6124913532f92de25b44b3826b09d653dc3f7889b1dba23fc97f96c1303e16a494e929f2c1a39847e18f7b1f1a4cbcc198fdf1d5e3ac4aea897312ea1d3c428892911c24b2496c8f1d1eda482c416882f10624e2c9c688c11fc63cdcaa9865f033a412a8f8c96712d2010c4b788e712e960be7d084eb110225a44b687ef11363e1476c88ff2d4a5a242a9983d12e6213c4b793a310ca53d4acd874f12ee0bdcc24982f007647c4230845321ee494c1a5916d00e64aba87bc5531f4253dc4b4896d08c25104229845f21ee07344b585250e321aac1338975243e56cc47097871eee543c08e85b325060a2cc1b51f1ad120bdc19b836706ca5daac17d4f711fe527c4b7896924e65abc1339604b06f482c32f584985aa0dcc1ba976a9ecb28cc929549f85ee154c2758881069660b419f833b12d60e84a4f846108a61c64a5c96031eca46bc4ba982b924a543ac23c89b22de1fbcc23982b11021fbc9d1884d109e154c4b3838312de239c4ba582bad4a6112c23c8810fde25ccc2393a32a6a610ac23c88111fe226cbb9896927fe45bc3f79847305661244b988810fde226c7228e4b306e259c2a9884f305e21844b794f50e9e0bdc8f8834b22da4aa4acd9307307225dac24d4f50e9e13ac440916f11fe5dcc4b4959b0e9625dcc24874b12e613ac440916f11fe5dcc4b4896d1dba3b7cad58f851f8660a40688553307a25bc01d8041307e45647c58f7b20920ab48f7916d1f8625cc4b6896f008601044b38553134a47c47c591590b6e16ec81980c123ba575c825983b2b6560fe4b685bb2066477438c95d7307e56cac14c967019e60a2c24d84912e60bdc2a9983d12de0104c208f8b22b216dc2dd87192f6625aac24c967008625bc4738974b05722044b487ef2d12259c021896f11ce25d2c23c9731102226c8b794f711fe5dcc4b493ff12da3b7476f95ab0fde3b64c2389731102226c8b794f71dba3b7cad588ff2ee64ffc3f797b50aa6213c430982b12de25cc27588810fde226c47f8e451c9660bc94c836d06c64b5cacd874f12ee39bc8f8846108a660c2c15d4f510c225bc2a984eb11023e143a5982b10c225bc4b482d506e60dd4bb5582ba4e65abc7c591590b76477438c896b12d225b4133982ab08f5da4b44896704d6596cb069605272e39847bd983311ce25d2b52c5532d4961162758881113645bca7b88ff2ee625a49ff896d1dba3b7cad587ef1db2259c135984512ce226c8b788ff2ee625a4c23804312de239c4ba5847913645bc4b393ff12da02dc47f977312d209aca7b8edd1dbe56acb2d929f2c1a48e4b0281e921f60dcc91388e712e96116be2976912de010cb2d929f2c1a48e4b02929d1cc23dec7c69833265e3f7c8318fc303d225d482f892923ba067407492c925b216c479397a524163cdc32f5843909e154c4b357b388be5ecac20c9731ef6412415692a8b07f52cc4b5583d8aa62184427583b839a493ac1cc46108a6494ac1bc04312de239c4ba5835a27e074c4b5583392de0ab4997d32f2d5560c68b69252b05f13ac3f78edd2baa566c3a7897706960bdcc16896b0e325a9c1d08081067d60b622f80830675576eaed8f7ab05725bc4b4896d250e5814ad994e1244d5ed644d916f29ee23fcbb9896927fe25b476e8edf2b56259cc14826b016e58344b380b712d209ac275888111fe4a1cb028e611ef65ed44738974af6b25bc156932f256d53dea7b97b512dd60a64b380b72ee625a4135929d008625bc4738974b04f3b6c44e9698b04b0be4c11c2b1258d608647f8ff111bd607e9d18783212a4bfc4b387d9303b0e444b9581b9d0e3a149415819816e259ac0bc6b10d6616d2c0ac96d050641dac09c0bf00a24a5a79cc5f325023ce43345811816e03044b3855528e5536e95692af055a536ac07c97111025052c06c03d0372596ac05c96d039609a4b9e5809887e3e5ac03c96d09025f92c02c2b712ed600e4b3803d272d) (ReplayFast.packedGroup 6 0x223cbd3955505f244e408e89692e5623a446d5621b0e61184229845f2b0625acb1094310c521de48c98974ac4325bc4ba888f2e9a5edcb1797f8abc35ffc3ec92a8a327239c44788d4a86318a4a188970b0f3494452997b6a8636234054871530e6032c06380b70166092412282530ad6220427585af286261e476b8edb1dbe3e0c814913921520adc8c994730f0657828c9c96b08be464c8e1813711fe1972c3cc0a90e2a02dc440856b09d616bcc3c8edd1e1e5abac3cc0b70ad6220412480af01666174c3c80b730ba15ac05487152882042c08288810196031cbb496211f4e211ca9497ff11fe13ac44096ab25ae3d3c3c997a512de3e2cc2055e1910257747d397ff255e0cec4ba846127565e8ac45c2b7067561e64bc84532d6e5ceaa20c8812bf161f6388867d27e961cec39987d016e0924129856b12ea1874474944130f261f4a20897511d21874a06919f12e161e6c3c888f12f24bb4b5a96c112e161e68cf8970a88351043c18970a88361f4c399441110225c2a20c56b016e62344ba88e90492094c42197ff25da223c30e972b11bd512e294985cb0e715ac120824930fa1184229958312f261cc4b983470152117c4b587111cf2031c4ba944b28823decafe888f2f45510622f896b08a625e4230810b2882223c4bc5441a8821fbcbe591bd09ca580c4408970a89725e449591a924a2225c3f8944ab0e725e43ec917324a2294c4ba587db0fa1184229958330e661e4c3e845312f2116422789691d720324120824f020e3984943913512ea223ca7b8629233e25c2c3cd87d12d2032406382490482093c4b998792092047c944988f9d26083ac3ece790482093c4ba987d281a6234c478629311561f605b856b049e09041298249015e02cc06480cb30fa25d44b48e792bc2621c2b580b7015e094c12480b312ea61f4c4092330fde1fc4447877911ce3edc98e88deb10f25bcc438e7901520924122824f0ad60ccc15b91392b4625c489f987b0e223dec08584eb0b65621ec4398891ef5623e4b480cb019253dc47392392c0a4a1c9138e811d4644e2c46c3b5076644e2c45d19f12e16226c4289693112047c94458899d0e3ed2c43c9691cc24a1c8b18409111e18a48cf8970b10b3a547489288b1073c64c075881910225c2af0c3471d5e3acc1a7897312521f64c3f896f2bc249d494a878d0812223c8b7587f8e7e3db2c3ec97927964bb4b5a96c112e161ee0948119256961e6230845308be25acc3c845312f2223c4ba5879a35225d2c3bd1352c0961d64bc87d92e2d61ce4bc87d922e649445298974ab07114c22f958312f161c64bb8dfd08c237fa902cc0d240961bea1187150dd961b611d82371ef54b164b987cf10b64b12c35cbd930d22f6aad4c96b17fe302cad45869839a25b434a81c512d5619e2d985831f7d61969d8896eb0c725b4242932ab0c3120c929585fac9e369ac2ec77f0f0a3de2b3bc3912ced616e4b682852db6492aa10c1632841613e8a6984eb0b3184c46d585790b62022c2ad20723a9614e8389658a66f4cdc0248968a723022417e9390acd715743c2966ab0a3403c808584fa2523dec039820eb09b0cfc4d68340b097412417d8330af6725b414280c128dd60ee142815f04d602a42408260a06725b424297e4a3df2d0459f85d50ba6261292dc88324b552b67bc967b25b55c06b8094acabcf3ebc595957f1ffd45c68949170a00f3ebc80395e6b07f2fcc60397e0a1d3115c87458299f364bfabe6c08b2f9960e6b978cd4a60f1ddc3be8f78a17b115c17d844320b627e485e58379eee022419b538b92ea239c9325007aafe401a7b6c97310ae43faaa2c77b2a89554e0b59416aa1f3f0c03a92c8af6b120cbaa5315a7964c52a38c63125015e1e831912eae3325b4133896d03963eea955c0ff05e64aaaab8d5712e3157a64b480372bd1576e1a788292bb550962749424b007259c07b9802a367117c8d954258aba509287bc34b01024c2291dc96d0d1248ea9f7ccdd22fe337ac22c56d10c222044275827a02630746195833b066609c47f916f27fe5dcc469969912da18bc316984527de25ac85087f10a5243dc4b3856d2f0e15b487b896728e225a4bda950f0ada491c7e195531eda04748ae938b05565de4959550f92de239c4ba57b5a2ba5ed2bc3d77912e54fbec1996990ac64fba87bc0b72d5d554e2b693a306be3f729c5d6f12d5d3db64b380b72d5d47c6216842721f54fbe47f88d30c5a60ccc22896b2d325dcc9ff916f27de42843f8896d12d2259c13591f111ce25d28f8c96f2fd6010c94f8fc32a914cbe17c8f76af6b25a413394f724722204421884f05ee4e8c42d886112de00ecaa48fc3040e4b7415594b0adfb0becad555d592da072c241973ca7df220447f88d30c5a60ccc22896b21425a643f8884f0a521c64aa4857d09d616eac22d8332d321fc447f88d30c5e5dcc4b493ff304e6114a8d96af27de4ffc4b681bd22de60ccb4c87f1308a2204c1388ff11a618b49ff896d2baa259cc1e896f2d4a25cca8d884f2d5e03141b8836713724e8c275862f2ee625a4a7b96fd04ce45749248f0d2f694fbe3f8888109d625b4133904d21e647741b783652d4e507c78693ef066e566ca7a57b5a3ba5a9ab7ecf8112d225b413392492dfa477414390a7283e3c3429493ef293e0cf48b298050696))))) (q (q (q (ReplayFast.packedGroup 6 0x61a40e181cb12d65e764b6870f2f395536b278deb2a9957aeaf58968a3ef2ff4b478c0723ed647668f90e2b23724a449159199866404aaf8d0fd17e6301a737c3411cde57c28b2c089263645940338f7aaf9f022cbe759179fd24e0cb27954d9b4e36e49aa954cb22b25e4bdf9050b0e361c44b759138f0660cac38d277133649d2a44d3832c9e5224c3858cd84ce072cc6654f992da0304a7c591189a24882aeac96d04ce5752c87d40d321b46444ba590b92d6022c4b597c7050249eac84c70f29cd641e39f89291e4564166d7953d1b61585e8ee870f2c2e25ac4ea808b24f53f66b1c8fd8b207223c9f153b580a2029c9da5901aefe3de4c7fc4e71f7d52ee08094bab1fb1c3c4b558fb861a0e0c05b8378b1f321e43c1884cafbf09d41cc97dea47f02a4134923eaf0b1374bc258f790ae1de442753b38a564ecac7ac71523f628c4920503592ea1cfc4738937225d4af64b892bd09d6221481a58f3887a4bba805d341201563c605b856d2d8163be33f86811ef15b9e3bc88deb1db25c42758a17110a63b42a696e6b1db149c2d853e5a7ca45d2c75c07f1ef563a614280c120ed5f36be6896aa9bf1d2ca6f58e7a1525672980c4cf0b7e4c02c72c30d0706506a9f9c69327e5465e7bf9196b1c7072c96652818bf24a02861c96909aa23ac86158e192d2184c474975ca0570c3481557798d225de2c6fc70f0dd95db6186976cb1bb44fcb6d58c597626312c6dcfab238563663c198d79102212a8bed0d112e23fc42758719218245f42928f712a096356c34869321f6099c4b658d3a9ea3d3c8ad5477a31251dac68c6250bf25baac67cff525d95de62969778b19b0a2c8f658c5a6a26312c65c4e91f7d3c2e7858f78a74f1cdc9d358c9a3ae553295ed2bd12e155e64b681bd2af15326a648f7b1a520d3c69558c791ce1dc446f58c5a1fa5504c35589d8f9e6272a81d5032a0d630e7919042b1831cfc8985641aeae5902c5fcf53204562f633a86791ef93c364b88f0d1e5a5fc2bd0c11d2f4162ee232845524a562e67748ee722b216e45059502b16f304cc368c14b16b4564ad284df1fcf284c2dc534590fa213a786c971110a13ac2d78f0d257b3dc495e54a9823a4ad2a47c30d21993be677c8f030cc151764bc830328b94cc63c196a4a57b25c427588851e325b9a794cf571e523df2c52c4e72c0541c683898a4a3a3474480550f1910243c2a12c7790c5a5092811c9712046282c95e54d58cea4a1aa85c7372a15472613e907aa39f1f3c43c884aa6bf13a4ba15359a6b2434aa43c87d10955c7e3e7887d2e3d5b4eaeb826725993ebe22f8976b0d761ac7d796d2aae761ac7d79572b0e361c4a4357adaf5a3ebcc35935f239d3fb6bd6986b1f5e4d7c7f691c929aa4cc4a4794a9268a3f9a805d7ad20154cfe7d7986b267d4dcebd69372a1cb5eb48724fa39f5e3e8a8e8cfaf30d647429a4cfaf30d64d2299ecfaf30d64cf29a8cfaf26a157467d7986b2ba13fde7d7986b1fed3ffe7d78ffe9ffb3ebc7fe50fdb0d643f299cd86b1f5e4ce29b1d86b26c54d86c35936117ce2fea7cad8711f29434ec3890d2b1675eb467e58b1b0d62f92c57d86b17c562b6bd68cfeadbb01f403396dcb15718a4473888f0ee24382c54c69b0d3a3dc47db88deb13b1e0cc4e5103a20616d2c53c971110a139c96b58a580964a5abb3c4e52ecd52063629480b147216c2af8844b14300ecc09589f910a53d2c4ec85b0abe55aac4dc55f0dd962664b78383288d471ec3597ad1f5e331c8e3554db0e24d6caa65897a1122ff2c4ac969023e5a8c749820ca7b309240e193d9248554f6b1d8f892a79502e8b68e81256544b64b5812f12d608ac896940b24fd58864b989750e7e58bc7bc8f9b1e164feab17cf2b1e6244bac49c979219a073c813587ba0c64b645289634a3ef307c5f4934ab1233a04aaa502191d2187446a4ea3a9ee4a1ab12c8e712de53dc474962512d13a06494807512e562364bc87d9276d50c64ba80b7016602bc120824f0ad625c44409431281a4f2cc4689792bda1e0c9de87d90fe21fbc423896912e63edc1cb9193233e25bca7b804324723a0489c8ea3204150c605480b712e222044ba94310492094c120824f0ad66244af68783111e5ffc3ec87f10fde211c4b98fb723ee0e5cc3d989329ee239c474896f12d2010cb2d93cf034e58bcb10989527ce25cac4ad1391f0604cc7bc84e71f7e1654951807129d1624e2b580b704a609244b898912bda1fc43f7878312ea223cc1057c988be5f22b9cc5e92e7162464bc845325da5ffcb60588989d63c64a0a587bae5a104446951f792e21e0c440871509d63c64aa3588191021e0c4235887846a260a98ec4eb11fe19829a3d34720255aae7d5865cb0e72204bec571192f224acb885621ab065fe2a18c0b7016602bc12482530ad650c405b856b2c4225cc3ec96c112e150c64bc845327964bb4bff96c112e158864ba9621286218a405b98730196032406380b3015e09241298241049e15ac44796ab263a090412480c7019661cca1886292d56223cbff82fb249e1a6c34e971d2e56234a98ed31d111e18a47c1988711d23c7c46a90692e3a1a74bca9881249d4c7689c82b72a564c74a7b88e712de0aacaf091f725314c768cf8970b1034f2c21d5887911e18a4c4394f72775621eb9588daad57) (ReplayFast.packedGroup 6 0x25b40af97b4a92b508ca4a5a0b942a436aae9c58d2ba568260ad94a8af43056cbd05a07afb65e1abc0c5e92f0168162f4912eb40725b40af9719136a4922c6bc55331ad68068b689292d6167fe0e590b89ff758147bd589992de0b4cc4c524da2da24a4926500da01a3feacfec96d0d121bdcae95977996625bcca098b319ba337ccbb9340b3f75824ca8544ba8965a9acc4c1cb04ce5b6ccc450b985f642e2b19c9292c65624e229989320513be677c8f7ca8d7436c50a946aad1f5a3cc8c59f996825e9459f4eed8a5e22147769900b3ef51744fb99e6b3eb27dc92653a791224e9acf9c26b02a66622cf8cffd26a567be67598b0b3db25b418b83192de26602cecc30d33b167aeb7892fcb3d340dc81e59e7860642e2cf2d51b28e5678e0218383253d47b67fa91ecb3c3110c03a820ab3bf61548e958f3889663caceec8930d1e17942fa9470b3b719f4bf959d988a64bb2ba8c4eb0e325d42c66c1533199675e6c49342b3ab508cc7a59d38ade58e4a119800b2d32fa45f8934d32d167464b4826f040258a2ce7cd231a6967365e181b51789672e2b799c2aba32fa499e9855312e5742ce4c87d0ad22122ce3cfa121495de62ab9778b10f304c60a91bf310d6516ca28bc2b38b250ca8c536d978662f45e2500189be1982a6dc9730722536a9ecc56b30d24f6298ac1df1c7e4c529f9c6fd27e564c676a9930af6b25b40e597b4af973b7c34b97caacdb38f471d966c9f9f3f3c800536ba6d64db29b9cfcf26d940167ca9004a01b3e5480658adb15a4dca8ead8ad1a2162c6c568d0e9f633ec4c585381a70262c2c57cbcf315d3bce23089769de33bc4779595b9372656aca9d95312d943c643090f0b08b1dbcc22573bae7625e2a96d71d2a594f6ec3493daa28b575c8a259a1b34225b2c60d8c112e547e68fc896ca1d743ac4bc5957b2ae25b2980d30112cd63d6c7a896c9e5f1f649985907b20e25ca9d3c7d1274d59deb3b896eb077075cc1d57c9af9225dac4fd89f12e161e6c3c8978a17b42f44bc50e9a1d225e2c06d80d12d15f9e31397e6a3ff12148ff54398ad250e298fced5263d5ae676c96b8ae9b5d344bc53e7a7ce25caaecced92bb156d60de95b4b347668c4b6592f8fb664bac68c67f31a1496e38e925ab0f761ec4ba57ef814a5fbac12c2a930494e6e9cd896ca0eb41d44bb51f789da477407385b2abcb1dccaf25611876a58427f0d0631fc1661ecc391f69deb3bd47975207a40e4752a27c381289d670e42b956ab3831c3c96759bf88865e6aa4cc069264166165a08b3f330a5262b16c96b0a5e58b2c50c2d5314144f6036913cb37b054cbfb55d1aba24752c50c155314166ee03992f0b22f5b5c69a9916b3731c3ccdbc67d0dd966d68e18e6d24f160fe60e9346b30f661cc1f5013a0c6081ac5acee531694cfe99f9012b367075c14291ecb36325d4473873f225d66be42b887d1091611e4b68267308d66b62ac855d1ef15aee43c96baa49325b413381cb249163de43e98f6b357149c9654fe7a2b23f9c8ad59a9a1fa4d32beec8792fb9481e9a49089240d669e42b8779109966964b6848303ae5ecaa65d4cb315d62ce67498b2b34715443889956a2a3259c0219151253a09ac92b59a18aa263d2ccfc70f2d41637e31498deb30f661c60e4fe5ab363f92cced58929e1666e15a8f7aa2fb14a48be599992e22204a7a5997a0865ab2ccad16d22615fc638c97f0a1831c648605993866e3e842a996a6b3231de48ecc88f23b14c2e87e930b178955c6ab89912b31f3f34c89598d8f161e24b7d59319db664c2cc5c85110ea2132cc4c28b04c14b0e27192c2b30f48545ff530b973e4c2c4b45975b2ea4752cc2cf8d2f49660e9449063225d6606b4d90fab2ff2c544b38b9f12d22cacabf986aafc35f844b5597d8f06653a8fcc71123f165ee7fc8da6b2f3098c13059778f8e0bc48ea992132eb434c9035485a006401ca428b14b2e725b489c8fb89eb73d6cc59597192da02dc7dc596f99a26502caed40d32b94136142904cb2db145c8b0596b8e2215ac05b9242b2d347dc8448c1cb2cf15ac1299242b2cb1df4b63596390ae1de442257f18bf25fc2a47c97908a6523ac5fc5f70cbd3d767ae98beb28725b40e583bb0772650a985d0fd30d64c2c5e1596184fe417acafc0e7253565768ec8974a02b30dc80a595b92f20dc406180c527964332caccdaf2c7636c2cabc67d0dee4b3aaedc3512bb565567db96c70e225a82ca9c70f2d8e5a82896d7c3225960ce3c1888f30655a467329690b2a32f34c57594f91ae2944469594da986599abc9d4f72f26236aca5d58927b960de7e99836b29352c4a54536592f2223c9b25947887a10ea875c44321d565169058bc4b2875bc487d592f8a3264baca0cce7316564fe021965aa64f148c993593d90ae58e47ee593ba6a643f2c9cc1cf03a23ddac9bc85725fd64d608f9288b26748a40219262b2631564b31592f8d025522ae1c96d0152570a93dc9d524f5595634996a0a46b48d4b2a592d841226fc105592ba1fa2fca869d0fd269562e629298b8a45748ac86955db9056576ab55d6ab24fd64a667398b31a19630649498c09e4316f479085b8a7171cfc9c5592792d2099c0a996a2a4771bdc91d5925880e260ac5bd8b732473e34b33592197862f14b048f89317947de5f991f6b23f)) (q (ReplayFast.packedGroup 6 0x25a437e860f22bd6bee4b4860f2eb945c68b8896ab5f325e43f29587ae2a294cac35901a75625e2990c06b26416b862a89ae109924702d70dae130ba1fbcc805af7911e25d2c96c07332596bd63f396bab5e745b4221925cb5e306f4133914cb5df5dfcb015aeda1a20e844235aeb91ce45bad74d9512462532ad73c15f0c5625b2ccbc9710ede665ac9dcbb112d22e74918993a9d173a2c97455f78816103cafb575b84d2110c0e5975aac3f072c22195fca4d73b6476a8ed724d56856ae89a1530a9552634c9548a38b120423f91c512e257b44b6511d92d644747259774a23b25ac8948f7b223a3a14b0f5ae5854e5e22d71c967007e03dc94e5339a6726462780cfcd11d65d8ac83c97312de215c4ba892911de61fcc838f00a10721e48415ae1b0ba5772c29c96f2062614c7bb5645a99a41228e2c4810fde1fc448b9ad6b52f3f7c155912f352e25d273dc0731cf664b2956d3a312e64124b2192ad238a5912d07da0f1ef56b764b3960535b96b7eaf686310c6641a2d6ed02d272d6b6e3ec92369ce739cc73d54dba79e536ad6cceab1ef56b5e4b694232645612e156984ab5ab1dbc9695aa1b54225e2d4cc7d9353225e2bc1d5d70dea1bdcbc18968a19f25bc39f896f11ce433a8d2c96f0ede4692d69c97908a64f2c97a5ad192ce01c41c5810325456b364b383912c1960a6b8e9828a23325b41359118a5635034bb98a2d356e25d2b21c9732c864ac273dc9731cf6590cd665acf97e256a460694c0abff1de4aff5acd9cf639cc95852cdabae61a411f92cca8233de4a8d9410b5970d2c04080f525e16b2638c8553358f13acb535ac589024942d61c45f068565a67b89900a7174e2c4ba598792d2259c4b780432c1a50ca99cd00726ba2ee4ca88bf32672661ccb45ac1876a0ecca265abf92ee0adc1d997c8b57b117c9df97a12b7d6aee15b91b2b33f508cccf5ab992f21f649275ab791d22352d5acfa1011645a2d59c969034e00f4cc15a8790da0e04d0d515792d6455c8949a86b2bb0ec4cae517b92e61f6c8bd554f870e553ad58c97920d2493ab1fc3b12c7d6abe03692a4ac1358249188968b55b1a4c92c5aabb0d21a24c9653c585ee4f129a3d8690d123ee2c4bc47508fa260aabac96d04d206f4aba533f92ce01d41379782a67b3f74426877f2c715afe42c96beb2d3401c9ae8bb932a24d4c87e996917d24cf499f9897268d6aa6c3481cb28516a9ead6923eb3af475cceb8db6b54b5d24cc259b78ad266dad51c96f11de5c0ad50c45520b56a6e4bc89293535670e3b799c2b53f25ac09b91e2b53b1c54a285a9ba756493ad4cc7dd0fb2699a9a2c7cf268947b614591ecb4af1bf4d2b5a9791de25bacdbc711336d6a562b4987ca94f25e4927925330d2529ad49c7110d265d92d48d0a9249d4c5ea1e9316b51f259c13799e2b51b43949ba5a8b8a2e4102c71d86931c55f7e23697deb51358d41075a8780f65112d42d3c903416a0e79f9a0b28d16a063e79a709e0f3c1c4b751e78e12479ab3ecb410ba62cfa780c96f0e7e24a4b818f01099a4eacb3e5463a8c625baa2dc96f10d6516c4b75775a2525dd47bd5a3192f224a4d1857658dfa5d9283ec97511de179c44c907cb4ff0a444b5571592f21a4cb8a56a5b0ba5a92d3ec16b090a0fdac56ceb1315969ee4ba9a7991d2223c8975a778206645e0848f7aa6f70f541e98982b15b3a94949571792f21a24b8b51b7997646dc66b98b126de3484c56937b322d5bceb798978b4eb0e14a664e919d220812d39c88130ba3e9ab6fc56f2dbd69c643e856924655286a50896eb1e70ec4c795a6392d60a44d315a6f839e5012b66d6cd1b5d69b60e89324b4d701bc9505a69ae3a213a922d86903964912bbac06f2ee9699e0e1845720b56996aeb86fd253d698e4b58455026e470abefc3fd2fbd69869a7923132a13f063888fc0b4bf12040549a5eac671a4c9d59632b4bf05ac1459734b4bb15a4c405a5ba59a287492b5a598dee695e2af92ccb0db047c7bd57d38da25f4cc36594bb2963ddad2ac6c72339694ea0688d2b4a3171406f59578aa2655a776cfb7112645843888eecb49f010c1c1929cb4971c44a814e679cce0982d10c2df344147663b891d8a69353dc89755d1aba24d24d255a4da40632cad25d21530a964fec9f8968b49312043ec8978ae075c0c9315a4792d209bcb145a45907e490ad21d98d329d6906a5e958b328968fe16998e4b47b25bc39f886b12de239c46c926309964582c86d40d3219643ec8792ecb2475304c9194c332a168ee4b6848304ce650ad1cd4251f3567ee3a7989eb2473084c9199fab4571c3c3149a2ab45b44c440482f7345968dea589760b46b25b413394b12e7968ce27596a6b3f73084a60958b33f568c69d59732b45f172c9655a2d869a4c2286dc52521b54c2e595930aa00b401480b5a2b8dee626ac7bc56931ed68a622b90270875689e7fa99f2b4430b74d105a2590b6635ad11c37b2a6d51ae4b5870f0cfa51aad10c96d1fea65c2b41c1c32d05687e2758f18b43b13aca0a57ab89d25eaad0dcf231e0243fac5acee3316948d616e9235275d441e2b49106b3e702a4cf95a1985f6517ad0bc96d0506611ad0ad1bb2371620e4b887151102620ad09c96d02be5dbad08d73119a9683e01e92faa6430774990546b92d617dc362946ab41b) (q (ReplayFast.packedGroup 6 0x1f64d4d5b678f1a1dbcdb2c96f0802010c7565b6392de215cb8150b3ab3642cac33c4e530cd5c9e96495091f864a7ac0cd8192e4d49fe7d0852f24fd43863c190e0b6c325b4b4d8fb8b6bf02ac94d5b5d92e60bdcd86527ba4f6470adadc96d04d252c482f5b59924a411adabc2f72a3d624603a82073122110c92959bb810666eaabac96d2aea273cae15b5592f2223c8d4591b9286646a9d3c781274d67d64bc99f522d5646e3e9888f32356d4e4b4941324cd6b564409ad4b6a325e41d8847f291d6d3e76f8edb20c65ea44ba57fdaffa41a27d9c4791f656c664b79b1925814cde99b896eb69b41a44bc4fb3873e3ecada5c15729fd6d260de9176b18b401cc625b47837a09a4ab15573aae661ac4b45ac78d26637abeed7dd12e150b64b4803b2c093ba67748ee733f152f684494bd12d55f5e1d88976a8873de427294429f633ec45e1938120122e7c5ce89d117894ce64b48f9f02ed6a1e1c19a86a0270c7c8094eed91223bb28b2c1c122c9455e7209156a8233944a084f018ee23c02ca5cfd3329566260a99988b3971f54ce559699f6e65a2afdd5fb12dd5646ac889669fef3fdc99c599fb33e25b2783cf0712d1624ec498978b3db27cccf659c58fca6712c7dc48331f560560e09814b6531bf4d945b0db61a25cab1fd63f12ed616647f9858b5073cdcd415a9d8aa26a72d2bda5712d9670e3e799c2b4cf699c4bc58f3b1e625e2d27da4f12cd6966d2c896cb21b0ec4c8657ab8c4e5eaacf1d9e312cd679ecf38978b3ef67dc4bc59ffb3fe25e285cd0b912f16766cec8978b45719f4d1559db8e22676abc9c4012f2561fec3f8972a1bb25e486e92eca11725e492e8a4f249d4b8e971896ab61f6c3c4b65041924225e2990c30926416b2e0389acaaa931fc4aa45a0b92d6682c97356bdad7a25b2be9c6d32fa5696ed2d896ca9330704a4c57798faa5de29d9c7d527654c5671d9314b4c36984a6556a9ad5225c2b92c0732c856b667248e452c1158467278e4b2c11665e22f8338a277184c8cd5b1780864eeac1bd1dd0e22470a90bc973055a0d1cba35ab59f4256facc9d229253d464e8b6892b1d0258729ebc973068e5d1c752833eb6830dd43c69b4105ba0b7c169897112de4f5ca599193332613ac4408569356a4b4c4b9921733261c542b49b4112e2220427598372326664cda082dd27ae0dccd8b878d12e22204169896f0ad24b4c4b9836d06ea5f9cc1e90691f0644f49d75b17b62e259ac1bcf19288245a48c9878d05a625bc969897305be0b749eb94b306c60d6c1b6837527224ebc134897111023e0cc1b856925a625cc2759ab5272644eca1c89690d1225c4440856925a625cc2759ab5286a4e4cccb87e512ee4c24b089048b32f665cb96897708be4cd409a961135b1665eccb907f1f16566c40d92e8a27701d4a66913b1ef641247549ac312ed485e4b398371f06485c9d75837afce6d12974d04930996c5e9df9aa6b3271e34ccc9993368225c4275897708be0dd41b982df05ba4f5ca59948d05a625bc1b1836d2b366c5c1f283eb02e205d40af95ad25d260dc4b497251f561d347e193bf12ce218426a9041211616f4d9794e32fad6c5eacd888109d652ccd8b907723ba50b4d635993a3266d04169896f12e21e342a985630ace259cd098f0112d1464eda082df05ba4f5ca59837306da40fc4bb58158112485a9ebdb4112e225b4169896f05be0dcc1b682dd07da4f5cc558974b6831e34da0896d12e223fc314994f12e96d06da0896f12e223fc16782d506c60dcc1b683750f1a5384c0a9b4112de464c4478974b02b25e4b0584573332566c890897109d61894317862928ae259c2a98971362e41dcc0a91dd257a664a8c9d4e112e20b3c16a837306ea1e349ff91e9322618943179457362e41dcc0a896723ba154c95e5b418f1a0db41b99b4112da464cda18974b68b41a4c1e5b43911e6baa8c9d60b1f3a25d2a16d41f10360cdada0c37306da6d04a1686290f1a464c4ba5b418f1a3e744ba5b3fab0e25aad9ec78312e16cee4479710a50b4a144b45b39af9625d2d7dc6fd35f56cde8b692dcb6476c8c4b9593b8b7a4102d56daad12f160ae493982a9f9317ac7e45b33b66625cac62d8c532756a46d488978a0273f7c18e9013225d3c5e2de8f170b6d6cd63c18970b0470a9cc114f0b9e623c2ad99c44303866cc64b9807525ba4abcafe8eaf2ee96cbeaeb86fd2495429e7d090a6a92b17cc2f29494b19336d46f498c8b65b25dc94889c72519684e4b6848534255d161ff9744b65725d44479af2b653575cabc528b8456068c94552778b0216ca95cc9710e9a41fc95c87c724ed459e272856522cd6c9e344892b24b957ee4b982ad2bf63ace7599746b5bb259c4b4804335b96c960b584852ea653fad91c2ab25b96c86349896d090a057cc6a5655acaa25b2d8fc18102fe4a7a7cbc4711f2d5e269d78f7707665e22d8ec0f526756c6e75b8ea925195e261549788b633281492f560f92e6111c1ab960eb62f0a14a599076b14f1e1cc535b1588025962c7bc7cf31ed655ecab896cb62715a4d88c8811f4d6c3e9208a3124856c36039834b255d561eac38978b61761a43498689228e25aad84c8e911ce25a4d83c04312dd6c16035965eb60715b42af9560b60316bc07e85bab5ff25a4200993eab235134ac88f76b5fb) (ReplayFast.packedGroup 6 0x25dc38a824f2ea618a4a5494051f56619c4b850d5a7fe25c2c33c8ff2dfd44464b389770d2644fc7d090a512e1502e494940ab76f6edc4b3943112ed6edede38975376e60cc4b85bb78ad651acddb91110f0625c2888c7152222210c4238f4b2846619c854986f0e2a1614a208970b76f15acb68897304920914ddb896b011625dc89f96db2be625c486a896eb76f25c42b5970712d21c3c34996d112e651ac127824121aa25bc20089770f0657cc88888432db63d2c7c194232ed21bb4ddb962b24716f8638486ecaf475e8c9575bd7aeb20becc3c5a89a8266a4a974c2f725d159e64b481a70082458adecc78b35614bbe4b780af227240c4ce4c2ab288d5ffe2219bd537a24ab2942c97933b24a14229897325da216cbff8848a8bf1454aa44f35a5f260ac92e4fbd8d36510adbfc39112e64e8c3ec8848b67b1a4c92e5159a2da3a0496e52ab873a4aaab68c7d92da15d5e7d3885b0f163e6c424591b92d6115cbe6577991ce5b9ac1bc5b30b6e3e84c1b59c790aa2122b40c4532d0151ae4b8878329e9437e86f8978ac6b418cb1a8a5324e14a164bc845321b96866d0c8978b297030c062994b2de1589e4b982f706fa485aca5c2ab32956f768158978b43b145c7285bc792ee6f1ca188966b3bb3a3c7499282b78f6f1ccee896b343a25dc09b8249048a21f44b8845f23863e848525bc7b3ba25ac4bb9bc704a609242b580c137ba25c2c3dd87b2c4e4994a7b9284b43b68744bb5b89a9ee100446d5a1d8c5215acd0e99dd12d66f1c12982490ad60304dee8970b43b1c5443e946112e21e0c47f9a1ca25744ac4b559ddb78e094c124856b33ba6e244b9946b338e02a405e89672ef225d44b9991b1f0640a44bb59c78492094c4ba9bc7338e6e24bab8967286225dababc9730f9e5d5c8ac546bb712671cde3897504a6092405b80c128d6259c8ac975792e66804bab546b92ee6e244b98253378e09243e999d8b7136e24c088970b71325c4dc489672d76094cde387e5049225e44bb845321b96e26a188976a2b34564dc4589b8c3a626aceed9dd12e61a3c348971d28d602dcd9e546b8f9e15ac43e8842b3bb6f1c12982490d2625e422196b0aef3216cbbc971d3789671e4bb824904a625d4de399c733ba25ac297871128d6259c2b59b7f0492094cde399c728d6259c4b5852f0e225c7c7de8f350d266762dbfc97336fe3cd4349869112f267dca2f971d2d853ef6a3589670492094cde399c72e3e25ac4a199d8b3bb67744b5546bb38e25acde38253049215ac12080b7015221f4dc48fc112d625d4cee896b0e2221f44ba84e528d617dcb3d969f1f7a672476e869136fe4bbc49e894537b26a0cb3c9a0b12e645b47a18fc30da21fec4709a88b38f25dcce3943112cd519e08592a2b38f25c4de38253049215ac4bb99c737ba6f1c4ba8253049e15ac060888509d61c5485294670a566f5cc558974b7af25bcdeb878d05a6223c9ff5bd78c526f7c44791eb0d366f5adefc6290e2a3bac77388ff2fc653fca7b840135f5671e1248253378e25c42b59bdd12f21154de382530492091406280c133d2604409a8885338e470adeec7832d763f6c3f4903cb7b725e422a90dcb7b35b1cc6f59e9b3d225e2debc5e50be651c2d7ddafb12d16f567278e4b12d2047c9e49926b3571474cd55bd3b24e069c4b44e7392e6453c0398e7325e16f46a7b88e927d16f3ea7b9b0925316f364b9807508866c8ade5d30736856f1e4b89bc712ee50342b59bc92ea61e0cba55bc98f064ffade3c97704a625e41dd89f707725bc489c89672e3e67fc4b95bc5908e29344225bc3acf65aeade0c4ed0b656efe1569870b6eb6dd44bc5845a0d26112bd1cef32f456ef630e9764b77725ccddcd0492c856edea11935eb10725c42759882a8b31fb4a2c5bb5820a01c4951562d92d61a4cb1650938ede424acd5c5bd104a66aa977cef312864bbad9ec56b0f9e6cf2dd9c4cb2e356cf64b3885b10fa6cf44275bb18f066c4add7c78b1f7d3be63e282f112dd5f8ebf18ef8b75b3e840459bab8e2a15a4d195ba9b0ba21e496b5ba79ef64f2401e965ab74b3c642d98f051ef9526e4b4826f2292526cb2d54dba9b64a1aa5ad4b512ed6e8e1ae93a325fd6e7edcf896cb7431e3416995dcb73f18a49915b9d92d210040d192fa9ec74b5c7b192baa67b0d749d1933cb73725b4c348629264556fe22f95bea36f25cc68290ef236d6e66240896d0ad250a2dcbd51b1ca2211aba2c3952e896e56055856b10856e4e4428fc0ad9f1c3cb675b17b62e25a2d01c96d0902680a86fc45321bd53c60b182d929e16e462b488811e313c9e2758f26b71f0e04a6c5b8d85066a7adc5d4b12ea96a8e2669aa2a90b4e047d8900926ba2ec4a428b9cb71314bc43e87110ad216d2aabc1cb2aad5b2634996c89e3f1fbc3f8906923be3c7ac8ac7890f166452841d08312e152b67bc874f29596e1e8b093e2b6eb223cdba5b85856a6e0e1a3833a9fc7580c7f15b8191021dbcc1e5b7f9de6250c86e5b7391fe6dcab88c0752c3d674e2b8856f2756674c3f79710b6fb114c17d9524b6f70bec9275b7992f21f4cd4d5b7785be41c2dbac92b21156dce8b098c6b6e33f344bc56d585be5b52d3ec2d334f96dbe0ca94e8b6db10048189b4aa443488451d92beb6d710342098982ac8b59149575b6992f2)))) (q (q (ReplayFast.packedGroup 6 0x5f9a837da61200e2c542cb999920de6c847fe8b2b0af2164cca594fb220267f48a29b8112e145164b4896d015625bcc4c9c0d37360e0c7ef914500ea55a4e018972a28b575c8a29147205953eed308ffd16561214a7d91ff12d1652ebac87f10fb21fbc41e89730702652c242896d1f7a6b5ad90db210fca644c4b85b21b64222044b85b21b4c2401c58a85790b2e213c3c18970afa303d4be8506fb4c2401c58a85930b1a25acaa4906f1f9a1e2cad8506fa0de69848038b150b1a25ac2bc85971ffa2cac80495d73642703c5dc995117862f147a09bf50f0625c2dfac84f110616ac43b85ad37ea19eca61916f1ede428c4c292010c96191c469520192d64804aad909730d23dac36a925333c23ca2e07c96b0af2161c2cb8bb10e32703c43e852f109e16ecb9f9054b81f644c4b850558cb64152d90c7e5322625c2a94c62d0f1654a2837c97134c23ff45959007162a165c2bc999912d61634aa480ab0e3241bc4b49b21381e164c804942707427044bac87d90fde20f44b9999f2a3e0b4c16f82dd295665445dc8bb1296267cae08c8810f06213ae07c4852f3941be83794fab81b25bc021840107060b4c75654278e32509acccc97134c2401c58a85970f06425295fd65301bd4db60af90f2a95725bc4b884eb29564db482190811e9a4afaa13c4eb1102509aad0d5a133316fa6df4896cb7c725c43c19be2a9f769848038b151ffa2cac80486fd12da02a4a7d9c0b976248c4b155c09b59e40528c2d5a92982302c91f8bfcaff75fec8c25c07890a692491b4f3d9e7a3cdc331527992d606f41189278b303099ccc051e7a2d627e482d5a0b92d6682c38991e6b2f309fccbc5c058816103c4c15c03925225d2e00c8812b816ffe430910aa8e31a3ca385725a0925c947bd58c5b18a4d2adfec6332cc56feea068ef308424102dfcc7ef30dd40a67218e3d12f20ee48145bf78f1a53dc1f0916eadcf1894b735739ae7225d2dfaceeb1dce62f2c04c26d08de101cc045a6f877669ba9b7d36f198e3352b7ec4532df96f96df281cb30d26fa2953d729254d5c3e430855f221a442cb875bf3a00e4d4adf8d9e312dd6fbe4b884eb0e3222043c1942728296fb644285bab7d761a44ee92ceb22364444b754e5a5ea25cac88d04332225392df4c62926455f86bf09918b7cf079c0f69238b7cb072c4b65be392e2666447f8f4f2d593a967528eaf068158ae5dc9950b7073a94dc154a9a81a23541d88976ac6325cc7d69630b517259c42d855935155f3ebe7896aa22325e418196e8a30f1e2c98f54959dae3b6c76f869b292953464b7896700860e44d669226a58f0b44963502b88fe40aa89fc36b06d243eac18c07504166784c18594bb682506aa1bc70f286d59de4b782d92ced5c9e4b990ff10ba5c9a952c06b25495aae22f8976b0f33bccbac842330f15116a2296aaa0cb260c832937b12ed591e7e19646aef7057c06098d523fe25aa7a9d72d0822183c330550784f60a1c4c15bdfa1b22c5ac6dc391281551ae2429242b77b1dbc88358a9837619cc4b450d5856e3ed28dbd7a11eed3fde33086b10cc565fe4b987cf21fd5ffe47f878311ad430e4b7877912d225bc47590c2a56323fcb3591612275473e42d91cea89323fccbe57539b5e36c4a6796cd2ea55fa66058c20a5eb25e422982fb25e95ca645a88b913096ede4bb897912da110cddb8e3f1c766b4acb7d161356d5bbe2c185bab76f25b44bb9bb71a7a5bbc58a900726ba25e422181cb32de15546ce948526c237ac61597291a2e114c17d90eb33fe5fa44ba8d89281a0ee41268dc12db62cacabf8fa335d22fdc9b4912112de32cc9b989710f062204a2484eb212a3e9c8b792b12746215443297ff173e65fcd86921717622fccb0492051fee4054b9891b71b5e36c4a679753917a22ec8ad870d0e3a2612890c77935d55ca64b68977376e65bc4bc855512ee5ca41d8912112e15ca64bc82fb12f2110c4b6897708a64bd2ddbc979039626e4cfb512191fe1e0cb609af522424a163f18ff0addf25e4221896d12ee02cc0579ad2b2df25dc4b3896d016602bc4bc844335a725e417d9ad2a40725c4663920332dd3c1e4bc81d737b5430e4b3896f10c213548618f072ddd3d2679a888112e152de49494b69e6b3cd4a1889769e6b259c79a8253049215ac7a4928512ed3d26a068f49379225c27a4cf3512f23d241d889769e9325dc12482531e6a15aca18928512cd58d6b1a89749e6b25c44ba888f0c523cd47a49bb7016e259c060856b0e2a092412290a509d623fcc638fa10b665ca44b782d32ea63bcc86a98a9377a25a4bc9897728d66c944a098db0cb95d4e7cc897728d73cd4ddb8975111e23fc31498c712de0b4c05b8967018215ac38a84eb0b66170c78c9729214a3e847a4946b04a6093c12482452ea66f7ca838f4d1ea63d3cbbd8929124a25ccad3994b11be3e0c89f878729a15dee79a8975111e499446396a89e6b3d24ddb80c10e2a02dc4b3946b12ea0924122856b0c52223c4b893ff214a13ac47f98c7233e1e1c7d085b32e523c644b788e12152639c2c2857b21aa3e6479a982b2ef63c3c7bc8f831e725bc4a838977230e0ee4ca550d58b863bcc90e91c312ee25ac7d5813730cd4a0645192809e9351ac4ba88971e924354ddb80c1048a092405b8f852de244444b39a9d12d2) (ReplayFast.packedGroup 6 0x3ff44408fb1200e2c5cb35855316562ec48048b9d02a65214ae1897912d662042c7954936724702d4eda9d0c1e22047b5869d35c1465ec6f89711f624e049ae9007162e2ec48048ffd16562e74c668979232e0a2c054826b263e3ec45d8938126ba3ff45959009173a63344bc828b200e2c5cc349a9d29d6184c4ba9af723e54c7ebb890610c1e15447b59a9d263e639c34e9b20a8bf401ca2f8b16b1bf25c49b098df12e27134c818be92aba4dcce208c2ab20725ac9b3937326d630ace258bf7320625e4a0b861d289225d2c6fcbf526d24dcc9b58c2b18526b3cc6f9c4b27b625e49f99a60a63f1e1c98f53dbb4c24f6c9f99c4aa7b769849ed9a610dfa712cb688bfd1816308460a861d0aa21c44bb2868f0d221a947b8931f2d96619c7c28269302647b4bf795baa7b7187424186fd1656154444093db1ffa4fc44b58bfd2b3a429460586a7182a3082c09c03902d20b54c095a61962e401c9ae9a6135d2702c5ce80b70706010c13599e302a62c5c803935d389646eca1f95b512f24ef44ba51bb97fa302c6108c13237646fcba481f103ca66147d18b2b33e648bc23a847d310e5df42028192b6cf23d446f58df985230ace2598df389630a46159b67282e2ff46058c21182a562c7fe935d34c2648c5ce870f375615a4dd888810d4e25cc79a94512ac16d9e615861d289225d2c6fc97931be25e4349826936ce25e43498b2b0e2215a444080a936fe6a4c58b900734c22e74e21804312e64a6cd8984eb0fb26c043c28529353625d2db3cffd26ba6984d749c0b173a1c3c307970902d6010c2008569162e3e8c44096c52a463cd4dbf9c172ac225ccd899a730f0a6d9c2fc9b4f216d637ec6f900735262c5ac6fc61d0d2669845ce9bc92ffe226c44e86392c72637a85bd3c903256a4e44085693526185c30d91c120d255242c790b6ab175d24ac58783185630a41348b2b376215a44409881015225ccb5b93a300ea110ce239142a82f505ce2754ab9ffa4d72cd9c61d289225d2b68c979037a5b4424193f11ffa401c5958b173366702c38a9009173a52acc4d590391fe1e0cc818974b8831bd4e2052a7a00e676c58b500392e60e4415692b2a82f05ac1348481282e220479a5c4fb816713c801935cb8a72fdce2959b392f202a40de8269090666cc95381690f0625d48108977281a67a2e29cbf324094ef644793bcaabb71345f48971388a70e4d4a955d0c261e0c47f9bf4a63f139c98f5c519f9a467aaaec1bd04d255d45958ffd26ba6984e058b9d2aba02cc0579abeb89f697cc1d9c0b173a4022b68c979090206f413495b527e2702c7fe900916565b445ce53f1a6ba6984e0593f117397136614937326ce4e6c5f45c4b92d62ffc84497e8a54f0594a0b586b8cfa2cac7fe8569352a68acc6f862912d22c5cab086a10dde1a7c37c986b261625cce1a9353325e2ec4dea99bd12ea6614240998d329e17dc47e8653254d48564b58bfd242a5fa2e24c0f500e2037ae23c2ad25b9648ed2f8bb138162ee44b4992330762ff4605536797fe25ac9b0908926cd71169b08bf726d1710eab08b9ca9832fdc60594c0b88319f42b498deb87f40b406f5c3d98564dcc0549c39050a4c3ae1dc96d0e22655a817d02f2d6170e65fe896b26c24d9c9b4921517d22fd2c56c45f12ed3a9e75398ad252942464b68267212170de13599e2b28f1134ca35c359682175459f513d860a44f296fd2df12d161964b391e530ca4b52b2ac70f2ca970ce03a8443385d70c6740919336463ddae17c1cf2c395a5eab08968a0df047c7bd902d20dd581e4b983912c0e4b747ef9696b85b01d4b0e5c2b925225d2e14c97305ee485ae13c8cd322970967ef873f31315d36a0697052e99708e2b49ad49ff725a415684011ff5633ec678978b8431b7cb245be18cfa1bbcdf052d192ce13549685b5fb6be259ae0fcbc3178a6b6433c9904b37708b41a599baaa2361a40de951112d546de79d9a1ab57f25dcd5f91b6ad6b5ad4e0ed75912f15ba64bc830d2dd1706e2219341a3ce47141d8843ab54f1204d5358b3b166331c9a050eda1da25cae0cc97321da64e2d91d81d36455fce31197f2b82f158c2949a32b82b3b7476a8edb12da18a4b1c96ceb82725a41339162b38f21ccce354ab92f260ec36e88ff0f06653c4ba4f97889209c41bf8f96b33f0b4c23f83f6b8231e3c3ca92b6ab1f259c03a839104d2563a82ac3b10902556a794c26f228d3dae34d87152ec9556e0e59680aeab1214baa514180ea4502900c94321424962b72c96d0c4a1a6c8fd57d5afaa288cb725b5392d23b6476a88ef099a6d4a7b7c6d1046225aab40c2fb2d015c5e4bc87d32e2d6fd6ca78974a9e753cc1be98809e8307dca2256d192f2070c142815f04c2548479a50ed87226f32a7cc96d02a653e28cbcb9f0dfa25b45ce815309d618e431b95d70b1a165c2c38579110259ac8cb960312d643b4bff80cd110225b4d09957921b255ecb68906912e63e0c977519792da054cae1896b05165524c4094eb233e226c8cb5c0f92e265a4cfdcf7133f55c6eb8d896eb5af01d4e01c0f720df00f406f5999b33241bce018fbdb6a225dae01c8ff0db61e0c8a2d94f12e9555eaab896ca32f3f3444e9196a9f752c49925bed89d66fb2ca5c88f12e96c8644d91eaa0c3054c830506fa0de223c4ba57e78ef6)) (q (ReplayFast.packedGroup 6 0x552c8939a6512de4e8c1c09648b4d7259c07a9a6aa427484c68b8d1eb1eb25b42b498f4abbf01d4aef527da3ba1c3c93e55c3a0920bdc1a152a192ce4794950986524525c0acd9c63111a9521690a8be9359d573665d95ccb27325e4c9c99f6a32f154cb3851099f86163cc3254e5a2da24dc49594e4a1cf1be437790e6b213183cc845b5f92ce5f0c8169b5ea9ff05aca7f52d192de4b4488452a790c255aa8e9ccbd23a54f161be93c4b7731f743ec92eca52725dc94989f725196b16099932f85fa4cba8cec44b087a4d0298dc1c126353a4674b8e90b86f70dc4b35957a696434cb629944a7d74fac4bc524b92da417c4e7924aa2e31cd49d458eb92d663ac8b85ae79f3e6b9c4b45be789d66f9cafc58c190d663029f4c96902ae10049f44fc59b5e22ec6d8599f8802667a9f7d3ef1f89702e8039c0b173d4cfe91899f121a564b6116992c9da72ec476958b1b16261d66638cd0a1fb6adc4ba586b82be099c1305aaf81120bf4d575ba18fb25ad486f5c0790ba0e0c97f568d8c466002bd7c96707024492abed1dd050a4902912c96b011648944ea957ca66f136499b5007a00e6544c5797af37e56aae75b8ea92525466e9768975281a466adc7c075371d48fe82492aeb7eb66a4c1399192112642aaced2af299a565ac91d00929564d745ce8b2b162a09bc8305c4b82a6685a7a4daff1d1a58a2c7ec97908a60bec875918531fa6aa2d31c96b27aa698ad51daa312dd4d4e17d9184a6170bec2299939383553064bc845321d56a7680c91849e0f25e42408f06a30b11540e19c1aafe76fcc86956fda1a221e4b7e52c18e7e215c960545f90f21f9c421590b97fa434a863c96d0ad2431a766c977026e41d2767c6292485545e3c19516b10715a4c414ffd9ffa6544c5797af33e13b4ea558bb9315e702c5cf99f0b8134d8ce045999a69a3f8c9b4921533314dbe9a68fe326d256a4ccc4fa3a9563e8ac58cced3161475667691d4ae635cc49b75443ae62335ab97d72f26dd5736b978cd6b233307cc8c4fb19f622fd29b0cfb126c14e069c08bf49fc74e045fb534da7024d82ab9d57326994d2eab9934aa69f55cc5f95007a00e4d3a9aed00726b93ff67fe934eb7df154cdf75725ae4a25cadd3c153374d674ece98978a40348044bc5981b30225b2b73c89d2dcd3bee77d8ee11e0a3f8cae654adb0ba52b2b67d6cf12d95dfebbf9442a2af39148ab5a2193d26882ce5c76f339559563149654a84f154ca13551183965442b71c96b01165b8abaad75512d94186830896caef71214bbd502ba05625e2de7c8e7379d6c9ed938978a2b324a48ac5b1db63a259ab25c9332c955d1613a9744b60b0bf4d824ed19da23b4c7678ecd32156ceed9d8978a27b02ec89e4f659eca25e2a65c0bd05b205cc8385c5389da477407885b2a3cf479c4bc5809871e6022a4ac89929296dde05f9b76b5076a0c4b557ab8ee65eaadf3cf192fc540be4408f34a28b1714b76556b8ede55aad1fc47f347d6e068349b80b87325c447f96acb8134da4e04536d84d64db2cccd0151f9d7026e048fceb88b184c47593678ef223528c8c8ff2321637e4b898df173e40249c0936731be2e7c804938112e271149b9936b185630a4ccc98df388a4dcc614936b12e270e48a2902f12d230a40af9a4703fe10040219be7387230ac33e826b0e1e714ca658ffd200e2cac58b80a90aa20984a2f80e92fe66174bf580deb8a725a4614815f348e07fc021826b387230ac5cf900927022fdce299215230a6a74a608b1726164d4c5d88f492aa540be4bc89690802010c0af9be733a240ba8a2c971388a4dcc615878311fe18a48a2599997d22fd4d6794cb1ffa401c5958b1733321544e25992312f21a4cace5c4b8c5259729b3c96b26ce4dcc9b59c4b2b5230a46158b9f20124e045fb94cb200e2c5cdfa8b9f20124e045fb94cb1ffa1c548038b1733322cac4b4826b0086057c2009163348e6744c1d923f2c0a07d40ff897935565a32dfac8ff0c5256f461586870d0a3dc4dfa5c4b97d22fd4e25568d88023ff48038b170aa22cac054826b00865a34e0386ed12e6189c311839120d25f44dd09226acbb51244ba54c189d630ac387867d18521544bf9888128965faca208f3534a170e66158975387a30ac6149c3912ea2e7c8049381090225e4a608c2b1852092c123965d30d625a4135825112ea70e424089790116691c0fa867d2d56089c49581ff00861004b028fa933a2458c5cf900927026a74ce9819929962ec4e29935321fa2f14d6c867b0cee61d449d89410d524cfc3ec9956a67f25ccbc1933f35964674ca25875985212044bc9875358a25ccbac9bb8a9832ff4a6094cb33a64a9ca2f86270c4622048e05c3d8c525122cabd0391fb961ae4ba8b9f20124e045958ffd29962fdce29921537561adcc359b54b87325d433e8483090a25e4495888f249e20f49ff5c45b1be2e7c804938126c225a44b89c4538724da4a658bf51ffa2fa45959957353a70f47fe862f165602a40de826f353a418447f9007162e154cdf75957973e40249c09c452996401c58b871926c24da45fa995717d16a768038b170cfa56f2c6fd8df27024d748038b17353a637c4b8919729096a764b686fd0c1e1c542a89240a90b4e049ae9007162e3ff45958fb117625214d4e897934be66caa42d38126ba) (q (ReplayFast.packedGroup 6 0x4dcbe481d7066a470ac39d08112ea6bdcd90816b12d215a44bb841129ca61cc34498e7111e10044b883f70f060b4416c97f9296668ac4b3826b2fd66bfc02194312cf24a7cb0694e9026606547339b6ca96725dc4b58283026e52ccdd691c2b1cf61cc4b88975315625bac39daf712ee1044d908969210205ac4bc845330e610044b883f705a20b64c7398ceb0e725bc4bc897130e642044bb897935ee6f9486f5873b0e65aca840db2135ee12044bc94393642420412582472ace25dcd4f9bad12e1559ed90956712de090cd7b96790ad24204c56824b048e1c444bb97c9026e25c415a888109d6507c8948226a10325ac4ba908135ee6c8424099d2a1036bdcd90848112ea25ac840896b35ee6c842408975358a3bccdaa5081af6225cad62c96b0e226bdcab3896f12d21004d908569048625dc208825302d66b14840956712de6bdcd90816b33b60664d7f59db92d66bdcd90848112f212144b399db35be25c2840ceab12e242047a4804307226e9cd66807101be1714a205081890a25c4240897912ce6b7cced5ac5aace25bcd7b9b21090225e44bb89690802090c208848504a605ac4b8961b358a6b74d6f99daac370144a785567b5ee6c842408979090a25d4ab397c92b36586c4b8876f12ee092c123856909d6424ce0090810f266eb4a11977f30026a7aab3daf712ea6c84240896b2ace674e37a89790d12674ca1b5567b6426bdc240897512d6559c7799b54aacf6bdcd908485090225e44b8876f2bba1fbc344897512d215a4ab388812e6e7004b878fc5212642ac4b5871112ee1044129824330064cec7c58e8b09d6566cdc89224a6776c84d7b89750486094c240897912ee10444b58969090a1a242b4956712e21dbc44090ab21265c3c7e29c012e6e57743f7980326766c84d7b89750486094c240897912ee10444b58969090a1a242b4956712e21dbc44090ab21265c3c7e29c012e6e57743f798030e223eac86d9317078a4c147c397811dae139cb539aef2a5e50d4824531792ee04cc4b5871135ee6c84242888104a6092c2408975222e4c5cd93533b9d564cec76b84e727266bba99dd68d23814e4ea1a9392af0324acbc091c0a60b4c1499d53179efe139c98b8f76b64f25ac4409b26b00725dcc019b1d2a4a3decb46977f1d161e4c8595393a7263deab87c96b35ee6c84242848112f21a244b386f712e21dbcb8750c392ce157c30e90c2a217211488587ef28455c3e387970e9f670a4c7d95781a7565e02dcec9690086055cce893e937396996a1191fa9f8b4e8c1c09092b73b6e74b9256cdad9a3f147e89a64b58b5494d628eaaa44b410c84059c99f426eaac39c30d0fba61ca8d2c96f10ae46928bdc96f12ea45ec4b9873f126e215c4739161340a46da990d321072240c4ce48f76b4ff69fc91256699ef2504cb3451379eee44dc08c932cb64318a4c7a587590ee214c423539f9a2e4e7cc3a8d20a3ab345c9bc93751a4243bc68198b0b0eb61d48ea58e7861a0becdd88972a3e718a447f994eb5ef25c44ba862928914c7e663897134226cead70c7833315660e31499b8b6f75ad4dbd4ea39d46660a7b5ccbd19a23d6a8e8da4d23a16d9e17b83a12b55536e4b989690086536a7b0c96707060aac80d5817982a3dbc6094e4f9c9e39349f753339c8a391c9f75b3bb3de6934c58556792f225cc8bd87d92ace6da2d93c97912561a24d938941127615a43889b3b111e6b7cc40878320d23f54df09333302e3d847a195a736cd6ce64bc868936e94b06960896eb83325cc0e79019383161464b98d0521de6142aa4c1e7371d592622982fb2199592e42f964ab4cb36bc6d896cd2aee22eca7650db8d8e436aa44cfe91bd65222ddadbb512cd5afe37c88e52d7d667e208999ea22b13ac4b8599f8762667acbfc85732fd4fd62b793f4a62b15bca2f50dda81a223c86e599f82ae667ad42d9b5350939fe73f93149f1f08cc7c759a9b352552ac59d8b31a194f060eb9bc727816d7e24292ce9ee7120c9205409b78e0982b0ac9690ca25852cf4c979076211fccf452a78abe4a9a9f0c2cf27c1671649599c4b16332ecc585be7b25666a2c58d443316140e686883a12d114f1e169837d278d68164ba89370fb63e6c8b09a04a5d725e422983b125d53d4681883f6b64f25e4d9392511eeb1fc49d550bd838642f2bcbc4432e4956469d183811099498637c9260a5b718a4db95bbd90c241a4dde51718eda45c2d8adb1512dd4a9e3f292a6a24f503431783ef11a53d9e38a95f89e433d5c7908f7ca0831f64491597592d62ffc8449974aa974224c13532388a2112c4c14e55b5ce39540b9906c9cab05cc4b6816312d205bc72a8e531c7a38ec7bf8e3935ce4c8c4ba897921521fbcaa589732bae225c494873720825c9c409897921521fbc44b954b12e624a482095d70e6e5c9c7b386930db21b5cc3486fd12ce1bc437f912725b6591c477877525a65644bcb8f75211a25c296dc9290fde1cdcc24889712ce25bc1c195912c1a55a441b92db1ea225c44198f671de625ac4b39bad12ee40e433888f91fae6f9c7d580f70742502281cd0391ee66f9c1d0911336bd449e4bc90a90fde225caa5897312524104aeb87372e4e3d9c36c86d70d361a7437886ff12e21dfc8e092db224e4452991c17335ce4c8a893c7ad2831552e36c86fd12ce) (ReplayFast.packedGroup 6 0xaa47bd53a58ace4e92aa8c97511225542a08d1df282148cea8d9232a4575ee47e6545f8ac6517a87ed40d21f9573e1c1958906f14e1630994489f470d4c1aa8982ac9359244ba54a5a94a58aa806d35720193ff67fe94a51f4555369ba99ef2dae524c9c18fe92a9952269ba94932dae5222806d00d26aa62ba902cd9124096936663897126e26934b9753f592de32c49fa57adaf5a36da9a1d3431b6d3fe67fc8da8ac9f593c9c25205ac9e36a29b4cd231a6d4de66909378a69b4d349b45361a6c24da29b1d36326d14d6e6f4935aa6b337a49ac53579bd64d5ac57cdeb26b13fb67f68fb120122ee4df998af17e2481480a983933de348469a8fe92c9e369c603982719763344ca08d0d1a3e34ccae78d911b4a36ec8eb922b26c24da49b5972f21ca4dd4b6b93871f26405c7ca8e14ac8b59144b95c31a2da24a4e1859499c766522d32da6512d939fe73f8978b33b38e4cce5ba7b74e25a2734ce691ce239ca7d9c45d1f65671634199c4abbf577c4b958c1b18225cac74d8e912d9455e71c9156b6436c844b653e186024f8285ed0bd12f149ee93d896ab897712c4b65aaf83826abab2ad65512d955ce9a795729f2f0ffc7cb534fa00e4d3a8c7c2f5231d414e1349b8e9f1f04047c75951a9223ddab34d5cb2cd13e8e7d19950a7f33cec9fc51159cc66d049395af7a1ca4ddab24d649387a25c2c9cd54f07066a8ab24d64932726bdc23f9b38b27364e4d7b897707626ce2d2dd3ab2e7164e6d7b9b393272696c4bb91150822414cacd9af712e223fc4b8888520fd696eb24896f34b65c5c4bb5a5bac9264e4d2d98690d126f72d2dc9692c9264e437a861d2b6a696add4dba912e15c5ed7b999f367164e6b249af7327211fcd9c5939b5ee25c44b599392e2e552444293b30e2214bc49b867d2c9225dccdb9c25333e25bc4738771222a16c4782905712d61c4433e9af70bda6a0c77688b0a0af415c88285c721b63bcc4a2893d1f5658fcacd92bb1ec642348d19260ae2f25e44a19716aa935924c9c897112ee5524dc99c25333e25bc3b888e712de24dc4b5867d35ee1f3c42b96df2c96670ccbf92c1343615c43e091a1341617d4b3d5b9392d664e4dc989690bde1bd4da99af72dbe58cc96f5b93ac9268fc4b75549ac9225c4aa4876f37255526c9c89772a926bdcb248971384a667c4b788e712de02ac42b99c33266157cbd75549b27225ac4b485ef0dea6bdcb249b9336a623bc1d880ab2dbe58ccd1f954936c56e4ed1f896eb27364e44b8856935ee25ac88a9b92b36f25ac4b486f50c3a66dac9cd93912d66bdcd7c964912e60c0c1c0941ab273592416e82df12e625acd7b89770cfa6714c9c4f059e0a3bda882c96f12d614bc4b8888528ea441482b8ef79dee51e296fc9770762523cb245549aa925172b24d64925be239c31497ff12e14b7e96f964935ee4f342b4967534e225e43f187e7278267529e6d2df2c926bdc4b5867d0e1e21f42b4852f279a69c4d4087e30fce25cccdc9a650dee6f1c88a9b01272e6344914952ca78312049e053f59976480c6865b878ad21c44a14591190c2644296fd64912d21bd42f79b530ef2187496f86530c9a6e1c34393f4acf759eca418f78ac935924e1e8970ac936bdcd9c89772c9225bc1d88fc1276a1044d7b897110f21e0c98a97832c2a59244b89af70f064c5443c9a5907e2233c7db86310c6652b43f1933d24ad5e0e4b59053026e1154acd8eab2f06698c7c28e43264225cca8b8fd90cb61a14b755a6392d60a4422a813702ae1044d3193d500fe0214d4291372c45495e7ef9446af07508c32b86592105696633e9615090225bcb2489710f06055c20080431f8269641f897830e1e495abc1daf710f2575cbc189730f9e63e4dca93a30dea661ab0ac97712e26bdc1d8887908224454b0a964912de25dcd7b867d1f824ed41d8840136960b44d1389710f064c5488a909eac2b25ac829959b2a2d427e4b8887931a2584c84f9516ac935924240961512d64e6c4b45649b5ee25c4b0a896b12ee0ec44b78fc1276a592433e99c5274e3f647c19892ac9325dcb0a896b12e66bdc1d8867d338a5922b0ac97708220ec48299af712e221e4acd89690bde1bd447489712c2a545a7e0daf7367225c4d7b887d1f826bdc2b4897112ee0ec43c19b1312e65d2c783908131e93f064b584eb1f815e0e37a95d712de0e44bc180712865689e2409a26a10315a443e863111a218ccb3d88429f8315a47e05bbf92de0df4ddf5af7b5ee42044bb83b112f250e4d90896930e609ac4bb9af721020ec44bc8689281a05ac82893352eb2406cd7b908112ee0ec44bc8689281a41444b99b2112d261cca1885692c1644948409af712ee25d4b2583b112f21a2499a87ef0fe2503449590470ad25a3488a897111021dbcc3a986f0dde439c85188f9256d44964b593912e2600dc4b88fc52249406e4b7840133a2536abbfc39130815a36840940d35ee25dc1d8897912ea582c34493350fde1fc48288973364225a4c39826b07660ed441e83812d1a5dfc83492291efe406ad4ac0373109582ed7b908112ee0ec44bc8689266a1fbc3f885690dee61bac39c9670dee6bdc2b4908112ee0ec44bc8689266a1fc43f7986eb373508ccdc5081a10250e4c395081a1026c84d7b897912ee114cb059a9530e5582e4b582832c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25d444788e73041557ecd3897912ea223cb24896d202e09ac0a9955f27d5607ecd3897912ea223c495964912da405c13581530fca422caafd8f12abd535e6dc8d911b4a593ac45cf77265e622a7c7c1a51f1d518e4409ab12a366292c64d543265d593eb2798c8b56f25d4cd3896b2f6225ac4b899a712f21a0c3c18975111e4fac3f887ef356e669c4bc8975111e25ac34193eb2eb225cca3194d7202e0e44c0f99d136ca6e72ce8d9a712f225ac4ba99c5306625c2d5bc96f11ce6082c0fd9a712f225d4447896b0d064fac3f787f112e21e0c4739820b7035094dc0546392ea669c4bc89710f0623a44479762a9af669c4bc896b0d0625d4dba94d707e260cc4b85bdfb7be6fca81adbdf26b9535e3c68971334e25e44b5868329ae700481a9463303e50341f69912b03f669c4b594d712f21e344b89c010d06607c4b78975111e4fac47387ef3041518e4bc90510fb2518ac0fd9a712d6592480b94d712f21e344b89c01206a25cc341896d04d6054cc0f89751256223cdbd9ab708026744a6d5ab792e260cc4bc581fb34e25e4b24901729ae25c4c0f804312e625ac3c69c01206a22044bb868312da09ac0a99a7912ea17bc495888f11d24facd5b8f5934f649bcdbd95270fde100480699b523be4e2444095ff27866204dcb856d1f0640747a85389a52a5c8c8bf874927123f9495d84e70cb65ea281ac979245640d2a6bd4d72c92405c4b680b702a60b7c16e976aa9af535c4b7878d334e25e4da18974a9af5924a6b59b592e601c41a592a8a02f25a44ba88e9202e50344b887832ec56aded5b862112f224acd5b86193561405ecd3897912ea24ac4b485ef34f6223c47490171e8e1fc48ef90e112e1405e4bb99a712f225d449589690bde69ec7ef888f11d249bc80b964912da3d949f597331de661a4346868b12d60a0c09b9673336a5c74a93928f2c76184c8b7909b1cb60fc41ef865323ea49b4266951cb567223cd5b538b8ace3f32d4fd8690d066a7aa31c89b113a5aba81ac979128640d2a48c0b729623ddc7e99490b14f25c484c8815314d535e4b680b729ae560281ad03512f13e6649f8f98a39309948e450358fca3d9280bd64912da05b40b58969334e25e44ba888f11d2467c4b85a799fbe25d42f7892b34f1581ea8d974aa01b25dc09683d920e9669ecd3878312e1669ecd3896f201a5034b03964912da405c4b4826b02a6215c4ba9035126e239c39f946320c64e2cd5993f9326654f47c49289279225b44bb83bb07720ad489c91190336065494959a7ac0e59244b6901712d209ac0a999a7050650fc825856d1f4e22044b859a7ac92405c4b49607334e25b40a9897111023e9c135856d223240340ce897112ea24dc4b5992f12d2010ca0692871d46102439b9820b34f5924aab500da01a1e0c4b8500d92ee114cb24896d201a120cb03901712d209ac4b888811f4e159c2a9856d223225d4cd3896f00866e9c42e929f2c1a64fc2049bd2b74f592480b896912da4034241960712e222047d3856d22320a0c2b3856312ea25acc689828b27f25a4021826b02a664fcb029ba7033606547555bd3a02e25a4b24896d201a120cb0388811f4e159c2b191610ada44644bb845304d6054ca9381ff37a66dbcb5159a792ea669c39f88e734094036b039649202e25a44b68153201a1f644b898f121214036b24901712d225b480680b312ee43ac18890271fea5012875c97708a64332806d01712d259244b6815321214dde9bb90e32dae36449c38da51b764032a2ac7193465581eb03878312e154e603a9644ac0f592480b896912da581c0a9826b12ee54e41dd83b92272515420d846f08ee25cc17d90eb2c9225b4b03953912ea12047ce50eb92de536c2028fad00ea590aa9cd64912da581c240897305f6405c4b4826b02a654e44b7897521d6107444794db29ee45ba875d64912da581c4ee897708a643ac4b95539ac0e54e4b24896d09026d0c4ba5539ac9225b4b0389dd12ee114c8758972ac0f25dcb24896d202e25a40a996072a7210ac1dd83b932e554e64bb89732d0259240e5896cac0f59244b6897312ee114ccff4e739102154ca81501792e2405c73996072c9225b43ec98f10f0654e44ba501792d625c480b8974aa7359244b682832c0e23a44479539261d405e739992f0f06581c497964912da17bc474888f202e1204aa8948aa02f59244b68e732c0e1f64c7890172b01581e4b889752c92405cb0398072709581eb03830d1ce61f744b5992f12e222049d2971722c225d2b8bc9710f0659244b69717090223fcbb95717ac0e25c473987dd2c9225b4c7890172b01581eb24896b1ce664bc80b897708a625b4b03940d25da120c4ba88931122546cd398970ac0f25ac4ba8e73325e405c4bb84532c9225b42f7893711d2581c240955123be467c4b85607ac9225b48148e7f2272560283fc46f087e45aaa72d4e512e539ce4bb8e7312ea0ec4474940d30b225c2a72cfad2a764aa2739c97512ee59244b6897320aa23a4739888f2c9225b44b8878312ee53942f7897305f6467c310861920fe120ce0080752c0e54744b7507f92e625dc80b96809ce7405c4b994c112ed3e564898899112e546c42159af8f9e66ba80bd649039625b27e8cfd11ef95296a5290069f2737049aa5bb58b126ed2affc5532bfd581e20e9606a6d7) (ReplayFast.packedGroup 6 0x23fc44788df243a6d64ad353c785ee12149e35b5fb7ea25d44b898ab12dd675e6ce93871b4a36ec9ad900533ae4d62d32c4850aa21c54d329b5f0a5651642bd9beca5f3250497c58bf825e49ea7fccd931ff16fd64ba896737ea62fc893897712e262fc3c188ff12da6fd44bc81cb12e6110c4ba8967302225bca6082fb236a114ca0683b9279667d483f911122763dfc23b8969289245bc133969b00761894a7b9895250e6f0cdbe97252c324c0cad0512792ee25c43c19c392b4222042a984eb11fe25b44bc81cb12e6110cc08896f29820beca0699f522765b844b4944929e6449c8b78f4b04ce3fc490b989529ee3e04789972535a647748bc8e5720bd60463c188ff12f2072ccae94c0b17f25dc4b99bf512da41544bc5bf592ea25cc4b8896737ea62fcc0892bd381225da95ed833257a611c4b55c099b3a259c4b98d0512ea6fd4c5f981117622c54595957f26a22fa4e058bf1185664ec9ae9381359e4054e049a4d21ca43bcd6495a5173e2ffc4b5908912e257ccbd0981521b232cc65d92031a7a25b4c238d89299d60564b681bd090a5bc4c0a5847b08e3ce2ad2d09b12e16b266ce8cc7162a2fa4e058bf1185662fc4b398112afe2cac5d89351327625c44ba896d37ea6b24294855311021c64ad28f4521b232cc65d8cd11a7a509cabb84eb2c061714ba8935d27026b3c80a9a111a0a7024d2690e512e653d45fe9af133764fbcca08d0d23a953d65f4896712e225d44b69bf5317e60442a9888121362e7cabf8b2b162a4d2c38c95a52ea2702c5f88c2b17624d44c9d897321de34149ae938138126b3c80a9a4d21ca331c3c194f537c66d145e19667342a32cc6c48f6b299d47566c491d49e8b1c644b89427080225cc1be82d338520bdc47f888f0f066f8cad09b4537de70e4aa38f7d1e8a23248bc8f8b1e7645b4b925203998e33444b8920332ed707e4b68267383d4aae7d6838925556046c08896d12ea25c44b39bf5317e610cc19897304ce391c4b581bd050a492cc6e8976a7734ee47bb5c1f837a0a14bd096db2495391e4b8896711fe391c3f787f11fe26fba723c96712ea6fd4c5f9811308625c44b69833090a1e0c4409688a99f34346639a11299e47547238e4b32b1533e68b8d0d1a3e438c6639a1112e22fa458a896723aa36446d78db1299e707c6d288bd2b2a46e4bd68fecb08725c495e896b3086535ac6ec96b01160a14af998dcb02325ccc5f9bf512ea25c44b398113066426c4bb896d04ce057cb9e81c730d21004af99a352db653c4a65942d2bd6432c07380eb01de41240f181e926124bc4c3c982eb0234af4c08896ab08f154c4b6897129ae611c24294489e73154c4b892bd12d625b447f888f29ae611ca249b8923d2057c79c584392da1214c21581192da06f4bd994d6a57b1f9495e89432ea21f944b6878311fe223ca6b98112ef6234c31786250c5a5754c6a9584a57b250cba8896d111e535c940977b92da680cbbd9258b17f25d44b8909b12d162f60b895ad2de26abaa81d3233835426e47f888f0f0623a484d5815b02a6602a7ac97109d61c64a8688ff29ea5aa47a79503317a62fac23c62f0c4a611c8ee92bcb2776904c9d99a92a8255ca79cc97111fe13ac4b6826706fa5d44442896b21e6611c2aa91dd257a3c347c186251e725bc47f382ab2571610e47f91d9111e25b4133897306fa06f489e98430c5e05740ac969b233e47a4bc9901f055657ec94c8fcb02fa613a940c483111e250c94086250c5a4264c30925924021a643c093a911425b62940c88f11fe653c8cf87870f02480485090992502422a860c8e90c26236a8bec97111fe45f486051d1998e25c48e891c6b11362244b85bf592ea25c44b79bf511fe6642dfac96f12da25d44b8896737ea06f4855939f284a3eea9cfc96712de25c49cf876f10c225d44b488ef09aa3c5c7aa991129c617ac8ed542591fe239ca129844a73f25b4dfa81bd12e225bc3b7896710c225d4142939f04ce47fc925855537fe4434968539fb7ea25b40de897112de259c4ba8969273e259c4b4966b12de1354477896d050a1dbc4308485018263a49259b2f0c5e5a4cbae9078a5a3239c4479820a0f341e42ac92d0b7eb25c44b7896712d66d16440876f11fe5094bf89b449e2f259c275855311023c5a7ddc96d04ce3eeac9dd54b34813c5e4b38f1732756116b739844a9af1f94b5d539facd61dbcdff8f00a3ab32ec68b91d5273e43bc82a8d1f2dae3fa4a6b5585a0d25614c895a4197fa301c4b5982734826fd2e05d35d38154c364bc87ef26196746ce899a712f21f64aaf8970a9af617c87194d6b3a325ccce88971342e607c1a59ab70106669c4bc955f0fde5d6403890172c9225b413582831f1e392c7228975111e24ac0a98977305a6a7c98482b7336a25c4cd389792abe1fbc3f8878312ea223c4739820b36b25bc0218391377666d47ef987b1d8602a42b6913931023e0cc1a9bb528c53b0e87980df1d8611cc1f1847b02060fa49bd8ecc9d8743cc06f8ec31d8a03d40818487271e47342455a17ac9225b4d5b901702a6685ace8c97333a225bc1c890170086669c4bc89712abe1fbc3f8878312ea223cb24896d356e054c4bb813708be6e7420084111d4e4f24d7f88e930416e764b899a712f2607c4ba888f32256746cd3897912e2557c3f787f10f06)) (q (ReplayFast.packedGroup 6 0x223c44893071e16699c78a9994a23f447c44896cea7cb25bc4ba9bb932ca44849f289f9298225dacb2d40d111e53044bb511f92da18a4d75979d223e6592aa9d0ef339d4a2e08f928ab773259c4ba9bb912ee554cb61896f061a6d44a039120ad8725cc447896f10d6239c3bc96c2aaa725d4ddc897733ee554c447896f0ef26baaaa9c97707625a0279acf352aa553167b794c4b18325cc3ec98c0b77325bc4ba8967377225dc2af88e70ef25db422994072aca437c85c99b311aa6ff44b9556588a6157c3bc976d10c255948869bff12e63edce0d9366b77325b48619bb9343a25bc4ba826702b267b40af94070ef26baaddcdbb9343a430c4bb9a3b291d4c1e4b7886b1122224c7bc930737656ee64ba888f343a25bc47390c312ce21843bc96c312ee25b482a968126ce18bcd1d56c392de25cc39f87d9125246dad0ec96712de68744bb96c312ea25cc473873f08a66ee4a0698931e7645b4cfa90f112e1624e4b38975218625bc4309a1d12ee5b0c4b68c2b162a4d745f493810ef225cca2d8b9f200e6b3c80a8cb11a06624c595957f2bce64ecc588cbb0aa666bc68b8d8920524d349b9972f21ca5194b8c8dc11a7a448ca498fe924925a6c3178f81347a367447f948930be3324c82937719a26992924cd3d18562c549ae8be92702259c4ba896f0ef2430c4309a1d12ee5b0c4b9945b173e401cd6790151962340cc498b2b2afe579cc9d98b10aa666bc68b94652246524c7f48cbb1b124d349b9972f21ca5c646e0924923ba3674a44985f1b5e36c4abb990526ee22f47c493331a3e34347ff99411ce654faddcc96f11ce25cc39f91b10ef22184d009bb9236e65b49fd589392ee68744b6896f12ea430cb8c877904ce5cf40ae81591f3a624ab61c44305f667d2d0ed71912de1de4da18974ae3325bc3bc896721865c642aa9a1d12ee5b0c86f5a1d92ce430cb8c855512da25bcab2897320aa25dac9dcb9f269e2fa4c9d546190fa5182861d0c3343a44cc4b7896712d213544ba896d09022184867897312ee1de44ba8f9d298168764ba896f12d2259c26a9a1d12e621ac8675a1d92ee44cc22182fb33e944ce8619132a7fb39149fe513392ea25a44b3913312ea68744b49c4512dd68764b6905512ed44ce4b7897320fa44cae22c88f388944ce4b7897322666874a2d53e5a38a1de4da153fd92d639349fe89c327c93ffe4b5908917fe2fa47ff934b33be3d6ab72d6e50c523d048fd4fb388263ecac5cc5510e2262e2887d5e50aa2443cdde56c5ad8a55ca8bbc96b050645da830d06112d9430e4b389690dfa430ab7cd73f2df141b6314906cb2eb1a4c8fc4f5b97d265047ad8e4f2c1265d2980d3011ef9699668f933332516d9e37e861d2d7955364b98d0521de5532830c26720c13d0634e91eaa69b4e049a65bdd9ce23dea9e2c55f32c548068b7877d24014be68958f7aa41f3b5c76a855d241d5fce5d897f2a25725ac14281bd1c96393489589c731d543a631788d2b4832fa4e058bf1176225a45cf9bf3348142ee85d90e92d6a68944b95bf592ce25c4dfa92f912f24f144b69bdd0906216c3c19094b7bb6fd44b39bdd10b6154cc408970b7bb4be44ba9bdd12e223fc7a093c525f225e44b39bef12ee18bcd1d948eb7bb25a4dee9b5112ed6f764bc830d12e2501c47498589e8325c47a0878312ce6fd442d90949e834be49e2896d12f225ac4ba8f4112d225c40e588ff37ba5034474861311b66d444bb4f4192e225e44b5845712da0c3427581cb11fe5ba4dee897720520eecd1d96f10c5e5a6ca378089263647747a05b778ee247caca9d1f30f0e654a9e2c97137ea4f14dbb92f912f211fcdd85b77a78a4be44bc897112ce25dc1d884532d2a4332993cf9b264d4f164ba897111fe18a4cbe57f392d22e7491897f2a8a3157ca2855c991d25d8ab52c7d92d4940e644790c0a5f36fd44b88f2f12cd55c63c1885b0fb2535cab8504da09a25b28f3d73312d56d7edfa89711e5e259acebcd9333ad6fd64b8897537ea6d7c47f862932f96d7e4bb897336be259c4bc82fb0886114cc8f91e6b6bf6fd44ba897136be23fc314997cb6bf25dcdfa89670abe25c4daf8715110223fc314878331116d7e4b8878337ea1c544b3897112ea6fd4daf92f9207257249e287ef0fe2508c2af979f25e642a42749baf0b224252b27cdb92c9d4f164b8878312ce25c44ba9bf536be4be481c95dd2b9325ac22f9bad12e657cc169837d2b9244f417b83a1220225a420097a11f2e50849e28f7736ee00ec97d9b67254e4a647ef9a650efe4ea2d32cf7f21526992db3db67067a06bc0d68faca0736fd481c89710f0645d281cc9710f0623fc3149882a2eb4be44b58285037a6d7cdfa897312e2259c8ba9b5f37ea259c2af897312e24f1c7ed5175abe646d4dd6845f306a5f0c7bb94cb22ea412415a9b85332e5d6481c52f9a5f259544b352f992ee259cdfa970912d21a4c3879b5f0abe25d44b9897120aa4be44b8878312ce25c44ba9bf512e641548858855358d4be6a209c1709d64be42df85c30b823d14dfc87850efe512c9d5986f284617e4381920d30556fe6440855f108e57742c29bf8b05760ac85191aeb58f1a4c387855f0c526b1c3799b5910fe52e2885c97336be259c4ba9bf5278e25c482a86930e1e157c88588470dda21fc43a86f336b3) (ReplayFast.packedGroup 6 0x5e848528291227a6284b89901f1eee223c31498ab05564f84d7291290abe63ac8a5928b2bae4b341e195e2b1d725acbd0913d1eee407cb89897931d64554c34908b22da24a473a50a5a68a5bc4c53897537ea6eb44b49bc712e225e44b385510e2a22147b390a50a5647ec31498a6a3f747ec920869b0b02703add6c96712f2629c93c8977375a4402b34d85d2cd16f1e4bc9bc70fca6cfade3c157378e1214bfb55119ee25d8a93cc975314e5bc44bc87e52b0d66b6405880f25ad4d16b7898a7367225d2895ce452255629eb788967314e5c7c9a29bf512e2629c4bc897512525bc43e9897712ce4d9444793a712d662ece25896911d266b44b59c4b12d223a44b6828312ee04dc93c89290fa65444447897112ce1214d94948d09d663842aa88ff110a66ac8ca9300b35b467c30c99aca68b4d144ba59ad90b621e43c199ad109d57be4b487052bdd4d16c53896710b65bc42a9934512f2223cc8a58a792e25bc44bc98a729ae259a85fd85d2d15629e4ba8979314e223c85f896911d2184c8cf8970a17f42fc7b29c4b37e942fe4bc98a7111e5bc44b58943217e25a4474916f0fca5cfccc150bfade225e47b298a7217e25b44b89bf5250253e27b2c9792de2629cdba868b0d1a223c4b888ff1ee25a642759082b14f42fcddc8973278e25b285fc971217e5bc44bc89672ea225acc53909b12e9629e4b49c4b37e942fe4bc89672de242fc4ba88ff12f26dd4447868b1ee2629cc4f88191ec95f3e3c087872df66fd27fecffd38155bc64b396f112f23cbc4b856f1ade225dc4bc89672f9e6fd4d3f965512ea25c44bc98332f9e6fd4b78897712ea25c44b989793772586c84d8968af9f25e44b399fd2f9e25e44ba983312e15f3eb78897312ee5f3c9af9a2b12cd5f3e4bc896737725f3caf9896b01160a14c1a845f12e21e0cbaf923b3772532c97c523ba36a3ddabe7c96b08be06f4be7535f92ea6ee4b78897312ee57cc9af896b2476707c4b4535fa4766ee4b78897312f21a0c986896902be10044bb95f312e2259c447878331a24f94cd68f7f0c5a4d7c4b491b504ce4ee291dc971213625e2b78c97112ce5bc42a8897712f248ecb78871512ce25e4349979f2de225c44ba9c3d377225dc4b389792de21544b83897136be6fd4dea897527d269f4bac523bb75a48ec4ba9bf52a6e41b4ddc896712f2154491d910127d225ac4b4845f0e2a25cc1be9c2925e541b644796e4aa6f54dc83652f392d618a4bcf92f330d2575c8a693fd1ef56eb64b5897112ce6eb4dc686892b796e364b59bf5037a6e32dafc9670d2656f2a9bc7150aa269742c29440ade325d44b396f10aa654dcdaf896b12f2223c4b6897712e25684df188ff21b21e0cb60988111027004e1c87ef10aa3fc4c108fe5311223843a9875723ba3fac9c68efb0f963be48c79b48ade325e4b78983312e15bc6ddc897912e66d7c4b58971213625a44bb95f312da06f4bd096f12fc147062a9871911fe2204bf89c17288262048e085832a516d7ea9b897936be63444bc868312561c64447953712ce4fac2a993e537b24c343f884e52a1a551aa9bc9752a6e25e4c198970aa6f25d4a9b9bb9364a25dc4b5813708be25a4208896d27d2099c0de957922ee0fa47555b25aa6e6c944b69bb937aa4fa44b897598e3225e444789670aa66ee43c196c131025104e0b97590fde21542e08583255a608490e952922da46baa9bc97512f2426c4b85b2592da6ee44b989772be60b4c2429b2512ea54dc4b85b2592d21004d92896912da05ac86582672ed6067401d9162aa6f426c4bc561babe646d4d04961aac4f4fa47bd5a09876a6822d3edbb912d210049f4841137aa25cc7cb82d3090a0df417b9a7d2c4e6c941bc95371ef65c941cf960f2efa704cc93803b03d65b74b895a098266071cd04561badb6586c7bb55ef8c4257bad57daaf12d5446e2aa855f22356e0668b90ef29256ee6ddc9b8112f2072c4b381c312d661a4bce5b8192de25c44ba896711ce6e02bd5c88f2241614668b9850b30725e4cc19258af1325e44479258b1d725acbd0913d31d6407cbc458c1af86570acc1ca5324a148664b9892924316ee64ba896712de25c4ddc897911ce6e02900c8e712f2223cda1877724015f864b684851f755d7e15a95252ebe527a9a7cbff162a2cac9a797e0b70323fcb739b80a7cb25e4341892b31a26ac2ddcc96f12ce25c486c9bb927ca25c44b798ab12e94f96ddc93e512e225bc4b3998312ee25bc4ba98c112da120c1d89680b3071dc4da18974b18325cc28f98c0b77325bc4b893e512ce6ee4cc197ab36ee25d2bd5c62911fe25bcbd5876f0abe1bdc4ba91b111ce6dccc63897729521a1c7839592b307259c2af86f7330625aaddcc96f12e26ee43b7896710c242528d8c96f10c225d44b9917b0996433addcc97112ee0c344ba896f0ee225b424190df3771430e0ac99ecafc3301cbf05bb99f3a67644bb53e592ce25bc9f2897312ea1cfc4739bb9218625b424184810ef246c4c9896d8a187259c4b793e512e621ac4ba873f11ce6ee486195af278a1de486791b10abe1f5c3ed8f9b28b64cdc9838fb7336627e424083f307be447c4b59a9922da5e1cb1096d32471447e7db96ceab5f6ee4241847f13e64f944b7897512ce154431495af23f6447c4b5912112de25cc435873f281a))) (q (q (ReplayFast.packedGroup 6 0x18a4cbe56bd92d223a4b5e896911d2184c4b8830d09d623fc38c855131726becd7e86fd1efa3dcc922940733ea45b44409194ad7b25b4241940730b167ae2a9885b3101702e4b6848302a6072c133994333b15b96b72896cb2eb65d44b659499c860564ca454a5a6ba5294e05535b9b764d6a8ebcdbb23ad3e4e6dc8f92a6f3364c6d253579b824d5a872d0e526f1664ecc98966b70f6e1c4b6599d9c7666727ccc8871f31455e72691569cff072c2418453061a40a473f916b03f667aacaac4831f4d4cc64b687111102154c99887db0fae3edccaa96bd1dae139c93b9968ab7756ec4b5985b2de225dc8ec82fb230947664ba89712b7625ac8ec99a12de2259cce294d7111e070c84d9bc9338167164b8983333416706bd98968ab7756eccd099c1338a25d2ce0c9752de256ecce081cb3342223c4bb96f130b625c422982fb3836644aaddc97133424764c2d96f112ee25d4dfa95bb334259544b355bb8516072c82a91b52d020ee41dd95bb33125b6c4b493bd20ed47664b896f13342259c8ec94d7090667f482651d9b3425bc48e2983312e94136cd096f1238a10a420f8425084e1074c2d89773772259c4ba9bf5111e413409b88ff23b243044b4992d34de60cca6b9af506fa44f4c5099a52caa5624a0086292f860aacbc99154a09b25d4cd096f1238a259c4b5965535ea60cacc0c44333020c24cfa59a1b0b65bc417d896730b625dccd096f10886647ccfa59a192ea25c4b7899a1209a12049c258d1b1a25a74cc69bc4a52b4a54dfb9870b78b21f438c85530a5e6f14b4f84e52dde56c2826c97112ea5bc4cd0985b12d21204a249c3d0c5e6edc82699a12de227744b48483090270f4a24862f30b66edccb0896735ea30ac316862511fe1e0c17d8dc108ee11bc8e792152de266842409c3d30b66edc4b489dd20c148565d88553173e2c54df9935d200e3f8c90a9015333225dcb78985b36fa6ee44b3966326ea5a3cc959ad92c225e5a9bacd0530b636248778d171a7a3674b9890e526ea5b5c99996fd1c9665649c19357200a62bc9aa8db930be3fa498f9b80adfb25dcb78985b09d65bf2999cd3d30b636744bb9bb912ce4ccc8c5954d288632ec8568cb2b2c3098ccb056fd88a65bf4824930325ad462e8c592ab2cc966868e7896712da18a4cd0599bb336570aa38c8930bf251c2d7ac48109066bd4b5d92852891473e4ba96f130b625dc4b3845305f6647ce0d9965239e5bc4c2d8967323e25d4cb29bf512ee114c17d9c1b12e26f24ddb9060a39f25a44748613233e25c2c2dc97112ea259cb78897330b6473c4b6996f0c2623fc0e589770f0659ac84d96b911d25d8cc989160a337437c8cd56b988a60c34da8919ab2df1e0c4748483090264c4cb791df0fae2244b4496b90f562372cb7c783326265bc2648783326223a446b919f32de224c2ae9baf0f5e5d5a8e7c967239e4d14c2d855f2e0d473ec2d861d12ce1bf49a289732de225dc8e787830abe628c4ba9b671f4e5db4c7199310fae43f4ca797ed0f5e59a287ec48121bd473e4bb9b510c3a5bc48e781cb09061e0c87e99d8a39f259c2af9b66b0b725ccc2d91cf37aa25ccc4e9bb0b7ab25a44b69bd52de26334dfa5bd58f06259c42d897532626fd4ddc96f112da1e0c4b482670396680c4bb845312ce4184d379bd502a6446c05e80b92db66bb4bb693cb1f0a445c15b8e6f37a23fc4bff589d92ee4d14c4e896735b625d4da8862923e61e04ca9589d92ea5bc4c4e848138796276b7889670f06157cbb681cb35b6616c4ba897708a625a49a28973219a627481490df077664c4cc497ceb5b74d144b9985b12ce6b6c4b49655313b5bc4c669bf4a39f616c4b489732de2259c8e78973313a259a8e7c96d239e072c8309bf4b0b75bc44b4934512e6259cc2d92c512da680c2418783326225d4d21950b92e624dc3eb950aa58b68ac4b3585b92ee5bc42298969268a259cc2d896712e6147c9a28975274e24dcb4e92c5102223fcbee96fab0b767040e5826712ea68acd01973d02b205748139833219a67d49e582032cbd654eca9896caf9f5f3c8f95a4391fe3fc4d2159c192ce25b433e86f70abe67029a2c97112ce5bc44b9934512da616c24084830f0664c4b7087d71fe25972b70c96d12ce2204b70585b92d64d144b6828512ee022cc1a96f103ae1154b71897312ce25c43c1985b2de21f644b5896710b65a544b4909b12e9616e814985b03de5ba485d5695b34a154c7ee51cf818215543c191cea68b25c44bb934512d6022cb78897708aa259c37b862911fe070cb4a855f2afa25d4812997d03f24d029a2da7f37e946065e18bc5339a4602b78c9792de24d143f289672d7625c2a88c979124a24e4929534592ce25e4b788975268a54444b987d32de6629c9db869b0d3a24a44b9881710262074a849167218954464bc8975268a25ccb7898a70fa6223c9db869b0d3a54444bb89792de24d144b987d312ea4edcc348929314e5c544b5888f31765f0c34e869b0c526ee48f496f312ce25c4c5588ff274e3dc4ae59a91319613a4a229701335a45fca848fdf1de154464b488e92a2225c2a22c96b00fe08b493e9444a68b4d144b85279825e585a9a2d8a7268a18a4a248974a68b6ee41be934512ea629cb78897712f2259c169897137ea49e44b58137375a25a49f48401378e) (ReplayFast.packedGroup 6 0x68641df83c109020fbc0e59760a2f73674a635a1992f21204d0c917ab2c740c4913517b92e625c44bc848112ee1e0c0e590df20520c4cad69b1104d243eaca2d94512e645ec4bc87d932c545eeca2896f12ea45ec86781d7328a25cc24089773742658a8bdc77922f6239c31697ff12e1433eca28973219e25e43ec9962a19f433c4b5994512e625c486687d70fb6690c4ba50cdb28a658a867d94512e6433c3ec9962a19f25dc22983b10902433cb5a90cca19f6514cb1c97512de25cc42b877932c645ec77790cea00b15b4b38523390fa48ca7dcc88120d25da4aee8fb8b28b25bcca290052f5625d2802d005328a25bc3bc897903ae25d4cb29aeab28b25bc80289771e0e25c4ca2975102be09ac9c8896f0ef27004440935b11fe25d4473888f12565b9cc6398210c5a3e1498697692a3a61a4a2b906307d20f7cae295e91eed55b647f88e7111e24acc5596e7318e55b4316986935615d463bc848112ea7004473888f315660849b687ef31e1651680289771e0e25c44b4909b12e93ba67749944a717644c9c597509e0f25e41d88f06a00b25bc4b8900532ba5eac4ba595d92ee23fc4b7877912f2657422192f4a00b25d44b7897112d625dc47f9005111e5de4316905527c940164bb905512f14d6eaa2877938023c02cabcbb133e263147749956a6d356b487d5a1f9102687acfac9790886072ccfa52138e32539ac8ecd1721de647283ec96f12e61f6483e8e51320d6c462b69b10b39f673c9099368a90f15b4a4354e5ab821e54dcb87ef25fd58c603a9631088e5392c9bc7d9326d622e824988aae7b25b4133815f2e794e1ead690f2a6f34de49c3935b200a4d648eb8d8926854c9eb6393271ef14d867d89360b7cf6f9caa5990b3231430e4b690c323e14e0e9c18fe930be4d5c7c998af2009474e8e998b2ade325dcb7895ef12d65c7c9a989772e3e25ccc5c903d12da25c4da89bb0a07b259cb8f96f112e625dc1d895ef12d6075cc5c8481207a1f74815885b0aa663644b8502b92ee5bc4af7896b2e3e0ec40eb902b317362e44b9571fae3e18a44b696f133fe120cb2a98592bde68ec6c489750c262c544b395bb2afe2cac7fe935d18564dbc7f195a9202a2e7c312862d1b3a4d3cb9889710aa634f48778d1709d61e0c4409881215a598c432885519663414ae69a8d36765b5cdc08fe930be4e1c9ab9005315e5d4c7c959ff92ee5bc4c2c95ef12d65c7c314896d34761154cff5a3bade25c7c314896d3476120ccf35a3bacaa61644b3971f0c52184c4b4896d2de225dc317955b3476712c4b85859abde25acb78971f0c5225b40eb861312d218bc312862d12ee11544b3897330b24bb42a98f9b10b663644b852ed92da0c342419a3b25d961664ba89712caa60cacf3d65512ce5bc44b89c4b8aa65d42b8fc971289225d2a37d1dd0e2a51bacfdc62533f63fc2d7ad0832d315956b2a862912ea51244b8565592ce25d4b78896d2caa6bd44b8565592ce56ecaf7896b2caa5bc44ba89772e3e25c427588ff389625c4b7895ef12d6070cb2a897708aa5c7ccf3985912e9712e4b682673896070c22a99e712e6154ccad885b0f9e51bc84891dd0c5e0564c5a8f3333da50acb20585992d2184c47489732bde25acadd897712ce216c3e7878330b23c5c958940d0a2e6a2c97b8f570b7e5a0ab8fd6552de257bc4b581c312ea25dc22a89672e3e25ccddb90dd37b60ee4cc0896911d261644b8565592ea5bc44b3888f2caa650c241896d0aa25b944b8594392ea223cca19bc912e15a0e4b488e91f91650eb2a897512ce57bc4b596f112ee25c44b68455270a3cbca24896912e618bc13399432d0559564b394d712e15d46b608913322557beaf796f12ea247144bb96550762556ce1d5655abde59544b3575192ce56ec4b897512bdd3d767ae919925b23d3481158d392e223fc27598d32d515d46ba8983312e962e64b38f2f12e13f264b494e31f923df2e1dc9732bde259c7978970abdf57bce1d89772de262e422192eb85f64baaaf7c9672bde154c4b8888138765bc4c5c848112da668cb00871137ea4cc44bb96f108860ec4ddc89672be60beca60930b37d66aa416c816f2bae25a49f4840100764524a798ead2e4957be4bb96f131720ec423f948eb87725cc4bb96f131720ec44b88967387625dcda898b8b87722042a9885b38762124b5a845321994cc64b889672b764cc2e1dc9672b765bc42409330b173259cadd96f112ee114cc5c9c3b2bde25d44b887192d7a51244408783382e56847f88f4b2d1157be4ba8967317225cc28f9c3b12e25bc449b95ef12e6259cc5c9c3b2de2072ccbe897712e2114c27588ff0e326ee4133992f12ce62e4e1d96f1039625dc4b8845311fe542c4bc8e7f12d9542e186848325da68ec3179beeb25f22042a9992f284e1e0c42d950b1096551c95899552df63fc4b5a8153280e45acba19b89040248e2af7c9692bde184c2f788e90e0a65bc8d395512df663bc9899a550d461f74a0397fab2fb25c447f862932f962e64b888ff12ea62e4cf5897537ea25dcb7889672b7625c438c9c0b12e225d447f862932f9702e4b69c0b039665942a98783382e5684b608f4b2d3162e64b4861332f95af624199feb3d7259c4b8897333d625cc4b395bb12ea25dcb788971061a5af4b789bf512ee702c4b8897511fe)) (q (ReplayFast.packedGroup 6 0x603e4b884eb301d513ea27897112de424c05b94bf367223fccf2932b321e114c4bb544fa12602dc4b88783297e513c4b588ff33ca573c9959a53212667644bb55cfa12602dc4b887833672674447f99e504d6077c0f095892b9e6394868871909d66f8cdf79415349e5374a3b54bfb672424c05b94bf28ae077ccf2826b21860784d3c83a12b9e25bc312862d12e223fc83499913672424c05b94bf28ae077ccf2826b21860784d3c83a12b9e25bc317897111926884a0d9b5729456646cc88974a97f25c4a5f944912e952fed3c9b3934066792d3cd09312e2513c4b599d134f252fc31697f1382d52fed3c99d112e2513c275896b0e321a0cd9c88ff0f0652fca3a980eb82f1c64e0b998ea18710b48615a79b6726794d069092a89f424c05b8971367267940eb878328ae4db44b888ff329e25d2a51c973212625d4a51944eaedf223cc635b39b6725dbc4bc8975111e69e431693e4b4f325d4473897112f2223c3b888ff11bd5dbebb7897336725ec44ba576f92e25dbc4bc9a79306625d2d3cd9e512de010c849897936721a0c05b99d102be1004c4c82d3278e69e4dab89752cb64c348be576f92ea6ce44bc868336e955ae42b956aa8df1c54c44556b8fca58e4ab55b3992d606f44b899d109d66ce44ba896b11fe679484980b728ae51bc32e8fab2ede3ebcbe6576f816e25c44bc896b28ae23fc3c198333106684ad9cd9e512e267444bc896b212625d4d9c888f12565dbc2f68f3caedf25d4bb7986936e95dbe4b899d133ca25e44b59093016e25d4d9c936d2ede18bc447919112de09acbd9946f1e1a6dd279ec975016e4db4bb7862f232225bc1c188ff09d63ccc79e946f24de4b64a708fdf379d3c364b8888509d623fc345868d1e1a3dc4b8098ed313e5054d278f4f1e3653742938f272f4a4b2acf2d9e50396424c4b899e5061a1e0c4bb845311fe25a4309908323355fc64b888ff2fe251ca841c971213625d2cf2c96912f225c484d8974a1af52c4afa536992e625bc42b87d9273a0d6c791936921ad51ce4b8947333ca13ac4209082a93b13acd0f88392939513e4b793b112e61cfc497944f343614643b99a5b2ab15e4e2e28f66a127424c314897111fe1e0cbc998d1212625c4ca287d935c224bc3c199d10c5223fcc4194390d1225d4447988d2d7e5464870983b11c225ac851856937c15e4eca78974b28b25c43c199d1212618a447f9883015250e4ca298d12f26010c135897712e60e44e248975387a426cc55815f0ad2458cb028fdb244e55b4c1a9b7d34566b727e8d60d244d50e6c689093287225a2a76d4ed1fa14116bd29044a127424cbdf98d112e21e0ce00938b12e2517c9155093af7e1204c688971212655cc4ba909b12d2072c995509392ee25cc82a97bfb1a225d4bdf9093306625c2849d945212663444ba888f2b421f64e1390512f8a701c97f885b12e2057cca28401008609acc689573213658349a391631e9246a2ad0d09312ee25d4bdf89732b424facab68970ab43424c0af99450802010c13598d112ea24ac44797bf33a225c4df195a111fe1e0c44084eb38025ab4a7297f512d64f942b394d4a3530fc4913556db28a09ac0af8f490086458c1c880a938921004c68892b111e674447f956d0d064f948d497f936f618b42749525301a3fdaab6d945072209ac02180a938921004c68896b306a0a14ab69226b01b60347bd57f5880225d484d97f520c609ac0af8f490086458cacd88ff12e6223c9c894d10fde3f947f8875323965c8c96c8f3d23566c541f683e7272a40c2a68c78302be09acc78968921e60fc4a68509392d225d4c68909b12e14faec68909b12e148ae47f8783380248ac4695607913622744669606af7f63444b887832f7256843a797bf27d625d2843c577210d4da67e1858b33254fae3f28fdb261a4fac44c951ab60b6c149b4583592d60a149c8808b306a40c2e08c9711102704484954e5a9ca1e5c3c897389e0f0b641c89c49206201ac06f80f7265e6102a6ac719374a17dc84794d50cbd68663b79936a3c702248f1580b8902602cbf795acacb725a4135965ab1a36344d0c8975387a25c2b2dd60529a2596ac68c97733a2686431487150ad26514c6883911e0e25ac33e9a2b30fa25a44b884eb110240bc47f8783282a45442929b00a67f25a45ce933eb1a368644b99bb112e1517e4b899fb0f06517ad0cc975343225c4c688971305225d4ddb9a19290225e4ca2826b263e5124317904b23ba3d2cab055a3ab4647dac68d38512d152064ba948131a26744a4096d7284d3d2e2a994410b126202a13c5530e3225c4ad087831102705ca1394412a0a16247a598d6adaf5204b6b896904d660a44bc99d1015225c4ad088ff2b366fbc317904b01da03cca4f845312ed5206c149bb729015b16c1396c51dd15206b6b8969328a5584c144ee99dd2609aa3bc97109d623fc38c9477282a52042928f27345d5b5ed0c8975270a25c2800c66f200143963c1945f2d3160a6c148969343243944ba582992e26514d0c8975008609ac4b9878311025124ab98fa70c5e18b431285530ac660a4b6c93a32c4a07fc94f50e5a70a25c298fc96b050a02a4135904b12e218bca2455738f066c42774dbe71dd255ca9b8cd3d26e24c7c87294932dad55deabb85251e3216e444196ccadaf5b5c9c15a1992f2) (q (ReplayFast.packedGroup 6 0x25cc1079c251ede4da2bc6c3b10906072c060986b051e057ccbc830d0742651cbc6840b07f60fda973c62f0c1e5ed27b7c96b0bee3dbc9735637ac6e5364db1545192de1de4a28553392d61154be155c1a452162cd355b8b92f250c4d565b3db67a25e2ca4c9790fe21a7492c4e658ada15a49255ab592d66ad44b497a112ed6ad684d8978b67b50c4d9e57c58fb25f12822c9790d2650c43ec9982b11f25a42009b169d1b3a34c4754ef8a5e16c4a779044b82b584ce0a8fcc9d0b4eac3f899829eeb45b49288f7512e93a267448e8504095926b2496f0a59f575c13492ce9d273a347495431a86225c2d82c0a93609631e4309864a36f02a4be84ecf92da1c3c767554faa9e0e048db8972b3bb25cc1c092b2a86325d4a188943306550c6a188969213625d2c7fcf792a3663fad04d43112d2426c4ba543192ea6794a189a0905ee5bc41c080750f066774cf28a37318e48a4d848043007a6ad48249747255e3f7cbca88353265631e4bb96f11286631c0af8e65329268247798a3737162204bd7807504d20e04b7685c52f22154cafc5431af6225cad04d6f11cca6524d0499dd318e057c13499e52f6225cc03a943133ca5ec44b996f11cca65243c198c702be4364ae08edf1db23e143f78fb92a6a54caae0c78311025704473888f304150c64b780432ac20e4406f943112e625bc1c880431e0e6d948165431af223d2ab30d6892b224a7aca4da09318e5bc405b91391f0a1e0cc78856d11025704ab9890d108e25cc9d1897525de239cc105a099cca631c0af96f133ca25dc51b83b5341265247d5897511fe04740e38f8304d2223c8c996252cc250c4b399ab123ba5d9ab30c78328ae237abb3ced92ecd3996cf28e6512e65ec44ba4e659cca631c4b796f1146e6794cee966126b570b684981c738594d6e24283df02be424c9ad9a191f06071c9dd9c2d12ea48a48b6888f2a526ac2d0cc4850f062204ae09a1921b223fc03a826937461fbc7f8976f12e96546a589950b7475e54dd198c92c895986b78878331e21fbc3f8890d12ea239cc104e65b18e0f7c0af96f112ee39944b989752be6598489c909b362d5986b788e6512e60e44c638ef333ca67741f883e307be0fa402196611d6a01bc1349acd3892037c2e288810aa613acb014e65b3ca5ec44ba5661b18e6794b3096f100860f7c1f8848502be25dc03a95f307223994b2c941121b25582b30c9732f6225d2a08c3df2de263c489c87ef0fe23e0cd8b84eb282139961348e651cc65984af4d13901bd3ad6b7889771ef60ad49488eb51d6225d417797b1303967764ba909b33b941d61ee83db20e96776b7898c72126047c0af82691de66774af4974f21d157a6b78811f02be09a44bb95e930363a1c1ee83db25123a2c01b8e96abd35bc40e4811f02be09a44bb95e902be5bc413483dd07b652d49479a95296157a6af492832e2652c474a90d49d2f0adca5859ddb3ba3a2474b83dd07b64a3a874c97333ca5ec44ba4e939d260812a28c97310ae46daad5c76f326d3ade4bb82b51d6e4a42b2fc3911f8a25baba2c4732e894d465958be937ce609c9a89aa5b02e6a92961d817297a62dc82184d30cde4b0aa50c2dd2cdd630e4b798c3294146de4ba896f0e7e46da7e9c2df05ba52c49d78fd300d2597adc5c2f7070201d424280b704d246d41d0941b275e0b7c16e83b502e2071cdc595f504c256ac8ee9c03299a51444b45ab592de239c9db87f32e05500e01e838100ea09bcbd7967f28ce500c1b39ab52205540616f816f2a0157c6803947b2be22fa48749bf2a45b2204bc9560db49e58349164ecf9d9e25b2a33c03d28cd59f6b3e9c3523de5ca445999f8b73f01bc07a92d4b2c725a4137896f00861004d8b960532c64beacb5c0ab07024b52874d6491761631e51b9be8ad8b2e7cb628968b3cb67943c18970b3cb25c448796f133ca631c9ff88ff21d25ed2c63d9e52de228dcc6380b712da18a4cb558c7946e631c0e59b9eb18f631ccf2897512de25dc4b89863333e6432c31d6f1318e25bccf29a3f12e222044888975128224ecc3185690c5251bc88396c91ece23e47a1586392e2618c84d8968b21b426c4b459e5ade225c4487891112ee250449d95dd25fe22044b68843039609a42b699e5321a471492590552b0243ec8ee897312ea6b9ca73998b10b25f2c27590b52a36199ca0c8f85283a1accc0594ed0b6164364b8890f1286644aa9cd7112a71679648889711102210c2b696f12bba25b40e5890f128625a48f59912b2bf59b401c995eb3a309a44b7896935fe3d24b148043023a1004cb158c792ea25c4c6398ab12d9631e4b8890f1222250cb7881cb31e2644c47f91c512ea515cc635b398396471482a9581384625ca8f5d1c52655513e4b983812bbd5926849964912d94cfe5d8933ea8ff51044b84f539ea651fad90d09336416dd642e83831fb95d9e76a9766a0a702dc8295455aa365152849c97121266dd4a27848312f21214c198974b6eb424ca278485090625d44b88979111e6dd4345868d33f647aa884d02d2211513e4bb944f0c52424c4b888ff36726744cf2990d291d6796a27897133a262ac4ba59d1b3a2513c849862912e21e0c47f988307426ce44b798fb05a670f44ba54bf92de62640218ffaa89f6ce4849944f0c5e5ed2a27db3921260c34d9c81cb289d) (ReplayFast.packedGroup 6 0x56b4ab990fa9f3725c4b849bb0ad8b422482a8976a1134224b629bcd2e1225c43c188811f4e158c2b396d8b6c748a40219b62b79b6f34b8493a312e21e0ca24862d0c4a3e6c97f5bcdade25c244b88a51379a01bcb8897090f06216c84a5711ae224e9c872571191ce32cc61596f1212623a458b8971361225bc4b498091a0653dc13497092e2258149f7878336224a7497d8e6132b2072c8258d8931be2944a6480e92e22417aa64cb2b299206744b88d1717d22e7c8049381200e6b3c80a8cc733e2644c6ce9370ae2318bca245bcdade26c24b848783362209a494f885b21296026b8487833622558442d9094ad8b4224b78909312e65b14a7b88e711d26c244b78969072270ccc0480b322724064de6580992e625a4c048391212609a4b8880750396678422180df1ce23a6c17d9b232c86577cdb0969b1d823ae4757847725f6260c0db8f7aad8b25cc0e589710f0665948b75597a55e53348a79596a11370f44b85a418d2654628a2c269016e451494f570992ea5c24b7880b70396120ca2b897111fe1e0cca759f197622e7ccf88ed317d2690484496c4aaaf5bc484980b72aae5ed4b8482692eb60e0403a97111cfa394c24181cb20ba25dccfb8f2f12e1394e94f8e5302fa4ce40bc8fef1fc163ee4b888ff31114176b789093039609a405b89730606110cbad838100ea5c44a279063255e3f7c8a78eaf1ef6533482e96f1212609a44b997110396110c181838100ea4abc8a7944f1d5e3dec05b94cd31f617142418553209e63ecb7889730702424c1348075016e5c440e5844306064abc8a7944f1d5e3deca668553245a25c2827d04f23ba51044b8505dadda00fc01e896f12d24174bda8f9f20b2165c3bc96f4ae135bc484981cb04d202dcb8498192ee225c2c0cc9730606110c1c099e100ea5c44c0c944f1cee5672bb8c9752ee23b8c24198fb22b60c340e58f33249a25dcaad90df0fb25274df18f7ca93b2204a4e4f33876225dabb8d77109d6456c79996f10906072c05b94569e6723fc7995771861a5bc4ada896b04d202dc0e59771051a09f40b5848336720b4c8a98974b673120cb7880b712de0c340e589773672437a771d15b2e125bc413480b731f63b8c7729a0d2aae54e4770896912ea15a4e12897109c22204dd285b31dfa5e94d27896f0ede497c46292b69dc35c24a9c89712de26834ada896b04d202dc0e59771051a09f40b584831dc2469418682d322a625d28d2d06b12dd3b8618696f1016e683477195b512d609a40e59771051a09f40b58ee109064694169915312e954e618696f1212609a405b897308860e04a9c5a0db41a5bc405b84830396515ad06d15b341a25a4b959000b41b5bc4d06915f31f625c498e8f030ad23d9a98ed15b2639457eb8496f1039602dc241915f061a20cc4bb83b12ab6437c4ba897338561f64e129569351e25bc26f915b12ea239ca32873f119646243308eff24d1457e8ad89692e5640028add6f1016e120cd755709ade202dc241897111026bac4ba970931f625c42708ee51dc65bc48ad85790aa25ed4d069ae722bd5c26b848974a2a75f7cd1191532e9a651a8a9d15336d65c141fb54b7a12601d41c082692cb25bb47319bdcae135c244b494b712e2120cb7880b7060663ec8499c3334da547c86880750702110cd06855135d6072c1349a332f263e84b76921f008600dc4b798ab2e1952de2418973061a5bc40e594b7249a523cb848969384a63ecd06855110b63b9c7be94071e3969b61819aeb275e25c4d3684eb1102429a78ec9732de202dc241885b039649344b49c2531f668342a89aeb12ee3c742bf918312e63e8479d882110523d7c984926521a2231cc694f3baa121f6486f5183a20625c278ec97322621f6486f4ee792e614747738f1d230552de1d889769dcf16f4791883b2191523e186970912d225dc4b983b109065bc4a4781cb249a3b9ce1280b735d6515ca0394b71e7625bc46388c5333e603ab84c30d2e12120cb7880b735d625dc7e48f2120aa25cc37e855125ce072c81f87d92bf268fc7be885b1faa525434e9a68ae130c3424189770396437c7e4970912d53c867758fc90dfa63ec2a884832de202dcd75897725ce25c427588811ece15fc2c498d30aa20ec40e584831e420c0ccfb91852d9225aa790c1cb31f6120c4b9830d249a20f47904fc9ade2683424198fb016e6bac4bb83b125ce4154afc948f12e624a43ec8fc912e6216c2a98f570afe51fa7e4c8e91f916bae8ee8715209d531611894c512d557e6d1f98fb0b7a57e44b85a3f910225c2afcc5532bf163eec7d96f0a96f52dc4ba58fb8182072c241945712ea0c341d0940731f668fc18689750906501c3bc9aeab1f725bc8f498fab47f0c340e58483347e516c86f8976b47f68fc4b789752f1a23bc186909304d225cca278443070201d4b888fdf255e25c48d68eaf205a65aaa2dda3f12de1de43ec8975125268fc4b797d70e7e5e34477830d039609a4060945b2c6e4ec41bd8381070a64e4d43954f2436488cb8195691e463e2c2f5890f122a4eac92a95c125423e1c4bb8f811e123cdc79f80f9205a46749729c051fa558de4b7873f11de58da7e9daa705666cb2bc6c97712d25e344b8878d0906424c0e580c130d647748ff896b341a68fc4b7897504d26d447e9905533ca1a4cb23811d2326))))) (q (q (q (ReplayFast.packedGroup 6 0x57a44b982f733e957a691889692f5625bc02189710f0621e4c789660ac3b0c6c750961d1ce257a2befc3092fbe25d2963d9f512e60bec4bc59f5ade2424c4bb923112d2099c4b999cd178a2f0cc54897533ea25d44b996f100ea424c4bb923112d2099cce68bc5178662a496381cb0886453cba29503071650228a7c97300ea4a54bd5888f255e453cb4852c792ea43e44b996f100ea424c918896904ce2f145e18677315248f49639141276225d487c89732de201d4a1899830d321a5c9009609366e48044ba90f92862660c34b86992b0e5bc491e9093246225a41338973258e6b6443e91e1246225a40af975512e65d14a068897275649ac91951e1ae6660c48b68215366239948f093a32af56cdede5888f12de5ccc1c882ad366d4ec69d88e4d325a08b4da3992122da1124831811d030205ec8129ad1252a223c7cc80df25465bb4a888f590aaa671cad353b1ade243e44ba923d212648c44b4826712e64b1c8a099cd178a2f0cc54920b2762057c9f699d1072254ec4b7847b2ce16746918896912e65bc44ba92c7276225dcbd0815f00ea67445e28bc3315248c44b489732de243e44ba923d258e424c133914124164ec49f689772f425d140af960900ea6734b38847b1f464aa415496f1227201d4849826734e2465c82f9543363e3ddcba7821326316746ce892ef01124c62cfac97933ea072c221848108de51841c8838b12de4c8c3bc8f9d20b551864b9844300ea5026aef92af1d5e453cb045ad180ea48c44b482672c22541c1c59ad101be5bb48cb92eeaa0f48c44b48267178a2f0cc5491812a0e11eca0491e0a04b5bc44bb81031cd6541c8125671afb259c29f6d74502be01d41338485016e5d548ff93ed0ad24774a83946110fa149ca8990c8a76325cc447929522425a4294ac3912f5625bab48d60912e648c44b49611178625bc02182ad2e8e5a4494a520192ea43e4a1892c7247a5bc4849923112d2099c4b9822d111e60c2963d0f912ea25ac963916d111e5cca963c96b12ea43e4a1899830d2e1a64ac3923d2de225cc96389732de201d4918896904ce424c105897521f2561cce68bc5178662a473d914f047225bc957920107024ec4a9d847b1ca2521c7dd52c7ac124b1c91889691786099cb78909312e601d4103817b35b25844baa90492de2590c957896f276242744b852c7b796223c4b7973307220ab48ac5233a46225a4ce68bc5178662a4d6c960912d2057cbaa923312e601d4754896902be099c0218ffb311e5d1c9638fa308f65d82919d23312dd49ae1c893a324d625ba91ed869037a48f4cc150f992ea25ccb5a897721f21f944bc848133e943e63f387e31fe251244b84ec192e6111c1058ec1255d68a675795dea053565caef4e839102546c7d3525fb326497ad53c97930d206f48b9923da86225aa91fc381247d54ce3f28978a25709a4ada82831cca210a845c9793306422c4939084a0f715b42b4907aae6b25e43499b3d37ae5e9abd1c97337ae5e8ac8dc97308860bec957525392f2494c92798691de650c49fe5951a2724cbcca850f592d617dc87a92e0b22f6b9c30790fab5a30e2cd68991725456e8671c8e41346d5f662b6856921f559ceb789673211212044b897090152072c13497d92fbe25ccc35897707626e84c8d89712e6a426cbec591b92d6646c89595332dc648f4d538fab1d0605cc7c28311205268a487c81f7327a58e44b79b7505a2608ab9ac9712fb261ac47f97350efe4f8ab9ad089090259cc0548977039640a4ad6973507625ac422098f321be697c4b897d930d66424bde84530c1e5f7c4b982692faa68049d1885710b66e7c4b79ae3211e0ec40e584ed09d259b48138f832bea58e49939208a11f423c7d5995f12ee57d495a8f7b03fa3aacafb9864b2bf657c7bb5a01a11225dc24081cb205259ccd2f89712fb261acc8480a92f7a5f7c4b983b134025c24dd08fdd2c723e0c2fc8f77211e13b4b36896f0ede630a9f1c89127c5630e39f98c2b047608c8a154e38c1e3df4a7184e31ea63f5ac35d0892ce609a40e580a9090243ecad6986b12e2426cbec586ba05225dabefd08920aa25dabecd0892fb241544bb57d992ee4224b3997d912d2057cc479031348e418c20080432fbe25cc24081cb015261ac147983b12d665e4d01826912e25c241d883f728e2102cb289a0931aa1f64bdd5651b1e657dcb28929b2fa248dcd1c9962afb325cc24081cb015225a4d2f983b12d6680c38789712e1225bc42b873f12ee0ec4dd09a012fb23c8c4b78ff328ae23fc3d49530ace725c4b398f3503963b5c84496c509023c648ee871523c2426c4b44f1992e21e1476c8ed509d6220478c9504ace75bc44b890892d8a59cc7dc909b12d13ee60e584812e12057c3c18fb8ace725c479a84eb21125bc413481cb09023b6c76f967312e2426cb62567392d2057c3c196733722551a76bd6f112e242240e596c5090215b42b4932b213625a279ac9772d8a25c4b8490891e6a3b5c76c905512e61f64b574f35a11212044b8970911025bc40e58f3512d65b144bb95190d321a4c34b985d2ed25602a8cc4810396220479a896b341241544b987d912525462dc8c88137223c642b690faace7477438a9672afcb15b42b495809e6b09a479a97e4ad8b5b144b9908912ee5c240e584811f3625c4b7882692052) (ReplayFast.packedGroup 6 0x6d2c1d89ac112f21f949539647228e6a3cdb18e6312e56d2e4bb897136961004731897331565172ccfc96f2c4e667c84d89789cc71f3c73199c2b6c709bc1c0967f2f5e533480f9b631ef66aacbd39bfaac4f09bc0ab896f2c4e047cb14562792de7034b13556392ee5bc4ab182df27be13b4b6a8569026e59247228e4d04de392cbba916d045a25c4a538443333e25ccc7b896ea94f25e43f2994b294e62ec8ee927f2d4d61fec3f9b072e4d558ed5f96492de209bcab1811d33d21f947228e4d1c965dd48b680b11e4a40dcca597153176455addcc96f00867034d90826f080256d40ab819327926e6cab14e639cc625acddc918d108225bc41c971b1dde15bc96d518d92da684cb8489692a0b426c4bc4e63af625c244b69a4136a225da92fd7090ad225b2bc8c979111e6e2ad20c92928626902952d09b304225a4204815f362e3dfc89c8f77236a4a947d0856709ce5e44b534f759eea6bcad8cdb1924bd5dfebbf89729cbf397c73180deaf2347743889b5aa6db25c4275826902be4cac9b6979130d225aca829431231940664b9901921d96e86b78897537421e0c4b85ba1b7423f148ac8979111e6a9c918896904ce3a0c05b8979368625bc1c1888f22de6c249188969081224a4b089ad912e223fc9ff994f0c5e18b43129457362e3ea4acc93652de625ac7798f5d32423ab489f958906c23e04cfd91649d074564dd08979111e45bc4728fc5178a2f0c33b867b0fb25bcc7418851210a60cc4b84e839f8a6e844bc87d925fd6e864b897091f8a1e0cdd08edb1dba3a0add0c9751f8a45643c19ba11db270f4de696d8b74323fc7f8994f12e945667e2923112e245644ba9673090225a40af8e3f37425c243c19b12a2b325c43c1915933ea12147e28971362269244bc923112d258445e195ab344a4bfc4b7885d0802010cbc79226a2b30fc4cfad23112d2057c4bc99f522b225c47e293b72eaa1a6c34e9c2324623f144b89159276e02dc4b482672c222f0c4b7840100860b4c1c196a51fa14ede4b4815f04ce2204bec87831f4d67d67e299f5276e25d2cfac9790fb23f128accfc5039625e43ec923d12e95e9ebd38eaf22b148f60e5923d12f13f16918896912e65844d6c89772de201d48248fc5323625e4cfa974512ea6f8cb5a82f7247a223c3bc9193265e550c43092fea32725e4bd0919323cd6f8eb7899f52e8a48c44b4897302be6b64b0890491f8a424c13394c3178a2f0cdf19609241644bc918896912e625dcb7892c71f8a67d4d6c9611209201d4df1960925520aa47c6974512ea646c4bc97a702be424c1338bc51786530c9148037030252c4ba794c5111e54a4a958ef308be46bc4b5552b8ef2239c44782b5370a54ac7d0897121c262ac31286470c925d54bb490970426417a897c9732de201d49548eb112ee0ad47ef991b12f225d4bd3888f11ce44bcbc38fa907ba41d41ed8fab365a3adc4b58ef32f461c64292986925c25f4cba75a47a75646badf1d23112d23934df19920ae8b48c44b496f112e667d4ba2815f258e01d4d6c961120923f14c8d909312ee099c5e1896f12ea010c9f3988f348e4bbcd8f80df2c3a6eecc20960f03d607ccca89c491cd6041408194f12612460427697410aa63b24ac685b2ac3b25a40af896f311e010c200897900ea099cb5a82fd265e48f4cb1961d2ced67d696389732de201d4d6c961120923f14c8d897912ea60cc4b84fc592ea25ccb78839112de3f144b996f1072225bcd6c9611258e41248498977246225a4133815f20aa25e4cfa96b50fe21fbc84e897312ee4b1c82a8979246225a40af96f107024e8c1c8896f07160e54d6c96112092099cce68bc5178662a4a618e6d2c123e34a62907b08f654ecbe396311d7e25acdc18ea528623e8486892e30d2e6e5a84ed09d12e641544bc839112de0e2c1ca9ad92c22412403a923112d2099cce68bc5178662a423d953b2c62111c2278fdf20ca08144739634a13b427476582b512e264843b787bd110242ca84ec97320aa25e41c8896f246225a41c5839535b25844824807504ce67345e28bc3315254ecb188447089e3f7c832820511ce58d2cfac9732de20e444b787792a693f1694a912112f2072ccb2507b856a25cc82a897902be0e2c1ca82671d9654ecbe39631088e3afc4b59b83055270b4a188fa1227263549714ecb88b20d04765907b2cbe25c2736c39112de08e4736953b261211ec765897120f63f12963c9732de24b1ccfa8381072225bc9d1909d12e167d64ba897333ea4b1cbef90f92de201d4849923112d2099cb089ad9178648f4af4815f2a2225bc2008043311e691c9779b1f297e5a2cb78896f0086100403a909304ce587494c855326215a2e91389710f1a5a2aa5fc96912de010c0af94bf2c3a6262a88c97321f267d496395e9246225a40af97df247a5bc403a909304ce2f145e186770cf6223ca889587111e48c44b496f12e8a057cbef923d00ea424c4bb8267178a2f0c33b867b35b24504bd095071f22422c3bc92972ce20fa41f19005228a0604c48974f309e3bcc8428eab10be0844e10905eab0f25aca1895872e665edcc489755124e1a6434b8181200a40ec7289660a28b21f4b30529782be01d41338485016e5d54182901f04c21b7c9d78037252e451443e9c52abd325cc918896904ce5bc403a90f9258e)) (q (ReplayFast.packedGroup 6 0x2aca8a9071236662647bf845f12f21f6404583a121525f0c39997d11c9a25d4ccd987eafa302ac7bd94af2fa20d449948974b0ff61fcab59112a36713b44bb845f12f21f640558fdf23660ad4d3598690d261a24be1911d1ef60c8ca5783512e4d46ce7ef897708be25e43ec808b074202ac8d9835905ee5f44b93999712f2204c40892510d361a7447f9ba8b32f444cccb8f7b105620a47c5812f2c2e5f0c927940d1f6a538cc4251b39fbe022c8d99ac30642209cb935a6b88be25e43ec808b074202ac928943130ae69acc248f7b01ce62fac2bc7d92ba6216cc2b881334595f0ec3486932f853e5eb78826f015625e4de08f9731821f64adf869335723f0c03a91312de270944ba5131a2624e749d193a110b625bce0680432c1a25dcac197c2ab7f0c2c7218e3d277e022c1d080ab12f2493c9288977281a3bcca1895bf056e4f74d6197c310263f7c75783212592442487f58c19f2e0c2cb7893bf23fe09bc04583a1015625e44b9838100ea700cc6089731c7a3e143f287f1107e3f1ca119129228e5aac93e9b0eb1836304d859049295e4dac95458c181160e844bc98ad24a225dca1882b731816ae63ec8f852de209bc0559bc10d361a74d8590a92c72508cd5c826f01160e84055838138064124a578f7b304a0ac4dfd9720b5736ae4e0195c707065f9c4b75ab98fb25bc413783a101566ae43ec830b2de270344ba82b110ae3944bc2921925a6576c406984cb5733dec4ba94af384a0d44c3f4f9786165bc4137808b074202ac4bc9bc113aa3e5cc34830b1c8638f49df826f12f21f64d5c9251281a25dc77995bf056e4f741a188131fbe0c84a84950f1eda6fc27cbc97307023e5c03a9acb380662b474587e5357625da745d86901160e844bc924f24a225dca069431056e666cb90812f1d160d241a28ed13809708eb789b3312f2708c8378974a07f5bc44bc897520df45b4055892b1d0224a44b9826f07020bdcbcd9b5d2f4e41bae11c3a12de202acd998979378225ac3878693286225d4cc1904528d71fbc3f8883f12e6508ca359b56b6676ccc23f9bc12de20c34e1180ab0742547c4bb9b5112ea25cc3ec9a40b8476eac4b85b33b1ca6eac4b858e592d65bc4d90830d038611fcde098e5366625bc4b89c23207e25dabf1c71511fe18a4bf15b33815609bc4b99b3307026b5ade0c97736a225c4169896f315625d2a80d50136a225dad28c0df0b8a4a7a9efc38127be6944de05501aa0225acb6a96f1277e6afa9ccc71527325ff28a3c20f228e047482492e91eee3a7cba35501ade209bca80897300ea0e047488e892c925bc4a80897300ea0e047488569007a667ccde991b279e6e2ca278eaf08866c347ef9c332e121a4ca1896d504de055c3889b8722964a244ba97db2c6a25dc8c283b108a64c2ca349117117a25c473994029d1302ace014e91aa0225ccb2496f100ea0e04cde991b088609bc82495fd1d223a24215963cb37b1a4ca188975330666f4d4496f12a0225cc1c09b8b080270a4d7959bd92de66f44b85af392ea25cc03a86932862223cd799735361a4f3c8a559bd8fe21fbccde8fb732e9452e13781572296683acdec83d107620d4d4487110ad254044b9869328626e2cb7899bd32966bcacdec0b7090a66f44b9838100ea1a4ca18826f02ae6c34cee92af1fbe3abc9e7949b2fb66c6485799330f7a664cbcc9a4b28d258d2d44c5692de254044b9838100ea1a4ca18826f370e02dc4b8897533061fbc3f888353512504ce1b99932d9225bc31c95e5215e3dd47ef99dcaa0325d43ec9a40adab6e2cb7882df016a5b54a8093df09da54842b491f72e12652c9fe94310d26580c86385872cfe25d44b9892920814ff6b78964904de25ac0e1845727fa6cccd9a9c0d30da6ee28fbd6f12daa15a416f93df2a4213b44b880b5006e09bc0ab91f72de202d4a808f7f3716047c4ba95b5208a50c434989731d0a6bcc03a923eab6b5bc44b595b5373625d408f96f112e202d4a809b8b333e3ecc1ae8365228225acb239c2312e64ba475493c8a28370349e44fb392d63eccb2496f12b6a25d408f82df2a4225c405a9501006e6e2c13781573296688c9e49c0d2c8e708c3b7897307023e5c8a0967f20925e9cbbe983d221e578497d8fdf340d47de8fb856927be548427689711efe50c434987112c065a9c2949ad51f9a45cad6adad512e547de4b595b53772708c4b98075070259fc06f9a51221e47dc2db9289315a3e840cb927ab66725cc1c09b32b5ab0e04d28c0b5006e09bc03a9a512cfd4f264b58f7b315a4ff2dc5d6f12c9209bcb5a8371061a0bdc4bc897332966e2c4b595b5279254044b8856935aa7034dcd9bb9023e5dd47bd916d24a54f26b5a830d12f2652cdc5896b061e6afac99c38104de02ac03a9c03326642bce249b8f279264d47bd599fb33e6d444bb599fb33e25ac4ba9af90d265c24a18962d0caa47e2d9adb3525a5667eccf96f12b6a6e6accfdb41333e11fc1b7835d06ee558c4b896f12c9225dc20881372c4e4a9c4ba5627ab6a09bc0ab896f381a589c2008043279249cc0c9811f22025832953c9790fca09bcb2392a7228e53347bd97a72ad66aacdfd9b1aaad725e48b8876f10f24b4cab599cb0ae21a6cdbc599f92ea558c4b896f112ee667c4bb813708225924bd089710f06558cb78826f11ce) (q (ReplayFast.packedGroup 6 0x1d422189752c3e57f44b681c323896c8ed918043387d4a564ba986b2de24a544b8888130d61e0c17d91eb2de201d42218975277a577c82a81cb37d141568f5986b2de2110c17d807504de57f482a89710f0625d483491eb30d65bc403a844305f609bcafe905512e225d444797092dc941a67ed9832a77b25a49de9ab30c4218644b6970920d25da40e582692c3e5a2481455dfb0d625c43c182fb23d65bc403a844312ea223cc348917121654d4aef92af230a25a413795fd20264154a7b88e72d825c244b6869312d625bc03a844304de57f4e179a29364639ec0218f7b289a445406f518592ea223cb7893bd11d225b41349012a0ab47ac2b68553205170feb299c3ea05325cc03a9028a38b69044b55a29b4524abac35d86b12da47144b5869337d161aec35905512ed61aec358972ab2f57f4acb51c5a38a25dad4ec715288147aed9096f0a38b47144b8897531ca426c4b451c5ade247144b6986b23d609a44b99a9d230a05cc05991f0a38b25c41d891c503865a044b987d92bba1e0c4b8586bb0d61e0c4b851eb9c7e59cc4ba586bb0d647acb8496f104d2072c3ec91c5206625d47ca991735d625c4b3984eb344a01a4bf7931b264a47944b58fa1287a16c4bec97e520fa172c2e89ae72f96484c7be94df28a9645eb8491eb0ada3e9a819d1eb2e125bc413481cb238a0c4418995ad2fb23e9ac35d1eb2e121f644b78857109947ae4408970a0fb41f40e5896912ea47ac057986aa0fb41f44b9905512ed41f6b8489710fb257b2788c9751e22639484d89689e236d444bb5bc192e26f04da88976b78363944b49bc11e2241f4819896b0d2625b4134869712ea20e42b69917371e6f04819896b0d0601d434998692eaa25b4a17970904d250c4788883f0ace56dc9d59a47346260c4c48916d36ba3a3cc205b8f92de6e3c47790af0e6a546ac8bd03312d66f04349896d2e1225d4788883f12e6159cd18507d87060e0483e5033b7823c44c34856d31ca25a42b485670aa625b481982692e121214baa924b12f2645ca298e5523ba0a1cda093bf285e688c9c38f85300a3de47988f2b1e5a25d44b88fd72dfe25dc337972d2e26117ca5088e925223f7c938962f2a7a4dec7409a74a15342a44bc5bc1b7823bcc4b55bc1b78250c4da889769de720fc2b693bf0ac63bcc7de807505ee42f44ba99dd0ac6547c420883931ca25a4d519b6908865f5aceed9dd22ba4eac4bb857129424e1a7dec5632a3e3ef2779c563277e547cde08ef3107e210441c98e512d23f7c8588e3d1d4215a44b681bd2e76641c4b7905320d6498a858d3bf0ada15a49c3c96d090a4e1a7dec83f108263944b499071f794e1e4b68269270d5f5edb4847f2fae0c3485855b78ada15a42a9896d04d256daa8fd51f107e158c2b39a9b0ad225b42b69bc12a3e25e4a18896b04d2121487981711caa06f48498553070620fc03a901f2b725e54d98988d12e96a6e4b99a9b12e9506e2b685690aa6563c4b6551fae1215a44b65b5787426d5ade0c56937815bdeb7b8978b78325b4b84883f330625d2c72d6f131ca25b40af9755378220fc91e8974b78325dcc72896d2de25c244bc9bc12d6a20ec41e87d90fde1fc44b6815f2eaa071c0e493af090a02dc4b9951f073e0e04a0d9a2300ea5c244bc9a1312d650c4c6a94eb23ba6cac9b692af23924f7c1a49713226a53fade0d8e512da5bc40af970912f2684c4b59431090a02dcc6a978912e95e6e137811f36164574bcd58e5b1ca1c542b4897137825ab4c72950112e21c542b49a1f28823bacbf156ad8f0625c427588812d5a4b5c7a79ba4b78323fc4b858e5b1ca6d444bb58e5b1ca6f044ba904512d624a4be158e5b1ca1a4c38797090c52497c9215bc1ade26f044b98381375611fc181941ab75725cc17b9bab29321a4ca189aad2de225cc1c09bc128361214e0a5499874225ac4ba94992de202ac1378973070201d4e019bab366640fc40e904924a152664b99bc12de202aca8f847904de0e0403a9c0312d652648ff9bab36663e849eb903f22523e5c8249acb2842493cc568f7b112e22644bb833d2c7204bcd5e927906920d147688037285261dadd5d6f12d6a6eac0558f0f28461f64349891712e625ac1c08075074209bce019048a8476d444bb4f0fade26eac0559b331e1e6f04a1196f137565ad4de087d912e60e04a0d84852731508e4bc970908fe0e84dab89730fae508cd22870f31c96eaed998f0f107a20fc41d95010e2a6eac3f7942312e223fcc445babb6a225dabbbc3232eed6cced999bab12e16cced99897937825bc405583a13846695c4b5870f0d2650c492887d928d5695ee1183a12de202acd99897904de47fcbe1897307020bdc03a9c0320924e64b789b3312f202ac8ff93bf38463e5ca1097c312e60e0417b9a5701160e84927925112ee5e844b8943b12ea3ddc3b795d911323dfcb3f96391ef2574c9235a5784de25cc03a9c0312de010cab09c493082658cd859a56a4f3117c93c504992e601d4137808b12f26c2c82494af1ef63aa4d618976b4af183cd2b57c3ade25f0ce128974af8725e43ec97c324a25bc4a809bc104de47fc9df8f97284225dcbd089711eee00dc055951520e246ccc4c845f01160e84d35985712ea5ebcc3f57c3ade25404de0826f23fe4efc7cb942112ee5e844b88f77006e) (ReplayFast.packedGroup 6 0x9bc4b9807512de0e440219c312d0e25ace188e4112e24064c8f9bbf12e65bc44b7839100866c0c4b69295015e53ecdad8fa123ba038c90b94970aa6440ab43c0df2d0e02bc92e5881ade209bc02180df2d0e02cc92ec5552ca625b2e18d6f104de25cc4b7839100ea6efcc8f943112ea6acc4b8901938626cf4b99925d12da4224ab898812c06558487d905f314a25c47b89bbf2de2647cd59897312de5a647a3826900ea0e04de58e8d11d23c7a746c9691d1a010cb768e611d453a36134909300ea0bdc1c0896900865bb47518e991d1a6c5c0c1820f30821f644bc5b1784d201d48498e8d12d2010c17b9b171d760b3c16a91e929223fc48f5977eb14b25d4a6b9832b1036cf44b696f104de010c06f96872e8e02a42aa9881110246bc2c498a4ac076cf44b68973072202a444091af0ada139cb019217292d64962029924a0336c8408f991f377e5bc4137897300ea25bc4b8901912d650c4b5189752de209bc4b8811f323e6efcd5996250c26467ab51d6a312ea3a347499ab330d245b48235019823e5bc41379af112ea25b4d5996250c52467ac8fdb2112e6110cb78826f00ea647cafe89712de26c844b7901912e6110cddf8075072270cc95f902d05f668a2c8fc96f0396647c4b695610c524f62e19db212de225d4e19826f12de555ce1e896d2272558482f91dd1e95555ee1e9556b77f18bc4ba944912e16c0e4b79b032ca53ace4b78973055a3accddf583fb04e60fc6149ba121a5594e4b8878312ea6accb2993ff213625a4c729bb0aca725d4b29909b12d1594eb2998ab2de225cc03a89770f0625bcbf5804304de6394bc8896b08be620c20895ed34fe04dc7db9c1d355622042739a5d373644b27dbc9772f2225ac22f965331566c84bd098e512de1004b7889732be601d43c197eb02ae1044af6813727a65d6ce0e9aab1f6e42a4dcd93d11e524f248f18e5b30a5620e4bb979112d6594cc5597a112de1004b78804312e657cc4ba87832fd6426cc41979b387e707490b58838c52620a896d12d254660dabc8c975356650c4bc89b3d32925d6c7db90e112ea6acca1899492f225d6cc55896f2de2419c3c1897337ae25dcb2995f31d9e25e47bf94b1111e4a92870d1bd21c2228ca385653b87a25d2b26c96904de0474b265c3f80ea25a41379c3f2ca6047cd8596052b3e5e2cd579420af3725ccd90896904de25bc0219ab32f2225acbcd9b6505a20fd4c4796531e0d6d9603a896904de25bc0219b65288e40b415599bb01be70fc0529962b15762ac4ba52a3a92e1624951588392e21e0c47f9882a57f010c1378973203201d41c89c33257d5b1eb639b86b2c725a40ad9962af3701d4bcd8978ab2f565c96e5b0584d26c12a7dc0af1c8253ea80cce3d1c86406294ad29512cd575eaeb859725a961ae1d8986b31f95296a529350b79b6f344b65a47a862691c4bc58ffb0ba63facabd9572fe546f6a1891bca81f503c4b351b784d246dad1bda3712d95e9e74097a712f1401605b900512f15be6a1896f8b657110cd955039a07225e2dcfdb9f12cd519ea338966a3c7478c4b55937b26e25e27a4c2691e916f5e17d9bd712f16e6e0de9b9aae8f09a4b7651afa86246bab5ad6b52e8d528618594a0b5e3424cd785557aaae25b2b2cd659269249d274ec07504d20e04b768e9d1d7647a4ac486130c5e6c5a75dc26900ea424c74683812dda59647568ebb1d7a52dc2239896b08339dcc2057479fbe1fd4ba3592381d22caa7d8c96d21262fa49c08fb132462ec2b0fc96d2b5a5d52849d0932de16c86d9096f0b0131f644bc57c5af8a25e2b7cd6f912f16caed958978a86350c44bc5607ac0e25e2975d86b25d55eaebd58978a17f42fc4bc54d7a9ae25e284dd09b12f142f6c3590bca2e345c44bc54c1b0d65302e18dc3112f158d6b1a8978a817502c4bc58dbb1b625e2e00dc0112f16f2ede58978b6a361acda850dfb0d6437a78fcf1f12f16c2ed8589789e033c044bc5aa1b0d66a82d3dda7b12f1644ec898978b06760cc4bc4f2f9e5e25e2c6ad8d512f13a067408978b15762ac4bc57b9af7225e2bf5d7eb12f141ce8398978af975f2c4bc574bae9625e2850d0a112f15d6e3f78978b483225c4bc4fdb9fb625e29e9c7f112f155c634b8978a1131a644bc51eb8fbe25e2cd8c7d912f16ace4478978a61f22644bc586bb0d61e0c4b8516990fa14ac8b485af23ba4c3ac35d86b12ea223cd5988e922dd51464ba896f11ce5142d59dab30f0625c2d59d86b12ea6acc317944912e16acec3596f112ea223c4b4826f3566418cb12916ea52b09a403480af253d6ace4ba986b356625b4e1e8970b5675c24d59986b252a25cc4ba888f125266c44b796f123d625d4b7880af2ce547ae8f5804312e24224ab893d2a3d725d44b4938512e14d267ef9348b5676acc3c18970b5674a544b9885d0fb225d44478929336225bcb78838325fd4a56c35929512d26acc3c18970b56725d43099ab2a52b25d494a892923d65bc44479a4112da5d6c83199b112de60244b85a4192e247ac94a87d912ea69044b581c32de209bcb0f844330965dd44478929337e418ccd8896f00860e4403a9c2f37623cbcda0967f2cae3d84c38584ba3d64a544ba888f12525bc43ec9a4112d666fc83199b112de0e4413784432c3e01d4724984aac3f4a543ec91eb2de2)))) (q (q (ReplayFast.packedGroup 6 0x438c8498be920124e048039485202a60e4cf794931fd25fccc2a900b201e40447fc5c49a36e712417089752de225ccc0e896b2862636cab75c4992ea5bc4b27826912e60e4403a80a93892450c8fe91b7278e5bc4156981d12d650c4c6d92512e66483cd2090a09c7f5bc471f8e43038e587a9e3d64f237a4f1c4b951b7ac9e25bc8de8973278e5bc44b789730722593c03a80a9303a09a44b59431236e450c156897531b655ba8dbd6f112de593c4b98391236e010c01c922904d202a4dcf80f500ea52c4b78897312de0e44bbc93e6a96352c44ba96f112d26074b27826912d650c4ab79ab311d2184c76d955520c6499c84395d710895de61a58972b03b25c4cd8964f383a6074bbc9c0312de25d49e9975b1fe15de6b27981d12d61c64b26897527a65d6c4b88ff1b5663fc447f9778ac9b5bc4cd88973237a25a403a826912de0e44b26804325de4a7cd288553288225c2c0ed81d31ca25ac90b8974b1cb25bcc728970b03b5bc44b5975b27a6593ccd8897300ea09a4c0e839112ea5f2ca969b4cb03b25ac4b7921712e96396b7898e512d6593ccd889752f966d34c0e8973072202a438c80af016615b4bad93d328fa01d48de82690f0a632c44094412452211c4bb92a32be65c4a9b0d6f12ca630ac8498be926c23f3cdd0972f12e25cc465990d9301154b6272952d230e664ae01d6f1015225cc1c88075237a09a44b4815f0086700c7a49c492efd602658b94a4a42f551490b58e5b1ca60248de58e592e263944b4909b12e94fd69fa991c9ff33fe4ceb5aa5ade26154d5295d0ac9f594c4b655c9b5665722868d0d1074221328bdd17b2c9d4886910896ea1af25cc8de95f312ed5c4eb789713227256b486b56538ad2594ac28d85126f1531ea63964eb7af25ccdeb8974a42f5f2cda65bddabfa6f72c0ed6f133626074e0e99b1242d594ee1e96529db770f476d4f01b87a3c02d7adc3d35e96026e1e9808b48f70f4d235005b87a4012d5adc3d35695f16e1e97c4adef70f4b7b5431b87a50c2a82dc3d2a09581ee1e9606a6f370f49bc5937b87a64dabd5dc3d2f5542fee1e90beb30770f4cc159d7b87a675abc4dc3d2f11483ee1e920f12f1593ee1e964ea13770f484d5171b87a45c2b1adc3d2c69502ee1e940ab1b770f4c6d5c01b87a7002c19dc3d30653cbee1e8f2e9d0370f4740588db87a6232bdcdc3d2f715556e1e955512f141cee1e9072af9770f4be557b1b87a5ec2ba5dc3d2e954946e1e9250ae6770f4b995c1db87a7072ab7dc3d2add6406e1e9900b69b70f4da650a1b87a4282baddc3d2eb56906e1e9a40b6e370f4db84fdbb87a3f6aa99dc3d2a654f4ee1e93d2aae370f4ab85089b87a4222cd8dc3d33616acee1e9ab2a61f70f4987570bb87a5c2a92cdc3d24b149cea7b9b0924e560fe5f4947b307e6f9c6098c1535b2530cbe95c3d92ea70f44b681cb379a12044bb90df062659cade6dc3d237a25b44ba8971379a59cca2487831f0218b4b6c5c3db87a25dc1d890bd2de225d44b88e3925d6183c76a970912e661aca60856b0ae2706496d896eae135c2485e89711c724bac3078ed50ad269cc76f9b12a5d718a44b48e3912e270f44bb83b1217a1c3c4ba8ed525d615a4b8490bd1c723b544b8870f24861a3cd3952eb92e6110ca6092eb30d2659cb0996a12ac24b6c4b74e3992e25bc44ba96731c720c4cbf799c929f53b5676a8edd0ade5b3a85ec96b12e25c24e1e90bd376225cace7d9cf2aa625cab84d70912da70f4da88976afd32ff44b58bb1290a5fa4ca6962ab83325cce0c941b007201d41c889d932364acc1a59a9d240e07440e7903112e67064a0d81c312d6072c4b6870f007261a4dcc92cf2f1641c47fd5207a5d625dad4ec1c312d6072c4b6870f12e261a4d4e92cf34a170f64ba9c3d12e16bdec589af6ad8f01d41c880deb62725b4d8987852d8d5746ae8920712d55be6682897321de6bda8ded1bd12e93b6e3c48edb2df1421e2bc9086a37b46f44b4938512e146f68de8973281a25b40e58975323e6594890540da37a25ccc8f940d039625d4cb29120a81b25ccc8f91bd0ad20bec221897522425034314870f248661a4cb2540d92d6070ca069aa112ed46f64ba97ab323d3b6e76d8ed52379647e4b9991f12e24bece0e897535660bdcd81c96f2de26c0cc89896d29ae63c4ab052fb92e2647c4ba9ab325f65bc4d90826f12e625bc1c880752d323b04ddf991f386225d4d5989712032010cad9991f360625caad9c96d2b6665c4ba38e99050e23fc81c9bf71d6669dcc928ebaa5f71e0ce009af592e21e0c47f991309d66bd2dfbc96f2de26fdc97d93911d393aee75d92faad3370c4c8f8973037a6c0c4b65c31b86261a4c8f896b286225d4d5989710f065e24bad93d32d3170c6c8f896b28626c84b78896f12ea6acc80c9bbf04de25cc03a839100863b04e188e391c7638f4c408f7f2b125134cce8eb31cb269dca5d8f7b1cee39c473c974f306245b4d9596b520c66cf4bc398d52cb269ec4b694f7312e3af49434f7f92de25ccb788391364201d4c8f98811c7a38ec7bf826f1d826efc4ba9ab312e240640219b030f0646bc4b6976122da5e9c89c958f1cd26c8cd3b94bb1ef6417c8e08e611d8e7004440855337a264944219c5125f65d6c8ef5c51b8a225e28e0d1c112f170c64b5991f2de2) (ReplayFast.packedGroup 6 0x6f41348075041645b4ba79063016e5f84baa98bd12d26a5ca505431ade23c44b29896d286215b405b97b1108622044b857b192e25e244bb845f2f125bc4b29896d286202dc788856d12ea5ec4aba8881108e1c64a20858909d65d2ca0f965f27a666c4bad9c1d015e02cc03a8269370a6bc44b4921728fa25bc86b971325465f2cc7f5af1ade25e2403a826935e25e84a33988aa8635e24b78965312ea5ec4aba896d212601d478881bd04d2492c8ee82150432085c105916d28627074a9993d3348e159c27289711102597ca209a51245225dc7df9b8535ce1844baa89692c9a211cd789497318d50c6b7897892ca625b484981bd04d225d4bd8924b042a55d4a18983133064c3cd2086af28aa25c2c0edab512e93c463c18970aac35e24b7883912ca625b403a957504d2010cab09a510aa65102939d2732de15e26bc48f11303a5b044b85789ade25e244ba9c491e22159c4b5981d2ca615b4b27826930d24bf4a1899832142400c4b789770822158cd23970b12e6424c2a98e812ae24bfcc32916d143e598472e9bdd2a6a502c758990127ee566c73283e9033e4a32801d6f11e2215b4b27826930d2159c2b1896b12ea691c7408553303a55c497f9865212645b4b858973143e598472e900337b955c64ba896b303a50c4cc185632ae261744b858698ace158cc0e896b286261a4b7b5c4992d65ec6bd891bcaf1325c4b7889751e2225acbd889732f12712438c981d2c9e426cc788f4b2d2d5e26c0e896b28625e24b78896f1e227124be2897319623414b298c2b2c9e424c5f48b2b29564e047699485202a6e845fe947b176260743bc92ff10c22c5ca5298b12a864014dc093612df234f47f48fa500ea55bca9a92b31fbe367447595450c26217c429896b2862496c1349869211242841039b711f0a418cbe092111e0244e4e1689751b1258d47b48b9d267e617cb3e9aa523a26474c284f01ade225ac788896f389260743bc92ff10a650c492d885f2a86184caa2908936e25f049088f011992593c13490932f8a25cc03a956f30d2081c6588d052ca630ac5f48b2b29564e047699485202a6e845fe947b1762218458b94a531624014dc093612df234f47f48fa52a6a43bc68b98c7253e5334dee81851c9e57c2bc4d78912e94016b7888eb0c263c44e24981d0ef24bfc42f885310c25f144b9956f2a6a593c8498075237a25aca18925b0e3209a4802852f10fa581c9d698c7253e533492c94fd2f8261a487a820737ba418c0c28f8d24da193ca775543ade2593c7888bb117fa424c5f49c4916563b4ca3d9653185652ac9c09485202a4d844b797c519623414dd0981d0ef24bfc4308b17294a62c4b7c89732ade54d403a8d3d04d225aca188969173e25d4e16954332ae6a94bc4923d339e36247f4937f265e3c44e24981d0ef24bfc42f97c512e625ac38c8d3d2f7218b42b384e528da64746ce957732f54cbe8508f8522724cbcacb597bb2f6531ad52d6f138922cacb27909337422ff4a529aa523a53c464b58f11237a5ec44ba4f119e2225c2c7fd22931fd7126b789c49303a593c8498269360a25cc03a956f2bfa48f44ba556fb03a25aca18916d2ade25d2d82c96b2f6225d2e24dc4912d65ec44ba5c4992ea5bc48de89732c9e02a4e249b05236a39241348075205a46dcc63981d090a25acab890891ca221149cb9bd724c61cd47f88970b7af46dc4738974a72f5bc49148577272d6c16c0e896b2862660c4ba51b5ade2593c8de89732ca646d417c9b0530d225aca189bd6a36b46f4c0e896b286246d487d998312e946d6b78964f015225cc13480751c9240b48db98c7303a46d44b8876f21a146d68da96f112e6593c05491bd389209a403a8e49205a46dcc6389751f0a594cb27981d12d650c491e99832e7a55c484490a112d2394426688ef24c63f7cb378976a36b5bc44b9964f015246d472193af237a594c13480751c9240b48db98c72b5a68dc8388f7b12ee25c483990f6a1f75bc4b29964f015209a4c3483f521f54ebeb7891bd12e64ebcdab4e43ade246f44b996531c86071cd824e4992ea5bc48de89732c9e02a4b298f8d1c9271248db8d05303a09a491e924b1c7e34f49b18fe912e25bc4b27828b176225acc0e9431330655c48448e512ca602a491e8fb1185632c4849807517d26e845fe90352fd258ac80a947b2a46605c5cf9bdf307e62c4dc08fdb22e2546a9b1d6f1237a593c0549653303a48f47d8826924960a2c8db896b2862660cab890891ca238fc9b18d3d26fa39348db9c492c9e607491e8e3f237a34144b989712de26074b27923d212602a4b298d3d04d2492c1458bb112d650c4cc1908918566e845fe90352c5648d45cf9bdf307e3fc48b893f4aa475bc4b27828b2ca630aca91981d21262fa45fe982731626e04ce78879217e474cac88b172d0a6154c9198c4a6c75bc44b9964f2ca630ace248cb121262fa49b19373176243bc7c68e49236e01d46829ba117fa25ac4b890352fd258ac80a947b2e5e6bdcc1f982737be605c5cf523592d66074a1899832ae2422472895c89c7f5bc48de89730152594c03a8381090a0bdc1d08e3f246a0de2c0bd6f12c9e02a4134896b302e52f4c5b92c32086134c07e98c7244139367268e491b126564902917aabe35bc4b298c2b2c9e6e845ce8bfd2be2609ca6999291a3e)) (q (ReplayFast.packedGroup 4 0x3d24d7f978f235155d6bc496f12aea25b40de8fa72eaa6b9cc7d53d3ade23c44b29896d0ada02dc42156e3adc64f4cbad89711fe25bc4a0d856d2ca65b8ccd891bd12e2597c47f84eb12da02dca188f11382260744ba92ef2b9225a27f8c96f1fe225d2a0dc9752dc65d6c9e9941b12ee4e447f88970a7235e24b789653336246f4aba896d04d206f492591dd27a65d6c9c8807512de59341c895f31eee3e0ca969b4ca8375e24b7896e3336246f4b29896d037a09a4925807528365b8c9e989752eb63fc44b8541b92de0e44a0d966d00725b1cd2895a2adc725d4bc496f12ca625b4b71822b037a70f405b83813682424cbf089712a0a25a2849d6f12f126accb29896d212601d478881bd04d246f4bd5916f29ee6c249399bcf1d5a397cbbb5c3db5663c44e1e97892de26accb29896d272250c478889712b926ad4a9a8968b87b5eac8b788e912d225c4e1e9b02aa6b5bc478895352ca625b403a8269110263c4e0096892cc2503cd848f771f0a6082b71c97735665bc4bc4965312da06f4a1896e312e213acd7a96f12f12594c4b681bd12e222041348f112a6a45b44219c012d1215b473291dd21365e24b78965312da25c4a189ab5272225a4ab0940f12de3ddc7c28ff0b5eb5124d7a983331e218bc2b19168a2db5bc4bc4896d2126) (q (ReplayFast.packedGroup 2 0x25bc1c1970b22de184ca2b862f29ee6c244b483732c0a49cc756960d1e5e25c2b85d9b1289225c2bd5d7ab336366c44408970b3635bc4bc496e312e666c4788965312ea5c2cd599451380e25b40de826927a644ac92591dd2aea154cde099372656426c4b8532baf125bc44b681bd12d2057c021932b0802) (ReplayFast.packedGroup 1 0x3c44b71897333625e244b88975311a60cca2493a71dea3f6abc4c9752f125bc4b29896d016e66c4b7189731e2206f41349ab32f56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008000000000080008000000000000010008040000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008000000000080008000000000000010008040000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000000000080008000000000000010008040000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 78, 87, 100, 159, 175, 219, 230, 235, 250] 0x400084008000000000080008000000000000010008040000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
