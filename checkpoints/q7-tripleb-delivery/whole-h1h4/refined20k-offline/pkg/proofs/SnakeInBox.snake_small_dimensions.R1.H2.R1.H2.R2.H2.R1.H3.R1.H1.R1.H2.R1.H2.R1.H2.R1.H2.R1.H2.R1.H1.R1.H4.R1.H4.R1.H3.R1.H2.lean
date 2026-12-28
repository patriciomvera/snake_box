import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd43a6)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11b806)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11e635270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x72064)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc758730c)) (leaf 0x1e62ec59833)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12be50278)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 121, 25] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023f470881)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xba15422815) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125643484)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c728e3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x101dfc260)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x109e0c264)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf15db256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbc5712e0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11462126a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x104177) (leaf 0x12fe5827a)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x114a27)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x10e615428)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13b8c6)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeadce252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb355f2bc)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11a62d26e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xd2d9e33a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124898)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1328b4)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b826)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11fe3846e)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12de54278)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdd5b3364)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10d613424)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x5)) (.fork (leaf 0x1ba2744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12d8aa)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x126645488)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1298a2)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11862926c)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 33 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdb5af24a)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e264)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12c828)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11d80a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a844)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x144858))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11562326a)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e899) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xffdf83ee)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe0dba24c)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfadee25c)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11f88e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x129e4c276)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427811) (leaf 0xecdd2254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb5563234)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11c63126e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x15a29416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1376674cc)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x107607262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d53a8)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf24e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7506a)) (.fork (leaf 0x14227c4b81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x12ce52278)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdcdb2362)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c470881)) (.fork (leaf 0x1422744d895) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x125e44486)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe7dc838e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11762744c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1025fd3f8)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x104a07) (leaf 0x133e604be)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf1ddc3b6)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbd5732e4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x122e3e272)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114e2226a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11620c05803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121812)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 18 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe05b924c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x175ee42a2))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1348b8)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e82c)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc4d82302)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276)) (leaf 0x1ca38c52865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a824)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb4561234)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11b62f26e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0d416825)) (.fork (leaf 0x1c629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1318b2)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123896)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x136e664ca)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239454869)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2b452825) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10960b264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf05d9256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c124e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x113e2026a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13d8ca)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10de14426)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc357f23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e4648a)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141f5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe9dcc252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb255d2b8)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13783e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf3de0258)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbf57723a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x124e42274)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x117195) (leaf 0x147e88288))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13683c)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12222408809)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x130830)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xce595242)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x132e5e27c)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12789e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x6a054)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc6d8623e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13c848)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc214426849) (leaf 0xed5d33a4)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb6565234)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106605262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x137e684ce)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a29451825) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x106e0640a)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee5d5254)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762bc558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x73066)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12c651278)) (leaf 0x1ea3b4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdcdb224a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac33863)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ce12266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e470881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf55e3258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x125e44274)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1622bc5382f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x133e6027c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x109e0c416)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf1ddc256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbcd722e2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12263d272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c678c7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x114621440)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcbd9031e)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13065927a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2023c4748d1)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22e454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x134838)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4581300)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x128649276)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11a804)) (.fork (leaf 0x17e2bc5388f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11ae2e26e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x123816)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x136e6627e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd7da8248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd219431825) (leaf 0x108e0a264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x139842)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe3dc037e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17a6ed5d8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11361f26a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x610a212422843084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc9d8c240)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13d84a)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12681c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14266)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x85)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126e46274)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ae27c4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe95cb252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1de2c45782f) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x118e2a26c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12c8a8)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d88a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13a8c4)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622bc5588f) (leaf 0x17e6f55e8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x115623444)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1005f93f0)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcdd94242)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13e8cc)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12781e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc658523e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xed5d3254)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb5d64234)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x138840)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xea1941a825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105e04406)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd4da2342)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x137e6827e)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x124818)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10760740c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeedd63aa)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf37c)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x179eec5d6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12d653278)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 57 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b324a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x126645274)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x129822)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1de2fc588af) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x117e2826c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x102dfe260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12589a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10a60d418)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf25dd256)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbdd742e6)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12363f272)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def45e6))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x114e22442)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe05b9370)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc568ab) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5b036)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12e8ac)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f80e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x12964b276)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12a8a4)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb4d62234)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11be3026e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xda19416825)) (.fork (leaf 0x1c62ac51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105603262)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd45a1246)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13766727e)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x109145) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20230440841)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10960b414)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62744d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf0dda256)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbbd702de)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12163b272)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee5da))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x12f65727a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10e615266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x87)) (.fork (leaf 0x17a2844e88d) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf85e925a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1181f5)) (.fork (leaf 0x13225c4a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea5cd252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb2d5e2ba)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1378be)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13f84e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdc5b124a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1338b6)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbfd782ee)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x125643274)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe75c7250)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1308b0)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f27c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x6b056)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc758723e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13c8c8)) (leaf 0x1ea3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xeddd4254)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb6d66234)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11de34270)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106605408)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3344)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13866927e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1944363459791820c6c191808706aa0f522cac8b710f617122c4c3ed0b6213fc27c458781ea0d122bfc8b701d206822b8c5170af915be45f865b0e6d156e39f89550e79154645f88770dd61cda2a0c7a90f560f4a299c6d30d9a0f9a298c877118d12ee25d88b08a5f1dec3c088d28a571d1c295452d8a221c84295c74b07cd12fe25f88b08a53145c3d584f88a4f161c49f85808a4b242c2e1452390ee22fa290c6e90dda0f4a28fc8b7034224040ce451d85fe1e9c460451980fa22dc43d88be8a2322f438e82a90e4113de148828d075d13d6135827107a913ce6be8d8c887f10fc5cb44d5887e2e52267c43f1725132e21f8b90899310fc5c740a7814e2a92262c0a7154512f60538aa0895f029c54f44ad814e2a72200c401152d12ae2008a92893f1004548449b88022a3a24bc401151910162028a72891f10145384489880a29ba241c40514d911fe2028a6a88fb002c531447b886a284223cc435141d11de21a8a0c88eb10d450544738812280a238c17313d911be0b989ea884f109c4ed446b884e2762218c431139910e621889ca880726f421c8403135d11a621c89aa88c722ac32340fb915a03ea071c8a901c502064568080807b22a401e420984121914460445d918621dc32e87de88b7161c499858488b3144c2c244498b16141c2a94441816a22ca21fcb8b00022e3207cc8ad01ee03e2014c8b3016200a405b443d883610ee0958554886f22ec127804104ad10ce2a9892d0aa110864f189e500eb116403a88bc883b11ac45f440594ce0fb4534440195122a2c07bc51d0a3e22dc07b88c287ff029c5638ac9156a2ac45518a9514fe0ff653a88f914ed0fee5538aa90a75029e54c83f11535028624b80a11171029651d80a51479002e0058a4d147628f40bc800b081210d452680a714022844511800b149e28ac51a4179942a23c450b40a7947a28ec4f988ed13e9002e21d80a7086a284c2048a05086627c421389e102f20ff41ff8401080a0fec0058d8b1b1225c2005c00b12fd0fee1fd898c880b10744cb4401880a26921ffc40113690ff61fe89c482f310844e940a7886a10240b984270862289c5148a15142e28445008a0313e627d44f689db139a029c20183ff135a26bc4d4899d02f2266a053c9bd136e26e40538436887728ac51c4439887226641f4899a88730ffc4ce4437899222ca21aca0707de2822204c173086627ba0b9c435086e102420183ff137e27044dc89ad135e26a44ce8173133510de21889ce886b109c4ee4433886610c421089d08867109c4ef4431938e000c4e4442793aa0fac4eb442187fa10244e143fd88020ff44d94401880a10044d14405883a10144ca441d883a10846c48d8712dd1086005897c883b0fec4c5440987fa100c4d843fd88020ff44d04401880a10044c94405880a10246c38d8512d91026005897a880b0fec4c4440387fa0ffc4cf43fd88020ff44c844018802100c6c28d8312d5100e005897888030fec4c343ff87fa263c1ff84011b0235fc4b34401801625d21ffc3fb13050ff61fe83ff1b0636044b443ff801625da1fec98507f722b44c0400b915225ca004c0091256002a1fcc0091252002a1fbc009124e002a1fac009124a002a1f9c009123e002a003c009121e002a002c00511c6001a1f8c00511c2001a1f7c00511be001a001c00511ba001a000c00111b6000a1f6c00111b2000a1f5c00111ae000a1f4c00111aa000a1f3c8af1156233a1eac8ad115223321e9c8ab115e232a1d7c8a9115a23221d5c00b114e00221d4c00b114a00221d3c00b114600221c8c00b1142002219ec89b00150cee445800a864f22240054309910e002a177c83300150bb63cb800a85d719c400342e98cde001a15ec66d000d0ade3358006855319a400342a78cc6001a14ac661000d08ae31580028453189c00142278a62001a112c52d000d088e2958006844314a4003421f8a4e001a10ec523000d086e2908006843313d4001420f89e6000a106c47f000d07ce23e800683e311ec00341ef88f2001a0f6c477000d07ae23a800683d311c400341e588de001a0e6c441000d072621f8006837f10f400341bd8876001a0dcc439000d06d621b8006836710cc00341938862001a0bcc405000505ce201800282df001c1ff800482d3001c1fe800482cf001c1fd800482b3001c1fc800482ab001c1fb80048293000c1fa80008273000c1f98000826f000c1f88000826b000c1f780008267000c1f680008263000c1f58000825f0f9c004411b87aa002208bc3d30011044e1768008820f0bac004410584520012081c22700090406112800481ff088c00240eb8442001206fc21f000902f610d800481330864002409783e6000204ac1f10001024e0f78000812307b4000408f83d60002046c1e90001022e0f280088113041c00240878206001203cc101000901a607f800480cf025c0024065812a0012031c09300090186047800480bf0234002405d8112001202dc06900010166033800480af0194002405580c60012020c061000900ee02f800480730174002402b80b20012014c0570009009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801d000d0066002801b000d004e0028019000d004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x248c0b684b7096a065440c88c11042207c40988bf0a6e17dc1f4800f0b1a162c2a4852d0cae19441e983e70b7a13e4272820d03e6179c286873d0c221bac41b88d3117a0fdc1cb83591119065622d85830aaa175c30486110c0e0bb432b86af0d620f4c35484fb0ad505fe45d88b100ea06041ec8d6d07c635941ee8d33118e0f845a48ca1192a2fbc6ba8b6d188a22fc63785f716be14dc5ec8bcb1a2215342a7858d0b22162c67f8b7d1a522e1426a8bad0ab212d404288c119820bcc6578195010a230417988bb19fe162c2c68d1116da311445f85f700ea2f641ce839306ea06bc0bf86eb0a56255c39e86a110f615aa0d7ccc105e632bc61888bd0b2234a42c68b7d1ada35945a48ca1192a2fbc6ba8b5f073a0e4c1ba8d1d072e0cbc1a9835906560ca466b8d5d11a233b45d78d51035e2eec59e8bc916a22f5c5b38beb16ea2ffc5c18c15099e30ac5d48c41177231545e38bd517ce2fec6088c27187a31446368c7f1922327c6568cbd19a2339c67d8d0b1a3234946988d3d11d233046578d410636353414e8d5918b2358c6338d6918f635cc6478d7b193a13cc6558d79197635c46668d6719c6358467b83a31aa9065668d837d0b42316c175865d0cae194432f8cd707a60f9c5d784ff0b7a07cc5dd8b0915ea179c59a8bc9161a2bdc3048b3d17ae2c2c58f8b5117d62c945908b6717fe2ce459b8b75182a2d345a58b8318562d8c5b084cf16e62dc45d48b8116fe2ee426584c9178e2e945d08bd5176e2ed45f38bc517862fec5e98bd118222f8c5ef8c2717ee2fcc6218c0d181231546118c1f18d630fc61d8c7f18a231346488c6718c6327c63d8c77195a323c6468cbd193a326c6688cab1952339c65d8cb9199a33246718cdf19fa33e46858d071a32345c6928d231a6234bc69e8d391a9e06541878d411a92356c2d142ed918e22fc17582ed0a1a234c39b83270dfe212410c83d28a5b22fc175852d05da14320b6c8191182208429b85f70ee21a2c34988bd0d920e5c32b835307a623442de80070bce18240b64195869606541a745a386a60d646ae8ced1ac633cc6b48d031ae634546bd8d2109e634b46bc8d371ae235146b38d571ac1168645d820d0a660f9c15486a08ad702040b6831e8ab3231c45f876d0eee143429686570ca20f4c1f385bd043217842f388491082129c308872911a60cee19d84808a5b22fc39b86ff07a616f42f385670aca0642286c87110ea234a21ec67507af195c35f43a39a0e352468b8d391a4634ba1cbc31f122a0c820f3c2a907cd05fe04288c1117e14dc03a88bb0d461a94299820d05d61abc2be860902da020418e83bd02fe05ec0f388d08103082c040416d86a60cb419488d10346079c0b6819e85d722fc39f895f0e710a8617583e6835f2ccc0d78b34852f01fc45f423391621104307848707c20f8c2f141c181ea0e6c0a241918d82255c35f4181916217dc2d3417d9032208411988c081fb18fc42d87ce81f714b445e4085917614041e986750c6a1a8a041c8c30a82117200ac8c5002a020c04283e1117103e66b18d551ad235846b98d671af635c46bc84f281cb15342ac854a810b22dc30c88b10bee14dc1ee88c70b6e07041f185e68107005445b817102fa22c401280230ad617dc29b8609118a0f8407240178b6e179a00ac015005e03840c0817702e205f423688b100ea00c445d8039007600cc0018025004e008401188eb117e15ac2fb8537118a153421e8083103220842c6858b0aba23040f38017116217dc4628537117e00e4010802307d2003428d8517033e220c1f083dd07c6231c2f185c3090e0f4c220865b0dfe0b9c39b401791860bcc2d08393072e0f841ee83e307b2231c2f18017090e23441708440810700bc070818102ee05f44588075006222ec01c803b0066000c01280270042008c2fb85370a9a10f440c88210b1a162c46081e700fe0bcc2d08393072e0f841ee83e307b2231c00b88d105c21104243860f0bc5005e460807507ee0f1c1a9832307ae0a74040401581f2005407b80130032003c0068017006222ec01788b10bee038401985370a9a2064460843d0b16163441080750b4e231407b818102ee05f423680390076000c0128027004606440ca81e7117e01fc17985a107260e5c19683dd07b20c8c4638081053a0a8414b82d505c2020a00bc0fb01fa005c04285a281f303e445c41c78e0a0f4a07cc3e1118903961ee83e30bce038e2db88c6810723441fb83d6810322f437587710a561904391407f918620a446188b1118a0fa400683dd118e170c2a0845c802b03840b8817d08da009401181c7116201d40be8171002a03dc012802303ba01fc07a856b005e00c445d88b1006617dc1d188c1103214dc2a64015916200bc2fb8031117600cc00c8013004a009c007800d0102020c0428015002e039407e80e301f223fc29b85a081c3038428688c088db01fc45b846d117d071e45c81d9038d16562db85948ad7071c45c43a3918a00bc45880330bee22fc0128027074622c42fb83870a6e15321d1c3a306fa14dc21e856b0b750e8e46183e9001a0e8c1ee88c708ba15042e1c701091a16fc22245bb85f20bfc2d9c45d118d16c633a86330d45169e4588765092a12da2d1c8b7117e11b404045a18a9a2084462823385e60df2116c233045a0eba2cec3e70a66) (ReplayFast.packedGroup 6 0x1bac6a98b3d117a30c45a883c318822d9c62a8b7518d62e0c63f84cf19222ea464f8bb9195a2f1c65e8bd519a22f9c6738bfb19f630446858c271a3230f46928c511a62319c69e8c7b1a9a323c6ac8c9d1ac632ac6b48cbb1ae633346bd8ce309e633dc6bc8d071ae2345c6b38d231ac234bc6aa8d391a910bb645f84e5041a143439e4223917214dc296855508b6175c30882ec810314546b288b90bee2d7c29b8b49190a05fc64a8c45117e22ec0d78ab517b2006c5de80030a9206542a7808519fe16341108591118233045be85a11a520bcc1d6808118b60bac6578b990ca2197432b865f0446335c1d183d3175e2cd457a85e709fe140c57e86090ace15a45848a75162e2c7c68e8acb162229e45988b2b159e2c9c24b8b4516822b8c59e84ad16b22d5457c8b5115562dac5b48b0d16ce2ae45bc8b7716462dd45668b87170a2ce45c18ae1087e13545a684cf15ee2eac5d38b6317462c2c5dd8bb916e62edc5908bc9178e2e045e28b3717ae2f542658bd316962fac5f38b9f17c62d845ff8bfb176a2fdc5b88c1518222f0c6068b7f1856309c5e88c230992310c5ef8c3f173a31545f98c51176631ac6048c67178231fc60f8c7b179e324461d8c8f17ba327c6268c9d17e232b46318cab180e32f463b8cbb183a33446468ccd186e339c64d8ce3189233ec6548cf718be342c65c8d0718e634646648d171912349466f8d23193234c46798d2f194e34f46818d39196a34546a78cc51a42336c6968cef1a6e34046a58d131ab6347c6b18d2b1ad234d46b98d471af6355c2ca84f28b0b35441e58d528acb22f43a982b1122a0aca2acc6d10a1903e628a8b5916aa2dac5b48b7916ee2e1c5c2843f09aa2eac5d38bbb17722f245e38bd716a22f545f58b6717ce2d345ff8b7517f62d8c60a8b8318222dcc2678c2d17022e8c62084cb176e31545cf8bc518d62ed45e98c7f17862f8c6488bd117ee327c5ef8c0d195a2fcc6148cbd181230f46688c2518a2339c61c8c6719f6313463d8d0b18c6323c68c8c77193a34946468cab1a62326c65d8ca9199a32e46718cc919ee337c6838cf31a2e340c6918d151a5e348469f8d2d1a9a34ec07c41e783e2079a1ffc3e70a6619d431786a68677162c27d8554861f14dc303858d0b09063e1f488bf0f1a05fc0198031117600bc1ee88b1004a009c0018013001a1db43bb82e307c20f8c45c85f70b8614dc0c788130d161a4c0be856b073a194432b83ff07460f4c2f385e10c22181c2b284a70a1a234c2aa830f0e52086427d884906760f9a187c8bf0e7a0c9c423418f917214dc2fb8003002606542a7858d044216442ac417f917e230c0c7865d10ee05fc18745a38b1a1644469439387ea0e4a1d6cceb06b233b21c9c37f06a20e4c1d645959af235846b38d70878735041e18d428ad71b2449986c68ac3197439b454991761a8c4ab86a08a2b35741fb8d5e88e3146c3ef443d843608742a54015802a23141f088b8802b22c400a88b3083a1e54107c8b3085a083a1ffc68b0d261b0a1d1c5bf0b7a0f4a1bac54110810cae28d85c486531c0419442e58bc625342f4429d91761b4440986a4841f22cc3078487099903e66ac8d4901f106be68788211a2105b60d788b080ff22c42fb8487096d005646288b107ba231c01c80230042083c458807507ba231c03f801508da02ac45f80e50f1a009401d812f116201d40178031117600e4019802707d200341f083dd05c60b841f183d91172231c2e182e510321a2c34988c102da24fc14e416d918605f4179839d072605b4364832b116d083e10788eb116e1864119c3e107c622e42fb80178a6e005a107c8b107c222e42fb85370465039645f878d005e00c445d88b10066009401383e9002200341f088b90bee170c29b80e511320b8c18788c302fa0e7410788b9117e19d437f86570d921afc39b868d0ae618b441d85e6841f0f4c2de820f0bce15742aa430f861e22fa195c6570a2a0f4a14ec65d0d9103963c688b10bee12dc17180e5041e14dc246829d0a9d0ca637f83d2861f145c43b865d07a61bfc39b42e587d200342fb85370b8603942a7820f053b15842af843d07a5088e0f9822307cd0a5e36786d111a507062d888ba835f12dc49c84b480ff01fc1f088b8832b15344a0854a831f22fc46188290cba21dc041817f8e021cda03fc07f116e182423688bf02fe0f74463417f8b2a22da03fc033006222ec01788b100ea17dc5af853700762b740128aa70072294423e84050046285401089b7080610c4213847108e611ec5118a2b146a10844f489ff08f2287c5198a4b14be123c5438401014e2acc4d48469137610e423589e713f611dc50d8a2f148e296c2448a8507fe2ad425584c515622b0c56d8aef08da27d44fb8475143228b45218a5709062a0424f84bd155e2afc56c8aeb160e005453a8a7b093612bc5568abb15aa2b9c5818b1b0082300c00d8bbd0006004c01383e9001a23ac45f8b6d046602b417282e305ce0b8451e8a3f14aa11fc53c8497095a2aac55c8ad115c62bfc58b8b3102fe008401d8025038201fa0bfcacb159a2b8457d8b13165a2d1c14b817f164e2ca458f8b0f031e2bcc57b417f96862d6c5b58b7907c20f741f183d9058a0b2c5a488c7190630645aa85c316d22ddc5c4843f02fe204c40f8819104205f4460839d0726))) (q (q (ReplayFast.packedGroup 6 0xbe33e83d2802b2314458801507c2008e45c85f7031d00866a08d430786218c45e4015918a22c401180210072005405c88b3016a23ac45b847d0465005e45c85f71132005a00ac8c507c2005445888b90bee063a013c8b90c1616dc2f24015918a0f841f480230042009c01280391162005401888bb005e20840f188b30176206446088c5103e204c09780410076000c00888b90bee14dc44c861305ca179c24685b70746170445b82e707b20b8c17081d1117e05fc33a86570dfe05f41c9856b105e234434686cf07ee0f1c0d4862d033620ec07b8565061e234a254c8c307320df20f1c8b30176231428a85a703c622dc45c85b70bee226445f85e710f614f419483dd1082173428e88c307360df21ffc5f70bc100be01788c5116217dc1f088b8805f00bc458818f07c223120f0c7570ea60f9a0c7c8b90a6e121c30782e481570f04157403387fe22ea017c033005e22c446280ab0b160f8445c85f70c2d02ae0118021007222c400a88c5116602ec30c8031117600bc1f480230042000c01980391162005446288b3017615840f088b90bee14dc44c856d0a9e0b942f3858d0b220e8c33a82e7117e195c37f856b0d9e14cc05588bf006222ec45887770952063c28685fa8157156405584b48c3322dc30c82328c2f14dc2a745fb83d61d022e6c8b3017614542d381e3116e22e443c85f70b6e226445f85e50bce123429e85410b930ca442045c78e7622fa2e2cae315f1168659981ab166908a63a089370e7502e605c88b283cb22e429b85e8815702ac45f88bb0a921e34317822903ca0f9a2acc8bf117615242d0878d0ab1170e39288bc8b63197441481908ab318bc2ac8229917e195c114873e8b4322c405585a1096916ae32e88290fd5169e45981d90175165629e85898a0213e22c2c8c310ee15043f1456d85c622ca2b3cd2707ea34a22b2c893113d158645981d5017515660f483e682ff22fc461817f1052197443b854101061fa428b851306521d04150c1eb054114b66758ced0ffe20041f340e5917e197443b80e48a2b22cc0ee80ba8a0702ec45944b387ce18ec392447d8c2e18642204473916623ac05a446d908a2534425441d88da1074459445b98563102228cca107e6328a175cd5505d50cee31f88c0865722cc0ec80b485db14546b142eb8a2a3582162c7ef0fda234a15bc791117d099629a85170b11088e3f288c2844322ec15b82e90d41086e2af856d0a9d082e45885f7090e12e20f9c20b0c8623020f7c54f044215320d7c8c30fc225943f240ab83e202ac1f340ad90ee158200ac8c5002a22fc3c880ad083a22c41f0820f117103e611382250a9503961948736815722ec0f382bd0d4102162d584f8802b005446283dd118d0206440832a802b00ec56e802f156a0094553803914a211f42028a2b00462854458842108de11cc23d8a23146a00844db84030862109c4f489ff08f2287c5198a4b14be123c5438401014e2acc5638033135211a44dd843908d6279c4fd8477143628bc5238a5b09122a1425584c515622b0c56d8aef147a290452b84831502127c25e8aaf157e2b645758b07116611b44fa89f708ea28645168a3f14aa11fc53e849b095e2ab455d8ad515ce2c0c58d80ab002a00c4020802707d2020446288bf0f1a32545b68c45117606bc5ec8c0315ba22c45e5801b177a000c0bf812f1aea021445f878d096612a43b6877705c60f841f188b90a6e0b942f086070b7a0e8c19486570cea1cdc2ac856a810b32141f088b9169217dc44c853716be35940428813103e20640be8d291ade33fc4608cc107360e744918265075a2b2c68e8caf17de2b3c5718aff162e2cc417082cd058a0b2c6508c6f01ca194432e86570cbe335c1d18baf15ea17842f38af9091a18243038b1307a622dc58f8b7d165a2c9c19d8b4716860f9c0f881ef08a2114c62d8b35161222f46188b3d161a0f0c1e08b23055e2ce41058b9b0b0a03e2072c2eb03e20bac29b88bf058a0b2c072858b06761554194821b0e6e0c3c28687450ea222f41e082b081cb14ac2b283e6810b22e429b85f7117e1e340ca854f0a9208840f382eb0ca20f9c2298447117a021446083c104160b1416582ae810300ec56e802f156a0094553803914a211f42028a2b00462854458842108de11cc23d8a23146a00844db84030862109c4f489ff08f2287c5198a4b14be123c5438401014e2acc5638033135211a44dd843908d6279c4fd8477143628bc5238a5b09122a1425584c515622b0c56d8aef147a290452b84831502127c25e8aaf157e2b645758b07116611b44fa89f708ea28645168a3f14aa11fc53e849b095e2ab455d8ad515ce2c0c58d80ab118a145445f878d192a04bc6ba8b6d188a00c445d802f035e2f640208c0300762b744588025154e009c5e5803300362ef400183e9001a0f74699817f031e321407283e111722d242fb81811132170c29b8b5f096e12d46378d6505c60b8416583d917de328460c8d6d0102204c40f881902fa34a467f88c119820e6c1ce8923075a2b2c68e8caf159e2b8c57f8b1716620c3c5be82230ca2197432b865f19ae0e8c1e98baf15ea179c57c860916262c7c5968b27168e2d0c5ac8b5516d62da45bc8b77170e2e1421f84d5175a2eec5e48bd717d62ffc60a8c2b06760f9c27281f3041a0bb42868b3518b6) (ReplayFast.packedGroup 6 0xc1c46182ff0f42230212bcd1b073a34720fac78d117d02f600088bb04ae10dc05e81f4857f0edc1e283c1057d01a603488b68ab30fac03e8558819b0fb408e80ef0199188e00086810cb218b2310c58b0c4d18762c78628880b217420245c187d618822b6c1a501ae15b42b2458987da1622097c8c106ae04ba1c3c5c1118d078e45b80e9070d071e3f687ef03c6071a05ac8b1091a02d22c3c877118621ec43e8587116d16ee17985ba8a530fb429444b9916212e449a84be80131874004882d0f26227a239c47301710e5e1cb88c084cb1eac13242e585ca22e204dc3ef01350d161a288c2800f001c31142af855e22f239bc0010c590fd61fa88348e6b1f4446047338fc2230a394c7e911851c963f188c28e471f7c46147218fce230a25bc4b7116112d625a88b08e3f12e445845e58bca22e22f0c5e1117112061f784808e3b1c8c45e471b8e7222fa382c741117d1bce38f88bc8dd300040fa46e78e4222f2221c00308851aae35588ba8d531aa445d431b863623021f9c3ed01990ab615688bc85630ac445e42b5856a22f2178c3f305e10ace15988bc80d70fac035424f849e22ea370c3e90059093612688ba86470c8c46043198632230218fc31f11810c7618e88c086430c844604347868e230a1a7c34f11850d361a688c286970d2c461410987e204221bec37d118913e61f684f88337066c45b419d833a22da0ccc199116d067e0cf88b68dbb095c45d425584aa22ea128c25111751a8635088ba8daf1f5c46046a38d4622ea1fcc3f911391b4639e88be8d9f1cdc45f46c7908a231a35dc849118d1ae6004889e8d63210446345e78bce22e2337c7cd118117a642588c68bc7211c463455b9086231a059c0b3116502c605888b289a7134c45944cd8ab622fa222c3eb0889122626688b288ef17a445c44318bc622e21afc5df11710d6e1ad835f11a105e624488b102f2296c5158a5114a6297427088b3147a29045178431142a028450b41798cde11dc51e8a3b145628bc0bc843083c331640f08c5a8d5f22e42f089450bc91ab645c85f700611a9e46388790b6e185a352c09f013a0eba34ac8bf0cba1542105c8b10832082a349c8b303ba0134058468b95ba164c56f40fd81fa230233dc2fd075d02de05b88b2880f0fa433c842b080d11662c58458843b149c10e858f07cd19ce462891b06f919a633489ba88ef11dc522402180423532338c0211a9119be23b8a46884310844f346638cc627da2b0c1a7034a22ec1ea82010ac2095a336cc0304e630122e5cb330b962cd2335cc590e9a316a30dc59f02b60f9c309c00507a913065b781d716d911e65a08b4316662cd4593890d163d11be60186d51809094e12988ba886b183c2ef439d90560e744614409840a22f2202c8c110c2219445e820506351006460820507820c6a1fec7490e8a234a1a4c8c104020d5418f42bf908e1bac45e41db916e068c0cf41d78c2622e40eb81db116e186c4594173917606e40e486a0814f0afc3a688bc814b0d2446140a387d2101a005c3fd0cd6029c2008427150e101423c846f001605cc204843514c629445328a151456028c50b8a5313ca129445840a393d6280c0528a17142a294c52889f313ea028c26088b2814b28444fe8a0f144a28d40528a4888df11bc50f8a2b146511e65158479146a292c0058a648cd70fec55943fd95922b1c3358ab507f919ae2138a8309561314247c3fb1561109e247866b08ee292c2138479146d19ae5308477148a28ec51e8a5f14a623cc5284477884e28ac51944318806286a213c40308de2882201c4770cd619b421384310cd2100a336c42113d119ae33189f88cd326dc21789b887772dec0038b7c85cf2ef40028bbe847b2f2c1738bcb047a2f32173c8bb0cf62f3215bc2b71166324c1738c94856f324c15b8c9487730ee44608d0f103a34421dccd0f02fe3442010c0211a860eec6a04021918200846a183b91a81008601088c68ccf35b41fc8d6e88f735d40048d7688f311bc512847b0cc61024500446f88f2199c210846e8ccf198c4fe4421884222c232fc8bf175e197c5d84197832e22da332c8c105e6165a331c9f3083a27d2330ca5114a6191e27684e707cd19165fe8c111826300c6028bf7123a2fba321c40d096d18de1f3862b87de0f52314c4130aa9189e28985828c4b1b5c312436999d60da467646258dba0f9a310c6f7089a1112144c2890daa22ea1aecceb06ba33b230fc8c10fa625443ea45818e3622f210ec57d043a160230cc28b05020f5230bc8c71082257442441a1834222da1dcc3b909a323041ddc85f0776231a23ec8b309a211f42fdc4db07cd158645d81a3034a06a41ea827d0ac223422e6c15f02c20eba2d3c8bb04ae10dc4608323063604142d345c190b61e6c42545a7810e0f5205ec0bd07a90e261c0838911a1163632e87408adb23a40c54565834a035c0c6456191760e0413f82568ab30584035451d91820e1417d831a8a2b0d541ab83d488fb22cc26881e909990fde27a825087871c7445e42a1917e1d041508736870f06940cf4069832e0674034830f834e0f520f1c4e909d6234a0e3c7f30fde1fb43f883e709c61394469418f99d61fd4676417f870e2312097c0d9072d02ee27784f111a502d622684b680831c1c0e34031917214f42de85e0802b005446383dd1189)) (q (ReplayFast.packedGroup 6 0x193e406880b07cd18be317864f0e6d0a5615482950e090af615e82a70e0922be45e820908ae0f0a23ec9350b85108e45983e7084611f2456c65d0fd5206e40d817e8a172064285819482ff05fc460477983fa1dd610b86e885bf1dd43bc82df11751dd63ba88bc911b00d437046ab911a1aaa224c58b0a0e112449885548ca3162c1f341eb8d9e194438281eb07cd22ae67b8cf9075a335466f44039456100a454cbe317ed229e675880d19d9053656e814d15bd22964318322914711941e94229845222fa052c8c3014a245c1a648a196122c422e8cb330ba22cd244fc0dd064107c62e181f10785227631987368d871b0c4a986c491372e640f98b9a913321dc1e588c291232e641048b9a90c70d4c43144fb8e0a07ac36744f989f613e2446c9310d51222e21688b2911313e41e9488791660764058487d98a2319a439cb99040e2e6a328c8bf0ca21c1415e86c890df33346718cf690cb029c1ea486386a2234242fcb11164d113e22784448b6310b42d844b3917e14ac1f386510e09102e20580a288ab22f407d852b08aa12ca38ec52b07ce18ec38e44d39166136423084d2909722f431f8869078521164588771083222c422b85ff096d13462fb8844878b0f1426841c9839206f438f42078412081c45e4849873a0e8435f46398c72188a423c19b11fa0672422c5370bd5210e2df853d10620e8a420c35f1286179241bc40f014520d62a2854307a520ce08883ae8c9718c432587368a7b14fc29e83d290631044051410b875e173408540f181e20fca085c0d102160fca417c25112260952416c4371039162629e858890570ebc2e680cc904b1fc43f983e686030bfc1798301118221742ad482180ea22c233dc2fb0cf5077e0e781df11a1203e46080dd071e0814200892106311fee0fc86e88fd322ec01a87e88fef07f437440ef81de0fca0a5c14702960f523f4c8bb040a0e3c1274247848e09241d747e78f461e941e946418f46195c39b42098412190445d47e5917214dc2f985e68fc70e0c118837c8fc3230c1ea851501ce0d2a3cfccc519c11d166628cda897b32d464484bc8e83317c639473f8906313a39ecc35189d1cee61a8c488e73302460f4669847a2fca333cbdf17e513065ef8bf885cf1304173466396722d3232fcb3916a5192623f8b228c6f2c34591462d961a2ca21fdc3fb15f100b60168ad48c532aec56a461b805a2b3a2cacabb159d159e264874518c1132624187411895120e241873f186d120e234873d184111a61dd865f18150eee11e84c917e908f611e846909060eec5d0423d847a2f82234c50508d21cec5b24505895a1ce45a744ad892e19a459d449788fe199c592447f88fe198c587447f87f618b457d43fb845a12b4572422d805a125c568402d87720fec55e400d801e00341f4804f045a00b20bec17d11890a2e14586db0dc60a0431b43ed8b32055c30d40858a861e7c1f685170a0a0212210c3ed0f4a16f42ca43e5906219221e8c3e507a1100e2018a41084218a452c43b9880611fc2b38a4280430ee4010476787721d9a3a6c74d0ecd1f7e6748cfc8fb7339c67e47d799d233ea3eacce719f51f4e65e8cd28fa332f466847cf98fe132a3e6cc5718d91f2e62a8c6c8f67315c63547a798aa31aa3d0cc2b18851e665ff8c148f2f300460a47959802305a3c9c4af17d510fe5ac843e8f232d6c21f478f96622d123c6cb2f16891e165988b46898b2c1458c400b80162bc2255c00b15dd100e2558403143912ae50c8a3088f7359423d448f9aca35a20bcc17915b110e60bc8ad6801705e40058ada884f10e455f41798f0a123c26284ab02f2109c542478588722b123b5c439158111ee6b3847a85db356417640219a7e00823b3cd3d004119c669d86708ec734e433843b99a1a0ee23a6cd0b0771189e684862689ab341c31344cf9a061352265cc91099d114664784ca856f323422882b7193511462288ca88e8b311c3a0cc330e7f307439ecc070cbf2fc4264c23d17b912be5d584ae893f2e9c24f449b9746126a173cb9f090508f61dd823d05ce2e7432f8bb285cf0b9c5e0423d847a2f3a21fcb6b087d11d65b4847488d72d9c23544c196c611a21ddc73b09920eec5b084c116e10eee1dd8b7e8e772d2c39ccb370cd32c84333cb0b0cc72bdc316cae1095b2b3424bc3fb157111fe52b842087f718a41fd84ad092e29e452a847e87f70fec5554629947e159e50c8a2c883726a420d44f3934e106a23dc4f308f6199c6b9447b88f635ea279c4f30ace199c6b8456788f635e21dcc5671a4a0ee468c45678ace34c2313c6271a460ee468b46278ace34ba26ac4d51a420ee468a44d58ace34b2267c4cf056e327a267c4511959132e26582b71939132e2288caa897b12f415b8c98897b114465344af895e12f432f8bba897b0b9c5e444af847a2f5a24fc49f095e197c5dc44af85ce2f1a24fc23d17a9126e24d849f0cbe2eda24fc2e71789126e11e8bd28907120c24d865f1769126e1738bc2890708f45e8443f887e120c2608b7889070eec5c3447589aa11d42608b7688eb0eec5c2446b899e11ac2608b7488d70eec5c14469899611a42608b7288d30eec5c04439887212f40bc8a7f093d10e61fd8aae88431084257849b090629ea210c3fb1559106e23a8663084211ac21c84690cd10c1e20d88b085ff) (ReplayFast.packedGroup 6 0x7b638f81ed096d0f7e172843107be231a3e9c8c70ab6252c2f447d1889e1782267c4cf0fa5132e26587d28937132c3e8446b88d6126a21cc43915d522160bc8aec8fa7245c3e944af922e333a15bc2b718be31e224fc49f10e612bc5f64779893e2fa2301c49f17cd0ade15b891e88a331f4228443b860e10ea245c0a1091622ca1e5c8bf110a0f2c45b44a18c0622c2227c0a1094222ca1e7c137089d0f361e683ce8483090414687789133253c462484183b2210223bc8b90c1e11da435c87b116e21dc44c89028fc719d447946398f3a18e2320c6ff0c811dd63f188c488230f14435424384861dd2203c6db0c321b8c45743618822101a1aecceb19da0d741b0493786e624da078c30501e11b9e37388bc905f20bc45d446383e6118a314c76b0c5102de459807b016d143e28788b6933703dc28d81a103aa22da4ccc8770bd1265e43085e2932b21ec2f149938606264618283ae931f16bc2ad498d8c1216dc268477586061dd24c5cc7b08a12626216857c930f1064183824e91b3236436e49858b1e160a287c1d50a3d13e628784f8814302844584983899e1f424c0cbdb17c50a260c788c2850b0a1414488d092f725ec45f866b117925fe631897d923e31dc15b4847803a004c45b830f00f6211a403c80719d9138606084e111650cae4598053065519462c7865092f731641618c5a92f3294c52880c11162237c45948dd804a0eba45ac8c1197e332467287df0e9a0bb445a82eb0ec6237426a497180c225c2433c86707f1252621889490bc125de1d6852d11850a26601828918090a166028c03050a25d623788ba8497300c237824b11752476601891d18091d063a084bc8cff22e429b86090bcd00be33f802e92e73304664497180ca061a3c3c8b30f0e122249dc2db11790d7e45c835f1276179a4b7c4e711611486461835701da0292227c521089d25b620c86030a9925ae45b8b1d0b9625a65938b3c90df135448b886e869b24a40a5430f834a0c3a1a2c34501be0d32040c081116d1bf637c86fd07a5259e46083c10406199223ccb4308f22c74593438790ee0e1a29cc42b0a72028e20680a286c30d8446844078a72101a4aec8b10eca106438f49119176094c4888250926f0d641b888c307aa1ffc49b4957922e3332426c8211099254622983e6929f0e843f1494391860e6c1a6436386c61fd4461493f883a1b3a078c11d01e1213620e8444840f16dc43d884c83e7081c0f988ba87ff22e429e83fe8e6b04d4098873511711b5e36b88c08e4b230c394893f0e4925062fa8457096d24f6327800307a91cd62f9853d0bc11b5e39a893d0dad0fde45d823107ed24de00183e6926b22ec46082050b4d23ae32d8736919322e446485e70b6e066e45b819f11d6066a499c53b06f9210645c81d703ba2384420492d905211722c6c77f0b1924ae20683a2830322c420c818081b303641ab83249253110402e80b0924f2fbc6068c0f08de2f6c333415b90f21ac20abcadd15be055c0ad83d48bf713642fd4925917608141c1824e81cf22ec0ff86dc819f033c07383f2923323041c1840082f7231c43c837482ef05ec0bb831a9063127429f8429106123260eb8609033d093645d824d12320952457c3f107cd1dde3b6877711a5224645e8861115d1bce0f9880b0e6d11f645e847d0de51f3e45c8495112e1aba23bc48708ed133e46487ce897b224446484bc84af095c26742b791920ada3b5c4f30ed50b9e43982e6847b13cc439841b047a2fe224dc873093512b6279841b095a2d4a24fc873093d1e4e4398792887313cc21c442789e6109a016c41b09e600b20bcc4f302f1120e20d887309e6120c62443bb89e621cc20d83ba8cd3106c27988730cd11926279841b0c91125e279841b092d132620d887309e61322234c41b09e621cc2348c1e8c37106c279861a8a0b13cc20d85049247106c27984ad16990fee279841b07f508b6279841b04590ee6279841b0771100e279841b080511fe279841b08fe2ca2262c00b09891cfe279887308361cfa3a6c2570e99008612b80208ecf095c3b3462784ae189a26ac25709a91f4e44887d28fa322443e8445191921142265c8c91902132a48fc8911971245e4488cba922b123424883d284131ddc1fc41f3841207cc45e490f81e60fca21ac4351171242e44c88be9207230c07a819e91ff22f41e986f70c660f0a476c5a11681187630e84130b1e23b247ec8d905e2234247cc77307f123ce32c889c8dcf1bcc4a786e68def1bd437b83d291e31554476c93d0a9d0a2e601828b1809239e21688290d7d238e46385b710f61ac2470c5b7116d237e52984e114a1182e50a8a17091622c22efc8b90b6e22e4013860b1286177a46eccf719f2063c66b8cde91b7106c279822d0d16171246cc26d04de234246bc77f0eb501d610482ab00ea0f0a46ac8c50716043c1be43cd917e22641e648cf917210c42f3849d074523363368bf717b22f8a465c25719ca22ac3ef876709aa226e176876305d622d2405c6750cf20f4a255c7f506ca230a005c4f30956226c565814d1016002a44dc439001505360a68ab49123231465782ff196113ce53a80e114ed095e12b88c48837106c18384f290e7224445e8873113622ea464cc8519060b7e16f88b0916b35ac23d480b884e05e238ec71d1179011602280150dc1)))) (q (q (ReplayFast.packedGroup 6 0x50c56541cf916e073c0ed4a1396aa11d2508cae713d9283e13580e687db0fb456f4a0d981a27c2504cb3d141109f613e89a0941730e46264a0997ee2d442358be291eb27d46764189830e23d40c44a078b8a2c4a4c4c60f131128162e28636940719c41754a01981a27c461c496b8bea27120abcadd15be055c1f78422925f2c4c58e896b164e24ba4ffcb5108d501b6036806a93fb22ec01b827104a527ee4c587d512ae338c67b89f989aa226a4fbc0cb11a1239647288ba91b322ec11788d891cb1b7447282548a0b141417349f586e20dcc1ea41f18c7e216c0f8436399d60d8c67649f38e82332a39cc6670e71263e4638861131d1ae630886b893d315742194937917216dc33f490d80f60f5245ac1a9034622ec16e89e8910b03842a94873930e12da18fc31f1181212e16d8934906f1e243fec77d0b45141e2c585070aa91fe62da87f88827163c209854e8b332b2c2cc41b9837212ea3fcc46712191d8e1458c0c8b33186c2cc46278c4e226a2cfc457109516662e2868a884716642cf83e681a3034448443c992160f242f441b79166183c21140ed966606dc59a404381da042200ac015008519a633487388b7306cc25a457d8ff21ff44694567885615f2279c429106d12f636d83e68837230c66a8cdf126d0a4e3b182ea81430a4c05085b9110a12f4439841b09e6159c63946ef8dde22d2465c6ef1195236e2dc80a111b51ce61498738847b16e40508885047912b605085b909591e8614987a088b70a4c22d402d814200b2241c293014216e444284828cd302842dc86688c9302842dc8648892f02842dc849689930a4c2dc80a1110a132230dc0a10c35141605085b90a09248e05085b912450fee05085b907f508b6050822c8807028420145c58b72171223fc5b9014211fa262c5b90989002e2dc800b160a2c6a39fc2930b720284442873e85db1bbc17642eb8dde0baa4f8c293184527be2dc8b0093db16e457e49eb8526309a4f4c6dd086e0414187484b8ee2212a370c65d0e51010e02186e08447230c28987f30445236616e88d8801b0ebc352803500190fce03d80b281a7034c1f944d3806a027c0064469806a26d2211c8b3090e1e2c2698422877716e414980a107761ce4476846891371bbc3b3889a8c9f168458e436386c60fbc327492f967e2c2431b465f8cbe11aa255c0dd095523b648e8bee8ddf22fc37788c31aa2220c6a946ef9aa20f2c6a9429398320a4c60c88bf0dde306a149c8bd0526306a23ccb2d08f106ee25d892f097d06de0dd81b707a916e6579816515e905ae45b8b1f165623b20b2c16b117216e40b288b693cf0f7446348fb806e094218fc32311f60c7a4f2c0c70165278e02a83d48e4322ec3b88720937f337c63189be93c31a944594911806e09c448843f7806e0fda437cc6710dd277e4ab8ce293bb1a0434183d290670464419418d8ada06324edc66305cd124e10286dc85d3124c3418538831b0c3c1ea807303190a9e15382e90e492766102831883632ccc0d88b3492d32c242d08b1112d1275e17c83b7113d275648d82d493a71bac45f49d187ba23124aac49512a91bf61e986fd0e6d24ee2e3841d0161182e38186fb0dd624ec16a40cd81aa03320d0c30f03410ee605083b91161028650a8a170c16028445949cf96262c9c4d249cd8c062fea2c0c8bd0ee2115c2c0486f931621ba44fc8c1070a227a4e5c611104e1ae246fc0db030d0ee61dc840311be28f24aac5f708611c8620786a88d0f00d418388f08d0b1a1434384b68447088c4aa8720807300e402b825286932304100834911f60c8a16ec2d905b9272646083d50406165a4e3c8b90bea1aba4e2c8b90b5e1aba30ccc030c3230124e1c46b167a2d424e0cc03080e30124dfc97d199126f601a83ae9377034c18d49b9855e018c15a49b7917a115c4db446b910a11aa173c88505cd11d644284748f2322143c8443f910a10fa1ddc885077519a6442866888d3221423449b7917a21841e149b5813e013437049b3918a0bcc4d8c38506f926be4588771083212da4d6c8c710c21bac36349ab918e225c37d86b09353230406d8357064122865a084790b962282255c3c103090d8e1b184ab07a90bfe17f88c4930b10944c245a595ba169456f49a798061b8c60249a58b422cf23a3c4ab0e8d206e341842b0d7d0e361c6881b11752586461872312c21cca4d1c4250dc61b024a8ccd5065e335a49bccf319ea063c6608744926333ac6768801126d1c762aa89310aa5059e0b3816f0e3924f628b808281f703ec45e474786c624f2043c08706451226232848881f7254407d463d917a1d1c31e49a18352068c468499f916e0694076819a8bdb17b430385e6933b231c38186b0929f22c427584150969138e27184e90a5922165af84a116b905e64428179120e2b4a0bcc17915d5241e56e8adf120e2b2a49bcceb126e33b24a5c491106d247e0df83e6811706140458186922f080c18c490982be0c14487449d9212060a109c2130dd1126624c849d07a5243622684448e3722fc367895b0e35240e45d82db040a10da2b7c8bf0dfe15ba479c58b0a12154a474c65d117d1c0e38188be8c7b18f423e48af917e14ac1f386550e090b7616e88d0856722f415988e905691e3e1f088c48f0b1e3c3c28b33166a2cac58f890d16391bc63af86f10eb5) (q (ReplayFast.packedGroup 6 0xf8426c84dd09be0f7c30a84c70986133442b8644811f0f7446388bb11660b8c0ee8053074228c443b84190bee0f844a1808f117607cc000808d074628dc390408f93e2291445d877103e6152203ac1f307ba231c45f88b10bee0e8452683151166014c45d877105c6089c0ee8419016a28c41f08075092a1aac01889f1005e2914351407587ba231c45f86eb116222ec18a88b305c617dc51881f300ea16bc23d87d105320a8c16a407598de0f845a481f307ba231c45f88b10bee0e846998a4d062a22cc37588bb0ee20b8c1138419016a28ac1dc8a3117b219ac622807518de0f845a481f307ba231c45f88b10bee0e846998a4d062a22cc45d877105c6089c51583b914622f643358c45078a216c660808f02ca16dc0668b1f09c101d603a89b112d205942db80cd06262c7c66084e092d30f8446388b305c6230c07a85f71462178c2ad85e11216124405287e70622023a390c6790e41250e46385e10c2e12442a044e189c230bc14c82a303fa0c5e35282d4811f0f6c1ec88b303ba014c46180f50742295445d84190bee28c43e8892908e60c5c1c68a45135227c41ea80c3011d0c5e0f98548844f22ec20c87710dd6230442d881913d61a84299822711810c5645883e100450c4e46180f506260c5418b885b1032250c0c2896d0f6a0f223e6c8c70b5e265a0a7c14f11a1191645d877108321a842a781ef039a22ba270c5a116121dac0bc8b1516562d04509860311860eb466b84c50f1a123c67f866f156a28fc4b489ff17c619145fe86f30f2a31443d087cd09c119be08789b2870f231c3758386844f142433782270aad29560808099149d215e3a4881f1026234a1fcc88f10ae0fe2527c8c301ea0d2a526c3dd118e22dc51883e1116217dc49b41138bce02c2047c8c3011a023c134834b05aa044c4314a4b8bee121c17246ab83e602340fd86aa94930eb4679475f87aa13d402582688d5722ec3af86aa948f164c0a249b1821e26c251cc121147129161c6837c8d5722ec13486770daa1aac45d4a4399fe1352403c80719d50af615e83e69483036c1ea4a3f8c521a2c5084a3b8a8223aa075c09901d609a24f8c8b3024204741d786a513e128e608e83ae946f014c17186d504d11f8e3d487e292cb178c4b2855a8fa307143e84a35892a1782519cb3d08e928c61f188c486db294c52880c712f20db447349678c06259a26dc8b1082a136c38f440f9162124420749f7818e0f524adc3b913ed0e761ce88c48b03256c2c04a2f98221e822e5c9db0b960a0a516c46f17b527de3148a10936f2fbc237873881f703ec31d847c911724544e3478791161e1a4a9c38501ba0f0419247d38fce1f4a23dc771136d0bb6176847a8da31b444a985c693df14cc4f748e793ee294a2d8c78b0b61126632e878b11cd12263078543106a1264244494b8856252a228cc6308a128a63bc8bfa93f3319422849ef884a1b12444c835111127b652980bb14a127ae229874b0e4d034608880d08dc7109437186c28dc3230c43b86e08c5b230c28d862c93af22e42d785f50f9d2506289873285032f6c45d8a0d1442300c60282810ccd103e4588771081e250223bc5f508ed269e201859492cf2fec497cc110de5244603e806a89e313c452847459996337c67c84d500420bb423d8a0304ae33cc67a83ad197e1d12440cbd90ff118b646188810cba25820edcb09162218b40ed486f98a6319a3fcc4c108de2832175ccf305d50a0e584849713b6193c234427d93420a0c13e47df878a11f2034c01d00f601a2083c8bb05b20b5408388e482d305a40aa80fa8f2312343fc43ed87da2b72377cceb0e8e33b2211cadd08462b7a279c4af0dde338c1d68cf70fbe27e2242c679090a13ca24fc791093d10fe21f849e8f271e443c9448f887e1e4a176c2ed091d1e864f587a0906327ac61f46f393d630f221cc43913dd05e60bc89ee88eb2d5c23a466395d227b20f8c1f111790f3e48888ba86770e2c45d838d070a0cec2a4413182620f3a323c01d0036259a2cfc13902921bca1e6c3cd118d14d62cf88bc837706ec45844f993ae230221dc53509f10bd6070843a84830bd412045b58cf220c2233c9a7125d0b9e33182e6883f31444374081916e16d423386090101102e20f840a82cf22c425a81670c8d15f62be8cec944f0124063844093f7319c6228c508423084437449f180fa02c2086c23b0219248e40083730ec71d8c4f8455980e21562036c07700d9219e513897c8ee71dcc433446992460b9a086c10d08d10db61b6836b07a923d62fe85f1058921fe47a8cea89c3260c63389fa87e722cc27083f28d7321fc35c49cf967a197a4d3c9a7139d06f60de84b884fb09f41874a2798c612b66228c4c88d712b42354941928222c2512c5c50c59198e32485a10cc5288e26a82ea9443303c4f845e783ae179a50fc60906bd28760e88862934f269c59e4a1b85b60b52338ca53018e2942175c02104ae0bb4338848f05d611ea47bc8c1064623dc18e46cd8c761b3435449f794a203244fb49a78b962c7a394c9a705cd18ae6758ced0a5a0dcc1b8862a8ca7230c3f886530e5128660ee80b0934b269445b4a1786e20c8a36dc4af19c50a0636d828105ce055c4d3ca050cc512f66018c05134e12f20dcc1b9096d249e4f8891d124d28565fb8a0c83b724bc2d08b3c8287) (ReplayFast.packedGroup 6 0xc0c1f089430d5a1f8c4058673108627c40d986bd115e06a41f8841d016202cc16781c8807322ec04c81cf118621dc32e8269116e00e417f82fb05fa185c2f486a50162107403e81a90b8e19ec359870b07d2011201cca3107ba22fc45885f7000e03bc45988c7108222ec04c81cf118609a445b865d07060b8c029803911620f7404c80ef070622cc1718053118e28c40038271035d00e636e81af00720b1c22041af916217dc459884107c20c7c06685e105ca08444fa857b0aea06ba108c8b10bee22cc49483f30d4a12e4000892a839f22ec1c182e307420bcc1f0831f129217841a8835506ae22dc0b283db01ea22d40e7851f00f61d7a0e4c21103910c0e46388bf0dd622cc17f82fb05fa17a4352870d127509a63c78948849b0e341c1838503de153c0df83e70c76152202bc5f7116628c41ee88c701de230c17983e11292178445b8057019a1a9400083610745085e1ee88b1118e0f8401141cf86a222d4198819e8227183c268410187ba231c0778a31089e040417f82f311861a9c45b81131166014c17181dd117e02c437588770cba107403e86b10bd21b3c2e3867b0b7a16fc38583e907a61acc475407981b601e418c41a9835222fa089c4871161040622783dd118e28c41d0824d1166014c171810103ba22fc02b88770226113c12688b300a6040445f80570cba0f7446386eb05c60774058841d10ee171c23980ef14620e341c18385117622c42fb848d092208ac20c877102e617a42ed870d0e1e07bc0b3411392660f8445885f7091a12444a183a3000227c4339405791660b8c02981dd125211cc07783a1118603d402b821713e2051429b8593022619ca02bc8c3149e09a402b851482270e341c18385117622c42fb84190a9d04061ee88c7146222dc08086a70f561ea448a88b0820309341ee88c7116e16dc45982e300a6113c0778a31000e0e8446189b1116217dc2468491060624cc08981cf07b20f6c02e88bf118e1bac0488101078a0c7c2cb80c3018a218a181c3dd118e16dc0778a31071a0e0c115861710f622fa115c8bb0ee21064181863304550c0e24685f70a7a245410c854c845708ac351424d890e22c2110c7e70ab505ce463854102e502260f783e6810f021c18d4079811201e40a24113910e044a0e7c8b300a60cac2f38440835319742a840fd8bee28d2077c8c104420f744588315013322fc45982e300a6231c42d8a3107420e1c3758091118622dc07a81dd01de0bfc18283030ab60f240b2884703c6026427a821504d103be463885b0dd628c41c385f7000e03bc3d187a50f1e245429b86af107603f2077c8b3012222dc0ee88c307b603d402985f7118e0e842ad85e9079205944358587068a211c0e7819703c606a410b814b00fa026427a824d147203bc0a280e10a6e164c2aa424d860e1064129824d05b20e221bdc7ad0f62153218ac8b107ba231c1f08022862714640cb430d8746156a155c45b0f4d0a8e3bf89dd0eb509e640b8772845333541a08cd6844f085413582688443230445d88190c7e22c43b884190a91082e18782791341052e087814b028901d62fc807483a7218422a4007848a001a0e6c8c70b5e21844b241c991660fcc4fb417390ee185a066c15f019905b61d785cd01990406463885b0fa502962fb8100800f14dc0034091918e16dc4ca408f830e20844d7400787ba231c45f86eb149a001c518808f014a0bfc17988c310ee185c0b683dd1462231c45f86eb014a0bfc04782f3118621dc2f483e1012105b645981dd00a622fc17988c310ee0bf417f81fb03e60b8c35280b1083a01f433d83e9074623ac359856e812322c424388c7117e21dc2fb86eb0122292a052c007011e293405283dd1162231c1f08022814b22cc0ee805303f60b8c4f88898813322cc0ee805307420b8c35289f1088224a44f1814481231e2c32e86950452130c384870d0975023e5188007149a0f7446388bf0dd60e84460885b070e230c07a808f07ba231c45883e10045023e45981dd014a0bfc048830511c617a42ad83c902ca023c4358197061e01f404c8a390d4a0052052c3a107ba23041c38a551166077402988c301ea231c42d88b10bee1bac0f982e301fa21ec2c3890b011a02944f881450b2605b40b2883b10d6065c36b81a703560c3c20e880d0e8e052c001852b13d6114c47884b1090105b6463885b0ab61e3c3d287a3020324542f040fd918e216c45885f7074217a42f188d50f1e1e943d18915074610c4206856911e1023e080808e81d7075c0e98a4a813302444c840758ede0fe2022c7370745001e52683dd118e22fc37583a1117628c403a82ff01220dec4c7800710ee0e1c2f4861711820f140b282fd061a22c42fb877108320f8404c88b300a6077435282e31252110405880eb00fa19ec02283d5061e0fc40c388210556059a04cc8b108321dc42fb88bf0dd6082c0b68a4b098e130c38684cc800f0f7451888c7117e1bac03a82ff11c60dec45d8a4d03e60e8446182f301ea05f446080fd10b614242ad85e907921b5c0b2887110ea22c42fb877108321dcc4f586a104420f9c17781cd039205cc37288d3090e175c00388b30356066a047c099068d01d651888bb149a0f7446388bf0dd607cc1d088b10bee1dc420c80b500ea21dc1c388c11362023c45d88b10ee217dc45f820b090e))) (q (q (ReplayFast.packedGroup 6 0x118e23188c68fc722ec2b6838b07ee283c1ea46c98ff230e20dac1b50d91194e461879b0ca5152e20c854a8a1f01ec287465f918e16f408046498c92168432f47d383fe23922bfc1a50afd137e26f8c5a8fa3230c032851309a20c8a3d8c7a90cb2167a3cec8b3008e279212ac0e1086505460a888d0807700ec12a43b5878a0ed437647918a82118a3c7c0d5121d1dce1e9880b0d710f3e45d838b04620f3a101c8c10406285a3a7c2f30ce512a617f879b09510fe646081fb07f104ae55a8129025604221ebc68107ad08fe08c823f1119065607080dd03291c1645888450bfe115c49c80568a17106428546558caa1d3c38240659002250202ec05d00ca066237ac3d30cae1bf2368c6d1117d18560f080030bcd01be03788c68073231c37a80388493231c375803880ef092400a406f8fce2174376406b80de01dc035412f825e1852170c491091a1f9a16bc2e105ae2752069c3af0cf6034a053c203014e0ab2251c80b1139104620886830a7222c21d9c1650765118e43b86c7128e1ac2208c4a311720f8446243b387661ac21f2c46308220f94436461591820f5428a86148a9b138c18140118a7a1532007c011001e10bc21689e111191dbe25c81ed123d15c621688290ae11d7e0ee805302891d1e4608385025d1d1645d8239120506be45d8239035d174645d823f0fd1061e1e08186808b23044d4891300890f2e1e588c3110622fa21cc5a10ba222da15fc3b7057e231a056c41d015a22fa213c43915ba05e42138ab5120a2b7a01ec3070079024e04b8092895712ac46044178266105a07dc8bd0ee203ea1fdc2e303ea23a40c8404f809e22ca159c2b3117502c61fd80b0848f28e41234389871222e2052c0a511711d0e0ac89ee8e6f04e451d4489891222ca390c88b1171106e20d88c4888b111446244838f3a120a337c39b0cdd1c2e1f088c4808b01144604113890e044a07ec0fd11711c2652588b88d7315144a5447788ee22e223dc47b11790fce41386b882df1d141f9416982de05a2376c8c70d76257c2ad446d88da231a109c543042511a623488c480eb207c03a40cd85fa0332300c949117109e630082788dcb28c43e846d78dea1f8a36ac6ed0f21179e2f38c588d9f22ec16d87e88d8f266446345c9826a052446388770b91160e45b85cd034104fe07b813f0b0510161e28861080a22f449089d88bdb17b445c46a1918203743634447917600dc35041b3888e06ca363c38f08011aae44088ba8b1b163445e46a38f36266214ac29507cd1a86138882e8c9f0fc40f0430d861a231a322c965118d148e29187048c4f23041e086268c5b22e42d7888a8c4f23040fe83f8862f0d6418b404f85c6013a311ccf31a66189a1a7c8c3069e24041a5461d8bf60b7a30ac20311ed051e0d28147021112ae4fa891707a9127606e83c1093a12aa0c1c1a7030517e617983d50a2a080c4a945e798b625ec43245c58b5e217435d45578aba155a2d3c5f7130e1532159c8bd03fe039c081c1030565165e28a831e8b1b07e4157458789ca0f9a2bec8b305c6014c494456f91820bcc4318396830f01cc0c3418380e6060a18bc0e1072d02f61718316812707f404980bc8acb113c24a82d48a331464463455182ca16dc2d78565116d14a62fb85370c39147e29b88f28343068445b451d918e225c37d85198122258c47145078b5e217436344f5917e1dfc43b865d0df613ea279c8191059124e45d8383092502ce69980b3095e0e1c4b988ca897f01cc0c4417f903a05fa16fc4b9097e1c7c41082df055d07660eb81d903ba22e4470835e89c322e424389c689bf1d443aa88d289bb17fc28344838c6a23aa050c4830e8202843358c3089a3230c4148960842716f429441f783ee084a266c8b90b5e1f9212bca0307e61e7c5248256815b1dfc056418190420602263c93f0a050f5e3bf83d6890331944be428790420aba13fc58d117d09f60d281a704fa09fc14383d487ef22ec1c5801300320fda13ac27513410d0e1a1819a88ff15041e980410c4511ae074814a88d30e8411888d488cf151c1be445f91820e144dd88c088a726e42d34445874226c20c5c1cb0315106e1cd88d4882f145c44443f99182037428e43f399aa332c66f841b19f2288a1f1cb1102d62cb4450419781ee146c0cb43bd918620a4316404f91660ebc352804f1251010e28a83d5061e010a058c3b90ed62b4c5088b1308fe119c0584389906a287a1b0c3bd113d072626a81c8868b1b54362432b87c60f7430b43158a6e1122182cb1f08d10c0e2be8cea84d31e2c2308742849b22cc03e8a18848f0ebc12389b4844322c43b880b4842f23041798515113d08461f088c483b70e6c0be416d8cf605b20e7cbd9136d0726518889a8367117c222419f916e0ebc2e680f3033d056e46385b702b506be45d82db124906a60b285af031104064638877135503be147899c81b70e1446240b399ae13cc46140b187721dac5698a110b2a17140ed8b09092e11ac327865e8133105c4784007848a001a02bc8b10ee2106425a404581b60d5c18e4039918e216c11040078a6e085c45982e314620f7446381011082014c0778007117e1bac45885f7007222c42fb83dd118e22fc375821711660b8c51881011082014c0778007074226bc20c8771089a114c25c805710ee19741268269116e) (ReplayFast.packedGroup 6 0x1d661ee87590bc9141e463879b0652141a34fca2511b5199e3338c38850f1a7c14345dd8bba172429e48df9026153a3acc5af118d1a7658f88df116d179651883e10bc901662e78a0c8077016401d446b88d60f522f0ca070f410a1e45e869d05b6081414384b6849b22cc352824d075d140e04e816c889f30c449742098bea223c42c820880ab125402a41d3917a1bac0e94055912e01520e2c44f038a178211ac2350ff5017645988b700f6017428144bb8eb212ea466ca291199241662c82c118b523de5f188e482a3316462d864f05820aec0a848df940e237a475ca07144923a6260866691cb1d3c46548e1865204f2450c8c51326106a353c5410d4d17461e085f288bf230445d82050ba2117a443cbef12cd1716463879b0b8901a645b801300d118d633a8634889b170422687310e4d015637d8676805700ac02a84728a2b2f6c34583ba84eb230428a889a826704cc09a82748e532b2c3ca861b114113ae45b8b1f0b421ca2271c88719910c0e271897709d60c0a466c92f119a1bca46fcb2711b716844e148799612222212cc20504b11eee23687bb0e49026640c88f30ca202641f3434f91860e641a745f3935227220e9c1d311790c562f983148ecb165450289db17de1ce42e783ba8cef1d9433b44d197ca1302238c87908e10e96461887909a1089e1d2805305c6089a31ac6350c81068645b890d0341200e40183e69103220445c480999d6202467646198c3225d246bc8c70dfe238a3c7ca2f116a1e3a0d2c1a511bd12fe0d384be919724bc37988b591da2fda22fc3af0cf6117a457c3d911a12286503868a913b04dc09c85bf01490d260d38515069107560eb81d507bd226e46082f3063d2246460838501ba0c7c18c82ff05e60f1436388c2888b0bfc3cd84448cc70f8446243b98772284433189070b29223638186c7117d222e4ed868b1409222651289c30c6e218e2d08862910f25f430a8c6291070ca436344638652118a440c5f703c9190e462800684f713ec4574275922a17dc321420b841609ec187420b84ea082a0d6c62902d506760e881ad00f60672436c8c50f360f74463471b917e1e2c38d450b8bfe142a434c5951409159e41a856690c72c7450248318736052a3d0c8b7163e16845938a32847708ec5088663120e269a3cac571085d14d629a88bc8b032ad4345895a8a6b18fc43485810a6909a62628268887f002c314878502d610fa016c57100591bce60986f28f23304c418478f98261e823bccc1110611dae3bc87948e9f1de45fe46038c061e52324c60317f911d659f84748c6f2cfc4ff4427884e2c5a0bcc179162918a60bc8b16801705e4005440391b618da1dcc3b90c510ae61dc876a8477100c31440b185720f4a04ac0b10c91024e04a8092843f0bfc10f413d8f22231a09dc13d0275029e05388bc801f08ec00746f593ba1bd2251c1490945101620288c0882f052420b47358e6a22e22f7c5370c0e17bc2f541e983d222fa2dcc7ab0b7115261c18548812f218c462408d812e0234198832289a3134446147438e9e2312351c6a3118d193632688c482030404463457f8afe22da2e2c5c5118d057e0af878e8e6f283c45d46558caa22fa032c065118500e609c80388df324b4461455982aa1d0a04ec09d0ab11ae609a873683230e740c84077813e01da1d9c2ff076519be33788c48cfb19e435c44838cfa1be424146778cee235a39ac4910e6909a63c28268887f284c21f426984d210fa3a5c23b136915c6201876a817f22dc58f85a1017d0d3e46182f3069d148e45f865d0a450ede1e283b708d9125e2a1860f0ae10c1624b8304839f073c45d455985221562368c3e114620d7a309c39d0736020a126c8b305c609320f4c74b03d21b4210fc2f3043e16ea190c2130a2e16e407088ad0b760c822e5c8291309087e10f86e08b73145c4964193832616e2263c517084107ae1f7887e836b06d40f54409918222ec38186eb0812114a220c44103ea131a182c5cb0609093645980530499095e4bc86710c261982010c8c11982332445584d50042095c176454991760e3420c854886430d6419040d39066034a435c1d709991cde0a483290e6d21962a780e1071a0c6a431c385021e19ca0dac1b50d7d177e45c84870bbd215e458841903d9210e4938a0c8e9f0e6c3a7482f8e06231a268c51b09a1199e5068a2111da199a416c8bd0dd62242413c8c70e021462283c8770a0d02ae45e80710155207632b88be8b9f294c528897912de27020d5c5cf035622da3e6c8c70dd61f3240dc20107a909de13b8274888b111446044d7885a135a189c3cb10f60c4a3f2c3e1117110be565868b0fc909a61f18a1284cf1d2c1344191885e099c0c845fd918624f423f45998b3218da1d8c2ff07960ec423645f18be217f446948178cb61bf2327c64f0bcd203620688f08f2f1974414881a89bf137c62c434f918608541aa834e8f2b1e543cb88ed17f516561dc859489af1e2c26b46cd8d9a22ea3f4c8c507160df21a6c9a513fd04ee09d834c8fcb2b4c50846e993a60f2211bc2370dd104063cd81008f0f0f84462464d823226ca318c1d70c1206621a4c349061d0ae632686310df902fe5958b40813702fc15c809a8d072fbc2378a14893317f44478208891322cc3c1860f09321e1c21686830d021194244857107a5)) (q (ReplayFast.packedGroup 6 0x22bc3a682ed0526135467b8891199225fc24084bd0c9d1e7e1f088b88c63230c43b865d1052087c3e84623998223044618cd7075a24ea238c8c30a820bae461882908e1072e0e588c507ba231a0e5c8c511620bac3118c3114560ae45848179085e0f8c3c28b1111620bac21c87a1093e0aec22d8b1f164e22dc2d08a31022628f445985370bee1a2c1ee88c103960e0c45e820507822b2c17983ad101e226c1a88401010e2ad40708595140a273c485851507c203f2311c8c3146214dc2fb83dd07c2128c3578491117e150417b85c912291456515842f16222c9c3458acb156a165450289cf11820e0c45e8205198230c45f788b118de0f8411c83d907b60b6c5a4836d130e0c1445f8c450aaa243c3e5858b1872260c30a851510de313439d898b12fe1d04664879f116a22ac31144398a6e182436842eb87c222e2055c8bd052202aa0e5c8c503960f7446341cb918a28ac15c8b0902f210bc1f18b1111620bac21c81cb117618c445f8374839730c445d846f17de2f6451582b9161205e43c287930f32116c458863107c22d2450981cb117d1cce1ed809a839722f41f08a3107ba23041e082f3113e0e141d68627198222ec02a8c6f169216845ec88bd0bee008c49b88b3163e02745938cff1066270c33989511275026e1ec88c1070a191c068862701ba0f0404e8833075e01dc10b830f00f601cc0c181cb013615ba318c3e11171132603d86308873231445d88b1087213241ba88be89930f8445c4375946214dc33e83dd11860bdc43b83e10652128c1ba42259186144c2c58733044a155221ccc3105d6168451582b9161205e421783e315962ad42ca8b110d1628945198917118a22ec2378bef17b21e143c9879908b622f446083c1198222c41d684390cfa17dc29b83e116921f3c4e18c6f12260f7461c8a31126e128c27581cf19fe1cf449d888d19ae262c2a088bf146217dc3e78c6f0a6e23041d682f319821724052843b02fe1ecc4bf8983199212bc0e488b5115510e646283e111710bae1758438810322dc461851b1052020221cc8b71172182400b88b081030204041417f83c21854209817f13510bae1f088c4804322ec2378bd9198223046188bef1612262c4ef802119d618ac2968373100219c421c861509921ecc15b874109361f6c0b740219316165445d846f17b233046188bef05d6078462281ab0f961cec445849b095e33042408cc9116a00843a081e10c9e06ac33880a0927730c43c6442f857210ba43dc8c710f625921aec8c319ae0d7449d442793be25fc4b3416b884e05aa4b3ccf71992337c31149658dd6178a3ebccdf05da33e43eb496199ee31344df8623915e188a4afca29114d25263d98a0d130625224adc90b12b525263ea8c390e9a21bc4a4478d97de311445f8be312162fdc3e5878d02b3260c61c87d5141a1d3400c815905da193c20f495b8f4e25024acc87d12930bb44c5894882a31d340a842eb93be33dc26a87b312fe260c66484af19be0baa4abca050d15138e3bc84e30f21229e517878f09c711bc4c044bd897a1cea1b2ccd7118633dc67c8ceb19da229c66f836509c5222e61884810e76222c0e74955941a05642964941930625024a9c8c710e21f324a5c4ff0e3924fe622878c927b1ecc437849b127d24ee3ea893c91471d3449d41518fae0bb20a7c7cb0e76126c4fc87d513be33dc0e4414d82a2000c0a7402d8476053401640e58f16228c072494993be24b24a3cc390f19250e0f0852d128321f449f441f883e0a4a160ccc911210aee5f78799145a180a0a7cc5918b6179c16082bb029d1a0e45d8bd90d051e363e58c4d13061e3449fc7d5131624f63a689df12770bb4496ccf70faf135414942b798c60ada257c4af0fad22d62578ce4915f255c3eb489192ae3392446cc5318d11f2e62887ca8f1b3144634400b80161e323c2c00b0f09131626287848e9b34cc3a647679a661d9a149cd330525177645788c48bb7176c2ee4817902e0f4a1a4c349118113e627c88908d4f1a9c46348839106231a231c463118d16b644688c6826316b4098489d8d0224b213bc8b51189082e13b820a8b73255445c44a3913a22e2238c4711185089e1178226882f04e4251440590ba101209bc137082d028e24880a2846b0a3411a4133826622c20cec19d116d0bde2dc88c282bf0bdc0af4039826a00e2466c8cd1215098e2c9854e805b00b4508426184c6098416a4259871e0962489c8bb17b2244a49cc8c710f61f32496c77f0cae1b2a341cbe30d0630e2495c17f06f9249e0ac864e924b16e43b945c594620f742e247d3845e286a098c48d0261153645d82db0fa506c65f78a3d03621d92181c54d09ca0c0a490c6c112b21b12418c047106107261ee8d3319fe0722051c53f0145141650685051085247e2038492922f2f6445d8bef08de259a489cbe30d050a5e3068296916b0e0c3a141b18e7206ac0d8828a8f231de445a87909013294c2768a50900f201c40488d28a0b28f4282451597de1454237866892172fbc514890a8a0b173c282490f97ca2fdc421490d945a19a225ec1590e7106ae59a81ab1665007600f801d0c3105660aa81590979006600980190c3101be463870100dd242e4978a2d11ed200e462839b05e6025a1fac3f5100a200a483c61b0d39236e463887713591c9e43086eb0e4d) (ReplayFast.packedGroup 6 0x1da43ae8807032a0e2c06889bd049d06560f98a3d17de2fdc5658a2b11622ad429481950436141439d887d1872313422882b70996063436d88b519ae332435187c9197d06de5298a5105ea0324065887d13160d720b7c0a30126005445f83dd0a3903660518093116222ec02a88be8127028c00a8b09145610bc58882b902f20f8c3c288b10126230c0c7879b105233546378c31117a22fc1de82f70dc2088c45b8b1f0f421fc43fa85a1164e127c15d81b708b6027406c88bb17b608e416d83dd07c22d244e18a3119fe1e3465f83c1070608143a287bf0f721f042d68883056626e41f4854507aa19ec2d380d70649036646188290f36088c37087f10cba0bdc33e863506520e8c492891503660f9c2998425082a1b041f087890efa23d4357888f038e0b14050c59b0885024e28a8c3114560ae45848179085e0f845a4826907c6284c15d845b12360f740518a3118de005445e8b11116222fc622855717b6146445b8b1f0b422c9c4e1890b0f96028455a80d1004622cc51e809d050230e4626888d1316135c2658093197e332445a828902be1d9c176829319fe1352050cc45186228ac15c8b0902f210bc1f08b4904d20f8c50982bb08b622c400a80a314620f7445f8519116e16845888b1f164e270c48587cb0aae2f6c45e851505b6246c6378bef159616542ac8c39189a22344c584cb0902036462c8c5b12f61d5c3a986ef1382108c67f816f031a028436d88b5085a1e2c66b8cc91052197465f891f0d8103666188c6f07c22d2428a88bf188a155c5ed88b1002a028c51883dd0a322b2c5158595116e1684584842f16222c7c59389c30ab230e46268481057205e41f18a131216223413482bb08b61f2c4c584cb116200540518519186233fc0b787410e7606c2049c38b117a0b6c1e082f30d9e081427b83af13720364049823689af2b2c51588b112fe120417a861a85032fbc5ed842f16222c9c4e18be317ee2b2c50682810b9e186a050ca2b116222cc51e82f50141118623084d909ad06c65658a2b0b2a2c7c45b8b49161222c4345802309d606c2240cbef161225fc2408c5918b625ec39d87570ea6270421183548ab32fbc584890f0a971a2c27545198b6e146437f854a8aaf22fc1f080a314620054458867d0c6a0e8c279416f999622d40c683ad031e32fc66b815f02dd152e41383888a2b0f840518015117622c433e8a31117e18d41d184f38bee14dc20c881906be029421085010aad117e4f988b486ab13ac39c43458cc2186a18ecacb0d161d9217ac6711012193a144ccf7031e0d920cac68b156a2b2c51588b1032a1d943308bdb0a12162c40c854a8437078432784f311e5072e45a818d895e228a091c24f086e048c0c6419597de24341dd40a3814623120afc8af0fb6063c66b40a387c222e204dc661080501061d68288802b00544f388c4802b072c458879f0b7e16f400a8041118a230445e820505b602ac007404183961e7c2df85bd013627744588015118a0ba41d18041014622c429b85f7117a2304179891901c20e0c24a820507820b6c11c85a702be0b44143415f85a2114a051c8c1070622c445e820507820b6c11c80a30dba22fc461865905d21504414877f0c6221dc37182a10dc1028e02a88be8137230445e8015040a072c3cf85bd0b7e22c416d80ab0136003c462409b918222f400a82db18de30c451582b9161205e421783e30f0a2c440e5879f0b6e1e8424f82bb08b62c7c59388b70b4216f42df894d02ca330456588b1156a1a2c2fb85370b2a28144e788c5070608e404d88c1075a22c445e8015040a0f041c182f307ba0c8c022835107c2008c4598a3d1182005445e83830802038410283c1064630c45848a2b085e2c4415c817907c6072c3cf85b70f4222dc2d08b1f164e2b2c55a85950d1628144e7890b0a6e22c42fb8785093e0aec22d894d0a29026e4618cd507ba0f641ed809b117a22c416d8205070608e44c385f70cfa202c3b98033117d026e5ed81af0e8a158467f893b0c5621fc2c782f5030d003e46083c1101e230c41486a105b608e431388330cf6117c01a800f10161dcc12c86590689010e21580a28067230c32c882901061ae434c869104361b1200ac79f116222ec00a8055117d005645881cb0f3e16fc2de88bb0ee619f440588c518622c24515842f16220ae40bc83e30b6e1e845ec8785093e0aec22d8b1f164e22dc2d0894d18de005401988c3105219642ac83e11692270c46186590a8220a466a88c1070a03741ee800102ca22f41e08cc119fe008c459809d106624ec31580770cf6034c18d80f70f6220f43914033916222f401088b307c2008a010c3db013500563cf88b1117619f40e585bf0b7a202c462877307ba31bc6188b09145610bc58882b902f20f8c2db87a1122e2f643c2849f0576116c58f8b27116e16844a68cc115962ad434585f70a6e10642ca8a0519fe273c4898c390c4620a42a086590ab20f845a4802309d622cc51e81cf0e7a223401088bd013a246c45d88c107ba2f646378623105219642ac800107820bcc45f887706521ae42cf868d06ee0e340af81ef032a153c01983af0d4a0c742c983ef002a0d54021468d9052230418d832301c206541ac85550d1a1b0c3f5402199aa24ec6768021117d1b0e2af86c28f3f1e7c46244bd8f9631344c1888d1316))))) (q (q (q (ReplayFast.packedGroup 6 0x6541538c2e854722c400a816f03e225342df85bd001220fc45f81bd18de33045f78b09145610bc58882b902f20f8c3d088c5163e22dc2d081ed14521e1424f82bb114e19ac1f08b4900ca003c0118a3d04461ecc4c1868b15962ad42ca84eb121e230467f81b1187621bc15142a792f219c42e8400f916205bc00a88c514562c2458f88b70b4207c40f683e1169225342df85bd001220fc45f81bd18de230403283ad0cd620e46608bef085e2c4415c817907c61e845148785093e0aec4538cff001e30bc4858023147a0a9c458816f002a23145158b09163e22dc2d081f103da0f840118a3d129a16fc2de8009107e22fc0de8c6f19822fbc2178b11057205e41f187a114521e1424f82bb114e19ac0078c2f12161ecc4c18b49118233fc0da8281187221bc4c580b312fe311462642a799ae24f461c890f0502276c2cc880901f60fc4073426790521f743d485670a8107b62178b11164e270c1f08b4882af2ad4345886880cb22c400a816f03e225342df85bd001220fc45f81bd18de19ac41c8cc1118228ac15c8b0902f210bc1f1878516221e8424f82bb163e2c9c45b85a119fe23145f78acb118633540da87a90a822f6c41a8915139a019455a868b0bee10342ca8a050972273c45383e107be2d240d886110ab230ec271893d04360c0c0f6833d11f10196458801502de07c446181b519aa25342df85bd001220fc45f81bd18de19ac6608a2b05722c240bc842f07c61e1458887a1093e0aec58f8b27116e168467f88c507c2003c5a48c2f1386116c485826702de07c42df800911861ea441a88bf0cba20a466a883b19d633b403287d902ae262451e4009998223040b781f10b7a16fc4a68a2b05722c240bc842f07c61e1458887a1093e0aec58f8b27116e168467f88c5002a2fbc56588b107c22d244e18a29114e22fc33586eb037a31bc0cd8bdb17c62fdc15388b1002a05bc0f885bf0b7a22fc375819b118200241d6894d037a31bc3358bef161228ac2178b11057205e41f187a1163e2c9c45b85a1118a0f845a489c314521e1424f82bb114e0f6c1ec8cc119fe003c617890b032e335c13342a7956a1a2c01181b10a0a30ec271886f0f66126c151c98b10ce02ca133c93d18720a0411bca3d0045066e3b98657082d065e46288c105e61bac1c1823902ca22dc41481b510ee197413383b70fd20fe444f883306a60d641a88333067201f43f58197033607441a4827d05ba23ea004c8b1002a05bc0f8894d0b7e16f445f86eb037a31bc3358bef161228ac2178b11057205e41f187a1163e2c9c45b85a1118a0f845a489c314521e1424f82bb114e0f6c1ec8cc1118233fc56588c319aa1be441481b510ee1b1c28986e117b621445f1800917ee28f40ab8ab50d1606c42828c3b09c621bc49e87b30936262c675836901660dcc1b6897f05161cfa0abc8b1002a05bc0f881b517b625342df85bd117e1bac0de8c6f0cd62fbc5848a2b085e2c4415c817907c61e8458f8b27116e168446283e11692270c5148785093e0aec45383db07b233044608cff1596003c1408c2f09c630e43d9886f127a260c4c58ceb06d202cc1b987ff06e20db44bf828b02ae186c1aa873c837b12543b082a2801300240de41f1918a0f740f8421b99da14b43ec85ca83e307c40b788b1118a1b4429b41f1916205bc46283e1043607c43d187a5128a28c405241f182de183c51e89451162005446283e1043622fc33581f1146217dc25186af0922150466b8c45046d07c645f88b102de23141f0821b128a230c17b87a91462029204cc77103e2026210dc21b118a22c40b785370da1099e46082f310ee0cbc1db889e837b230c32e8829116210b4243878b04ce1b04153862505de17ec1f385f10379086e46283dd002a086c42d88bf14621bb210dca310435088e5f78b09085e2c4415c817907c61e8458f8b27116e16844e18a291596088a10dc8c507ba22c400a816f118a086c45f866b188a183c51e861710ee335c18583e111890c2e2fb823791820eb46608a2b05722c240bc842f07c61e1458887a1093e0aec58f8b27116e168467f88c511622fbc5658b490f9e270c6378a29114e1e9c4c187d50e9a0bb414984d519ee277c4c5887d0447242c2718c2f0126152c487421b917e230c43b832a832b22dc2d08b1f161230e461d8c2f032a19a20e5c1f308f9003e04e800e836b16f42df86d70ee506560108ab482df05bc46241879992072a0b7c3e1117103ee460838312f219c440d827481cf14ac07d40d999d624c418581a7030d028e46083c107062292049c8c105e60f042ca861b156a25e433883850be50056462801507ba231a00ac8c501460054458809301b205bc0ca80e7117d057651588b70b422c7c584831c81cf230c3cd8829092a22f402a877f0df61b8422e8223047212243cb865d10ee0b6c05681b5105222dc0ae899b0542000c29489a3061e0e2c07341b5912e272c41484f5054206d4212868112420e8c31288f50f9d06563c38195116622c4011419582de22dc45e809d07ba16845848a2b085e2c4458f8b270f0e2d244e188b10126028c45f805517b62f8c06c8897092a1dfc37d82db18620ae40bc83e30f42242c3c2849f0576116c62287cb0472005434585f70a6e0ba40118031094616e467f83d313ba1f9c30886070002192c320875b03e6) (q (ReplayFast.packedGroup 6 0x1164317817f0cc221f411e828081df080c45c8021116216fc2de80ef0f521dca077c01701a622f410188b91462231401088b10b7e16f445987330bee230429b82e50c0e184420c83dd10ee0f04414867d0cba1dcc4058329110618bc3d881b10b22157432887eb10ae0c243bb4021840622e451888b10042121c29b84348043034c0048203118a22f400b8a2b05722c240bc842f07c62d24509826916222b2c4598a3d0126008445988b9146223141ee8877118222f41e08c31075a2d246608b0911621a2c29b85f701fa10e434f84eb09461abc37282e318de1dac5f2849119fe116c472854101de1ac43e983290d5610ec61c817f10de262c6228c4d0245034e45f8203116222e446180d3036a080c45888b9118628c446280d310ee0cac3d487ab122a1abc2fb403784e200da111c3dd146216dc0c986d50a8a05ca069c0d3117d03f645c88b1004614dc07e41938b6e1824368418199822304437873d01ff262c4bf89df19921f6c455815081a7080c45c88b10cfa30c451582b9161205e42178203169209a41f18a13001222e451888c3118a22f40c088b1004622cc00b809d033a2f64301845b0b422c442fb8937163e2c9c4e188f70c4e20cc460853701fa31bc2518cff147a1a2c1e0838501ba0f7466a8cc10a82034c461854117c62c245658a2b11621fe437c82f7124a19d42758513065218bc1a240d3987224fc07f81650b7a0e8c19486f90f6203dc18d80d300ee03620c0c8bf040622e4458867d040622e451888b1030214dc25188c30a82064a0c0c8bf04060604458867d117106064618877001223041018017117228c446288b1004614dc07e8c6f161228ac2178b1115962ad42ca8b490d161a7c15c817907c6284c2fb893709d62f9461888e504d21dac3a7878f163e128c67f8a3d07ba33542d08cc10a8203fc2de83a30652196c3928181187224fc6758373100218543d9886f1306262c4ef87db0e9a0bb414984d5115633244bf8c45189906065f288b108321a2c55a88c316122b2c5158843047a20a44058a5314a22024112862f12de0f9a07fc8b906ea231207ec8bd078222cc17188b1117217dc51882c905a60b4424a80fd12ba060415882af03aa059407f8222802f080c45c88b1116e182400b428597c621f45fb8281931628345058122846f1d341768c45083d088e0d280b684070f8446241f781b224b20f8ccd5118633044608c5918b625ec3358757126230c44a341eb85b602aa0d8c8650e39069e46089f507820e5c1018a40816f02dc51383d481b307ac06c419d8c4e20cc46086a109a619ea0cac8bd07e2011429587de816f22cc06080b683271bac17b819a830f106401786f10ef605be2d188df11a5018e03188fc82bb22c425a81930b0d055e5658156825722e41d180fc806f00dc12c41238f6625fc4c18186815f22c410282db0e3221ca054c8c10782203a004c009118e0f74462401d9466218c23a4009801222c40b785b7118a10e200aca31127900264588009116623141f08022801f1e241f9400980120f74462400982de07c44588009015e00245158b09116205bc4628b1f116e16840f881ed02ca2fbc565800f117e06545ed8be317ee02a455a868b0b2a00542ac8a0d0a0a2d246018c05003a0064243860f08c2101c187850e802b02a455a88b102de07c400488bf032a2f6c00a894d0b7e16f437581bd18de19ac45b88c517de2c24515842f16220ae40bc83e30f422c7c2d081ed14521e1424f82bb114e33fc27187b3188a21f44c584cb00ca313461d83e1036102be45d8195117d02a65f78a2b161222c400a816f118a2c7c45b85a103e207b400488bf032a2f6c4a683870b7e16f437581bd18de19ac00783db0472216c2178b11057205e41f187a114521e1424f82bb114e059467f83e1071603445a4822309c61ecc622887d1316132c0328c4d187230ec617809d07b20b6c05485f70a6e008c51e80af12021ba41d887a30fce24541f481d5075e13dc0fb81f9046a10dc1278331061e04ac0d040af929a059445b85a1163e2c244cf819d0e72276c2cc8a5314a225e433880cb019217e411b40a9916200540b782db118a0f6445b809d07c22d24068838b03e206545ed894d0b7e16f437581bd07b608e442d816517de2b2c515859502ba28f4243860f08c202a437483b10f461f9c41a88cf07d212841d784f703ee07e411a8123067e19ca054c165116e2c244cf819d0e7213ac1f681a700d201cc05480af03520a6c16a4237997e0d720cec165116e300c30c827d033a01cc14283bf0351088e5a48a2b11620a0411b41958b7a16fc059c6350ee501961c38cd70cd625fc05986db197e1f6c1b28150801f002400a816f03e225344618387117d00265f78b09145610bc58882b902f20f8c3d088b1002a05bc4628b1f116e16840f881ed14521e1424f82bb114e16f42df894d19fe2b2c4608cc1001222ec489867d036a138c37b88c319ae0eb445f866b037a31bc49e8c39187630bc0e78021156a1a2c2ca84eb07c22d22004ccc111822fbc5848a2b085e2c4415c817907c61e84458801502de231458f88b70b4207c40f68a290f0a127c15d88a70b7a16fc4a68cff15960e0c00488bf00ca0bfc41f866b037a0eb41f08c6f1692003c55a868b0046165451e84eb0446243c1518bdb08de06d466b893d1872) (ReplayFast.packedGroup 6 0x175c2e58539081a10ac2cc84b90d661884528896f096503be0458c6f005e19ac0048017117619b41f08b491162008411888c107060184179839908ce064c45b85a1161228ac2178b11163e2c9c4e182b902f20f8c5098bdb17c61d3c497815713b613045068c390f0a1e4c301878f14620f7467f886f131623041d68cc10246311462640d998de335c4c580d881cf2304179838312f2202433880fb04ea07cc0ca40d993be31144b040d391820bcc45d8383046222cc1e082051232090416d809d092624d444d80d504da2874027408b804228c41f080171176002411888c107060184179839908ce22c4251802f0dd6125435681bc805f005c45d800904620084460838300c20bcc45988b1117a0f04102802f1232226c45b80d506a20d4c1ed83d90482240c04e88d90cca0744027406180c222fa031c8bb070608c4100826b0db9018667f80611162008404586eb07c228c417b81bd0b7e1f3c2fb406198de230c1ee802114620f84045866b07b60f644588223163e22dc2d080d3185e330451582b9161205e421783e30f0a005c5ed87931692284c3018b11164e270c5f1874f0f1e002445d866d125e1ecc4c188b305c61bac43b8cd511821a2c29b85f7094603f406c80630a6e22ec1c1823119d601841db8311043627f40aa862a80c71f543a682ed0526135467b89df1316311443e406199d633b41b7836901ba059445d83830462039c223856110fe06a40c5806100c5039e16c82dd1342062a06cccc1057205e421783e30f0a1e4c509860316222c9c4e18be30e9e1e3c49787b3130628f445988c115962ad40ab89db0982283461c893d030233ac1b4836d0775034e00488c10042022c45888c3044622dc00b88bb040a06bc1c1823105b622cc04e85370bee0f8451883dd094603f42de86dd0dd6097412d808f05fe19ec36383e90e1e1c541e985230d661ae2047c8c107062464339823501aa2372045cc310012005c45d866d17b60f845a488b1004222f401788b70b422c24515842f16222c7c59389c317c622cc04e819d02ae276c2608a0d187228c429b84a3118208141c1823105b61b7413982e312060ae40bc83e3142623dc3c287930c06116c461887719aa0f746608cff05ee20a412e808b05f60bf433d85bb0d4a0fa41e9808f113a15cc2dc408f8c1631bc1d980d9127d022e45e88bb05b623040d7820507820e0c48c867308a6035401284f6805f16dc21c402187c222e200bc8c5002e0f744634017802e034c46082f31189005e45f88c5005e0f7401086eb0cd622c43b888c101a60eb400b85a114560ae45848179085e0f8c1018b49142609a445c8a31198200245888023083214dc2fb88b3147a064c3998b1f185e2c9c4e1876b08b6022c66b834f188a1e9c047849518de260c07389db0b32294c52889790ce212941ea83f102cd039e3ea8be511ca21f44c589df19ee1d9c176829319fe1352047c8c10012005c10180d3004200bc045834f116222e45188537004622cc1718245094617dc20c80d107321dc44d786ad0d5e1c7c0ea88210ee626cc00081250d4a154405b408b917228c44588537094617dc1ee81b501f900be1ee80210cd6230406983ad002e28ac15c8b0902f210bc1f182031692284c13488b9146233045888acb11622ad434585370b2a1a7c0c9876b09d62f943a7878f0502335c62287a7011630bc472887d09361f54017849518de262c4ef8cf70ece0bb41498cff09a900be1408cd71182034c1d68cc114560ae45848179085e0f8c1018b49142609a45888acb156a165400b868b0d3e1dac45888b9146214dc0c984eb17ca1d3c3c780210cd6002462287a7011630bc472887d09361f541a78b1f004622cc2fb841907ba1dc44d786af0e3e07544108165011e0f1407788b90bee14dc17286070c22008c45981d514621ab417184a300ea1bac3b882d3005e061c05b874907e2170c0738633081604aa077cc6f1316277c67b876705da0a4c67f84d4811f22cc1718a3d11820eb42d08a311692330407781a5187202dc62682d308a231bc213408b94560ae45848179085e0f8c1018b49142609a45888acb156a165400b868b0d3e1dac45888b9146214dc0c984eb17ca1d3c3c780210cd623040048281188a1e9c1a78cd7163e008c51e88b307ba034c1d685a119820f04077879110fa126c3ea808b092a31bc4c589df19ee1d9c176829319fe1352045c8c104820f0445982e307b20f6c45888b90bee14dc20c8771146226bc357871f03aa20840b281a5016e0b1c35280d5121203cc047808b06ee0684105856f0636031c14f82f08503080c45888b9146214dc25185f707ba00840da80fd91721abc24881728043231410188b1004622c410188b91462005c06988bd00422304004853703262c7c1ee8cd7078230c41d685a114560ae45848179085e0f8c5a48a1304d233045888acb116628f40498733156a1a2c07e869f09d631bc3b58be508b623940778c3919fe24fa077cb090d56210c02280fb0479008610188b1004630c451582b9161205e421783e304062d245098269002e168458888b9004216dc58f8b2713861dac22d88c101a6002451888c5116216fc2de853707ba22f41e083ad19822b2c4598a3d0e662ad40ab868b0bee03f44ed8c6f19fe2f944728c4501de12442eb89150a820ca448e88291016))) (q (q (ReplayFast.packedGroup 6 0x5c003814d185e28ac15c8b0902f22ad41dc83e31692284c48b8081116222ec02a8c6f0cd61bac2378bef17b200843c9879908b601d42fb8a3d1166230400f83ad198216dc471860106be013c115860d19ae204c05d81550029030658f800501fd020609480fd002e230445888bb0ee217dc20c80b5071a070429e808109220e8c2a785690da102ee5298a510dd6030406384ef017609d41fe88510395053645f8a31116204a445d805518de03f43358cff11820f042378017000e2fbc5ec8a2b05722c240108179156a0ee41f187930f322c4420c87710bee02d400f82f3147a22cc1d68cc1029a22c409480fd002e17dc460801f02fe1bac45885f711761dc41c685490e2a1c5c103822b135d05fe3a1811f126d053645b8b1f0f4216841ee8c45139a08445178b490f4e00144c1891309c621f44c588af02461d3462682ed18760a4c39c84d513b633dc20189df12f219c466b85f30dae0e342a4853d03de18ec33040fd93ce005c00f80fd1006230207ec8bf18622f6451582b9161200840bc8ab507720f8c3c983e11692284c301845b116204a445d805518de22f400f88c105e622cc1d68017198233fc51883dd123603f4090811d06ee13dc0a6812911620f8451885f7126d053645b8b1f0a06001412087f703fa1e3444d833719ad03f60c18bef1182007c00b839b05e622ec48d817d07ba04a45188cff18622f6451582b9161200840bc8ab507720f8c3c983e11692284c301845b1162015463785f7083222f41e083ad08de33040a68491091a03f4458812914620f842fb893681fb2c7c0028c450f1a03f466b85410bb607bc0bf414d94560ae45848179156a0ee41f183e11692284c6188183122e2fbc460801f002e0e6c179867306fe0f641ed83dd025228c467f8bd900421e4c301845b116222ec02a8c6f117a28f445983ad08de3304420814d025228c41f088b10bee24da0a6c8b7163e03d40028c45122603f461c82f5029a1a2c116814509d6011c25e4183803e005c1cd88bb123605f40948a3107c222c42fb84191166060449b88b683030e6c07a853704c61d7a0b3c95713b5007e46289e71162007c1f080228267047c29d8708803f231400f83dd118d04a63f288c4803f231445f88b10fca22ec461801f0dae10642fb82211249020e1d18172810322c43b8838d0a9207bc2a7863b0edd013e45d86d711621b542db853d00ea17dc20c87710d4e21ec33c84910266214438986a90bd6181414b401f9166005c3f288c1116222f40b380db021e189c00f8491091a013c0ee80cd013a140c123804d00ee22fc4618541021e230406e83c1025a04a40c1882901061b8407b81a706f20512027c8bf0fca007c45884910101007e45e81670c4e005c08788c11462230c61888b30fca335400f804f07c2033404e85030d4a091c1f4804d00ee22fc622865d10ee0f7467f88b111760154637846f17de28ac15c8b0900422f645a4848f0f32116c00b88b303ba230406e83c1198205e42fb86ad025a0ca424e81830882208443f81bb09da193c3d389830faa1d34176829309aa33dc4ef898b10fa245c509898d017d013e4588a310fca263445b401f917a059c3138017021e230446180db01ba0f04459805307420914222818103ba033404e8503009e01dc23588bf003e197443b84ab0e49060645b88bf02ce005c12288c3088a1974175416798622f6451582b9161200840bc8ab507720f8c3c98b1102ce1e84301845b116e168458f88b10fca22ec45f805518de230c43b865d188a33fc2fb8419146228f466a8cc10cc62d240028be311ee1f2c4c183dd01e61aac4ed840314a6294440484e7128614dc414822482cf22c43f288bf118619740b38491091a11c20b3c7e5116228c44c6415581de1a0a092c34b07620d1a08dc8c5147209da07fcc4501fb233414240519162008a01bc8c1117a08bc16d8037071e0f0406e8205063223141d080af07b2014401a823f04b20b3c137826d04d626e415a846b0236077a077cb09156a0ee4588822d01dd03ce66087cb1306335446081f1187221f462680fe81df2c24444868a8033006449340ed8346062a04dc8430d160a0a002cb09147a08ec5888b27116628ac04d89c30c6e001407686710805026e11d8b11145622c459389c30c6e06ac04d407980f2230206cc2e30fa5005e462801707ba231a00bc8b1002e008c1f088c481a71bac36340af918222f410282db0d4202ac33d408b98de19b43bc87b313061f5411b4017802e2312030c711015d00be42588ba804305e43c24017917e005c45d800904620084460838300c20bcc1cc846711620f6c1ec8193116e034c6178cc114560ae45848179085e0f8c3c2801717b61e4c1f08b491426180c45880211176002411888c107060184179839908ce064c45b85a116222c7c59389c317c61d3c3c7802f0cd619b449787b3147a22cc37583db07b2034c073859913b613045068c3910de126c1d68a3107ba022c06c8017117623041c1806105e603bc4588021001208c41cc8467032622dc0458c6f14620f8425185f70cda2d242d08b09145610bc5888b1f164e270c15c817907c6284c5ed8be30e9e24bc3c287930c061e3c45983d907b600bc33586eb075a0f7451e8cc110ee03f467f8c4510fa262c0918c4d187228340cb88290982099c3ee854113b6) (ReplayFast.packedGroup 6 0x22c403388b7019a28ac15c8b09004205e455a83b907c61e4c5098603000e2fbc4e68b1f000a229c5f18bf719fe2744622808318de00f445b8015118207ec2e68058807b0c7c03987ab0f5224541ed88b303ba1bac43b823919aa17dc66080610746103425c81e9010e23041e08745035e00bc01e8069007e045c1e883cc810f30bc47b878d12aa03ca030c8c311820afc0308644810722c403388b70dd60b4c05682cd0d2600c2039c017002a0044013807f1186311446089d119fe017c0038bef17b62ad45a488b11462019c58f800517c62fdc51582b9161200840bc83b907c61e4c5098603139a229c45988b703ba1bac43b82390706185c06980c7076e05942de81bd18de01841f4812100ee1d2c1be839d0c261b8407b8073118208141258c2f125e28340794073863e021c1b881a080c3311400b800717de2ad458f800517c62fdc51582b9161200840bc83b907c61e4c5098603139a229c46088b7019a19ac00a838319aa230c4598cc100b20c7c0438061185e23dc3c680f300e633b2030c239070622c42fb80610a06000448a4059956a2c7c0028017116622dc0ee8cd5118628ac15c8b0902f20ee41f18a13002a230410281fb185e0ebc02c88f700fa33ac67680f30afe01ce400876280631bac11c8383116217dc24a8761059200c40de83eb016a05b40fd898680cf1bac43b86d513a216dc30b817b0f521eac29f80a480bf08e44608383116622f41e0820505b61004017845308120354039828d09ee0ab4352804d00ce0b0c02f80b903ea148a03fc3e11189016651582b9161200842478179156a0ee41f18a130c0628f400a80171982116c3d389830faa1d34176829309aa33dc4ef898b10fa23dc00280ef163a173c1268886806f2ad451e80590135009e3f288c480230054460807f146222c40088017118a200c4e882391186022424380270dae22fc3c5865d10ee1bac34a852308ca020c21484850cf2212446a82ff01a6185c38685d5135d009e45880111182005c00a807f0112121c40188c3118a28c42fb83e1004e22dc45f80370b61022646283e1117101fe45884191462004400a8017118223141c183e11172177c24385f70b6a22dc35688bf065201fc3a181210266044c1d1881d000205b401984b9082e130c41d871a80ff16d445f83290f1622c42fb84870832230c072865d0a4604e433a86b90d2e1a6403f84db03ce10f407c8584806722f410281ea803f230417989188023231400b80150022230411c866f117e005c45980150022043401988c3015e007c460867b07d61b5c49288b0806700cc45f404591820db41b088e68067004400a801711660434057801f11861b5c51888b110ee249446080dd07d616fc36a82bf116e0fe44154011918a22c400b80151166007c51888c10182004401988bf0cd61bac6228a2b05722c240bc8ab507720f8c17983e11692284c134800705762fbc11c8383073624cc1d68c6f0bee106451e846f198233fc4e88277024204741ed83d9011201144588017002a22cc00f8a31002222fc46089d100660bcc1f0823907060e6c49984a30dae19f4041404599ae023415c8b0902f22ad41dc83e311820bcc1f08b4914260eb46378cc10782081427b82d7014601140d8815301f62b7411680ef145228bc3d389830faa1d34176829309aa33dc4ef898b10fa1de4487893709d5023661780e708b603bc4ad408991820bcc11c838304ee04741cd893307c2128c24586a50d5a00043b9403391820bcc11c8383073624cc1f085f7117a0f0410282db12320c8c055811b051a1fec2c6808d066a05dc0b888c88023007c45885f70832230c45f801104421b5c49240119182005c00a801f1462030446188bf10ee19744e88239070622c42fb8419116622f41e0820505b602ac00882ff05f60bf433d86a514720fa403b804d06f2031c0198703059626740ad85bd074622dc40586b90c5e077434984730d2e1a640278079083a0f542e380a7104212d425b84ed041a176c0444033917e230c43b80c70bee106445980bd013e19d4019409f924a230a008c015117a0b6c4608205078230c451582b9161205e455a83b907c6005c00f8a310182230c1f08b49142609a462288bf13a233fc66a8c6f070628f44598cc1010e0c8c1ed83d90022048403b809f009a19cc44c85e7072a2fbc15d836d08b603bc3d3890b130603cc43e890f1316277c3ed874d05da0a4c26a8cf710fe18ac02785a502860c12008c8c1117a005448c80d501c2007c00b8239070608141e08323010e0b6c0558c3114560ae45848179156a0ee41f18a3101820f845a48a1304d2311445f89d119fe31bc45885f7147a22cc1d784f700021fec4dc858d01be1a2c1ea8671045a03bc3b5845b01fa22f410288b10bee1064459848b11de210414382df00221e742df8701109903f61308bef121603cc487893709d5031e2df87010d6103064588055117d02ee58488b7163e16840b3408185b613dc16a404f92520b2c4dc401f8fca231200ac015118e0f744624015918a005445883e100450056462801507ba231a00ac017003e230440188bf19fe22ec237812901fa005c0038bef17b228ac15c8b09004205e455a83b907c61e4c3cc814d185e116c45888c1003e0eb466080550cd631bc51880810e86047c29d8b4914260f74060812901fa)) (q (ReplayFast.packedGroup 6 0x1784308869d19fe27345f18913114e1e4449f8c39017330ec61881cf08ae254c03a82e700ae13c40b740b780e622ec458867d005e231c04180150b5e22fc05b800f016a02e408788c1070a1d0a05cc2f708c61ea41f08720816f020c46088c31006020c00a8073005e231c2d788b1016e22c404d802f118e01cc29b81d91176020c00a88c30052028a05bc439116d02d646385af116217d420c853704ca118c19487a90a82191448a844b10b2214c2f784b70eda05ba057c01b0061028e2d781130a6e10641cd88bf0bea0f8448d86d1094615ec2bc85690aaa153c27f817d0ee6202c0a080010cae1afc0fa89f0813722c44598083002a01cc2fa860f090e1d62014c083005e231c0398015005216bc4588438805301cc0418015118200bc45d88b7013602ac51888bf116200bc46380730106005445b809b117a028c01488c307c216bc4e38491091a150417b8462815728c44588845091617d420c822108ae015c382840f05c6231c45f80a707c221aa053c8c710c216bc0b987cd0dda0d3c1e582ff0a4202da014c8c1070a091417183e10b5e17d41cc82f3048214dc3a38477146207141af81d713661934088883309ee244405e82a50051028e45f83e1116200bc0398083002a028c46188c704ca14dc2d78a31118e1cd425188e0814722c445d802f118e01cc0418015013622f41f08cff186228ac15c8b490b0210fc5ec81ad1426180c22d80230a6e1a2c20c8ab5163e22dc2d785f51982230463783ad04820f6c45f809f1596165434e8be311ee28c402cc8b1118e008c51e868b16921cd425183d900b209944704059803e260c5ec88bb145622c466b808900b224fa04fc2e3048a077402989f103b6060204dc083116201cc4598015005e231c24385f50b5e183c2f2409797c60b9c3a784c100b500e64638a3107c200e4316409390aa205424c408f999222d40c6815f031e1d3466b87d6802f03a400b4085810a141a046c8c710ba16bc51883e10dda0b844e34089988a06dc45f4087918e21dc3cd885b0dd611b2041c073116222ec01788c7117e19f431a83a300ff28c41f084f280fb033c0d0407b92c6178a03cc28d048501ce46283e1117101ae626806a80db23dc43c868a80d7007c01389831316277c3ed828902a101a64c584cb00cf1b6c518818c80c70f84462403394562b2c049803280c330c45f188f717ee007c0ac893e80bf335c66086230cd624f202dc92f1291016617386c8809f22c445e803f08ae1dc40dc4045916217d445e803f08ae1dc4207886100ae23fc0df894a807f22f43b881d2807b045429d835e806728ac21788b10e52281c5298a5112f2139c1f64029916601f40358029139100be1ee88c4804f12b4446401f988a1f2a00bc0d7028d000e00189d1118d004632488ca8007000c458870b0045000e460802f00060bcc4624003918600bc00f80270022005400b88b1006600f445f88770dd6230445982ff076e28c41d9865d116e077408688c513a20bec17e867b018e1ac4352807d0b7a15fc0de803f000600a441481f5043e09ea01fc23911820374076838f007e016c0c48185061e04b41008253020a13e201fc239118201b41ea820109f2041c1ed83d906ce0dac468403d917e230c01782ff0cba0baa019c8b3021a02bc462402f917e007c4608017100600ba018c013106100be00f80150d4230bc51582b9161200840088bdb1162005c01388bd118228c403f8b49091e05e44618067017e284c301845b116e168458f8cd51166043451e8cc1118a33fc04b846913a200c41ca839f17de0f646228c6f008a00b45888b2713862f8c47b878d17ee03cc675892319d9007e45f88c10066007c17988c4803f231451582b9161205e455a83b907c601fc5a48a1300222f6c0138017003e001c5f789cd116222cc4608015006628c411c8383073624cc0ec866b075a00843c98603198233fc4e88277024200bc458802700fe28c42fb85b70cfd00be45b8b1f01ea00c40028c4518de2f8c45387a717ee260c01f84e310fa262c45781230e9a31341768c39052630bc26a83c10c8e1d140d7802f013a33dc187807b011e277c1148198803f22c400b80150066004446288bd05b6230410283c111660e0c1cd82f3003e08e44998a31005e114c06a81d9051a13dc352804d009d00ce46288bf1462230401e82f9002a0e0c17f8cd5118600445ed8a2b05722c240108179156a0ee41f1879300fe2d245098603004e005c66088b110ee031c01980070dd619ac033861717de0ecc45b8b1f0b7a273400281bd17c6229c6378bf7007e138c3d98983188a21f44c589df0fb633fc46082f9118603cc3a68c2f05da1d140fb40339162004401388c3007a0bfc46082f914620054019867b07d2005c17e88bd07820bec51c805918de3114459804d17b628ac15c8b09004205e455a83b907c61e4c03f8b491426180c618845b07061d1416d82050d4a33fc02f807f146222c401385f70b6e19fa02fc8b7163e07740028be311ee03cc01f8bf717de0e842be806300f20f5202cc877018e125437d877f04fe197c4ee86f50d8e0c9c154875b0ed20f9201ec8c5007a22fa01fca3d141a210c2e7822d017500f603f8027118622c451885f700e61ea43d589150d5e05941d183e9002a23041c1801117b601fc5a48017004e28c4461805f0cd6) (ReplayFast.packedGroup 6 0x1abc25184910fcd00564c987e880232fbc4af400b80160f74462400b801600f45188015038600fc45f88b1008217d445d88c70cfa01644e28329091a04f2005c00b07ba2312005c8c3116222ec45f803d146200540e1803f00e601042fa8165118e015433e8315118a02344e284e100de246c1ed83d91182122c459838500161dc422b87cd01ba24e41e5817502c2227c18d81f3105a07f414c87271066173416b872b0e5e26cc03b856f03220cb409781d100b9002e45d803d002a070c020803f062a22c445f8a31118a246c04688c11186059433784e1147a22cc45e8c31087222ec008846f17de2f6401f81ab14560ae458f800b085e2b2c0b587930f32116c01e8041062a230c0198b27146622c445f88c700aa31bc03d403f917600540208011007a22fc01f80450106058c0394045918a00540398163007e20a401e88bb116219f445f80410bea00540b288c7010a21dc46081c31462026c06d89c5091a150423183b5064100fe039801502c6231446188bf1162010401e85f5002a22ec463867d007e22c445f803d002222ec463805518de23144618073008217d42378bef002a05945ec8a2b0572015c55a850b0b02106429b868b038628c421c86d11692008c2f68b1f035a10fc0eb8611142628f43cc80a3139a2b2c51785950d3a244c06680b900bd00fe45e8535007e013c3b8845710c2230420a848d105a23fc1798543008a037419d81750635015e01e88bb002222c433e88bf118e015463788c5118601cc02085f508de2fbc00a816517b228ac15c81c31462246c0468b49138a138403788c1091a22cc51e8803070a00cc21786290f0a11e42478a130f32273451780570cea202c1c4883501821b4406681d71862115c375886101ba1f344c7839707960864292817502c2189c0cf88330c9a01dc19684c9042d015e45d801108de2fbc01e801503862d245ec8a2b057222c445f88c711862314020808d1182200c21786290f0a123c3cc8165146213844598a3d006611e450989cd145e19f4037874704ae2b2c30d805518de17d420c85370d1610e42f6869d019a30c43b8845700ea1f3402b86cd053a14343be815d129e13942ce406f918e0bcc180806f118101ee5a480c1019901ce03983dd118901ce46288b1116e231c01e86090465016627e8212807b22e41f088c4802300441ee88c4802322ec02c804100221c1445988b1007a231403f850b116e02ac460403d91720f84462401180220f74462401180b222fc33588bb008201ec20788b10bea00540b28bd914560ae446388610dd628c40e1893900e61bb40e68b49116e2c7c4608cc105fe230c66b8803075a231467f8acb085e0e141cc89d709c227140b5843f188a19cc63788b3147a122c2468a13023200f4171860303ae029c5298729164e0d345f1874f0f1e1e9c4c187d50e9a0bb414984d519ee277c4c5887d002230bc12085cc80ff231c0c9853680f722e41f088c480b3016446240639186335c1d6893e80b30f744638041002a059445d88b1117e0f8445c85f514622714246849100fe22c4020801502ca0f844638a3109c222cc1ed88b90bea2d2445f806318de01ec66088c1186222f45ec88bb14560ae41d682410a6e064c45b8b1f00b201ec45883e11172231c12288c10a6e064c45e8015116e09041cc864d0b99016655a858108321a2c67f81ad087e027c5098acb0c06165422d869d17c623dc02c407f918615042e4892480c7231c45d88b1117e015403188b880f70104458807b011a22fa03dc3e11171010645f804107ba2312039c8c70ee21bac42d863f049201a4246844c808301044628003116200540b288bb118e18d403f405b997e016a034c8c700f61ac2020c7e51189005600a88c4805f262c03484cb008232fc0474015916201cc00a802f118e22ec02a88be8107231c45e86d71162115c43087710cfa16bc2fa865d11b61bac3d5854107861b9c48a808302621a14347872d0ad5020e45886d704421dca014c41918b2316c0f087510eaa163c21286d3088613a40b74015946200a4039802f116222ec0418015016a22fc05d88c710ee1f3445e865d11820e14414867d0b5e0bcc1f089c7091a15042318517016e04da05dc8c70cfa16bc17b84630f520f8439040b7862e1faa05ac02900e622ec0178083002a22fc04dc8b10cfa003c05a4029917e22c40398083002a00bc46385af087222ec014846f17de28ac15c80b7085e18a43c28bd907c22d242478799116201cc0418015005e231c2d784e1147a0f641ed88c111860eb466b8acb01363304637816b1426273451780cf117600a42378bef14560ae405b842f0c521e145ec83e11692123c3cc8acb02d6284c4e68a2f116201cc0418015005e231c2d784e1147a230405d88c3075a335c04d8cc118de03045f18913019a1e44618801f0cd6260c3ea8cff0e9a0bb414984d519ee277c4c58c4510f9033e45e8c2f0ee2218422b866b0dd6245c0b485110f66108c67f89830112241c3c640cd922630e402fcbd917de27345f189130f22230446183ad19fe017a060cb1f00662c9c1a640bb917e22ec014846f17de2f6451582b9016e10bc31487850d162b2c55a8595140e11e43c98799116200bc4638073010600542d78113147a14dc20c88c111860eb466b85f5198231bc1f081930da22d242f688b7163e)))) (q (q (ReplayFast.packedGroup 6 0x132c4bf8c4d187230ec61883bb10b6022465f820505e60e0c0d7856100be1dd401286e9033d00ae0148003116201040068529003e0d8c45f864f007e28ac15c8b0902f202fc009842f16221e8458f8b27116e16840ab89cf15962ad42ca868b118e012c1f08b4909d62f943a78021093e1dac3c78537094628f42fb84950f9e1ab467f8c450f4e22c40208495117e231c37d8a2b156a165434585370bee00a40018b0919ae0ba43bf867713ba06f41d187e701622f6c3ad8c31007201b461c887d189a11442658067056e1cec1dd8a530cc212c42c588f0803f00fc0148a2b05722c240bc80bf002610bc58887a1163e2c9c45b85a1001a055c4e78acb156a165434588c7117e0104001804b11660f845a484eb17ca1d3c010849f0ed61e3c29b88b109460b8c51e88c3001608e416d8cd704e20124338823d188a00dc3c8805318de007c2de80b317b6124c1dd8cbf187633fc035401f803e14dc46384a311660f6c2fb86af038a124401584730492030c0628c311872009c6268cff00d600bc65f897f072624142ee4053808214dc46388b109462d24345802900062ad401f88b70b422c7c58488bf19ae28ac37d84950b721dfc33b86ad0c22181c5ed849313ba06f41dd8cbf0eb630c461d873d0eba1da40138807029d012e45888c707c2008a006c03f116e002c461804501a2012c04e800c809722cc463804a801b20cc006404b91620f840114013807e00a40018041118e004a006c09d0019004e45b88c301ea0e640058045047222c42fb8537009e004c02588b107c2008a025c8b305c6014c113809d13e205142c9804b11660344352813a809723c418389b5048e17344c9807c802722c445b8537009e17dc07a83990016011411c80130036012c0a5805711620f84011405791660b8c04e89f100ee05142e6824d1326164c078892b1109013e0ee80eb116500fe0148003008222fc46388b107c2146201cc8e90c6a2f6a014c8c5116222fc020802900ae31bc461803911820eb466088c7117a28c402c8c2f0b5e335c51582b907c22d24270896b147a33fc0308ab50b0214dc0d6843f007e284c5ed860308b6018c037882d094e294c116804e80df018c0148c2f07c22d2451582b9117e231c51888bd00b201842c0843f035a284c0208537007e2f6c301845b156a1bac4c788b119fe16bc2708a3d1166002c01c88c10706015c63788c3075a330417f8cd700f608b40274063805230bc1f08b4914560ae445f88c7146222f402c80610b0210fc0d68a13008214dc01f8bdb0c06116c26681d70d162ad44588cff12d61244246848b0b5e138451e88b300ae31bc461803911820eb46608b1f116e19ac66b800b0cda0b8c32180a71596294c04a809680c3231c45f80291462010445e87cd00c2018c5ed8c2f07c22d2451588c3116200e44608803085e0164565816b14260ae421f82bb08b633fc2d784e1147a25ac02b8c6f075a330466b806f105a129c529861b009d01be4638a3107c22d2451588c3117e00a445e86eb0082263c45880391182200c2178059159605ac50980610f9a018c5ed8c2f057210fc15d845b19fe16bc2708a3d1166002c1c1805718de0eb466082ff19ae01ec30d804e80c722f443088b108ae1bac005847b0dce1a44344872b0e5e15aa030c3e1169228ac46188bf118e00a445e86eb1462010445880391182200c2178059159605ac50982b9087e33fc4b58491091a122c2d784e1147a22cc005805718de0eb46608b1f116e115c3358c2f0bea335c29b82e30da231140eb80a714a61ca4593834d0ed6116c3d389830faa1d34176829309aa33dc4ef898b10fa23dc5ed847b0ee21a6c25a4057918e17d42d787cf07c2231201cc8c7117a1bac518898f0b5e1e9401c88c4805333fc4628073163e22dc4638a31116201042d788bf19ae230c0058a2b0572023416d83e1047223046608b4913ae13841d6820505e60e0c63788b3147a311403c8ab50b0214dc34584cd130e06b421f81d709ba284c03d80571162230c46380410b5e22fc462808d14620f844b5800b11820814179838309c222cc03984cd03ae275c11c848b05b622dc171834f07321dd4030800b117e231c5188cff11620104462808d118233041f089d718de16bc27088b3047225ac2458c45169228ac03c858100e61a2c55a88c304820bcc1cc877501b20a4451c8acb0b2a1a7451e88b7163e17d4102838300f60b9c15c81ad14262f943a7843f0ed61e3c29b82db130e13742668611075a335c055806f005230c43d388cb128101860d786dd0e8a009412f825b010224a43f04057845a2fbc15d869d1452004403182e71596028c5ed80610cd6015a03dc8c112f219c42cb4079801622c44628041117e023405488c280c7230c1d68cd717ca243c3c8801f00c6260c61c87d518621d34335895880eb14bc3ae875a80e722c446380410b5e231421c406f903e082202fc7b50f5e169a02ec8c70dfe1e8c236403d90de00f201fc8b10bfe218437587710892115401f841280b3231c43085a910f5015e5f789cd118623041d68cc119ae002c0088be30f4e2fdc4c187d50e9a0bb414984d519ee277c4c5887d0f2228341458357063d013e3c6868b0d3901160fc8078808322e41f088c4807f002c458869908f500f64bf802e805b00b42174033917214dc2fb88c70ab6) (q (ReplayFast.packedGroup 6 0x269c00e40038006014e4588053117e2314002800b00ae231c43b805b00b223041c18a3107c222e424684910b5e150423186bb080a038409b405b918a0f8400288bf00ae231c458805311721234248854114620bdc2314059918a016400288bf00ae231c43b85c5118901661f088b880af0f744624053918a014c1f088b880a7014c46388b10bea231451883e11389014e1ee88c4809f2334476892e807f225401f404d94620bb2025c8bf0efa1952024c3e11189011e3c1842d105219744ee86ca802b231411883990029010e00b83d48083277c015403390fa009c3358032807f1e041f9403d89f60a5201dca2d115100e62688666800b00141ee88c4806f28045168666806730c45004031861e09f447d401d91d60072017c391075601d2015ccf7148500a65f2874e804b33fc3a64021945e1f2a00fc45b0f95006e51787a68027031c4634011851e16b2002ca3100090036463884f10e217a2003c92b04a900164638005116222cc3c38022800b00a400188b1118e22fc00288bd0dd6216c31e8041001a14a42fb8537000e1e8c3d2891500220f4c1d185c10366178c39883e708fa1eb44794007800a30bc0148a2b1612231c00188bd10b622fc02086eb012200342c08b11116214dc31e85f701322f6c58f8b27118a22dc2d088c30ab60f240b2899f002630e400d88c5117a00a458480411456001c0ab81ed17c623a44ed83e11691006e5f78009108e18641f08a0d16922822009c8b1000a22f446388bf0dd60104014800310b6156c2de85bf037a31bc4618165012222dc1e4899f185e28ac15c8b0902f202fc010800d0b022c443d0849f0a6e18f42fb809917b6180c22d8cff0cd6335c00988b1000a22f446388bf0dd601042de85bf037a31bc617802914560ae458481790006216c04880bf004200342c08b110f42127c29b863d0bee02645ed860308b633fc46288b70b422c7c335800703da23dc3d9886f1316132c0328c451899004e5f78009139a211c6228619189a1e9c497803c802322f4406840d0b1614ac1bd847c801b00a446380030082230c0058787118a0e2c11c88b1001a0bfc3d187a5083600242548547014a0014617802914560ae45848179118e000c45e885b117e01043758091017e230c00587871692284c010849f116e168458f88c50472003417f841b085e2c4459389c30ed6116c1c5800907b212a42a383990f4a1e8c1ed88b10c7a16fc1d181bd016610ac6378bdb17c623dc0088c3911d2276c00d8a3d0b32010c5298a5112f2198433886b5019603241f8858b07aa04fc10a835b0249004645e866b0f6633fc437898b099e01946228c4c801b00a451582b9161205e44638003000a22f442d88bf00821bac04880bf1186002c3c38b491426231445b85a1163e22c431e8c2f0ab617a41e481650b7a16fc43a8871133e06f40cd8bdb001a07b45f188f7002230e447489db003628f42cc86710025006e4588022802700240018b09145622c42cc827912f219844f683d5100a1424408834f0c3d004645f8005117a19ac617802914560ae45848179118e000c42d80410dd6024405f80210f0e2d24509849f17b6180c22d87b318de33fc437898b099e01946228c4c801b231411c80f503ba043418988a0800b231401f88b700520034004800b04720b6c00180411186231c45885f70a6e004c04e83e10056001451c800103f20ddc4c388f10ad2158c21884211229001645888c7117e00340148009008214dc1f0802f18de28ac15c8b0902f200fc05f8b4914262fbc58f80230016230c11c8013116e027400185f700562ad40028a290042127c15d80110a5228f462283db009e03d42d0839b19ae009404e80f50736002c11c82db1162006c0238077006205144c98593125623c4219841901c2007c01d402584ee32fc32783630f4e00944c9892b06fa147c1ec838113061f540e48cf713be262c43e890b09c630c448786eb10b6276c019840302ca095c47383c703c500be17485b9025615ec2bc83d6804b013401289b4805704344504025948e1a1a00fc1f91055004e45888c711660f84011400d801608e451582b900522c2401081790006010445f8cd7118e22c4336803f116e2c7c05f85a100262b2c2178b11164e1e8424f800d156a14a40ab868b0b2a273c3b5804b11660b8c1f08b4909d62f943a7878f003e193c1b1802b18de00bc24584910c1633fc0128537118e128c3f381490b7a00dc279830d04922f6c3e28c310982016a012c00b11860e6401f88b7163e004c565800d009622cc1718029013a231c45f804100060f845158ab50b2a2c243458b4909d610bc5888b270b42055c4e78be5057205e405f87a10e9e22c4294801f0c9e00ac017848b0042127c3b5878f19fe0d8c29b84a3008a08e416d8cd7122a02cc01c808b197e0bcc1e0834f035e124c3ba802504be096c2e683af08e61f8406a8970806f14dc2de85890a0227a41af402f8052000c4588041117e231c1f0853709461ab40598cff007e00a451582b9161205e405f8013085e2c443d08b1f164e22dc2d0800d02ae273c5658ab50b2a1a2c46388bf0082000c02588b307c22d242758be50e9e008424f876b0f1e22c4294801f0c9e230c2fb8c450f4e14dc0ea83d9005631bc04e83db147a0e64005804504720b6c66b8bdb11d21e4443e898b005e) (ReplayFast.packedGroup 6 0x28ac0468bdb11ee007c04b80270072276c2cc8403156a005c30a8c4510f9026648a877317b623dc00f8097004e00e44ed85990aea01e2042c8bf000a1974001803b003201c4414806f0166018c20880b1010901060018005117e02cc037865d0e4a013445e803b0032019c00887bd0f6e01b404f800f0fde20a402a88b10a5214dc15087fd086500ee46283e1117100660298b09012a131400288bf0cba000c05580bf116e16840168a33093e02d43b5804d00de02a4637803b003e0104049803b000a22fc32e8003015622dc2d08019013200ec0018005117e02cc414808311620154330806f0cba1c943fa80ab163e22dc0118a3d00a62c24515859908062ad400b861513f502664ed80208033000c00288bf0cba02ac45b8b1f016620a404188b100aa198405a80530b4200b404a80bf1466013461888c5004628f4584806f145600dc00c809911ed006600c88be8083262c26580411462029a049c8c507c22d22010c005117e197400180ab116e02cc41480831162015405a806f0e4a1fb404484d117b6024c04687730026011c035853307ce31140e38415084a008443e403b8006001445f865d015622dc58f80b31052020c45880550cc202d402985a1005a025405f8a33009a30c44628023147a2c240378a2b007623dc014809987c22f6c5a4808d13b6166404c4037806e00a40278026816b168401688c513860f845a440a3804622cc46280b5001501e645c85f70a6e01e2028c023147a014c5848003000a28ac4588595050613ac5298a511012146c4b7805080830014001806f117e02cc39287bf0081008e05188b1004502d608c84d281470f84462409b917e018c00280b301460af204cc09b0131011e04d80468167026c29840598136016201ac09b0069003604d800c80bb026c02e40938136024c4634069813601a2009c09b002502c604d87ba811b026c04640ad8136235a055c09b074a231a045c09b0115022604d8088810f026c043408581360212054c09b0201018604d80608107026c04140818136020203ac09b00e9029e04d86ec814b026c23640a3813613d4463407f813601fa04fc09b105d008e04d802280f7026c03d403f813600fa03cc09b00f101de04d807680c7026c031407d8136038a038c09b00e1019604d806480df026c037406d813601b2035c09b00d5019e04d806680b7026c02d4051904a0282016c09b005a28f446283e100a100b60298b090006001451588b1005a294c528880912de2094053809b000a22c401688090006294c04f8a5112de20945188053161201bc45f853100fa217c3ca865d0e4a029405188b6814f160442f8b1f0a360282052c09b001622cc0868003117e00141c388bd118a08e404e88a080fb026c002800300de22fc29888c511622c7c1f088b901c6004c46b8388805b026c51880531612231451588b1005a217c58f83e1117217dc03e40a3800a22c4404800314a629444b788250a36028604d8005000601bc45f85310b55027e04d88c511620f840114019988a0062024c0250e76117c0154033961222dc58f85a100910066019801910f9026e1ee88c4813302242d989150aea220200dc8bf188a006a04bccbf1316126c020ccd51186230465f818f0081008605084de8037006c010866b089d007e6188c45003d012642f8048811f22ec45e81ff02061532024c9c300922d22039c553101a1f1c40b40558a261fcc43688ac809b000c002808f14620e1a020c7d500820092017c3a7075200ba023c073091a011c4634025809a01540124033806622fa030c0610cbd01d603a85c8811f0f74462405980b20012026c08f009902560298b0914560ae40bc4091800a063c001408f80aa0a4a028c051118d023631a88c68117131c463408985ee231a043c6b9118d02162fe88c68107194c46340818df2231a03fc47f118d01f649b88c68047008c463407b8652231a03cc2e5118d01de37f88c680eb1ea446340738e02231a038c5bf118d01be3cd88c680db2154463406b9126231a033c94d118d01863d588c680b716f44634059917e021c001405587ba2312023c5bf036500c601888ba807f0e8c4634035918e225c03088c68013000c00283dd118e1e6c45f88770df61f9423683c5010e22f4029810102ca147445b84bf00160b6c44b80590cbe22c424a8009071608e4208805513ba0e8c05880010c7210dc127803505a20acc01f88b1001622f416d824f060e10dc15983d50bee0fc430e403f87aa22cc07481dd015a160a004c06707ba231c02d80530012002c45f800500060f7404388bd007e011428e88b701a204040b288c710ee1bec3cd88970bd20f1416d838b04720fdc39b830f031201c441983af006a134c0298009116622c445f8783000a22ec1c5823907c222e4107849708ca011c13982c904a1019e1f088b8807f22fc00183dd0a3a22dc0028087117a014c0808165118e21dc37d879b112e17a41e284bf10aa002c16d85bf0b7a22c424a803f00120e2c11c806b026a120c32d83f70e6e1f8c3dd8725061e019a035c8bf00060f740028101118e10441d140678942062437e81c7104212ea032c84f118d018e37d88c680c31bec351405f80a6002202dc8b100aa22fa02cc8c70e0e16fc358403b925e1bcc476803a80af208c40883f4803b2c242b881790f2a0f8c5658ab50d16))) (q (q (ReplayFast.packedGroup 5 0xf8400988b10aca0ffa00ac8c5000a000c03788bf016622c403e8a3107c2004c0568388800f28c400288bf0cba02cc414800300de027c02c88bd014a001c02f8015116214a429b85f7002e1fac036806500d2003c00c85a30aba157c3be865509f6087200cc01d000a22fc32e80b31052000c037809f00b222f4052800700be005445885290a6e17dc00b87eb00aa01b403288c500e2004c246804700d60f840f283e70c0e1574025801911a50076002882900b222f4003805f002a000c04588bf01660154458852903c230c46228053161202542628a2b085e0f8c0118a3d003a127c5658ab50cba01bc04f80a50a6e17dc00b87eb0a3600cc3b582ab0d16231440688f107a60c1c20c81af17b632fc47b887d0936006c29386bd0d6e00f40434021804622cc00283410685006e45f80050166000c414805503c2311402c8c31012217642b98b4900a200e46268451115e009401582c112fe31bc3bf809b1139006636c8056802b0a341488011118a002c41980a30029001e02c88bd05220044462800b0472008c4598007021a2282003c8c500b222f4148828d147200441cd8005105222fc32e800300de02cc04f80a5001608e401188b3116214a42fb8537002e1fac28d8563116e23c4183874b048e264c0038908802f22fc00280b3000620a402a865d00da01943db87bd054220dc2a94011805a014c5848095098a0014001806f117e02cc458804d0cba022441480ab117a30c43928055116e02fc3fa85a11466127c05a876b007600640338071010a31bc0138011008231143df801b002e1854155809710fa23dc03d8bda8037001445f80b3000601bc32e8725009a22f405588b700760064033802700221efc0428c6f0126014c5848095098a02fc2d0802d1466127c58f8829010622c402a8661016a1dac6188023147a002c515805f0b3219b44ed8029009e006c04b8021006d01ee0468772804f22fc02688bd000a197400180ab116e00ec00c807102ca014c05988b1004622cc03787250fea002c16d808101ee02244628239004e01dc03d88350ee602640eb85750ba6157402f880d079e023c18781a101ae15b40848126813322fc458803b0112009c03b8915118a0f8403c4027918a021401188bf009a0f8463780050cba000c05588b700760064038809300a62c2404a84c5017e16840168a33093e2c7c0598829010622c402a8661016a1dac0378725186202040448a3d145602943df8099000a22fc059800300de1974392804d015622dc01d80a50f7e02140118c6f0126014c5848095098a02fc2d0802d1466127c58f8829010622c402a8661016a1dac3fa8c31147a) (ReplayFast.packedGroup 4 0x2f6c47b801f000a02cc02e8077000231bc41480550cba004403788b105c602f42b280d1156a14a434585f70a6e01e40f08c45002e21f43f5898b0aea15742658acb11e2006c18381af197d007602f80f5003a04344c9810a803b017c45f80050166000c41480550cba001c0058059117a0b6c462823900de22c429485f70a6e005c3f585750aee01e42b281f50d8213ec15e401980a62c2404a84c5002a02fc45b85a1005a28cc24f88c5001608e400380231166016445e82db07c22d244e1876b18de0014001806f117e02cc0098b1f105201546188011147a024451588b1106a00640b2805b007e24543b98bdb11ee007c00e88c500b222f401188b3002a22dc04e801107d2264c1ec83e107b6001c00582db047203d4012838b011e00c408580210469009600188b10bee01e42b4880c803b2b2c02f8045017a034455a85290d1617dc03c805103c2203401c84d1006e15744c58c450142132c62687f112fe198425783bb00910066002800300de22fc0598013106a23140058239004622cc02c88bd07c2003c00a88b71052015432e80111162029c1af806d03ae181c00c81f505c6017c07a85750ad215e405083fb0d821fd43db87bd058a189436f843307de15340578042803323140058239000e016445e82db000a000c03788bf0166)) (q (ReplayFast.packedGroup 2 0x125401a806108222774006806d00fe00bc2fb85370f86168c039400180b222f401188b3002a22dc04e800b0022231400288bf0166000c1f08019000201dc02e8075003a01640298b09012a131400a80bf116e16840168a33093e23140058239000e008c45988bd05b60f845a489c30ed630c445f8003011a) (ReplayFast.packedGroup 1 0x8c500020f8445c400194620014001806f117e02cc46288b10026003c00080630012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400000080000000a0000000000008000000084000000020000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000080000000a0000000000008000000084000000020000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400000080000000a0000000000008000000084000000020000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 86, 91, 123, 173, 175, 207, 234] 0x400000080000000a0000000000008000000084000000020000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
