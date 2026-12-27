import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2d459895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe6dc638a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xcd593242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11d80a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023e478881)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xdbdb035e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615428)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb5563234)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xeddd4254)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd4da2246)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2c45688d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c264)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11f88e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x79072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x160eba572))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb155b2b4)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2444688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106605262)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11e88c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12e82c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x154878))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11161b268)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb956b236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf1ddc256)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd85a9248)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120890)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1005f93f0)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe45c124e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1368bc)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c728e3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe7dc838e)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcf597242)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1318b2)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf7de825a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625449883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x110619268)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea394718c5)) (.fork (leaf 0xea1cc32855) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12b8a6)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd65a5348)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc758730c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe35bf24e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x114e22442)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 6 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb355f2bc)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2844f81f) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12a824)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfb5ef3dc)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b924c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13583a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc33857) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbc5712e0)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x110a1f)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12581a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10d613424)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe5dc4250)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459833) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x117e2826c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61d439853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xce595242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e003fe)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c718c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbf57723a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x16629c51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d8aa)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdc5b1360)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e27c4781f) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xeedd63aa)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd5da4246)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45288d) (leaf 0x150870))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc6d8623e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe24e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456891) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb255d2b8)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeadce252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x107607262)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc357f23c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfadee25c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a25449815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b736c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578a9) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x111e1c268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844f899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12c828)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd95ab248)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ce12422)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xca58d240)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x128820)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0xe618c29833) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc758e3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1298a2)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850))) (.fork (.fork (leaf 0xea15422815) (leaf 0x122894)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc157b2f4)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf8dea25a)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3945686d)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a268)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb8569236)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf0dda256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x124898)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133836)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc8589310)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xff5f73ec)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x115623444)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb4561234)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1be27c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xecdd2254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123896)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b45288d) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfbdf03de)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x117195) (leaf 0x144858))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba24c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023f478881)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf4de2258)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdb5af24a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x152874))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10de14426)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c678c7)) (.fork (leaf 0x16a2cc51833) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x118e2a26c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846f8d1)) (.fork (leaf 0xee1d439833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x167ec829a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11d88a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12d82a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdc5b124a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134838)) (leaf 0x1f637c6d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf21d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb5d64234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xee5d53a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd55a3246)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc658523e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12f82e)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe25bd24e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622b454831) (leaf 0x185703604))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4d88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106e06262)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5a034)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12e8ac)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11161b434)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb9d6c236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf25dd256)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd8daa248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xde19c27847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1766e55c8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc9d8c240)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x130830)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c1380)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16e2d459833) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x129822)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a472869)) (.fork (leaf 0x13623c45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x122814)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105603262)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x106a0b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf85e925a)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3946686d)) (.fork (leaf 0x13625c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdd5b324a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x110619430)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf05d9256)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x124818)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f861) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf37c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x11a804)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x15e2444788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce38c63867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc4581300)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6a054)) (.fork (leaf 0x16a2b452825) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xfbdf025c)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de3ac738af)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe05b9370)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457891) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1358ba)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 21 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f891) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12589a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10de14266)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a473869)) (.fork (leaf 0x13224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x11862926c)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x202384688a1)) (.fork (leaf 0xea1cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe7dc8250)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xced96242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x131832)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbfd782ee)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x85)) (.fork (leaf 0x1c629c51883) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf75e725a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdcdb224a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10fe18268)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d239471865)) (.fork (leaf 0xfa1d439855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb6d66234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12b826)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd5da4346)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f87d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc758723e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xfedf625e)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x114a27)) (.fork (leaf 0x16e27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4781f) (leaf 0x14785e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xeb5cf252)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19a2b44680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132834)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc357f2fc)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef25c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbbd702de)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c22844f899) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd9dac248)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10d613266)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1288a0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11762744c)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb0d5a2b2)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe95cb252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd0d9a244)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x105e04406)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf95eb25a)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a432)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf15db256)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd7da8248)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xea1942a845)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1338b6)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120810)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe3dc037e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13683c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xed5d3254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd45a1246)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x73066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfc5f13e0)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2644b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f02602))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023f460881)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf55e3258)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdbdb024a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615266)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe6dc6250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13783e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e413b8f169de7256c3bc8ef30ef93eee21686069f732534186806101813ede137826d1e2d3ed612582511e353ece6fa8e049ecb3d946134fb19eca30927d7cf6518453eb67b28c209f573d9460f4f599eb22d027d4cf59167d3e9e7ac8b3c9f4b3d6459d4fa39eb22ce27a3cf4716653e867a38b309f3f3d1c5974f9d9e8e2cb27cdcf4716553d2e7a58b169f333d2c58a4f979e962c4a7cacf4b16213e4e7a58b0e9f233d2455a4f8f9e922aca7c6cf4915613e2e7a48aae9f133d545494f4f9e9e2a0a7c3cf4f15013d467a88a749e8b3d445394f5b94ca3d6c7a28a569f0b3d6c5294f8392961aaa7c0c94709b53dfe4a481229efb0734347895c9ef71a9c42f4f79929e01d47bbc32901a53dd62e389d90b893dce13a8f169ee315842e24f6f8b96154c2d84f6d8a7614f44b64f6b92ba1a14438883a9c97392c78b4f6981ae253a7b3cc390d5230ea7b2cc1b1e4a30727b1cb190ab62c6a7b0c6310c6618d431b8f1d0e761cfc4b64f5f92aa06942b586249c4f253c0698e2701b13d0602d80569c5b25641158e2d04653cee46c88689e7b13bc03c89549e972c2c7918b0c9e8f2c9c5948f438ada15bc4aa812112bd3cfe5a18b451e9b161c4a84f59966a3cac59b4f5395be03345704f5d9eba2bc456f8ae11ea63d747ab8f4915e23d645528ab5158e3d745798acf15b13d4e55c899115753d665708adf1536262454e4f5d9eba3d647a48ab71eae2aa47a98a991e9e2a247a68f3f1e863d1c7a58f3d1e76380c7008a189e773cec5134f3d9e7a28d27a5cf4b147d3d1e7a38a4c9e873d0c52e4f3f9e7e29b27a6cf4d14f53d667a48f571eaa3d3c7a88acb159a2ae455d8ab5154a2a9c54d8a9d152a2a0c53a8f591e8a3d0452a8a5714a2291474d8a429eb3299452f8a6101a23d627aecacf15b93d6e7ad8a411e3e290a7adcf4114893d6628d894e9e932aac7948aac9eaf3d547a98a969eab3d547ab8f491e8a3d045338a6914c2295452b8a51148a3a645214f579ea229da7aacf4f15093d4e7a98f511e9a29e27a9cf4f150d3d465378f2714e13d3e53e8f2114fd3d3679f8f4914d53cfe7a18f3f14b53d0e7a38f4314953d1e7a58f4714793d2e7a58f4d1c0237fc50b4f4d9e7628927a5cf3d14653d2679f8f4514b13cfe7a18f3f14913d0e7a38f4314753d1e7a38f491bfe37f450a4f499e76288a7a3cf3d14613d1679f8f41148d3cfe7a18f3f14713d0e7a18f451bfa37ec5094f459e7628827a1cf3d145d3d0679f8a371e823d0c6fc8df7141d3d0e79d8a1c9e833cf45154f3f9e7e3d046fd8df914213d0679d8a1e9e7f28b479ec94914513cee4a28a1a9e7300244e8800a9e6f00244e7800a9e6b00244e6800a9e6700244e5800a9e6300244e0800a9e5f00244d4800a9e5b00144be80069e5700144bd80069e5300144bc80069e4f00144bb80069e4b00044ba80029e4700044b980029e4300044b880029e3f00044b780029e3b252c4a389689e3725244a289669e33251c4a589649e2f25144a489629e2b002c4a180089e27002c4a080089e23002c49f80089e1f002c49e80089e1b002c49d80089e17248c0054f099242002a783c91f00153c1648e800a9e0723a40054f01900e002a77fc80500153bf6401800a9df71b040034ef98d7e001a77bc6bd000d3bd635d80069de71ae40034ef18d6e001a777c6b5000d3bb635980069dd71ac40034ee98d5e001a773c67700053b9633a80029dc719cc0014ee18ce2000a76fc57b000d3b762bc80069db715dc0034ed98aea001a76bc573000d3b562b880069da7151c0014ed18a8a000a767c503000d3b3628080069d9713fc0034ec989fa001a763c4fb000d3b1627c80069d8713dc0034ec189ea001a75fc4f3000d3af627880069d7713340014eb98996000a75bc4c900053ad626380029d6713140014eb18982001a757c4bf000d3ab625e80069d5712ec0034ea98972001a753c4b7000d3a9625a80069d4712cc0034ea18962001a74fc4af000d3a7624580029d3712240014e99890e000a74bc007090a001274ac00709060012749c00709020012748c00708fe0012747c00708fa0012746c00708f60012745c00308f20002744c00308ee0002743c00308ea0002742c00308e60002741c00308e20002740c00308de000273fc00908da002a73ec00908d6002a73dc00908d2002a73cc00908ce002a73bc3ff001139d61fe80089ce70fec0044e7187f20022737c3f7001139b619a80089cd70ccc0044e6983ee0012733c1f5000939960f980049cc707c40024e6183de001272fc1ed000939760d980009cb706c40004e59835e000272bc1ad001139560d580089ca704ac0024e5182520012727c1270009393608580009c9704240004e49820e0002723c1050001391608180009c8704040004e4181fe000271fc089000938f604380049c7702140024e398106001271bc081000938d603f80049c6701f40024e3180f60012717c055000138b602880049c57013c0024e29809a0012713c04b0009389602480049c4700a40004e21804e000270fc025000138760028023000d386e0028021000d3866002801f000d385e002801d000d3856002801b000d384e0028019000d384600080170005383e00080150005383600080130005382e000801100053826000800f0005381e000800d0005) (ReplayFast.packedGroup 6 0xf341bb4f49870a257a7abc3f321c93d5678f848c9ebb16542c78f189f1f256436488b70e053e464a9860f13ce182a726ce4d1cba3c5a7a5c9550ac618cc3134f478ea21d3478c4f59929e3da44c380dc9eb70b7416c896aa29b45347ad8f591e8e3e645928f4b1f223e3c7ae8f551eae3d245838af516122ae45678f5315722bd454580ad12993d4e5498aa71ea62aec55c8af715ea2a6c54e80cb0a22253a7a9cab515462acc5648ad91ea62bb27c7cf8f15862b3c56b4f91959e3e4456c8aef1eba2c227adcf3f169d45365a88b609ea33cfc5a64f999f323d447a78aef229a3e4456d4f51960a3d3c5748adf15c22c0c57b899315e93d3e8a68acf15ad453e7c68abea29b3e347c78ac49f1b3e348a6914f1e9e3d448a58f5aa29f44f4548514da26a2a828a5ca5f095a29828a4cc0d1e5e303a8a3cc471e5a31228a2cc550dca315a8a1d143129e34641968d16a287345c4008d18a28325448a0895d1b1e23346c851419b1e42e46c85025a04a36fc7338dbca04b25748128dbf21d636f2812d02512c13e266f28f371bcd44fe6f68f391bdd3e467c78ac91f2244d47ab8aa49f1f3e3c89f913d1f1144fe89a8aa2a27b2a2c4a98a8d1ffe25327b3cc3b1ece257c0f58c38a277059c4aa51398ab2181a89bc9550ad61964315513595363cf454e513392b6098c0dd829aa2633c74897cf291e3544b60f0820f036944ae2b085c2a25325747778ee91069449e3418702a24b1f943f1896ca24743ac476841ca24318d43198feaa22b3c941019114a23f1cc44b6511d8e1e1c6425091191e3a1ca44b6511b8e321c4c77784a11e394466393910ca22f234445a88aea22b06f40da51138c1a254a888c5590c19443e6b783a91ae144363968f1ca21722e445751098d9222dc457510784ba44163928958a2073fdc78c51019ade0e746b850ff8b8243d47588f1ca1fb257441d89f9107943ee4a78ec31d9a14a287cc77712b543de3028952a1eb16f476a85c0a1e7097c12c8f1aa1e319842b285bca1df2f0c5e2864712a543b666e8cdf20de1ec44ad4f7384e23dca875c42b1cce2572874c41912c1439e1668e5f05a543960f48380a1c7204c40a8f18a1c316b44a84e679212254a716c959046638b44ae837f06ee399c7298f1aa1bf0f241e7896aa1bb255c0a7813908be06640bd50db823a059a86cc6d90dbe3c6286bc393072a3c6a86ac09701323c5a869c35706aa3c5a868c95b0efa27e43bf50cf929e14ac75f8526a19b3ed411650cb8ef2256a864c4290682107a863c83712b9431645e88b9118225740e4822aa187238c2de50c19ade21d46b850bf9faa0b3c85ec7ad0f663c7285dc9e10fa542e61eb88bf12b142de2048405201542d64af81df072642ce1c58997070940de1329036a1631fbc3fd896ca15f3cb47e450ad8bce17944b650ab805a2532854c6cd1e31429e6e384491b9140966de8dbf204a23f44ad50a58ad6257a851c5c513aa170a850c7a50f3e3c7284fc87710fa25b284ec81b10323c6284dc6cf0df542665bc8b8ca12f15fc7fb509589c218a2849c9d70a61424633e877ea11f036c4a7508d8f02256a808c6a711c64042845c33b208542260be8956a10f27743135085875e25aa841c86313fa219a840d0190df941fe75e8ec50a5941f66d28f331b4d41ee75e8ec50a6541e64d0817ca0ef253c0cc80dca0eb255c0cb901ca0e70d0420e50718d8e1f4a837ccdd05c2337a836cd6f1ae2220c4428f1ca0d703744a750699e3a419e3418780a0cb19843328f68a0c70cec4ae506184ca106282fc585115d3cf603b8f3d129d41766588cc4a0b7161447086c9205541666928f311a4d412e6e6904aa0af253c0cf80d6a07740ec4ac50558696104a829c9bd083541463168954a09f0d0420a504da03e3762825d01f1bad40be817895aa09321bc436896c9ff715fc2b38ffaa08f1b4437d50458cc21974335901d12a9410e214841ca08321944af503f92aa057c81e8952a073073c81c503d8c6618b281dc70d0e161bf281cc68d12b940d681a8950a06f10a420b50359dba3b642d450338aaa3c72818c5f50a9140be14b89af053140b62e685c4a057283445750298b9a17444b650279ade0e5c6b850259b7a10c46df50238e32276438b50218f4225b280fcdd11e6a374a80ec95702a6402a80dc5bd13de16fa80cc71f0e4225b2801d00312b1405e354895ea02b25442d589ef0b51404e350870ea0231c44500870ea01f1a2447b8836a01b05fc4ab4fd79fae256a805c17b12ad40261c389b50711401e0c28956a00b105c4b050038d8a19f437d5001840207ec78b4fff80c213644ad4ffd92ba0ddc1bf8e5307263c6a7e9c20b1fa53fee79185fb0a9e15227fcc5df0bca3f527fbc5670b793fd6791854f0b1215227f9c185134a05fa7f8c2df05b63c6a7f7c64d0c9e25b27f6c71313fa1c5a7f5c7230e3a3c727f4c95708b2056c09c817a9fcf256424a87230dfd3f9619d841e9fc70d2c7f0c44108253f7e3f687f712d93f563c88fd49fbb1f6c3ea896c9fb709f413f8f169fb3257c486869f10fa21827ebcef30efa3f563ca8f1c9fa7081478b4fd180ba181a7e7c955088201bc0b34fcd8b8e27ac2e04fcb89b225340648fc981c2038c78d4fc7921623ec20d4fc58886104a7e1c68710e220e27e0c7450e923c627dfc4131f7b)) (q (ReplayFast.packedGroup 6 0x361c8a54f859b0a3e12953cd4722874a9469b4f459a2a3d127c3cd131f0d416668890592286347a82cd0591a594a9695192a51a16450c68d52a5a0b234a2951ccf52543338494fcccb253b32dc94dcca7253332448bccc7b1ecf45146334f95986e3e527cecc351f393e7e6198f9ea28f30bc7d351459f5645148a38c2d1ece30f28a3d147189545168a28c589ecb2ff47b24fb197f63ec27d7cbf91f5d45265fa8fac9f574a5c7d5914917e645e46015149a292304294bcbdd252b2f1c949cbb125232e6c947cb8b251b2ddc7c9cb651f373cfc5aa4fa395f644d279fd28b1e7e3e8c7cd8b1d15f23e4a79fcf3f168d4a2e5718f89957a2b427c5ca511f1544fe5278f8a9f673ecc89f8f891bd544fe89f8df29f673ecc9458f891bd14a2e89f8df0a5134a246d191411b314a2683e8daea297452c6d091411b2d452e83e8dac9f0b3e146cf91411b293e1683e8daa9e8b3d148a18d229e8b41646984f879f0e450c6904f87a0b234ba89ed13d2286347289ed0591a553e567ca913d1ece311289ed14718a53e568a28c609f3b3e747ca8f6718853e568a38c509f3b451462f4f9f9f3e3e747b38c409f3b451c6274f9fa28a31727d3cfa71f3e3d9c61f4f9fa28e31327d3d14518b53d967b28fa722f2302a7d3d14918313ec67d88fa722f230227d3d149182d3ebe7d78fa722f2301a7d3d14918293eb67d68fa722f230127d3d14918253e967d28fa71f2e2c847cf4fa59e7e2d2a89ad1351f4a3e747ca8b1ea26b3cfc5a44f8b9f1644d489e8f871e8a3e148a552879e9e2532942cd091a0e4a14683830f1a114a163ee895aa5072004196894ea23f18c431a86370c66447434e8f1d09421c4c88c911e9f7f258421f8fbea50325842218fbea2e7337466f90ed22e549fe79286d70d4619e2895c5cb225545a64af843f22d144b6792912ca4fb3c84046806f00ad430e02084ad218541ce4b0842920e540de4b08265085240dc4d2841ca4f740dc4b052799e4201cc02b52779e4a06f419e81b4a4eb3cc43d38808a4e73c8402d826700ad49c6791812d0236043281fc153207d49be45a88cf115d3cee0f2895f03ce3cea7b7cf6f12a13d7e0cc8f5ea4db258413d8fc49fc73f8c4b04e319c7638c41684e3d9c6638f4168526b85aa261c168526992ae42244cd8180a4cf254c30789db0c19499626b8f290c861ebc282526392c210744d28416a0ff41fc4a74ffb903e3fea930cf290115497e20d8960a4bb104c4b0525b883a258292cc38112bd495e3158954a4ab189c4aa52538c16254a928c60912a5493e3078952a49b18a44aa524b8c4a2552797cf2f0cdd49262d98950a48f0a4c4ad52459e4a19e2921cf3311d5490641c895ca47f21844af523d90d2257a91dcf35124948e679686c2a46f217c4af523590ce257a79bcf3708c548ce062894ca4633ca4282522f8efe256a916c77b12b53dfe7a18f7ea4573c940da52298efa256a913cf27098548967988808a4471c0c4ac52218e02256290fc37712b94876791810ca4370a444ad5219852a256a90bc29712b5485614d895aa4273cc419b52118532256a907cf2b0af948367908056a41702fc4a6520981922532903c0c112994816061894ca407031c4a65201845625628ffcf1f005547f61148958a3f73cb40fc51f986fe25728fbc37512b947d61bd895ca3e70de44ae51f186fa25728f7c38312bd47b61c5895ea3d70e244af51e9870e257a8f3cf33080147967938052a3c73c8c2a451e182d225528efc16b12a947761198958a3b708c44ac51d9845a25628ebc83b12b9475641e895ca3a716bc4a851d18b5225428e7c5b112a147362d58950a39720fc4ae51c98df625628e3c6ff12b147163038952a38720d44ae51c181aa253a8dfc0d3129d46f620a8960a37706044ab51b98306255a7f9cff312ad46de296894ea36b3c8426751b38a62253a8d8c527129d46be297894ea35b14a44a751ab8a56253a79ccf3908c946a61cc839f12d5469e4a88585117a16ba8c5cf230bfa054c2a4856512a9453e4ae88c91cce431a7a7c03312b2125c4a84f979f2e3d3c57f8b0115ee2bd4567894d01d2253c56f8ae515a6453c55c850b15753d3e7a78adf231625345678ad3229e2ae404a8abaa14333748508cdea34b083c10a8f16a347029c0518f16a3432dcc2e98b74a01f403c4ae519f8ffa1b1c38b519d868a3c5a8cdcf3908aa11928ccc0d9129d465e78f86cb095212328cac5cb1ee1464e7e690f50b9e3c728c8c7a70f5e25b28a5d14b14c53d3e7a78ae8a31f40946e2518da04a370a8c5cf4f15d544f689e8a8ea26b44d454f518992b61a243f38778a30b254c26b9184a30f1bf44ac518592a618d4305518387de0f744b55181991a094c647517f978618e45e2517d99ba1e5c66f517b9e5a3c6a8bccc0122aa2ffa8bbcbd117a62f0c5e28bb7134e2eba8bacc8d0e4a323a8b9c7a912d945c63118954a2df08bc4ac516d929a03044c580bea2d71f743ec895903fe08aa8b4c1e90715459e4ac823312fe08ba893cfeb224e3c728b2c4d309aa256c4a683010181458e3c9878f12d945863a3874b1fc33f844b0515f89b22534064897f018945764ae81c908520dda8adc6d522b3124c37d51578b12162c78c51558cbe255c0ce81a512aa19a44a7515382ba056c78b51518ad616f27a9c95d0682) (q (ReplayFast.packedGroup 6 0x6240c3896aa7e7152c8f153f19d4617129d7d2c925f64b2c67f92cd1f0e4eba9e6c63127994f769ee895ea7df3c7489386832443274c91053ed8956253a9f5c6831dda42329f4d0fb24514d2e4aa863326953e3e4ac86891f1d4f9e2ac8950a22325440c5911112a54f9621f891912bd4f8e7ff9206a7c3254c0c591130aa625429efcaf715ea03cc07c8f1aa7bb07948594ed99db2444a9e7d3cf129d4f6e0d093d987e23ce29ebd0e322114f5678e8fd527a71a6c3c653d19e3e454a9e7c19f237d4f3631b896ca797335467553c980b248329e3cceb19fd4f16614935318554f0e4ab819f278304cc8054ea79d4e3a7c8d6539592a24ed49ca8956a77f066480e53bd9fd63c7434d8718a77718d492853b98d0a471a754d1cd1d52473a9dbd1a7276b278c87053b391b645429d8c951092a22f42e790e0a75f4b4469f93a7275b35449d5cd671af14ea635388d90e314e9e95592a9209a4ab47a8904b25614e961c7896aa6c7054c4aa937913be4d8a9d1c6a10cfe204c92253a18c6a3c729c1d38312bd4e7e0d0896aa73b06644a7539b842608348a953998afe160c78c539797422eda9cad1d123a6062c7a68ff2a727256424a88bd2723461c4fa91c6a71f128c4708712a71b134c8da538b895640429c4c63524994e1e4ac8feb1e3a1a147c753858d363c729c1c38f07be47aa9c0c94f0ffe253c27684ab23614dfe8638ed923954df675890e0a6f712447aa537992aa157c3199256a6ef3b7c76b9256a6eb256445b93738d1241a68e48eab24453f5e4ad8fd71faa135c834537192ba22dc4059324a6c7054c9b18954a6df13a48da536d87b20f129b5c58512a14da64ab818703263fca9b3c73712d94d964ab8187032246ea9b1c55f207d4d864a780a926bf06648df535d9e3a3be477891c29ccf242c733895aa6b7256c26b92f6a6b347147639112a6af1ccc397896ca64b257498b9324a6ab25744a88559119a475298ed31d12a946264ad890723114d4e7be81cb12b5443688686410c8a4d4a886c63d0c8a191c320910d12d94d4e3988f1ca6a30d7c1b8925aa69f47844ca91dea69b155c44a91c2a697158c92b53499e7a01c48d8534792b6071c16d9214a68b04e409d8f72a6871a1c8e1534181fa03ec4b5533f91c6454299ec5910b1a3c6299dcf3d00ea46c299cc32301260bea841d08312bd43fe38787131dd643fa99bc4e10c76492a766cecd1d9e3cba99ac4931ea94cce19f833d1e2d4cc64108961265f0d4c40e895ea65b47644d691daa657256c269890725ed4ca67608ecb236d4bde4ad868925ed40f64aa856320794c9e78e8feb0d3a1c62992c95d2396475434293238aae3c7277ad1d51dea431a990c7d70fbe41227c0c55724a14c564ad93151f014c7e33f9244a24f449c4ac531d89c218d498dd05113da493298cc67d24fd4c4e4069312a62f21c44398f1ca62b01844a653138d0249fa8cec34323394c460dd922a9c870794915508ba1162582722ce451c864972987c961088649740ac81571e2d4c360df922aa6170d441a78f16a61302a419182faa60f1bcc37b90c6a16742cc4af4e679cce10c44ae5305805e04dc8ff530386261f9c4ad5301842e086478b52ff8d42491297ed2fd0fba0c3c4ad52fd8fc225627becf7d0d16256297dcceb19da41bc97cccd1196632f297bc95b0fb2432a97ac94d2412261490252f392be111408e9258a5e3253407992ef80be48ca976cd491ac94bae6a48d5ea27b34e4686913ca5d3338c67b52e7a532334a972ccb919a54b8e65c8ccca5c3324c65452dfa28a31f2947cc6918f9451e6348c82a29345248a3529797922f7a7d5cbc917c93e9e9468bb29f5b2e745d9529b973a2ee27c9cf9317193cfe79f8b6ca54b2d5c5b652a39e7e2d9a953cb5716cd450e8a18d73254e35728a1d143254e35828a1d14325464a9469d5143a286352a951d2a1227a4a8c68752a1a53e4a8467c529fa53a4a7c672529da5324a746675299a5324a6c65d5299a2f24a6465551799ece45e464a4f67a28a3d9c63f5145a28a3eb47d38fab186145168a28c6a9f5b4a547d6929717ed4a56949929517c14a4e948929317954a46946929117694a36946928f173d4a367c9928d171d3e4e7cd8f9316f53e6e79f8f9b16d13d067908e0d1f6e3d0279fcfa31e7e2d6296ece091c0e3c7c021900100554b6e790809700b6054402b513184be1cac39a8259226140c62c6880f1e46159c2a89030a5b319b426e518f91ce1a527c4c9390d594a2e19881d2a26b112c0324fa99f522b9489a928b15f93e8e7d48fa31f122b9a944d289231d4abe94492aea5574aac95752d79ada35fa96acd6b1afd4b4e6b68d7ca5a335ac6be52cf9a82355a966cd411aa94b2e6818f44a593336c67852c799b233c2962ccdb19dd4b0e66c8ceea58332c466352bf9912327a95ecc8b193d4aee6458ca0a5733e5463a4f6597d63d9295bcbed1ec93e665e08bd49f2f2efc5ea4fa197822f5a7c6cb95175145368a68b849f533ea47c68ac09f532af456a52b19bb64ac27a8cddb1bc14ad695a8b6ea29b4ad48a68b709f4b3e945ad52b5a56a3d447d48fa11f2e3e6459152b59f4a2d7a959cfa516b94ac66ee8fb2a09b373c826518f9b76463a957cdb9231d46366db918ca55b36d48c652899b1a4a22955cd8b2511452e6c4914aa553) (ReplayFast.packedGroup 6 0x46baa8dcf430ad63d22a8cc0e501ce25aaa8bc1152439545613181e52621544e7348f1a9f2701cc939504f92c210a48274fa39f523e8ca528adea547129c99a53a792ba19fc8a754e192b247f44db91daa437256c90d89bb248d513e7958f1ca5af4b5c9fe944ea5af25749fe8d6925ae53849d3513f9ec62d8c4a6913f159e4a8c84c94bb1f254ebe9fe9285260632746578c97275d4ffe9fe93feaa234ff49d352cba50a4b2a89ed303250a44f282cd28520b14ace7b192b2a2934fec8a451459ec64fec9e2914519053e7e9fd8f9ea5273d8c9e2929317c93e769fd8f9ca5734fec95c4fa59ec63e9279fd3c51ec63cfa95acf6325694a669e293fb1ec64a646664f679ec64fec9e28f66a5bf4f147b193fb25bd3e9e7b193c51f4d4a467b193c525214a769e293fb1ec64a728bcd3c51ec64fec8bc8ca8aa1f4f147b192a2a52b3d8c9e29294aa1b4f147b1929317bd542e7b193c51f253e6e7b193c51f353e8e7b193c51f453ea67b193c51f514a367b193c5251a2ee27c6d4c51f194b9e7b193fb278a4b9a955d3fd25554a269fe9288a55f4ff4957514ba7fa452a954d3fd25514b3e98192cea59b4c0c9664f87a50a3e1a7a2d2851a0a3d12a84d3031a7940e69818d3e9efb3df481c895aaa0f07941665505825a04c478b5503827204ec78b5501a2ee2e5c5d054ff8c8a190478e54fd92be3c7498b869d208153ee4a7832923323da403880431e2d53e6a6b921312d5405e0f59016a9ef1a8ca084e61a45a27d491454eda9da398478d54f592a249244f290e0a9e732348988c8ea9e32564017932ca9df12ac471870ea9db0b8c174896aa9d7236c4af4fff9ffe254aa74c20304123c5aa73c95309ae190c87b54e58d022102a71c9570266065c8dc54e19af235ec8608d5b1ac5537e6b794b11ae153764ab8199012246eaa6dd3c51ec63e6c8d09098a9b34bf418187d2a9af0934127896aa9ab12642478f54a9a746046408c6318d9534692589f322e1533e36286cb1e3153362f98952a99718d42709254a9931b2445754c790ea0e9c4af514d8d02431aa62cf6316a253148a653039a664cc469a4f6392a23d8c4a953fd91c2366a9e2d13f12994fee9fd895b278a4ff44ac5285929a4a149818958a98b3e9495a54c38a0e139c8da53b1a76216144a854c192b2124c8ad8ef1230d52fe1f283c4a8ff1ff4a3f54bd8a12129499a54bba3422d4aa5cc95f03d20f9492c54b783164f9c8e254b5807242ac8ff4f579eae257aa59c961087e422aa58c89511263c72a57c309062225aaa56c31705f54d1ea1693471e3538c67188e3d241152ae79e84ed05a152a678c8f5d29514d369a6895ca95314242528f54a94f077c16d926aa94b2bdc0748af4a8c3518491a54a380821ff44a754a192ba256434292231df2470a8c5cf190aa23d744a98f1921c6462aa4fc30105f552764ae85570cfe431a74dceb51d363c62a4dc1e9063e0b52a4cc94f292f141c2848f18a92b25442e793b78b0a4edaa49cf19213a15a47fa5491816e02cc923548f91c21c3aa46c9511e32455c2a78ea8a9173a8c75691aca9134bf418087d2a90f3a6c74c91b0a90b46dc75091b0a71325542709388a907256439c88b32445520677b8ef1245951fe47084ab1eba43faa3ed0ab006e47faa3dc3e7078951e60a5814723d53e064a986331f0151de4a986330aae444aa3ac6a710d551ce4659470a02b25444648559202951c685c895ca8df06fca34546d91c212ac387546b92a216147b7546983c648aaa33c8b712b951964ae81c10376431c45b8958a8c7172c2b085bea44f42b491353c980ce4f22a30ceef246d517e29b853512d94fa6a2393e8a77325647f593b91e3951762e5855f1ee94fbe4ac8feb27dd4ebe6568cc319aa4ebaa2dc9591fd63c743429222a44348849114f6f92a2172c2a98f6f13a6492293ec05b24f95166a238ecb2871515e1e3896aa783255c0cb93c09d973b0476591aca8ab172c78e54538b9a1702a28c2a7054a42caa27cd6925ae4e9ca26cd791af6409c6ac8d62a89708241019408a89319ec92254479d8a3af48d654459ac635d2a21c95f022e0e54804544192a618d426b9438a87f254c326863124cd50f67fa8f18a8773344673543992a649444f19252a12b25547f5912121293ea65678fa8a86f3d3c9034f8b89a249429f3d3e712a544fe89f8f4f1f1550d66368c80a8672dcc2f18b749c5748cc9038e3d1c563c6aa18cd6f112a35c2a17d2331c56481aa16c95b00be0b7c817542b99ba0bb466f5429a74a47e2a13c561246a3b742e2542592be3d244d991eaa6fb12549be9392a84735346b15421a76a474a9d8c18b27614fc68a8856b27e1507e5cc8ba0a83b1c8c9c9541b833e40329f9d15727e550664da91e8a7d7256c7f58f1d27d61c6285eccdd217a337a763cec31d7a48a2767cecf1d8e48a2a0bc9530aa619348895415a11a3b24865541383ca4962a08c67d2489503e4af843907223d22a06c18b12a222f47b7540b8426083478b5409829e054478b54078e2627ec38a540589421c4aa01c54f1e314f864a9863327c1416e45e905aa8032dcc2ec8b74a7ff257c6ad902725a2359c6bc93a6a7fb30a481c8c2aa607341c9818d08a7f730a47be8c2aa74b0e449d253f98d1221029fbcbc30c822f12807c95d102222dc2ab900ea7eb)))) (q (q (ReplayFast.packedGroup 6 0x4d0e4ae89070c6a18cc98b93431e39591e29c853f1e39591617d830505fa25aab21ce691cc64842b20c1d9245558feaad8f40a483257492089f723a958f62fc8952ac77257c7ab83f303d2270c8f75639a2a6572c90e56379ab221746ad5635a2aa06649f685c0a0f3255c83c900ca453256c3ee9228a77f4efc4ab5633923210fc91b56318cfa3d1c922562f9eba16f2b16c4ab22a158ae8aa8197249958a66738ce922fa332497150218f324082b13c8db28aa16142e4562591b6406ab11c9510b9615548e7562192be15ac46d92369f4309a43a7895aa2a319848a851b992ae42244c791b8a65f257c21f932f1ead3e667cc8fa117862f145dd8baf134e2eb2b0fc45921a64972b0ed5cb0852498ab0dd0b10e2558660a994dc9f3f564c4b04f09a18e3c248eb5039991a323c8c0874112b14cde426895520924c5c4289336a5974b2c81c4f459e8a40e2966cf4525993ebe7d78f9ea59f4ad45c15039a0724b3ab0bd0391aa53e5682c8ce319f94a8689e93fb278a3d8c9504f9d9f3a4fec7ca8c76ac2b3e7463955099f3a31c282cd0592a113e1e6808f86ac2741bc4ad90bd0bba176c8b9561192a219444a95499aa8e255c04f900d033e52629aec95312ba25442ac88cd26b2473c8898eb11db64d72aecce8f2bb1577687195dcab4b3a24ad2556ba34a3c5c8ce956aa84f509c4af5363a99a4d8a7bdcf7b12bd52f62c194bcac1f062c9f391cea997532c4aa54f78d8a53dab06c18b27ce4732a0cc95f028e052ca0c9478a8df0cf4a375467837625640e081bf28ce488aa32c1bf28c94e8e36793a2a6ab0f349aa53198e9a4c62982c20b2609410e40b896110162074821895ca2b7456c4ac4fc39f8625727a0ce071e81524e7459492a8d30d3ca34560b840a0d34a8a536f8eb24dbaab3c72b21e61cd4a2751978926465a880cd6f1ae24404ab35535876654d2b04c34304c606fc896556daada255a730ce6112b5581e2f784d109be46d2b02c151015609d493c5391a722256288ac33d04e2079488a532da65a2562989c74d262543aeac990eb11de43a2b01d4cd1e9a19248055601a6a625140e855ff9ffe251403155fda6a6251c34852a5a5664a92afdd1550cb63fca977d2ef1299386670c8e131fe157e68aa819929a353444aa55f783322552afac6e30dc23c628e0c94f211e263c8e0518ba316254aaf9c3d507a625aa738ce7112d557c64b090d3237957be4b08459237957b6869922aabd70d2c4af55e98d12256285dc7d32176403404f894cabcf33fc7c355e5895616f2af1d331102e46f2aecd5d912b9578609895df808a47faaeecf191eba15942f695d6abb7253404e9232abb34c5c2ab9240abaf15448f155d5a8c23c72ae9c96108b643a2ae8c5cf0b85571e48b95c712bd573ea498f18ab9b480c4c6920aab970d1c1a48f16ab0b254cac291c4ab93254c32885592b0a52daac4d58912b9571e48d891524c60cec4b055c5864a0beaa49ce871d0617b4a4955c38142029478b5527aa4e2532ae0c94f2332260484755bfa5964b32adecf4f241156ee6328c6cab7343044af55b7ab46569c4b555b5929e46644c1906aab67339cad8d50919f64162ad7c88b1ae1415e4a7804720ad56b615f8cc8a69f4d3c4aa54558b9e5152ad5cedd1e394f1e66a93c71f0d56a6813906d12bd569e6469107191d569687186812489568e6478c8d04b656868ba8958ab3f32344dc8c8ea5d34ba489e559d85723322acdc75304ca256a854c6d3215156664b091bd137e497aacbc7fd2b2b12ac389559388ba24dc4ab5591929e1ff48d8558fa49a27a492a4e679cce254aac6c95f072a0464a12558b929e06648cc4f7b91b23deaac4c5591172431aac3c93712ad56164f990f6ab074e9407880f721ad56064aa8bad22fe2edc5e6557f92be0f9c8f489b52a953e8e4a68acf1f4555f695493ada0724eb2abdc7fd129d55e62e5855f0b8955de4a98633287155d646988df22c555ce3aa87591e3151a613681bb03f651a2ab8c13b1c0e082c0179568aadf00bc90051a981ca039c8d48fc8a8af0f2ca2b517797a645dc5d68bb6a193099422190c8aadb46e44c6900aaad70784131930caad33c5c86a91feaacf0e8c4b551978b06465a86dc955088a436aab2c0a12ab942166b78d71221e4212ab1cbc329fe2f12ab0c95922de26ac8ec50cd92b20f34866555f8ab62542aaec0712419556e046808f1e2d54d61cb83b112be3c6c4419534aab30c2c4b5555799d635e467f8d671f0e555681c8d50aaa707a493555519356485aaa7c11d284955364af83e724b1552e4af83e723d555261d2887512bd551e287850d1e3155164ad81c72a81550e8df898b23813df616989b105a14d4e9a98f7d12b155064ad9215130a4862a9fc07505a53ffe7ff894caa7b52c47938f1aaa773c9c1738f1aa19b25640ff90ccaa73046c92c509192b61f648485537aa32423aa9acf271e3938b64ac895d039238b2a99c6a5248954c67a58f1caa5f1fd4808552d807a3da2a95d2fd0fb2491aa94d15524ad439ea918e2721ce3c6aa93c0950a16253aa92cc79192e32648ba8c65251d41a691190691dee3c729b7c50726dd5336a66815512a9548e4a780e100d64662a90d2071c724812a29c65728a54db61e3936caa3f25840a98fc4aa3b098404e831f293d46be4a791ab13ba) (ReplayFast.packedGroup 6 0x3ab42e04ef39de63b3c78e5727894e46bab98d7311e3942ae8559726aeab4b7c970575399ba0b9466f575190f622044b6523792be48dc78c50f1895643c2b4ccfeb2d315d3e40c9318ae9b1c544eb8718ae97220c78e57498e563c72ba3c7430fea1f4aba2c961084210cc92d513da5d244f48378cb29e77405c4af904113da3ceaba1c6350c664f343948f1cae833ef48964e718952462a956d2ad209539ae900916f1cd639c2b9fc3e929ad4a7e4b08421086e497ab40c421084a25aa9ffc7f90fa54b5e853961725ae4ffcb405059ac9e5c24b1e9058a543593cb1e9709254144f6b27963d2e124ad489e93fb278a3d8c94f8cf6ae7b429c96b53afac9e429c9d7513fac7a5c2489f54dbae1258f4a6d573ba14e4ffaa88d0a72a213e16b2797092c7a4ad49fe8f6326064a149fd93c522863e12970d64f25c14516b84963d256a4512949d63d2e124a4a960d64f25814176b27905c9e7f58f479f5299ac9e58f4b8492b525314b7eb1e970925bd3e9eb1e97091f4d4a46b1e970925214a76b2797092c7a4ad494e550fac7a543a94ad63d2e124a52a86d63d2e125432a85d63d2e12542a7d4d63d1f514266b849098a51b5c24b1e928c9f1b5c247c654c5ae1253145ca8baaa5cf593cb84963d256a4b9a826d0a72099412e853904aae73593c6565737ae122e4ab9ad70917215cceb278caeae631a7499389d70e29424e84991b6a46f42742b49236ae5f3faca03572d8ffe5cae253870ea4a73e44929572992c2108421a925aae4f00d48ff572592c2496c4d191bca74318cc9d0567b922e5882929d25324ce399cb3d5723aabe47128bcc7ff28d94876089921c9ecf5c24b27963d1ece4b84b879178ae43552479494b0ae3f12ac86790feae3b12ac47085c09f573eac7d7571b9e8616f2b8cc8b92d8d5ace7e996b2ae2f0c9c79c571586ce0e32b89c4951e395c4634496ccae1f567c63c50a7a14e5c3c4af8dc712323722853d0a712a95c3e6e384471b9145de5de91769db33b7c76c570d8c7205bc4aa53e5887e4f94b10570ba5061c62b84cb87299a2e22a80c955175e2eeca80570792c210a413591bcae0b2584139970388865b464b096d124b95afe6b18ce72d7d5c06aaa8d66adff1b5c36e8f18a4f725841a08961088649ea943d28724015bf67ee908caadf0c34ab756fb917a417ab7cc95d10e2472ab7bc9570332570c8dd56eb861a5baa7a9c95d03923d4ab7ac5852d8d5bce94796f1a52e4522866c9591e3600c486656ef92ba0724b7752db80e6099c96d56ef885247e2b76cf1721aa3ef493c56eb806208d2b74d2e325d15b9e471869d0dba12a438a56e5978605b45e256e395ee2bd42a1854112d93e6eb1e894f15c252947cd56e18db65b6ab6fcf192ae649127d1cfa32c7b2ae4a938abaad072e8c5db9682a99b5334b1e8956a0c3110c83056dd88860994b0e56db8ffa1c6ab35c0752cd55b66a848c84adaf579cabe56d58d9e1b5478c56d39e2e01cc16656d1938a43a2b67c28305a943e64ad90f9140e48b2b66c95b0fb24232b65c9572bdf5334af754bd8da652f2b64c4ed0f195b1e50288aead8b236c40588aeaa73257c98581e92a7149c698592709c4b41044ff92349c5338a4712916ea89f0b9c3d6944ea1e732348798c8ead873ebc5e68be2ad833234ab38c8ead7f56c46a656bd859a26ec16754a79fe2529c169806b1e3538ee9238e3b2429416695a90591ec64fec9e2929f19f93ebe95a8faea5434ad49505149a56a45227d8d2b51f614ade95a92b69ecb4ad47b24f67a56a3d9a96fd2b525bd45e695a9178ad7712b438a50dba1b6053c4aa544fa89e3c6ab5cc94f012203a48cc56b783ae48aab5ac30d12b55ace8ce96b1879a0f12b57d0170e315ab6256804529461c4ab55c957032e402ab54c0a7008247fab53c95f03d245a47289258ad4b1ff487f54e392ae1164a7156a392aa19842b584e129a15a864a7969f80ea562ab4ed2411dea3b7c78e4e3785aa38dc166569b85fe098417d56999fda128c99356979d163a1c255962ead2b2054aeb5693a2fa3322a0fcbd122ee45fca0f569192a64484933568f929e011c7ac568da01a41e4a94568ba85642f479390d6a72325647f59127092a4e42aa4d549298e3c6aae8c4a32ba15a26a7f8952a9c7255ca71898d27815a1e5b985e916e94fde9fb8952ad0b323439a8c8ead072f3c5cb8facad03350c6a6553da98e54f2ad5cea92b56473a9c0d3810cc2253ab3fc6dd09521c3aa39c3d128e62562b3ec95f246e282491f55359ade35c44429534a49349244e991ceacf7487caafd55f12a5599e3ec9666acf3128c2e785c0acef3ffc9284fdf8b9a17447ef553daa9254f2727c9550332477c727913aaceb39448f65673816a02dc90056718122253ab37c95d1ea60f34729ce5323f146e6b0691b8acdb12948a8566b833244eab34c5cb23a5599e3fa9070accb01a4ada56639e86478ab30c5fb0bfe3c62b2fd155237559762a986330b96483aaacc3152ab1596e2b291e2a17342e44ae88b912a1596603a83230599595e4a889072b9159564a78325008647fc05a8f68aca718dc92a52b597e258445f752cfa59e4ad4b288b6aa56b4ad45c0565196e62dd44cf8b62ac9f329465182690ea6256aa9acd6f2a6a35c2b26c8d912bd592e4ae85590d1259268e18a09218d)) (q (ReplayFast.packedGroup 6 0x61869d09250b0bf2bdc9a08af4b0bb10fc92e5685afba5ce4b42928f2ac65bc2c2dcd4325d5614663198509cd339a40ed82ceaa8f40c4aa35189a412481497a8fff231161664af89170d4e59f2c2bc4ad0b7d551e9899546b0ab335c6755853a02e42cac28d14722ea5f727e7c1591f9d613e33e90ca9ffb038407280e31ff95b363ec96cd309b276c9174fcf92aa069c7e7584b9ade54f46b858498aae483a7cecb971ecd54e67068e092a71595604d82132ca958e67088e0d2c7149c60ad8e0d24e158fe7068e0f2c7d58c63668e8b2c6155c67058e092ae14ade95b8f9c9ecb3d947ce52b9a56e4ae2960cf6525713d468268f50ae675ccc9605847ae66330ab9bd73319814b3e96797369f632fa47d8573596fe5cd2c22c44712be24642248954addb5024b7657f3afe6258279dc1e51e755e2e22d978a9d9f3b3c4ad561dac3a2582b0fd61f12c152a6afa94a8b01f603c4ad5815b02a256abdad7b5129d57de2fb95f6af4f5e9c4a852ff8e8a4bfaab7d56f12b141868308960ac3358644ab55d99d265762ad2ce852b4958d60cb9634a29358440c654c38ea2530ab4ac5ed2d295e6e047979a9c4b38944af5009a012257ac14d8292291610e1d583ad1f9161068b1863f10fe48ea9bdc49b26f55ffe57b8af52ffe4f7aba8d7511ae160fe0ea922ab07b5f446bc583b89d64e32a86d50d22915f46be88d6e9f5f21ec6b8567bacf6257ab41cbcd1f556076c0e9682a5274a4c7d7583992ba22dc34490c6b06f572c8de58358fea4ea2b96c6a72e5960ce32a8fdcb06310a4acc582f8e46128c38d529b901625742148fb72bc5426684c929ab05b1fd4b3f582b8fba0c348685829972e5432c13c7f9292e6092c11c6db304558864af89170d4a2064b105825940a1f4ac11c6a722f160864aa891709da19842b594d09c633d3c718581f959e3d9ab9ccc992e715e6622d9798ae775554b9d4ffd81ce257419d96811ff96076c018bcc9f07405c7c1546d8ffa51b2c0dcfeb2b2d5a5e3309696a367127c8d957db95ee2bd4bed93deb0334fa43dd90ceafa70ca4be958178dc61b84aee58158d061eb4b665813862e25aac08c4a30b85603e26b87b31cc1432e73384292195603679e8fc92331602e9d086130c225182c04d31d26963c72c03c919122660164b082732da1600e8bf8baeb003202cb635297a52e4522897cd6f1ae241b41d983b1225d5b1645b96c4afff3cb4b2357fd92ae55b47f9809922a53936b089266aa87550c4a7530f92be1a74ba6923ca21b2f0c8868bc4a6474c8c87e570592c209ccb82930f02b23932bfdc96102a6116cb6857f99d2e3a4474a94fca2f72f0c5e2956302de05b48bd57f7ac2e359abccc31f03fa5e62bfacc8d0e5e323abf9d5cb2e0d4a5ebe49296afe3054c8305749991a323cb429748afdf3d74a92c6a329dd567eb9c959f2a495fb664097dcaedb5db44a756978aca5a5abf5ccdd19be0b94175896aa75f31e48ba93aeafd309847ad82d4ae9b3be4ba657e781ea560abf2cbe71f615f8e6b795491ae1513e176944eaa0f10fc78b8fbd2a0d5f865be9734afbf53a472156d39ee65b4abe9c2792fa5530e26994c2afbb325cb9c57db9e56591abeccf6d262d5f5e11b823f22cd5f569539098a98717bca6157d380e20b32be8d7b31ae15f3e2b188730aae5f36319920ea347468caae57cba1322e8abe4d0991f594b86191962d129d40e66468c8f20721cf44b6504b99ba337ca15944ea31b463482556f3ade64b82be3d29722925f1694796c125c147866378c80a89f1ecca2751039eba440ab8dd71b23c15f0e66897c1992e5ce465e5427a7e2509a9d7cc81275d5efe66895b2af7b2f8c7d757bba1322e8c5db551385aa38dca8957b9895a45444a757b780ea393aaeac1e124554a5694a9148a84f509caea57b5814601c48df53aba5a255549d59510af670ec41d98f1aaf63405c16657afa2122572bd6cfd5277a3c747f589fb0d0648e2bd5c65928b95ea66b797211ae15e9e2e5855523a55e968a592ed1ae95e8e03595c0af4301040479304a9ef2064a7b578f8d1222dcbc7579f92be158c442923eaf3b154c9335741ae823c5abcdc02f25b95e661398303013a0beaaa1c0752a855e5ebc692e2af2b2414480896caf272574bc8c689116e241c86352dfa5be3d9c970918118c55e3e2ab8840af1b4a3c970578b84e60c0c98457899dda3ba48465787a39a3a6cac24ecf92a6135c7679438af0b17b42f78f18af071e5473057818d0e2102bbfd543129d5cb686c972ca273254c4839138ae1b2f0cb868bc49cab402c72a9088aefb27a42e055f792ae53342f895f720155dee4978956acd759ac4aa5779991a4d5c64757778d325122bbac27306064ce2bb9c56523c55dc64a885851172588a8c9d1951e3a127c8c95723a3f247d473397229f8b09cc7e2576fa2aa55b2bb5d76b12a55db6a8c8f58aed7241c2ac9584aeb727b4bad57699e8644eabb3c6db0ffa1f4a7bdcf7b12bd5a562c785652d295d964b0843f1c865d8e8a9925cacf71a9cb3d576189523d52b17d5dd095258ba97fc68125fd5d7ea158f1b2ebb33741738cdeaeb73a4474a8eacaeb350547f5553b99ba337ca15953b21795d5e7478e931d595be64ae86872df15d36777974c9d5b257c98b923d21061a742b18f1c9ef7245c7bd4ea19d42) (q (ReplayFast.packedGroup 6 0x3b628f4c95f23da26648f4595fa6a6491abf3c1bb248d560eac197e701de435ab97c8e12e5d4fce2ae93f2b2bb0664a04900aae5b2364b96564da6620d0419d964d2991656e16f9216b2b3016cab2527783ca49da89ad1b101d214ca8a4d149226a063acabc95722a6570c9e155edabda3c5acaac96104e65fea727cd791ace5554af3906f19d544e689c89529cbf256c13181bb242154fe7088e0b1f7a110c1665471919a51c2b2cc94f01520c8c139895503325964a9f80751c4e397c7278f1ab0371b1cc0d57d596c625445a891a12fa959d6b3a9258b2a7337c66e864d0c9e65463cd87a312d9553e4af84412a9d64de4059936aa6719fca994ffba97a3fec78c594f929e039c18d9198b2073f248d49902aef71164bbd594d89a650e2c82c95f320a3c6aca5c95f11c659f2ca4c94d0062038c9025947a51a5ef2809c7f52025651667495b0acdf25740e4966eb28750bc7f85941929a0c34017916caab7253caad8f1700823d62c9fc4ad0e1d628e4a780e1314558fe038963eb27b255432d94d0b277458cb7e4ed9a6b23b6478e504792b222dc8235341a68254648d7593992b21b1c9c84f6192c210fc9859262b213642439b8f60a25b0d54896593791b65b1a90cc5ed2ee5577ea8295deaaa3256caa89218a83f2e84a808bbd283d64d67a1856b227561664af88e330b164ce3fa86db0d4e1c3ab8ccf4d2e315b3e14096ceb2633c64a4b9334b25f25349fa92f4a4c30b7c03580e124c164b60e4829cab2312acac8581d83d238da946cfa325662dacbf08ba3251a60744a9592b92a216047b759299ffe016c73059279ab2213c6ad59259d7a3b0c7305923929e4c5cbec84a123553eae9488faaaf47253c07097a2b2432ebca865751aea235ba9d7ccc9275d647e4a78ae1294a543ac8ecc63315d646eacd874f087e496ac8cd331067660e2995c95b0ea24caac8bc30712996456351931eb227254c269976aaa9b0d2caa65911a3422542c87cf3d0a4646fac86cff12a815b56b6a95a51e31616ea22985b1aed53d624a94f4b217166c2cc91c8ac97592c4ae5909a79a1ce47b0590792b22324af45905a1ae640e0ee91ec9ca7394c90f508192b21b248405901811e47fac7fcea920654d269a49272b16709c4c5958c780e6631ac7ed05d258563ee1e4824f22cd4dde76f988926ed44e62699138a73f064c9cf58f9b196626ac7bd1591e3163d6a2a85c8b1e725744a9976b0ab2241c26b90fd1dea56aac78c5cf23a548e680b9238a6e74dcc4ac58d78f26635ab25c9072c9563be3409588b1db13b44aa4edb92a6154c8e78edb24cd40ce4ae931723aa5be481950dfa9ae437c8ee58ebab564752b25c95d1192592ac74c13308be0f12c73c3a3073a25aac6bc78f1faa1254c6b515992b21b4c8ac5639821e0444b1c5245a02e4912c72cf1b1f6a00fc124587da4ce473c754987ca88b257c6ad90272889638e7eb8fd5309963861b291ecb1bf135c91658c1826e6302c6ec95904921b1c3929221a4422562c6dc5e122c55a9e4af843f2d4d63664a78047034e630ac6ad8d512b1635e85690e0b1ab09243638725244556bead78d6eb1a725742aa887323ad63462768fd50d3e245c3c6515ba2b6438a994d485265252c2c67d4d51e31633621e896aa973257c21f94b8b197256450387511e8e42a48ac57d990da21bcbec58c9887a5c5ac63c9550882047c89d58c5a54a4684bf0553992be10fca9c5665929e0384b3258c3929e0ca4aa14faf9f5e35bac60c12f1e2d41065e68fb0afbf5f7c78b523da47a27b48205867aa12619ac5fc95f10165d6a98dd31b12a93e6e4a68acf1f354b2eaf392cab17b326cb9958bb99664b8ac5bd6f122fe254a89ed29922793e9e4a98fa7316d62e68ba8c64b16f45fcb7855e9abd24722c5ac6890e094fc64aa895f0ad64fc4a30d17128c2495ac59c20d2ba962c64ac86c70e12488ac57cc7922ea5e32a30cec128c15d0e3939742b15b081cbba57afa6625ebac55ce8d21795ebe19d97aeb1535ef4ac0cba12b01629e7ea85dd22c5518691a946126ee3c72c52d61120194fb69f69590aaf70244abd513fa27e3eb2c42c4e120a14e3e9c784a33109628e035908eaaaf4b4465e951119ae555ac50d52701224e02949c9530c6617b42a69250ae4b399c47d9724aa7f09cca9f538b8ffe4e2ac01c6a70ffe53ba7d5cfab30064a4ac4fc4ab219d627680b86a72cb154fe191953eaf07135cbc1589ba82a41a484651a3842e468c98058999fd64c9c2508fecb12f4f348894f8799ce3e1ab93d7271e31571604995c4adcf3facb738f1cb12b5854642589399d23e1ac3cc9550abe18ccc3c555d9f7a5572ba0d0d32e816246111821f22d9623e7f593bd0946501ac46cedb1e39622e824896d1186475ac44c9df20a1621ea6690e8b10b3ac42e1553f888654faabdd5272af5620e2a890c6aaf755ec3e9587f8d4e1fd4818987eb10351dc7c096111ffe45b2c3fd67f1e3161f676d8fd4aff315aca304f519ea24ac2c2cc95f0ad66162badc95f2eb65fe2c3dc561247d61e682889df26f161deac097bcb0eb2bdcb238af4a36717542eb896c9d43253c75091b2b0e712b42e15871894a438ac37c4d709ca48c2c36c9c7237961ae9989706a5ff204c97f58699f524a9ac33cc8530cb326cb9b585d84e66172c31cfdb1fc1) (ReplayFast.packedGroup 6 0x46ac7578f1cb18f631c4aa5413a826257acc2d3992ee565e6b8696f0ad0b3204bee9685191d5c36b869978b30714547f651db8386476acc0c5390a7e4ee2cbfc95f07ca0d2c8b45171ab963c5c7de8ec1837a57527f2c43f1fc9415621f9054a4af495c7609170b2fb4144cb4924ab2f73c74a2a8ea50b85641e2499906b2f345fcab189551e4e5b9478d597792ba202cac459758b9e126c2e14fcd893e173c7e6576f92a25c4ca10587b910a61eacb5c73f0bba65aac9ed93d2ede5342cb9c7d9304d5f362a997ccb0df4e847ea986f1e3965c626b9230ae6313943ca878ca12b4c749a590952e615c964af89170d4e48faaefc099005e577ab62d157213a5b1a710c94f09561ffc33084ed2359397622998c89cfb3ffc90d4e7f9cfe39f48c198c8adcf161446d96c6a47b48f44af505f91b243644575843b0865462ac0c15312a62e5cac04f3783123cda85cd0b920be25429bdc9070c6e1eac446923aa84325442c29455284163ae4a8895d0ab222e4901915731d557660cc9542a01b455432c900ca14b2554c22843f214a5342c3fd3a112a5551e4b09153209d40c646888dd2799483601d8f58a67b399c478925a9f2725848a9986cad335a644b0519b8656466ab02c3db07d625aa841c7231fd95a661a58459042e08648a9985caf63174c7ba54058e465012af4c9590fb257a2901c95d0ab222e477a5233929a48cc9018f4f2c194f064af84410676563299dc8b92c1d544646d91949c9f123c24e8f54a823533ca0852c9997a335c96495bf25a2393ca8858ed929e45540cb98ed23615a16bee96850e5632327fdc8e50e1d4cfe8aa819f267d4d7ead8958ba0de339ab7bd4cd2ad9527e130949ea34713b4a4352ff8db24bfac36c96130da43a2ac8c1e906520b5ac9bc585326d59f6c22843f2cf964a634187049fef12ac4718ff6a94712b4a51870eada70c8479c58cd886a6332979c95f03d24bcabeacfa32fa9536ea6d8950a02307a48084e4ba4524d4c90057e99d2a3a4ca529875129d58e62aa889510814a1e4ac81ff250d4e7625684ab273a46fab4dc3232d354a369678b511f494fce4ad894d12b20c343f457df92b609a43ad593bb276256ac7fd8ff12a1437e0ff90deb1f363e44ad58d7b1ae2542c45d88b12b964c685499309f573eac4a958f3b1e62542c71d8e312b53dce7b997de9d0f3a1c9f9595db2ba255aa85d50b2519577e70595deb28f542cca34edb9db625428adca0b22b55e3e483978eae5b3a04b9654eb86824cc419d94eb2df55536aa6895eb22b2034c8a56f591c25bd2a99c80d2a655b2e2f885eb2d954dde76b9376b1f707fcc7d4e099c1258e2bd7c34b2f5d60ee3a4983aaf075e0c4ad585db0ba2582abdc09d2af55c46b88895aa0a72584829925cab1f563c4aa526180be49829e4c27902ba025c9e4588992aa622492b512d84ee44b2c87d155321d49c67049270ac633a14b1858c5b18a2542c09d8132fd1404622282cea1bb3d0c09f85c2a8131614885573b92ba3514b9d57fb9e9e481ab82c1df1f914d869b089312e094d869b08219042e5feca0482f305ee0bd417c90dd26c20844372946d0fa24d84808895f088a0be417b8219042e5fecb82820712b20bcc17a90171c960ef409c95032da61d5c3c299291299392e80b87fd09565024cae900b22aa392cac850dd929e437403a91a32dee562c059894cad9b5b344ad5011ae0a5fec9b0820712b2084410c821705e60bdc17a82f90dca40449af84ab0ffa53bc80b86a31ff6455499d94092782238c25587fd29de1a8c7fd915503325ec4c2284450fa2433cb4c85610b7e3b744559082af631ff4b528ff7292e433a99dd6d3059a3c8ca4b933aa6bf4d8417c82f70432085cbfd940905e60bd44a790dd00ea468cb7b958b016625327fdd4092016540c4a88f211ff6254a808c7f5271640444a784ad00ea4d7ab82d3610432085cbfd9409040e256410882f305ee0bd417c86e512c2547cb828fe308864cc41de90d312be01ccbd8960512c2110cae9895912ba01cc7c98f21267a48344a957b1b2ba253c3fe938b2f6253ba7c9d91526261d544ad828705a54836039920d1e423e4c4ae903111c63ffc73393190d120a3caa38f1930fe576487c937b2dce1ecc1694f9392b63e4c4a657fb9266255aa25d01921623fb29b0d3611266255a9b0d36112b207f4470820304120bdc17a82f90dca512c496951f2e0a4cc44ae97fb22aa06640cb894f09561ff49b596a50fa2433abfdc8e12ff6165c2c9900aaff722bc45c8950b2df22f42c2902aa6c34d84499895732de0bcc17b82f505f21b9449687d10f8a2584a8f84432ff639749df90451c4225749b596c49c43257c985821328da12acac890171c974cec3c582cc9cbb39747118e4aa6c324cc4ab996f05e60bdc17a82f9129e01d49b08e21125a2584a8f93bf1cba392acb7c9331c1e383470382f712ae5024cb7892d250164a6b0292db3252256cb928952b2df4cc4cb7892d202e3c847078e0705ee1b94b82895d0f9222dc98f8f5d11c25b1acb7c9572c0a3ffc7078e07281201cc17982f705ea24b44b09705088625743e490eb05ae574c14392f6b2db533473388f32379448ec229122b0a361444ac596b91aa490abf3d7e712b565a6a66984511ea4972cb3d4851e39659645c9032b2c706dcb5b59619d52))))) (q (q (q (ReplayFast.packedGroup 6 0x663e0ff998eb3230ce4cc84e799cf239faa51c045294550467459410a2e340048b8550baa163eaa872d0e512bd67d610899f4b297652c4af577baef649eac00c8d9300166de13099b69d8307ec7604fe584ca3f928cdc1a3233561eec3d895eabb357644a758ed833e63b2aefc2012bbd42e61e690b8a14b110c8524e879d163a1acacc26732b15736ae6894ca127424c4a74fa189ca3e8284dd09b12b142ae052820b027642aa802d00512c15cb6741972cb22b1b14c8a5377a6ee2552c7dd8fb12b138260968e08b07717bcc1d56899d1e5a22bc8c5592f21686e24a86f90dea638ad0cc559262e1a244838840aa671b343aa9532b0d761ac4ae5a0d9f8e3f5ac56c4573159565e4709596b3cb3e64cf259f9b3f22f6cd068ba71eca5f945cb941eb42f5f947b259e5b3ca3d92d0ac8e12211439e19490e6b18b63149678fa325656316a628b97174a3e6495c98c5283d684e01781312d530824b5458c59f462d44c625a119f524acad07c955175a45fccd35a0da98a2e9c7cc599b84c6666ac82c49f2c4d385e70d8e1d1c2e611448b9904b417387c78b5a09a616390ac5bd291316d6476c8e8958b40f31e4640959eae77351496295bf278e5cea924d24912a1648624a9186acf3238cb3c91951e3962dec5b9920ad0f147428d870eaa8b256c16d9544aa5725648e3918726a654aab14d2e52c5150cea19968727dd66de18099b6a0cf256c7958e151e3a513c83350e792aa253c03a81992f6e439abf3d01921621c62936c74f24d959964a7809103325992788cf1120913b7e76b8edf20a164364ad826532195b967a791ccb35f257448399aeb3d767ac4b050e5887e43929fbc49521c15d8ebb18960aa1b5bc4a8693f72dc9562e65a895b25ca562a752cea50e1d4a3e363988e9f43135c31a87952461590619c821703725902905d20b12a96386c70922aa193254c26b976aab3f567cbee577baef643229bfd37f3135566eacd8fa112c1574e4b082732ba5661678c854f3309652e2b5994aae735f74b9c970f251d3ce619783ef1e715ad6b5a97e6b40b253c28384e727d9680e405910aad93245cb645a0190da490acffc95911924ee2cfec8f930d967ee7f58fed11c6128c99350718ffa41c2cfcd2cf1f464acacfbd35720325582a5ccf430ad657aeaf594b8b3eb117ca8e59f3acf227a4ae859f1ac22192c8dd59ef88c23d42b44ce972d1167b666e87a919bd67ae1a59996b3d3038c01e80dea8db1b6ca364eeb8db63baacf3cb6323426712cf2d41f2fc9678e5cb941ea13722dc33f909ab27f24b44b04edd9dba3b5c2e156abaa0a5aaabecd7d912bd401687489c92009674e4a799d3327e5dfacf0d2830ffa5dfacefce6711f25662bead7d51f59477ec2290e8b1930fd4c644e3592aa01b471a91de9c2338447058961069e3efab6fc6a52dbd59fe35388e32cfd6546ca88cdcb3133a64cc459dd92be07741c991e8a57b099478b915332b14aee95d92bd2e1e3212cedcb97283d676621e976cb3af1ff435196ff0e1d6756273909cac5b238cb16553f865201d40f0953ea54f3e8c95359d3808e0c94bbf59d192b6017c17783092421673e3f893ccae0b46a4abf90b3022e5c12ce6d4ab12b5672e7e491a903be42cace4c0e100d6037a845c26b2115671e4ae868510e2472aac0c95717b65604bde4eeba8da23847759596b38b2dacbf059c3afca3ec4ac08bd8a397472c4ae59c19ade43041ae895cb37f256c7ad9540af6f5edc4aa59bd8c3218742de59bb840a48aacdcc6572059545e19f9516b36f4d8499c59b592b2082cab7571b92b6257c78d8ff103be485473190b2a69f4d3cb8d59b392c211640a9813902760f04940589d84e66272cd8c191033625aab24d64912b966be4ae880d22995a7e4a783232d3d42364ad8743211954e64af83f32a7166b64b0843f067640dacc9c1ff3325468e742894f0cc252a43fc91a2a417198427694d0b34f2eec5e854ab92c210fc1329262aa0f2224447896cb35725841328f60b35325844ab99a902b625344af809701324c2c21f90532b262582b2ec55f2cb966a64ab894d12be258404b8099261666a44ab894d21aa3c9404c89611f6e549c048894f12be025c985898d33563cf427684e72a0e4a0c21f8f6103ca40dca5599a712ba254c14382831c86605cb4a95dd295212947a791af241603e47f88f2b2cea591c472823b2cfe3bacaca59ab929e19849f659a992aa564ccd2586192a61a144169860b34f258421f8f61050a52aabf6cc7922ea5fb2a59c96104ca52cacd2c96102a6665a71fc091235d38d671a8e3f05a5668e47095e4acd72554221966aafb34c5c91e4f119e2214d4bec5055a0aa2582cd0c9612a3e49744aa856b2cf9667e4b0843f20a566764b0951f137e414accdc1e12621666636498989f8b3f144b050838942420a752cea50e31665e4b0844120a5618ec318960b32b1a1478e51db8496476a8e5d1cb13ce475aca8d95119bd5b96b7297feb06360c44b04fe588523f92cc9c3cd297d545e0879516b3230f34a3d598f879a0fb41e2598d8b4a2542c6dc95f1c860d949ee583f837260fa7fccff931b55ade0dc96b6a43b043c90e4f558dc63d52cc5c8c9238546a68d4839b07425462cc4ce811d065bfc3fa870eb2b7256c02f995aaff35fe44af59878e2e3fb4c2951aba19e) (ReplayFast.packedGroup 6 0x5d02c41c95912ba4cac4ad8689120e1f6445b90e331064dfa839c96104ca41cad4dcacf1f4d4c8e88696f0adf3257448396f9262e4c8a7bbcf77129d6a66aef9170b52f2d4495352fb99924becb878cd4b52b332496392c319aa41bc6599a40aff3236cbfc570fa5765c3cc2351b3a1da67b48d9561392c211342129a62b1cb5a9cc7256f3ab5e56844b64e6598ca256463c8cdd19be5d7473287ad191a5bcab9ed5932e79696e4b0845b04e60cecd2d51b3a366584ad49d3cd28716a4663c989525f155bea74956ea667257c09895052666504a7fdd0171ff56a3e4af833b22d16a36b78959ea1e714d4cb8559f98de3204acf4e1bb1725d52b44cbc52d122f0a70ece1d1c3643cad45ce8d1d1e5d2270ace951d2e5d22709ce131c2a43ca97cd865317269029d7c95b04ca10a41b783cb20e610f4cdf5223a44625628a3cc6330a2451cc2352d79b6233246ad92d7275e56c46a18ce729664be29a5d34b321e3d2ad44c95b196a41bcb745a19a8826862d43d07f24a1676e78699db33855c6e6b78d712b5e537c448945eaaaf4174d2092c52b7e555a7bec2651fe23df2c42c6353109656ecad971ab50b579c9d5cdb127556a0ea349148b16b22dc3ec98b4b403233c4589a009fa3434c1ab808d1fa25572ccacacf254e2534be4950ca8ef399cb24947726b26652d40d57334ed69fea838f1cb4fb4cc44089052b2fb1384cbe4ef5a4823bd476c5a7ba8be46dad3cd70d1ecd39167229270abff3d1caff5a77ac0e3c6271dd73919794d2e4aa8917269567066b799c12fa20d6c71d50e1918a4382d3ace8f1d264c92d2acbaf34a965964ae880b32c969ce273931ab4bf697c8bf9040b4bf5f2cd2f586392c20d2c22b98629c5f253c192940b014638bacafd7dd308d38be71791bea8df083ca3751cba396399ccaf4fb1a9e65bcad35da6b254a2edad2fcbaf176e697c7d85a69b4d24282d38c1c9085238ead37d14934db256c186805b248d534ec4a94d2b4d76444bde5a4198da6902751cea31d3e4382d2ad7cb34a94266be59098b4d31784ca85a679d463a7c8e85a6595c2149456f5797af2e4ba2d31c43f0676496ad20cfab34814f1e66493c6b4c3154c9245a5f972e5f22964c95b196a4b22d2ec2a7056246fad2dc43f222a5d8ab9dcdb112be5ceca598cb33481620e4ae89070ea23d1c8719882b4b3258421f834b24b5695e7e983c4a42b256c0e484292429491e4ad81c90852491ab9bc95f087e4c2c8f657c798ca64447b34e6599ba337ca158e650f661eb4be356f3ae1a5bcaa1dd5b1199250eaa69d86529a65cdad2acbb72f79525624a9494a9eb1d0c7eb562392a22324b11945529ea3c72d29c6a31d4964ce46c9932a16b257c19d90b4b4a310d42119262b49f683c5cc941e9cff31b473f5a4d914a22648c35a27895a689acc5d98b12b9663e1a0998eb397672c4af59cd9cce241c47c99ccb46f255c22d9a36b25764ac4a857ab8b025eaac95c64b325538d60ae9502acb325540a9894f2cb206641918e34b4976444c145a4998de451a805d1550cb6402acc8c20b026e6642ac5c7530e9e4972b14d6292b15476e8ed8958a837255c048941ab3fb399ccfe500792ae401c4ce91baab4335bc4488d70b03b10fcc0e50f3a1e65682d23d8bd2e1e5ccad22cfa333ce2d4ad0ecb633439690ec8897c8b4836194b9b970fae1e32028a4d5df1e2d389e4a780751c4d395e4a780431ef138e671c8e57229168feb5b9502abff42a4bbb8f18a2934524aff5a3dac22192c84459b3a2aa1974805595592c2110ccaa54b5827652d2d1dd4cd2b315dee0a9977aa3d3257c22281e9067247a41f292f3125a2584d1d99b308b2054c940925f042a0d84d1c5a3b9266255ad1cc45906820f12b28c153327d5d2e4ae85591206231cb244f53aabe15644ae84291ea548364a780e3241961ee4ad8f4721a148fe4af923f30f65d2a7d1cfa32fc25cd4b2892a6b46f255c054819f20155ef65cb89532d865ef48bf8baf2f915f1eb8697c6a2175b4492e895d2662442ad1ace6711f243a2d19d4ff0c7a191c393896cb4633b6c9ac97819e3a4c5cbc05a2f9fe2485ad16d6f132225f22d15cb511f5147a64af83e523d14f9eb0893e721ed4fe646493f8b453256c483922cb44f011c2de5907b20e2562be9c43f03d25f4ac53c7932366629ab95ce812dfe5caad12d19128a948ee91d87a10f3a3c72d11c4932029688695397c89eef011c7bb5743ae864e82911c6890fb2488ad0fc25b24254c7e3fa87590f194a3e3fa928ea99f533c98f51f391c61a9c38d51f1a3e226b48f9548f8db6523a7d4cfa92fc25cd4b289868b073241c8719838b43b68445b5973533ce2d4cc3459e59f1a6792d0bcfad1e1a3e64d079a16a4f73eb47868f992a02685ac81d90312bd3cfed088f3eae6f3274b9b5847993a611ab99cc9d2e654aee64d9846ac2b585495d4fabac2a321aa84d509257539fea848c869f632f3c7d857bd979e5ef2cebcbbb17a54a369468ba49e2b4a345d354c5a51a5312967d2cf17493c369678ba69f5b4b3ca6254dba9b63eb2952d4db17453e8e7d192a4a5673e8c9594fa99f524a92a13d42712bd437e86f8958b4332324d0c586190526182787cf0f1e1a3c544ac90190d8e4882d04ce0f34115aaeb558956b30b5e14cc24e8b9d16675ac4ec4433139)) (q (ReplayFast.packedGroup 6 0x486c6c0893512b641bc4998bdb15c2253c5a88fa912ae067c0488ff3172e2e84c3b8cb534223c34d0797e535224f2c63c9a172c2a4174961895522fe2eb41328429294a55b40ad815d2b82524405980b7039206fc567902f18c64af4a6d8c6d00825bc4b429a5d323a32f49a892e325ca35147b15a71a10a5f4482dc31b2f4557064ad894f033e02447ac95c10082587290dc95b04ca255c4a7819f012210a40968131257a383c0df961d2a82050cd2e5959925a256c132893312ae253c0cf809132b23fcc90d80471eb23ddc05b80b3056a40ba90dc93312ae253c0cf809132b23fcc90d9933095a3d6405b80b3205e0ad415493ceb2b324cccac8957243625444ac88bd026a564c4ad8131025a3edc2149acf2bc6410c8a981bf05665502cacc93312ae253c0cf99592bbe011c4ad826512b669b4942961cb2b3256c132921b326612b44ad81c9061a10a4499894f12ae067c048921534da656409882b32c3965667f994911eb1486e4ad8933129e25444ab895f24362694229844f335a656482d895b04ca253c0cf8091241a257c21f833b08520c3490a9a7132b64d1c16e90d71c120f7ca8c9142a0b7416c4ac5143a7ba556ad46cfa9174225545d6987722fe536cd46521b92be256c4a8921b12b2416ca5953fd959e536a90dc95f0676256c214893312ae253c0cf8091061a072490d843f241a099402f805b21ae48549a393dd05ba0b641ef83f12a0a4fd4a0d54ffa5a23fe2ad8cd452b6168b665a994525c668b4c8e5a33b4661ca4a7f5841af2a61044b656dfa13a5b7a7b1cf951f0e4b34ad84e19860610a4135805f1c3264b2882d1050e3138b64ae84291c59684ed099a5aa7f7257c1f9894f351e0ca4bd190d6b4df577c4ad8fb734dd4d1ea219346a78b095490953ad9ab24eb2981cd45258e4b8cadf99452b614a164a7832905965dfa95ad2ad1ea15c262dc948ea48f256c1869246ac7b00c412891fcac9f3344d4597c0a4932d447d454459a9a4abca228f5122964ab2ad8cd4d2b616a1696193cb2b7e6a127fcd2ab2b0f35e4ac38f50b1af2544c6b85531ff24922abed2ab2bce55f47a85587a5524ab2abed57d25595b5e7a893cb2dae4ab2853d39127de225c75255b19a8a2574ad8944d25524ab47a89289209b4b54aaa92b1a04e3562969cd4d2b61698663c92bf31725422d34c951214269a4d305059a53a33a482c4f9599ce3e52975d2eb1aed585eb0b92d2a31b585c6b45555aaaa4b4aad8d5551ad15cd666b8ceca58f33549634f9799aa33b27d6cfad1f2d5316a628f969f1b3e347cb4f99a98a3e62955cdb125554abe6d892aea55b36c49564f9fa0b63e7a8dacfff23693e167c2928d1f4a2dac9539735174245dcbf296d930ca335467595e72aaa359c5db96c318da3204bee8cbd19a2339cad88d4d1ac635ec8a5918d298a3e6495c950920ba4b0cadf92d525124ac48268de2a5634ac48538d8108c2561a853d0a72c9e58f4b8492b5250a4c0c9e293fb1ec64ff48a18d8320fa36748a08d92a0fb41f46d450a7a14e36cc8128dc0a14f429c6e58fb31bbe407c6ea4e079c16381cc6088d92d5a47faa3bc42928ed5ceeb9d895cb5634004d58537da6fa25628e5d0fd23955b7eb6f8f189c8b39144b0555d9c0e5572744ce89299d629e3c798a6b57f1b5cd5f5ac3b5862572845d08b12c169c6d38895ab16b1b44c5a5885b10a2552d28c26534a1698ed3189609c7302cc71c4e839d065caad04c27734113c4e7898f0e9d173a2474551a39d023a0c8d159938672664a73dce7b1cf150467449410b55f1144d5754b5842a52d28f8d1f112b9666e0fd999aabbf381caef54d3a9a66a42952cfa32549441612f91049f372b845a88fa9159e3e6cd3550f3a1e65d42d67c8d929914df645e937cb59b3a949878f1cb59751049f7534b92aa245c9a55ac98926573abf0c4eb2b9d5eb67f597ad1d46501ad54c7d93552698a79fcf3f2fc16b1e5cb9994b207257c8d483f33206045ca125ac5a0ba4b127d8c3a51126531c7d85a69a142177cd345a9d92b2318cd4e588da4923aa4c465ac38d0e224c8e14edb9d524d6476d8f1cb58303a49125abf8fea1a8438d5aa1b5420e6c9ef5abd887606a479c5abbaae64e8c78c565392aa2444b2959cb92be10fcce5968eb203011c09b821532016ae63eb92209f9f255408f8fceaaaf46a47ac51cba396475279ad5b71e6a5de2b14ceb123a15cf66a2895d1b62258465f8cd719d6579caaa973d1a9a56c4b1494b319654b268ba8c792db262f46ad895d204e35146d88c6d2fda5c3c964917d2aae52cc6595ab792b20724cda4fd1868225741aa83571fa1554615895509fa35e8495e915312b6241c7e85ab592be1b6c46c98bf23563fb2d59c8530e296ac6ccd9148a5df1c4450187149c7b38f497753499e3e129c9a48f16a5e34bc478d5a319d5268c2d57c3cb085e0c4479b59c98652011cce45aad92b222f4c9c5aab92b21b24d2c9aa9a722399ca205aa7917a51049c855c192b6556c0df9541054e0ac4ae05565929e559403880b32331632e3b098cab54b0b7ca9e5aa3a20203bcc255aa1a7be0e84c2f5a9fa98a3e645cb928ca44f43b4cf6904b092a1c8c913571bab5e56847b6971ab0cf318c4ac8c7922ea619ac9cc9590fb264e2a87cacf2a1d690ed2196f0b53b31b4bf6537fa6a6) (q (ReplayFast.packedGroup 6 0x5accd56506192a2455c45c8eda9c1f257c4998957129e067c0488e0f12ba0cec21f93d920c209dc13c95051fe655b40c4815b279e454a830cae11266253c5a88fa933f22f6cd088f0d12ae02440cf8b97283e5f94d30895f1c1e2574a598cb320ba10fc9ec9027067635146c08d5b174231e4aa28951294a547cd3196d112aa2eb4c3b8e67084a53340ae917f312a6a44a20906126d23fcc9f08acf29b65bc46379a07197a555c4af895d296632ccd48905d204e35146ad917d258a6154d5692cd25a24aac7a892ad255235e4b8095e7342633caaabccc925f64b1c66892cd25a24aac7a892ad255235e4b808f872a765fac1ef9442a0c3257c4a7819f012254140f293dd20c2555a95dd2bb2b765c3a82dd8bd348e56ee8ba95ba9c1f257c499894f12ae02440cf8e0f1fe655b40c4815b02ba10fc9ec905b04ee3ef420693cea0b72b84499894f16a2255c048819f172e5294707901d175a5514ab694cd12a23fccb088acf29b62f6c7d48ba130ee25548bf96f118de681cbb59913120e444431c9a111e1a507cbf2855918f26254cfc9a6121924f84ba498bd20b6257c21f893312ae253c0cf8091241a254445c9545120e156413299ad0eea49848e195892a924cc487193dd1f9d416e6598cbd03124da4906895f087e4f6482d970f1172360436d96a9120e44444a89611322622e42ac92ff22ae583476d987d0d0e1a6c84687d50fb640c4b63998921c55aa666492fb258e3344d5696a90b1616248ab8f4721c61a04ad290c7202e5fb2b54cd5b12be3aa4b7290bd1f0e3d1496892ab1ea24ab49548d792e025fdc6a195b319e65aa4d2d53cfaab601048d490b305760adc9e757ed86764a26931836921653f3e78f97629c1f24cc4a7954512be255c048819f025a383c0ae8fcf2376595c7ff955c9c1f24cc4ab8131025a253c4a888b92a8a241c2ac8d811ab6257c5708b511f5267e45ed9a111e1a02440cf8b97283e5f94d308c79294a54149858fbd1c223d8421f8e0f03ca4f74a8f94cd2b0232cc830836912aa2eb4a20905d35223d646a1917f01c22b3cc25953d29b6470cb7893530d1231bcd03895918ca32f47b996c119e65e3497297352bce5c046bc92a9255a3d4494492d5259a4b148be9a949ceb0fac8cd5545925a55144998957129e02444ad819f1fd211649e1815d02663fcc73a97ecab83253c048831d01ce415a73ad1a5129e011c1f6818908b204cc0cf80912d1e632419480b5320255a486981e1078a69441248e752ed95fb649989572a8a253c0488459278605740cf81331fe63fa44ad97ed12ba10a413295c1016602d4a4881bf23fd485ead995b0afdb5fb4aa2893312ae253c048895b033e3fa422c93c302ba04cc80e8955299a3fccb0889510ab2099490b89592f420c347e999031fa2454c45c88d9262206ec80b89510ab21b6c40598bf1e7639f4d3387151d5658a273ed3a11db23e447338e7ca42f256c499894f2a8a255c0488459278604cc4a8819f203a5fb47f994cd0ab2255490b895111920994b08845934b24ec4a3b5217915a24cc4ab95450266253c0cf809108b240744aa97ed11b262fc40589511192256c1328559278653347f996112c1a3aa47a7849328ee4e848888f911ffe47fc79283552b9e448c2688eaca3ff256c1328957129e024422c93c302ba067c0998ff31fd2655caad804123fe02dc1df921734ba496abf6d54512be24cc4ab845912b65fb4aa2895f06960f9c4998957129e067c04881331fe6062422c99e3357a5a9cce557eda9662572ce1cfb72bd9678e499894f2a8a257c1f38d5b196a2b845a88fa934223c344ab813308b2678c04893c3338667e4ac0961520ba067c80e895522fe256c7f4815d175a3fcc0c49369172e52945ed9a9120de483413299ad087e466c9628d4320b6640c4ac8c6318da2b3cbf694db197a5bc4c2a98af259a4b949688f872e0235e495799ef255a452c6ba8d631a9a56cc679830106464c0417d5903af42582c8a959abac224f849ac93bcad675e84b595545925a55144ae8933129e25444ab80913356640c40588db2e3224d483a5903929e256ccd5893312ae0244707893520e954c6b08895112ba22e42ac960d1d52255448b895d101622e42ac8f6b2a66124c9d095cf2f0a3e4427584d12a6166aeaa2895d3356202c4a888b92de966ae49a895f33560fcc4ad893312ae253c0cf8091357a4834132843f03d2383cb478ff32ada02cc05b81892352640c8f78407022e68bacd5c935196a24cc5ed8ae13422253c5a88fa91e1a683cbf28c7912ae067c04899ab1fe62e5c5d0987729a6685cd30905d12b641bc962895f087e0994906818926d2356c4aa917f175a55146a1895d1b025294ab68e4527b2057482d9339159e536a99cc95b20de32d4b788c6f340e32f4c2a92cd25a24aac7a892ad255235e4b8095e71f0e33cc9728301267253a4c8e505b929e440482d97e2b357256c49989571c1f04c4096895f129e067c048843f257a383c1a781e533564f7421390611eb246a4195845327b5418609e814124b14f6619593d8aa8b256c4998957085224b4aa28153126a4182aa2c933129e256c13284292a8a255c0cf8091241a254490d8ff332b2011cce4968f1eee3c6ca4880b3016a02dc0388e09039206fcab4902f12b21b9415894eb206d6566cac8cc91266) (ReplayFast.packedGroup 6 0x2564631937d22ea22f4b6c904b225e22bcb26902b317a4a6ca8f925d1f7e32ccc3b8d5930ca6a749628cbd30aa4b3496892ab1ea24ab49548d792e023e1c66899d31991489eb5c9226aafb62546369a95190256fcbee92d125f655f2d38da71129d674ec9982cb058e12b4bbf579f9c1e24cc4ab8133129e254409a88d9012204b40988fbd0db6680c6a2895d1b02067c9068ae116a23ea4cfc8bdb34223c345cb941f2fca698463c9545294a5334ac0815302ba454cc4a905b12aa2eb4ae58f2522fe5e7c4ac8c63353a22f463692bb115e40ac493892b32723a3c2a9904b287e4b1456794db2de2647465f9855259a674c48b98350e3e1c84c2059d3999233447c395b1308656cc67983230f8a674c79e9709207964e64ac88bd0fb2524cc9c9aa91d1a51046ac90bd225e448cc6592c52e62332497d92cd25a24aac7a892ad255235e4b8095e71f0e33cc66887d1197a581c65995cf0ee64562b98c6a70fea5cc2bcfc93312ae04c48a98f2502a62b844a78b511f5267e45ed9a111e1a02440cf8b97283e5f94d308c792b02625482d815d299a383c0998951026a236409686db340635144ae8d81241a5514a5281bd125a5e7c664978b19e660f4747904b225e4b0c56795bf351a4aec9e595e72b6255549d695b2b07b24cc4ab894f025a0574bc58cf317b6067c4a88b512a8a2e5c70781310266360409a88d91f7a1b6cd0194cd15c23ea4ac0815333f26844786941f2fca698463c989520b6454c792895d037a24b4bcf8cc912aa45fcae58bad1a8a52945679a8d29b64aecb7892c718de56fc97d95e72b62390cc1e893312ae04c40998d81025a3ef4707894f12a204d446c80910db6680c4968bdb033e2d44aa28b97299a2b847d4958102a60574cfc9a111e1a507cbf29a6118f2625482d91531e4a25740de979f19925e2c67994a526062b3cd468d4525764b1cadf895522fe2eb4a6d96f118de4becaf38e43241a05ccae5864d0c9e62446c0892d11b2680cad8895d037a351463c90172456512cd018d4512ba360445e821f044622bca90885b2fa235649d5544b98ca610cb63911728e224ac8b995b328963342c48c92b3122396c7ff87c10e321c7c39091212f2a50e272dc95d037a35140cf80911cb66244110821f04463ffca9092052fa255549558f51255a4aa46bc97011ab266b421f93d91ec23ff49358e671e6639843d897e6b07b31947328cd1197e60f4bc6821b19194eb69558cd11ea232f49568cb3255266b49d658bb9ab25c02732d5b3328a41bc73298bab07b257463c944a9c8756c44ae815d2b965ca48a981bd1a8a253c0cf8091241a390ccb1922b1ab260f44ae95cb129e067c048920d2c3a10a421e82c105925e8c8cc994f1e360394b82583dae0232cc96a8cbd255633447a895b3255a50acc1e544b997a32fc659978d0852394ca79584390b621146ac8d7127554c0e49989570262383c099894f12a204d446c8091025a3ef436d9a0312ba0574ae5892d2e52454c0de815312aa524c0b994cd033e551498188bd3086249c49587c71e8e1f04a258e4f266a1c649939743095a135c8c29253267a0f541e999d8b08725444a78957125a236404886db340625740de8f250fb222f4493892b2896610c4ae894f0442087c11193e324a618d48908715095a3a8c7ac8f1d1e5a1a0c7e490cb1ca5610e91599e109ae461431a924f1cce494caaf925b07aa0f4c8f8843d30854c0e4998957129e04b40ae978b19e62f6c0cf895116a255140488b971c1e04c40998d81026a236436d9a03299a2b847d4958102a667e4d088f0d283e5f94d308c79312a416c8a98f2512ba06f4496979f175a4834a528c6518da6a2c707893312ae04cc4a78951026a2364048812d02623ef436d9a031a8a0574bc58cf315c22d447d4958117b6067caa28b971b0253340a999f934223c34a0f97e534c231e4c4a905b22a63c944ae81bd125a5e7cd4a95bf18da320466495cb2e522554906906124b6487c21e83d507a6050cbb65a8b98f232046648b5120de412c6599a8b30ca5f7497d8cbd2bce33449818e65159e536a830c95d1cce10a48c28cb32e926194bee93cb197a485eaf38cd1242d487e6648d4512ba698c729921f1ab25d7ca79955f2fba499c97d86392bce56c4b8095b325aa33449558cbd1ea232cc9569261307b60f4954538d98f223646c08b97115e216c4228d591ae24b449558f51255a4aa46bc97012bce4bec5679a8cb0870b041649843233167864a888bd11b23fac38c87150f8612b475199e11e3a3cf4341938d35921c12b82d5f31ca55e2ea74978aa897254480b869d2456088410f822327c6494c31b86312742125475193950bce512abcfc94f12aa257404886db11b21a9c48b87430fea64ccc1a9731095a3d640709567279e3cac9a58fc905860aa48fd83932f3d4f3e35387f5122e1d0cb9888d90db63a949ea84eb2cfe573abcec6332f39383e496895f1266255c4a7819f0122383c7f4813327860d2c7f9815d03124f3c20593d904ee5c14aad53cf9266255c4a7819f0122383c099901d12aa3fccb0893c302ba53344af83e71fd255144a89a591cce46149f093cf12ba15644ab8091033e04cc80e895512a23fccb088fe912be0f9c1a593c302ba53348c293e1279e2574c89843f11726ab4bd099571e4a4f74d619060a79f)))) (q (q (ReplayFast.packedGroup 6 0x253c4a88957033e024445e920d33924fec4ae8559120e1a24c8c91c32a9245a2b9ed78d2e7959560ad894f008e067c04883252caa3f6c7179057016e5712cb1ce0f1266255caef895f07e6253c0cf8091065267247bb81e92a7201c47de914926164004cb198e49c1f564c63c954515c26844499894f16a23ea4786895112ae067c04894a517b667e45cb941f17425f94d308e0f241a5e7c9b48ff3203a55b4b08818912aa2eb4c3b94cd22fe625482d979d2f1625646319a9d2c961f6463693910da2516c6a290a719926a5497d92cd257610444df827304ca39d46798cb334e2579c65e9555159e3344a6d96f1323a4b8cca28d4d355a4634a268e8d255e412ccf792e92f4a4ab2853c6a7122e1d0c3fa9731214d516e4ac90c911924dcca2d52bb9266253c4a88e0f2a8a5e2c4ac964b27220d044ab819f2f3e55b40ae815b17b62b845a88fa901222e5c5d0901d30ee6844786941f2fca31e4c4a9a9d2576318c63687d91fe658444aa94cd2f3a67e4d30905b22fe2eb49b4920d294a524c45e9aad125a6aac74690c928825ca46ac904b225e351473398cb22464b1492d9731087a332497d92cd25a263a467995e72e0235e495799ef255a452c6ba8d631a9a56cc6688cbf323a4ff4b7858e981220c8c9809645078e0f6cc74539192662f6c570894f16a23ea44ab8091033e2e5c5d0979f203a61dcd088f0d283e5f9463c98952f166a7495d954512b21f644a88e0f2c963fccb0889552ada5334bce99f934c2416c0ae815b241a3604a4986d1117a4e4474690c9288218d48258d4511f6499c96298cb29ee64e431a8933129e25444ac88bd2a8a255c0cf83472c9a556c8ab990b01d2137c89c5939b27209cc1328fbd19e632cc78f95bf197a60d4c2a8cc9242d64e64ac964b12aa1f6436888bd2722510447d9493353a31e4c4a92bb1b02632ca7b8c6318da64e289cc76732e15e2e499894f12a255144ab8091033e5e7c7f99611203a2554ab694cd2f3a2b845a88fa933f22f6cd088f0d172e507cbf29a6118f22e84c3b989520b645fc0ae815b175a483470794a52f1633cc89c8411216e09dc1328fbd081a32cc78f97a1008200bcd488d8126fa55a456794931a8a6a34a6d9835197a5bc46648c6f258e334497d95bf2bce56c4ad98e652ebe08741108e52a27344e49e7893312ae253c0cf979f2ada0574bd090d31c1e056c7e988d932ae02447f981892a8a2544b2596b3037a24b41ed83eb2bda5ca4bb6951927ea405c256831b329e0c2c97782ad275944e69e7894f1266255c0cf979f2ada056cbd099571e4a057470788d9299a024480e89551fe60624b0893692a8a254436d892d2272253cbd090d31fa60f34b5981bd2e520f6c1f595ed22ce5814bb6901704b65aea89cc95d120e202c864913931d568c64a88559120e202c45c9a30a75b1c9490953cf92a21614499894f12a255144ab8091033e383cbcf8ff32c2255b4a66937d1a8a257480e8955292624b46c0815b02ba5e2c679979d15c22d447d499f917b668447868b97283e5f94d308c79174261dcc4a905b22fe2eb490694a5279e3c7c7058041005e556cab480e12fa22b3cd4694db2de231bc9d68b511f522e5c5d0987734223c34a0f97e518f2625495d895112aa524c7a3937d1a8a257436d88d9125a5e74a5287d9117a53dc10e82212c9a5b14269972324a65ecc31a97ad33c2332497d956527194eb6632983519924becd4a92cd2bce56c4aaa93ad1cc94f3e499894f12a255144ab8091033e383cbcf8ff32c2255b4a66937d1a8a25744968d8102b60574bc58cf3203a2554bce8ae116a23ea4cfc8bdb34223c345cb941f2fca698463c8ba130ee625482d8bad03124da490694a522a6572c7929729279e3324d45893312ae2f6c4a7819f12a22d44aa28091172e383cbcf956d02b63fccb0894cd26fa2b847d48ba1203a61dc0ae99f934223c34a0f97e534c231e4c4a905b12aa2eb4bce91531e4a4f3c6648d452f1633cc8bf94a5159e6a34a6d92bb2de231bc96392fb2b7e579c4a7893312ae1b6c70788d912a222f4457892b124e2f6c0cf8b512a8a02445cb979f2ada056c6c08ff32c2253349be8ae11f522e8480e987702ba6844786941f2fca31e4c4a8955175a5e7449691531e4a4f3c664895d037a572c6a2978b19e645fc90694a52b62610c721895121da412ccf68ea3215a4bbc75593949c8756cc6688acf351a536c65e8e432de232cc1108c6f0852320490f5a8b98ca31b4d4a8c812b7e6a2c830925b34c610f46ac95b733a560d67a386db11b21a9c48b87f5306a5cc475293d51e3a13ac77896deaacb4b1c96659d3b4e255f29bec6db11b2680c89c931322ad5e7e4998957129e067c048920d1c1e2b845a88fa933f22f6cd088f0d172e507cbf29a61174231e4aa28951026604d409681311b023ef446c86db340625746a2979f33e24df44998957129e02440cf979f2376061c0c4895133e2383c099813511b204b40988fbd0db6680c6a2895d1b0248345708b511f5267e45ed9a111e1a2e5ca0f97e534c22e8463c9545125a5b4421f843d086a110c6ac95b730ee625482d99d3129e024419195652f15674e67999d3199269c4abe8c65117a249c49588af253632ccc3292c72b7e4b449558f51255a4aa46bc97012bce4f2c66e904b05620a9c7519226a6fb) (q (ReplayFast.packedGroup 6 0x2554a6695d71e32139ca429900b50f18d4d4358e7acee658c3fe895f1266255c4ad89a529662574ce6809d2a2a256436883010ab209940a98955299a10fc27693a331ce5d8c9ee9465102a525ccc0858b1142455cd409405236a66ac9de96432bf6506ca178f2b25e2424acc0d96312b24e8c40a94971266255c0a9895509da0274368895b06025334c6c90e3350246d4cc0546592be256c132843f1266255c4d298e72ec60794b3b94b312ba673492d95150ab25194915969922ca162c81d58e79266255c04e967726d2256c13289a512be10fc92d842729662574ce69515060222e42ac8f1f31ce3c7c4ac895d274624cc4ab815312aa658c27694cd102a438ca4b9a81236a229ccc058e7a3aa4594b4c82fb295a0c8416198e721656606499895702a62554cb184ed0ffa256449389a50da222e42ac94cd246666044ac961127c24444754938726de66aacc0d5fb283650dc84991d333023b5676a903ea6df1f5c818516592b225749d1893312ae054c4aa996309da257cce6895b060222e42ac8265299a10fc8a791d526a640ec2c49157292e6a048da921105be0abca9e90b2a07725742ac88b9240624cc4ab815312aa658c27687fd134a02744ac86d1299a22bc3e887bd319257eca0d91b120763d3c3e8893312ae054c4aa996309da2694a0d809d2bf6424c9d194cd22ca4dbc29c9188b19358447548ef4acef32d4499895702a625548bf8b97175a3e345ed951518c64b044ac917518f24afc82e895b04ca26944af843f24b6109ca59895d339a6944180809d0ab2350c837815d299a356c09981732a0a36045a881e51f4a3e8cced958130ce6a749628cbd30aa4b34b3b895f087e24cc4ab815d2a0a4f740f28f2532c6269404e89590da204d4c6c895d117205cc3fe99cd12b60c04132815312aa5334276892b319220548719497350245948da8f4f285e576cae09353245648441798ff127b63cac1cd99ff09424d02ae0c95d1fce4d34cff58c992ba2564493893312ae027445c855923aa22443de98c92b8159de6648e3d19a23e1cb8092d525563d4495692a91af2612cbf186352cee50baa8ac95b1266255c4af89a52966257445c951526620d2cb7a55159266255cbcc86db02b626940ae809d12b60994b018321060253a4a5699630ffa257ca59895d117215640a98955299a10fca8a925b34a25d8cce69505084e00bca3e93692ad225ac25683df28a239ccc738e772c8a470aa28d0b328a247aca3c9987202e077c08b8ff329463c6cb0893e1222244c402f912123b248449ae935311425622b22d353046962ce6c092a8a50b337c85e875f2aed68c67ff9656af234cc419d979112b95d7eafa98ceab63524cafa9157319d3e86a669a3cb52b35e48a5520d92ae49a48de8099012e572ab1ed63d12b160de2149836b3931954333896ca29b2574409914cb1af254445e89271256635ab2ad14b25694dd63ba877328716146c229258adc7617c79996e2a8af350ca115901a99a40fcc429386b1b314249515a198bde17b4bc29157094e64c2a0ec9590d925072c64c4950e46461aae0c959117a1b24a5093a12872444c7ff864d286e420295ad2af2569490e2ce9242a6df13b43ff8957013a1f447f995fb31da521478c90e31d0e3c728e8c8d910165c64ac9956c9d4f00bc7dc9584a917522c75391d0a2cb45949b758ed8ffe142425398ecad1f5e1478c8ed320a1633ea4b98ceac070c0cb014e0f9e8623948f55603a9d20beab58c3e71fa65ac2aa2d4bd2315658eac98933129e2544cb195452c062564b258e0f12ae0244496819f1eee01c4b4780e52b8263249fd9a191fe602d4c6c83ed234a0d041e2990128ae3ef4b9458d99266253c4a8954532c6383cc6c89552c06255c04889590fb21b440cf9a191fe65844ab694cd2f3a61444ac88bd0ab2241c405937521925e02c28cd4518c62f6c5708b511f522e5c5d0987718da45fc5d694a52d1e2b3ca6d96f130a268447869a0f2fca3eacb2a8cf3342e5424d2399c9241a592cbe8892d01d23604d4a8fa135596a566649a9525f6579c7a295b12aaa4aac7a892ad255235e4b808d5907e60cec86b81e9087e66b41c68cb3022e32f4baf97beb43324cc5ed8ae13422253c5a88fa91c1e6364d0b8f0d341e5f94b018c632a12255c048819f172e2e84c3b8c6d1f56691c9fd98c9339248344a899632a8a2564b2597d10da21f6445e8955125a3ddc0388f3d2d1e03941948047294a04cc09a81312a0a572c7de8f252e5268646a29a311c1e24cc4ab894f0122067c7bb807127f604c47de895132c65514b0189592c96572cc6c8955125a5a3c0748329008e4a147d0925d299a4d2cd565a3199926a54d1881e13166502cb22935307c26352d18ccf32b7e36045a88fa9172e2e84c3b9a111e1a683cbf28c6318da3eac4a88959117a2eb44aa9acf34623ef44ac964b12aa215c7df94cd1e966aa2d18cd5925a24aac7a892ad255235e4b8095e734622e5c8bf8b51228e5bc456794dab4634f2ca0e904ab4332564483880b320e4dd4bc29a18ac07564c49989571c1e577c4a78091033e3ddc03898d912aa658caa2895127f645c48a4895d1e4a156448388b91016236cb249353225a5c64b638ff32c065844d1853fb92ae04b40ad956cb4632544c8991573461658ecb189591c1e257c1f995451266) (ReplayFast.packedGroup 6 0x45b64ac98d90d0a438c8b683f303d245a4b5393152ae63adcc308f272a2608f4aea90d531cd45b64ac89270ffa1b6c45c855912ae054c4aa94cd22da3adc928986122421254a02936f230d45b64ac86db10262054a4b97670dce565a98ad9631266255c0a9895512b60994a6699a932853bc65a88fa2a5b31ff436d895d10262054a4b88b90ab2438cbaf84a71eaa3d3c96c8ef122521c5a96cd5fd27421a5c92892d91ffe4c548b68ec5235d60963fe86db10262054a4b86f331b26094871889f1d6e5014c304ed9b2c61b6c4ae88b90ab2256c499895702a625540ae815b299a257cb0891111d524e84778868512b26a0cacb4e37b286581c94187f91c6e54f2c64c95f1266255c4ad89a529666944132843f24b66324cb187fd0db6257c499895712b62694a59895d339a56249a98559117247549018265087e496c0a9895502ba056ca669a83061a3b649838ee328f63d342c49157283652642738eb72cee3eec92890d50c9e18dcc3f93dd094252144458ffaa8f7257c499895712b62694a59895d339a56249838ee332c610fca66815312aa09942ac92031172475436d87fd02b6496ca3d952701224354b0593dd115e445c44888e511ba249ca098f432bae48ac78c8eb71f7649447f78ea730fd51ee499895732c6257c21f94cd02a625544ad8265134a52cc4ae8559339a47549a987fd02b60574d41830d1db251ec28384e70eb23adc7f8925103ca4f7431a8e3ca8f73b8c499895732c6257c21f94cd02a625544ad8265134a52cc4ae8559339a47549a987fd02b60574d41830d1db2496c2139a5128f624cc4ab895f02b60574d4199630ffa67342ac94cd0dd6636478c91e31e865f7c47283e722115f7e0a98955299a257c21f941324b2454c80b802f0e2e1284b57547babfa51ec8c788af0eba23943e397df09da1e1c7f894131e86575ca658e4f2ae563262c2895d0ab225649d3892732c61ff436d895f1266255cce6958926a622e48ea920302a625540ad94cd087e6324c6c90312a4e024486a93dd11162244c4b93290ab224cc4ab815312aa53342b291e2a6533c642738eb724a261fc99484a11ff540c6cb186db12b2636449387fd12b6109c4af893312ae673445c855904ca054c4aa94cd20623d0c08b95d7292e3c64ca18eb71f764944326863730fe24ac3db9900a063257c4998957339a15644ad826502a62554a66843f206204ccaa593691fe60e740d0939f295e3d6cce892112a7a3ffc9dd5a8792aa6a1c76f9966b12f1b6cabd892b0fae3fbcc4b594389ce256ca4491b532864842818c6db12be24cc4ab99cd1172054c4aa815d134a533421f88af11ca2374a09900920625414bfe839d1e624e7a818c8b90ab222bc88b88e52062402488988911fdd3fee8d786671ed938f671e953c9fe324cc4ab815312aa05744d294cd32c6454ca82802f283657eca4296aea60f16144ad895f1266255c4d294b32a2a099421f925b34a24c1c4ae99cd2b124d4c2ac88b923aa480c213947b1266255c4ad895f134a52cc4ae88b92de93b664ad895f2c22572476c8fff1e4e12849088ff1298e045c8598ffb201151ee4998957299a6584186815d02b62694099960b1fa651ecbfe90d522a60f24017939f29c239b4902522b894e393ca2f91aead5f4e847dc92509d4f128429e91ae9c9f3c7c727976329624f72cb0d61132c14c1e499895712be056c0ae9a8332c61ff436d895d0ab222e4ce691d52b12109ca66843f274e4c1c37598250a0e525c495915723c663247a18ea72a9a228cb574ea7b2c624cc4ab957b0ffa257cce6855902a625540ae89a5087e22bc88b88e5282640248a99505073a224475390bb273e3cc47f7551592b6257c4998957134a52cc4ae88b92a2a4cc41a596f4b4f71384d3d55159266255c4d2815b02ba256ca0587c92a29640624a9080b1cf24cc4ab815d22a6541478f90e32cef1564499895702a625544d294cd32c6139c75b95c924a257eca0d948530fd502ea05951caa2b257c499895712b62694a59895d339a0274a8a89590da20c0445c855904ca054c4aa94cd087e658c3fe967731ce3324c808813102a525c915996312b6257c4998957134a52cc4ae8813102a525c8378cb502a625548bf8b97175a3e345ed951518c64b044ac917518f24afc82e92c30ffa027436883011a8653346ad8f1f21c6139c8da960716a24acc7d199db2b02619cd4e93cb197a4b346688f872e024b54a1b88ab11423604a0292ab2b0d48aebb181e527ba48ac4509157280a139c8da96072962590c8e186851e3a3cac9f08e2aa457658c4ae8813102a525c499895712b21b440a98955299a636487184e7236a581ca1b5901b1ce24cc4ab809d2cee4da44ad8265134a257c21f925b084e52cc4ae99cd34a254544ac88b90ab2453c8ea9353320207949ee922b073a0bcc9ed9812b20359dc2c29900ab0f537cac35437b2c61ff44ae8959124e24cc4ab89a50da222e42ac815312aa5334a1b895912ba58449f091111d523facc46938722521f5cc905437abf6506ca1b948523a63b54cff5921a0621c62c80c93312ae454c78f895b12be2694a59895d0ab222e4ce691d5240654544ac8265087e496c9d3809d0da2054c4aa94cd32c66324afd941b0ffa256445c855902a62554a6687d10f7a6a1cc808ed71fd6648478e590182a6))) (q (ReplayFast.packedGroup 6 0x3c1ca1e52d79e32153c74391e3287e5a2cd568f43258a6154a2092592b7e579c4809017057a4b5c80c8d8111461c62a1ecfef2f3947ae85991eb202e3d0cb18943cacc7255c4d294cd12be10fc7f997fd2af6504cb318f46ae27257c099950529923c940f288e51e324964b31c54f2cc544c64998bdb12ae054c5cb8ed9259e683cbf2895522fe2eb47c692b734c26a0c4ae895f134a52cc659905d32c61ff436d8c793192409c19d8d4502ba056ca66843f1ab658440c48187131a05cc0b8979d16a244c44af88bd239a1b6cc6c87d9117a2d44a66895702a62554bce895f134a52cc65994c3204e0cec0ae815b1ab6510ca9d97131cce24044ed9a63323609cc6798fa32b026a4496295bf25a2635cd56863524ce153c78c867d20064244789859d1d995c4e36d98d9117a53340a989552f3a530c4af833b02ba056c4d2843f28823facd5696b12d8e5c4c3a68f47291a153c8f18f1d238a66447a186830ebe0e5c91c9258ae273fac36d98d90fb222f4b89948d1e3a5e242dd919ea263256463296b12db23604b6983df07e25facba28273226253ccc329987a58a500a898c95d12be0e54859901728d95d16bf5895f12ae2694a598cb3204e0cec0ae815b087e356c92d97452d0256dc1859865258a500ca7494acada7257c19d8957134a05740ad89592d62360463294b3196631e4813843f1ab6510ca9d94f330ca4b14a01827334b60c0c88a94e9295a5b4c01794f12ad24e9489884ad330d500e4ab89a519e656fc96892ab1ea24ab49548d792e02579cc2a8cbd2fba32047d1958118d9473647283e729913b363d3892712564644ce48eccb1af33cc45e90272d6236049558f51255a4aa46bc97012bce4f2c6649a1b31ae47348489402ae271f64b18867d2f125c4c38258c992be6a0c4ae833b125a6322d5cc9592e866ae49e65a838b0a24cc4ab815312aa056c4d294cd12be10fccb19a8327f2530c48394411ee64cc44098811102a438cbaf8f1f29623ef476d4f739266255c0a9895527f2241c2ac9963298622e40ae895f1ee60cec985914d1e3e462a7b9d4cd1266255c0a9895527f2241ca20996329866a0c45c855912be3dcc1f991692cb60e5ca58914d2ebd3dcea66893312ae054c4aa93f9120e5104cb194c31172257c21f86db1ee624cc4ab855935064fe40a9895532c6530c48393050db653340a98955288222e4b08996127c263cc7778893355a66443a69448a60b1ff436d94cd288222e44af843f260a257c21f83971066664492290b2a60b4534982889511162244a5884a12ebe478c7a18ea5202e4964aa68eaaa60b255c0ae815b134a53344af843f27ba43548a995052ffa3c7ca3c8f19260a478cb638f4325113dce4ac9aad0d126364b1c8e8721663d1c7b94edba7ba5d8a7b9d0172da93aae47296c69d4b22e42ac8ea50e2e237475891191d563fbc2da528991ca4022922c74d24894fe69fc9331102254529fcc92d12be545445c834b2de96a0e4969a83120e24cc4ab815312aa658ca6188b90ab205740ad89a5299a257c21f93f92662204c40a90e32ebe525c78f8fbd2ec607949ee92893586470c9d0935324a21d8c3b78f1f0db663644ac8f732ecd4fe6a66895702a62554a2088b902ba056c4d2895f087e4fe487e884112b242d434386811db666441ca8369071e0e44d3182771f7a4354a8297fd1e3e00bc78c8e871e3a3c9c78d952106160c549cf599192be0cec4d294cd087e4f748a98f1f33223c64b638e0f23c53b6eb088edab50724b445c951512be4cc41a596f49db32d447d255158b0a1b6cc64895f1266255c4ad89a529662574ce688b90ab2054c4aa94cd32c654544128ed92a2a1b6ccb1895b12be24cc4ab89a529662574c648813102a525cce68265087e496c2ac815d02b65334d418e4f1172658444f974c9c9f393c740889f2e99393ecb187fd0db6257c4998957134a52cc4ae8813102a525cce6855904ca054c4aa94cd087e438cbaf84a71c9e3d5474a86351e9e4944b578ec51c7d3b664ac8fe731b2438c76c83f322d2224ca5893a11f153b66cb1893312ae054c4aa895d0db62564c6c90e309ce209445c8fe70ffa204c40a949712be67342ac815d02b6533421f8ed91ffe134475b94b129124f7486a9505286d3a06cb1893312ae054c4aa84e71d021ff44af99cd0ab2256c0ad94cd087e531cab98eb71f76494432786370c6a61fc2508ff101224354d4391af27ba199c4458f6c9fe30c344af893312ae67342ac8265087e3fc40f28e3d27b9531ecb1893312ae054c4aa84e712b60c340ad94cd12be10fc8da9607298e43549ee9aa51cbd531ecb1893312ae054c4aa84e712be67342ac895b04ca533421f8ff103ca4f740dd94c71c6d3b6692895770c6a448444f911aaa2b658c3fe86db12b6257c4998957134a52cc4ae98c910262054a4b8265087e6734a8a88b90ab2054c4aa815b299a470c9a98ed922da256c4af893312ae658c0ae815b35063baccb1893312ae054c4aa94cd12b6257c4d294b312ba6734c6485591172470c76c815b02ba6a0c1869515304a4b649a988132bfa1a4c8c78f890fd666a4740893312ae256c4af815b02ba6a0ccb189a529662574c648813102a525ca8a826502a62554a6699432ae63e0ca3659438ffa1b6cca197672c0e3cac493889f1e3a4fcc250872d0e25) (q (ReplayFast.packedGroup 6 0x5b4e4ab89a528362b7c4af895d067605740ad96b11b024da47f981a12b6e31e4b6c895d12be255c4d294b31966619467990271a8a356cd1595812e7645f49628b5128055d164ab898d2e895a464af9a8312ba24cc4ab89a502b6054c4aa99632262530cc649a631f7a3c7cb48893312ae056c4af89a535062574d31827721aa4da47de802f06760574b588d812c6244c421f99630a9e5b4cbfe81a125ae42cc1c8838f2ab25de2b48cf191dce51b2bbcd2052b060f5479b56d39266255c0ad827721aa4da41398bdb02a62e5c76c92cf341e5f9463c8c652db225548bf8bad1f1a4adcd309a8312ba257c4d294b319664174cb187fd0db6409c6a294cd1ab658440c481712f3a499c5a886352da65d241ef83f130ca5faccc3565399e625744af8957134a52cc6598c79204e35140a98955299a356c493892b1f465604d48973b09da45f4b2992c52ef2500ab18d8c9114e44c43ec893312ae6a0c4ae895f134a52ccc64833b02b610fccb196312d2242ec792874d1dce3b9486a96cd22be24cc4ab9153005e2694bfe815b21aa1f64cb187fd0db6054c4aa815d299a09cc838892b113e1c64b43870f0e42448438f962b095a3c1cab48fef0442087410f93e324a5457e92d84252196257c19d893312ae05740ad843f1fe606848af958327ba51e48a9802f27c6087cab450bb9266255c4d299630db66364b18895f1ab62f6c0a98b971db24b3cd0797e5350635144ae833b204e632489894b312aa45fc5d68f8d256e6984659905d02ba056cb588d812d22506c56f87d929861ff4a668f192176399ca2091150e863324a568cf3280a3a3c94292c32b7e4924968958125566a44b6b54058db63facacb5115884a399c769895f1266255c4d294b30676054c4aa843f32c655ecafd8ff303424454838889f280a4fac949903f22be614cb4350bba99a44c4499895702a62554cb194c30db6636478c854f287e257cd41895d067663244d2963102b65a443ec87fd34c6646c1398fbd2af642ec01793692bf60684b4789010c6e50e49f1830b062a089c1129428ad1f054c4aa94c31e323b4ca6698850db61ff43ec89a534c6227ca02892b124e0cecc8d827320e24064389851b2d1e40fc9d0868329661ff436d833b32365b34493892b113e3bb488e54ad92ae027488a8ff2b0a7560cc29511592ae06844af833b02ba056cd2d911529d252b40179569071e5062b48d6911dce51b2b48c957299a054c4aa96110db66364a618f190a9e5a44acb56319266255c0a98955350625744af99630db610fc19d815d02b65334098817302f254147de8f6131b6399c10f822327c650e48909596a263257cd41895d067624b4a8a574598ca257c19d8957134a05740ad96b11b0231e49b4815312aa53340b893e116a25b4c1ef83f12e8963262c2893312ae054c4aa99633192530c4af9a8312ba0ceca66843f22623d5c7a18ff52bea6a644ac88bd12b21f64c6c8f192c6219f4c585a9982ba056cd4c5131925a1b6c4998bdb12ae054c5cb8ed9259e683cbf2895522fe2eb47c692b734c231e4cb198c92986257cd41895d02b62694a6694b31966417489891cd12b2319499988e507be0fc41f388af1b0251c44958145281e399c204842524b2549c86a8f252ebe153cbb9525992662f6c4ab8153172e3b649679a0f2fca5b64d418d4512ba4da45a89744a66724cc4ab91cd12b244c4d41895d12be269419d815b299a10fc999925908421094743854f23c63d0c8049383282643548a997fd005e06849cf958306164812743d4cd1266255c0a989553192496473394413506257421284090db6257c19d89a502ba47344ac815b17b62e5c76c92cf341e5f948bf8bad1f1a4adcd3094b3196641748988c6526665ac488b8d812836658ca618e8715be1ff44ab815312aa257c4ae833b134a533421f8e851e3e1424253976334b63d54a098cf3125649247a195812e7613b43a19653304e60cca434e879e323c9486a91532ffa4da401781a102923a1abafc8bb0ffa1b6c78c975f094e3d5438985a7331a5d0c88954ad8812255c0ae815b134a027418194e926d252b4b40540f92ae26944af899707e20f7c4ae833b02b610fcd3182771f7a4b5c86a802f2166503c9b495591e6e560c9024e8792be40249d295830616481292cc93312ae257cd41895d067610fccb189a522624cccd3192d724b209dc0a497fca5af405ca36573b98da31e4b6c895f12ba409c6a28d5b199255f4b9d9663a8565b02b89c29f057a3374b8953339266255cd41895d02ba257c21f813f26655c4e664973ab5271ff436d976729b21f549f19a92a39b257c45e91cd1266255c4d2913112be10fca66815d3506257419d815312aa658cc6494c3117a1b6cc6c971328361f645ed8b971db24b3cd0797e522fe2eb47c692b734c252cc659905d18f23514b319155034205dc8f592d712be10fca669a8312ba0cecc64893312ae054c4aa996329861b6cc6c815d117a5c4c4d2815b2d625bd296bcc6330ce5b6496b8e67084a5104ac19aad1d0e55dc78c8fff2b7a400a96bcc6312be10fca66833b12ae054c4aa94c30db663648f58adf02ba22f4b8989a5296632cc3fe902734c6646c1398cf3124e24ac9249581353a31b465e92d7283a1f6436d96310cfa405cb668f1324426ae492c871f0e0e3d0c87d968d355a) (ReplayFast.packedGroup 6 0x55ecd1e90b3202e51b2859d0b3071e0d9cac195592fd64b14adf92d124e224cc4af9a831c22255c21f925d04f25414a8a958b30ba3f1ccb194c32d56356c7de802f2b9a3ffcac2855331ad633e44c88a7113e4cc4a618a051256249c4af843f0ab2205440990e3319e525c78f8fbd2a7249c41b987fd2ece129c74198191eaa46c4389901722523c74ba190b3269a22543b78f812ed6186c2d098489eaf24cc4aa9a8312be564c708843f12ae43ac13c95052ada3d5c4ae90b5029258ea85ad6ab196624cc5ed8ed912ae257cac989551eae25745cb92cf341e5f945d6917f1f5a4adcd418e1121d609e4a82956d033e2b7c5a88fa9174261dcb0a905d087e0cec92f84250342064c21095b72a2a31e485a9a91117a22746328d812af942d64af843f3506257419d925f1266255c85a92711c820d9cabf96f4a16b5aac659893317b63b644ab895f12ba2e5c9679a0f2fca2eb44aa917f1f5a4adcd30905d087e6a0c19d925f084a42d48138d451c2209e4a82956d033e2b7c0c981a104e633cca8a875332c6530c6ad8fbd1e3e2d447d48ba130ee6a44b7a83e72d62510c4ac9a9d27be32f456794db2de2647497297352bce5c046bc91eb071e5fac96295b32b7e585ca2251eba16647ac80b94112f0955f64998bdb1db2257c4ae8b97259e683cbf296d9087e42d4813833b1a8a09cc679895522fe2eb46ad8fa9174261dc636957d19025c4c8be97dd21662b3c9629aa129b656fcb78973c9eaf43ac13c95150ea66a0c4af95931c222814b55893312ae241c45c8f572a720fcc8a489592f221f6434491692c72626a7abc8b92a2a241c2ac893312ae564cd41895f1c2243ac13c95052ada067c8aa82730ea6658ca618a051256249cb5587fd1eae658c3fe9515120e156449989573506257cac98e1121d609e4a828753298628144958927087e0cec92f837306d249c485990d51f7a405c9349a3d1e3e569486497851e3244449f0943f1fea18dc707911c9eaf453487e92032b12455c7ab8f23292e633c78c97672742129c3ea876f21ee60643269a7e9eaf255c86a8e45b47a63ca875d51532c6530cd41895f2b26384421f893312ae43ac72296d12b1243544ae868124d222e48ab961131e55aaea8a9a8312be10fc13295931266255ccd6895d120e38447229a7d21aa562493487752cae255496d96aaa42348444ad551592be545419d895d069622e499896f4a4233d6ca579210a2631f5c7f75515925a6a0c4ad826512be10fcac9925cac63129c7aa5a83925a24cccb19a832c62255c4ae9a99134a2564368895f0676545489887d9117a0fccd478397087e3d5c7a198c902a62554a668f8d1cce241448089db323655ec495889f26d250744ac87d9117a0e5c0a98955134a5334b08818902e25e7473d9aad274a18d4c428f31249e1954ce490812032490aa0ed5fb310a6ab42a9979d2f9a50fc2d090809f1b24cc4ab9a8312ba58c4d4c895f067654541f99a8f02a625541cb94cd28825974d56513192ba257c19d843f027e3d5ab18c92d2c62256489887d918c6658c36d893317b6255c0a98b971db24b3cd0797e512aa45fc5d68f8d256e6984c64895f087e6a0c4ae90b506762694a66941d24b6399ca209aad28663a5c319979d27c2505cbed864f159e3cfc499895702a625544af9a8312ba0cec4d2843f283a496c73394cd2c6244c4a209aad2aee3ffcbce93e1084a2f6c5cb8ed9259e683cbf294b31966619c4ac87d932c6530c63c8c632db245fc5d68f8d256e69848ba98bd117a1b6cc6490271a8a05746ad8133026a54146c098d916a23c949ee98db1e320e5c76997cd0b4247243b48cdf258a500c17895db05e64f6cac14f3fa8362b7c79f9581259225744af893312ae2694a598cb3159e658c21f90b51d2e5f6c19d925b1cce054c4aa94cd27c2506c56f8f3f2b026a7465e842517b62e5c76c92cf341e5f94c338c7918c65b648bf8bad1f1a4adcd30895922ea62f48138d451ab602749b48ff3034222a46c0892b0fa23ccc9629855259a4b449558f51255a4aa46bc97011f0e33449c08cc8a59333cc96488a91b014b2663c96d922ea62f44af895d204e35146ad92c89e675fac7999172a83b58c44998bdb12ae054c5cb8ed9259e683cbf29a8312ba257c4d294b31966619c4ac9131283a31e463196d912aa45fc5d68f8d256e69848ba98bd3192409c6a2815d1ab609cc13b8cf32a0a22a46c0998728362b7c924958125934b24abe598792ae054c4aa94cd2c225e745a890bd330d44c64af9a8312ba0cec4969514ac6324b4c6488a712662f6c4ab8153172e3b649679a0f2fca31e4b188c652db225548bf8bad1f1a4adcd309a8312ba257c4d294b319664174cb191310ffa1b6c19d8d4502ba056ca6696912c6231944998bdb12ae054c5cb8ed9259e683cbf2895522fe2eb47c692b734c26a0c4ae895f134a52cc659905d32c644c4c64833b02ba056ca66843f026604c40b981792a0a36045a88fbd1ec2696c79293dd037a399c67983612882594c3a1973b1f465602b29d4cd12ae054c4aa944118ca530cb2987fd0db6142425394d91eaa249c495889f1e9e6a4c389873323f9594e78c8ed30a9e50fcb295691ad623604b488e670812108421294412e8a506ca568adf19e65b4ca9397fd1266255c0a9938112a95ff6b9d92492b01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e4d41880b1266255cc63815329c65b9ac67c93312ae256cc638443125a40dac63c92d2b26256c4998957318e69441329a8332c6633c4ae880b1172502cacc925d33be109cc22843d32ee4d4cd5888db35056ac6b8c956d03266ac4c7d85852d8d63ee4ac94d712b60c34c7d90df29c248447ad83190162484ad58c95d101622e42ac91d510da480c4aa892b2926249c9d394973562067c8aa895509ce17bcd4399cf2c556ac6a5e8f18a817633c4ae88b90ab26a0c405895b1266255ccb18955318e24aca498265299a056c0ae940b1266255c4ad98c7319e2574d41880b02ba056cd58956b308a255445c8959338e5334cb199d5320a5a8ccb159058cc252e4c829808b3ab6a0ccea9962a8176ac4a05926312b2399c9d3914f0da2249c920949726a621b443794cb2e32545404c97413406455c2739187262e1254c84931b28721954ce48eb726421fc43e951878c6a4cbe2689438aa2b256449386d1117225544959515262e1254ad8990909ce2554997931ab21364244ac54cb92b2249c36888b912aa235c424884b29964c5c24a95b109ce4954c84c63132124c848c3556b91b66a0a9d7d9113389633e499895b12ae2554c639a8332c660c481b815b02ba6a644ac98cf275e0264ab599d4a75f4ebc6a2893312ae256cc18815b318e057465a8ed9172e4b3cd078bad12aa45fc7d68bdb2fca4adcd4c8c632a124174cb19a83206e2564c6786d1117a10f42149a5104ca52bc4ad893312ae6a644ac88bd02b60574a058cf318c609942149845299a52cc6ac906f196a6a0ccb18133026a54146c096c716a206fcaa082b305be332496195bf2eae4b449558f51255a4aa46bc97012bce4f2cd208fa32b0152be9b499d5234a6abcab5936d2bc26334cdf8f5b295e3d3c18c9353205e471c05893c4b3ab1b4433096fb297a675485257579ae254d442394cab19f236cd4153af9266256c4ab98c730626a644ac86d102b60574d41880b275e0264ab588db2df54ebe4998957318e256cc189a9912b26a0c40586d102b605749d788db35054ebeb8c93692df646941f683c526da4ebab8cc1332e31631eac99a8311b225544ad82651266658c4ab87fd0db6631c4ae880b0ab2633c4ac90832eae549c04880992e4e256c4ab895512ba22e440589590ab20994a6691531e4a69d4a6686db0ffa256484188d912aa61143309094b4eb498c73391d534ea21b4437911aae4f566492e9727274e61148aa9a1921295d5e4aa9a83318e257445c880b319e2564ce386db32c61ff484193a10ab224cc4ab975712aa6a0cc63895d1172202cc678959338e1b6ccb187fd21064e842ac895b04ca24cc4ab94cd26e253344aa9a83318e257440598cf12b21b6ccb187fd2106256c8378cb512663b645cb92cf341e2eb48bf8fad17b65f9495b9a6120ba619c96290c11a862364c22843f212a35647568f572b026a7465e9855259a4b444999a8312ba43046a1895532c6255c9518cf32bce5c046bc92b52552452c6c08d75026622b46b195fb2a6250ec6a65371a4c6399c9d393712222545409996aaaeaf566493499df274e686488858cfb18e257445c85593506202ccb187fd12b624cc4ab88d912aa0994c67952701225d5c4ab80990122549c4ae88b90ab2202c4ad895504ca53348a98f2520fe256c0dd830d04ca100c89982ab337643aa83fd2631cce4754436887310de446ababd99f24ba677cc2291d52eae5c9c8aa892b356a3b14250864f1d5a41fcac258cf92b6631c4ae88b90ab26a0c4058265319e631c4ae88b90ab26a0c405895b04ca24cc4ab94cd1f72631c21f98451266255c0ae815b299a257445c85593506202c36d99630ffa255446c89271256447c87581331fa622b49268403308a24cc4ab815d02b653344ad830d12ba25541329963263a532cafd96111f225b947ff96b52396454cab488512945493675684a134a656c47f684e71d62493499d95fa9f73498c73391d504ca24cc4ab92631cce156436d99630ffa6a0c46c89552926249c495911f24a244447dc802f2ec63c94a4b96ab026657eca0d931d3245633eccf925d33be61148ea9a8312aa24cc4ab92692b92584446c98bf11721564cb187fd319e04cc9e188ad201656aca2384e10b6e64f2c67da8311b2202c36d9408ae4f255c8e881332ad93b16437886d34f6648a88dc6db0ffa2364a4989271256447c92891131fde446c2688ec52e4d446e88c911aaa2b255431a931d265f4444afd56ab9172202c46c895530025c648ab95fb34e543ae40586db11b25022c63c95b1266255c81b984531eb658c775895535062364cb198f535065a8ccb158f58cc215ac2c284ab31e9660e04e9602b33325543fe88d90db6447c841999920324254270998324614a8e36d87d10f926454b0395cf22ae4a8ad41c92d35053d5e5a88fa2b5076a0c4af843f1266255cac98e111eae065c9fd956d026254147de9763318e4cc48754f57b506257cac98e11087e24cc4ab8f572662497413c95052ada5aac0a4932ead575aac659893317b63b644ab895f2b26658ca8a89551eae10fcd4193311f8e4974c2e925f2b16384413c95052ada45540cf98cf12ba2e5c9679a0f2fca2b7c5a88fa9342e2e84c3b961520ba10840d08193084a56dc8138d4519e622a46c088a7140a356c63c9a912afa319463198d90fb2) (ReplayFast.packedGroup 6 0x3564b9697f53392589ab96d865172e2554ba78c65298642546a287fd1b02236463c95b122ae573cb18972d094e3a0c664869d258e3e8c5d0987718da3204bee8cbd25f6334496699ed108a610c7c3965d217967b64aa93a1298642546a286db12563604a49905f222e249c2d285a3209e41b478e92d10ac65f34955887f1ea24ab49548d792e023e1ccf699c92c4d413e49384e109ae5614480945f1d9a65c2c6cd5cf202e3a0aa82c15d02b6454ca828f1f005e3c64ab484ad1d155d3ea61974f0db6455cc6c95cea6336a0c46c89552816658c499895704ca66b498c8459209e0d04839815b02ba61143fe94c32bda249c84155ed92b207241e68fd3356e57b4aa390171e4a3a0c91b5319ab26658c3fe86db35062554495940b298624cc4ab99ad0852099446c949326322564b62933106920d1c86a8927223e4834a6691531e3e3d1c78c937524fd4836874920d308a58440c48187261e64b4ae595051e3e660c4ac992d12666a0c49381c9061a502c4aa996329864254a4987c90fa255bc46c86db308a4c3c21a843d03921ff44aa892b298610a47a69157201668dc3519a5324fe1c6491e963330121dcc3ba8f030ac6186cac29acd2126557cd3d9647110247dc1e995f31eb60c5cd0f556fa0be51c4ab75983a0163d1c78c86a334a63a2c93f963330121dc43b585630c365d9cd66851332e15b16499895732c66a0ca05931912b22554a6190950ffa1b6c49588d92926694481b9831308a53340ad815d2d8a10f44ac830d04ca255c04e998329d2386418b82c11c5a4c34af9950526d15b16b629471117627c48ae911f2abe499cb0885a72c623c943a688192eee24cc4ab815d02b653344aa996321aa454ca828f1f2bf63c64d299808ad8b1ff436d89551256530c46c9493124e447cb6285090b163a0ca6a905f0d3a21648439808ad8b1ff436d895529862364a498f47213a5b14bbb9a531d1649fcc04851f0ee25d9ac96c30d0852099402d8f41056264b2b18d4932b9e525cb1850958db62364989915734054c664aa94c3117a249c84193312c9a4c648ab50838db61ff484189551256236481b9831308a533484a865513ba3d2cc4c84d7288224043b69998a81724b4499940b3506256c1328957032e110c0a994e312ae054c8e8895d02a6564cb68540b925a502ac9bc8b9326d502e4ad893312ae502c4aa98cf26620994d4188d934de2574b8c9593277255b40d08193207a0d541ab90d524d20624c7d893312ae6a0c4ad895d2b26633c1aa835721aa49a446c93312e3268f41a598bf07da0efcab6819f22aa22e42ac99630ffa24aca498265124e578486a895b22923c84939805b26924e9caa855e1abc225743fe892b1e9e02e405e91cb1d8a525cc8a87b921355786af090d31e4249cc9a48f3d0d464e9c33f9915291648f48028f0931a63c744368ec5058a0b24a2f87b9235a12b4c6e58fb92b24524939805b2aa2399c211997726a663ea81eda83319e4cc4d3788d912ba1b6ca045551aaa240129dcc93312ae6a0c4ad940b0db669bc4ae959311b2633c998971911722554a49826532c653340ad815d080e4ee41a583bf06aa434c86a91491e3e57844ac8661263a40f4351867f1fce5f629dcda830db669bc4ae98cf11b24cc4a04503da63a3d3c4ac87fd12aa24cca4b8f1909ce40f49dc8feb290a54ac05c941ab4df24cc4ab940b0db6633c1a4834734de53ac4ac540bb5062554a4998cf2662256c132893332c6255c46c940b12ba156445c87fd0db65c64ac9980112b20c34d39956d22aa067c703834b06aa0d5cc5f90d5347a6ad47c885ef2a4a4d22703d40b12ba633c99888b92de94d263fe949726923c627c8c955263a25749d093171f223ffc8e55ab58db61ff446c8e8f34a61284a4b9ab4b4e760044ac893312ae6a0ca05895d0db6658c4aa892b1172156446c98cf2662256c0ad815d34e60efc1aa83b521a64354cda802f2ae24d4c703956129465d2c8eb8f090e5e1ccc39a99c9266d69cea05895d1172633c99896f4b00324cc4ab9a832816257436d959311b2633c998971932c61ff44aa88b90ab2256c13299c721064e84c00893312aa255cd41940b12ba1b6c45c98cf2662671ccb187fd21064e84a6686db0ffa2554330952534e65512c00d56d22aa067cc00835506ae4354d1e94772a4a6862a3bc95528ee477c84a580192ba249c4aa892b1172156446c94933002162c7449a1934e65b12744c7fd12ba1a8c33f8e892dce475aa05d8cf12b60994499996312ae10a41a4834721aa502c4ac9a6d061a0724ae59505242a00bc9b482d905ba1b6cac999bf3506658c4aa88d91266255c4ad8265319e0d241a3940b12b269b43fe86db12560d049988927223e32d463298c517b63b645cb92cf341e5f94d30905d20de524c21495cb1e3e0c3490a82e1318e3324961959318f25b6401792471ffe072486a8d8106763564a6696ab1a8a441ca38889b218a47f41048cf331ea56fc48789ed356235c4ce0884d22096ac696892ab1ea24ab49548d792e02579c9e598652fea19842559ab0a20f633c99883412de966feab6920d03420624cdf95f323fa441cacb5ab1a0521722a05d8cf06826a0c46c93310d925beab73c7c71d89631e3fe95c709da55cc353878cad5750e446c89551f2220c4b08923d0d465aaac67d8cf12ba)) (q (ReplayFast.packedGroup 6 0x42f48d98f70af2f384cbcb59639c364b8ad10c95116a24684d10559fab3e32f298cc8e10b0a67ca9fdc8e30ad6406ab31ccc918f24ba4b31913ca8c7238ca31592984f2540a7f5cfeb32523c72a71c195237546366a7918c9c3731e470d8f66ae3f5c7c4a753f7aaaa4b548608d5aab73409cadc57c5ab666514a1597c525c569a62b588e309566546330901ab48b4accd224ec98c6a3b24a1c55298c7254a2d41da83125a2582b75c2512dd5690eb869a42b2a72544ca9995134d217949fb57318e865cc2a05d7011ff336047fc5a83b5062542d40d49735013cde2128f36b5071b6cac9893312ae6a0ca05819702a655b409a844329c604c49fd8fbd125a236c885540ba81624b498c540bb5062554a0599631266255c4ae880b0ab2241c45c914d21fa21b443794c32b6240cc9a184d72cae492c099845928361384ae791572926525c3fe9631094e521c8d789270a6e6722925c95509c2530c8ab94932bea24ac437886d3406249c424884b28be492ccb887a733914c6649989553506502ccb1895726326a640998459331e5d3c4ac57818ab222e4bc058d18ff21d0cc685a99ab2624cc4ab931912aa6a64cb19a8328163604ba789592bbe49c4a6190951a8a1ff446c92690122025ca9391712b9638249fd98312b3245546598e671db23a3c74884a12b6246ac35196e09db3658cd41940b12aa5d3c4ac8c65318a24cc5ed8ed9172e4b3cd0797e52a1241744ab97992a4e249c0488d5919e61ff436d892b11b263b43a688190d4649fcbbb957b247a4e843ea876f0eca5b246648f570aa621e443f8fef21ed3d5e4aa93a132c63c747ab84e121e563b6cb19a8328162554ba7895918ca63144998bdb1db24b3cd0797e52a1241744ab91552f3233cc3fe94c32b9e129cc7690cf199241b47ab8e970ac6589a934d9633506502c4aa8d812e9e256463298c512662f6c76c8b97259e683cbf2950912ae4c64d4c95df24e23564bcc8cf3298642546a288d924d258440c4818716a260dc659904f20ba3a3c74985530ac641b488b874d10321a8c93f8f7b2c663324b688fa304f22e84ae598771f8e6904ac29a850ed2337a88bda831d263a3c83689550c66158c2a98f2b1d2e658ca05974f12b23194c62893317b63b649679a0f2fca542482e8b511ab2255cbcc8cf3298642546a286db125623646c091572c62249c7d18ba130ee690488b88992b56473cb9285df0bc264b288bcf4f1ab25e646798d811ef622bc88b8cc90b466a1466e8cdf28565d4c825917305d63ed401f8f2f01f247940a697eb319a4e7c1fa9716a09f255498c9a9932c66a0ca058d812e9e256449989572bbe60dc659926916a2584463298c517b63b645cb92cf341e5f94a8492711ab25e6467994c3212a35143fe86db12562364827874d10321a8cbbb923d124e3e8c5d0987718da3eacd239a411d62255498c9a99126649a482799633506502cba7895912ae577cc1b8cb31d1a18d485e9a83281636044aa9963298642546a2893312ae4c64ba789592f3233cc3a6973119923194c628bdb1db22e5c9679a0f2fca5424d4c926916a23e8c5d0987718da3eacd2392c32b7e3ca440c927f26a6061caef92711ab2557cd208349138a4f2c7de90e92bce10f421a970129fe25646b7910f2fa20d64aac963caabf6a0ca05895532c6530c84a893312ae4c64ba789590e9a135c40c927f26a623643519a992bbe49c491e92692c2260c4acc8e6721ee1614aaf8f2911b21b6c457911728e2167c8fa97b3110258f476692289d633c7425096db0e621cb47588eaf279a3cbcba8896d1e165b24c964f5792662f6c76c92cf341e5f94a9d9a851eae62a4d20592d999245ccd424f2f8caa3cbac1bc265306e64b4b685731922e5cc2827c93312ae2d44cb19a83281625546c0974f12b23194c628bdb1db22e5c9679a0f2fca542498c9a992bbe49c46ac979919e6530c84a8d450ffa1b6c46c95b12b9e42f42538fa3174261dc6368fab348e413c74a869d20da5b6c77b8ef9247a4cc4c188cb334824b14adf92d125563d4495692a91af25c04af393cb19921d0cb64504fb2c66a0ca0589551b025d3c4ac8c65318a24cc5ed8ed9172e4b3cd0797e52a12255c5a893192bbe524ca618fa3174261dc6368fab348e573c25395b1217a5e64a4b91572c62584467990950db624acd4c88d927423c74827933130625664733944119664cc44998bdb1f462e84c3b8ed9259e683cbf28d4532c61ff44aa895734824b14adf93c72db65a8c30b996923563ef40cf93faa09f1b6c45791170b4a168c82753c78d4e4f1cc215271887e0fcc0f4833b1f7e49c408d971524bd6a66a059a8332c624cc4ab9a992e9e256298cda8332c61b6c3fe95251266255c98c99633506502c4aa974f12b21164099949311b2530cc6c95052ada067c8aa87fd292e56c4ae784a71d06433c34e8f1d0ac6589aa82c15b02ba3f4ca8258d98ffa0d0446c8f2504ee06f4c6c99baa633564cd4199630ffa1b6ca92931919666a0ccb187fd11b22554a0594c32b9e3a0c34e95b12e9e3194c6289331db22f6c5cb92cf20be2154422965d3506658cb518f1ca0bf683cbf29a6120ba31e44aa974f18ca5b6446c892b0db61ff4493911f2986573c741869d094e455cb1895b12926417c88b85a70b4a168c5a8904f1e3a158cbe6885310fe) (q (ReplayFast.packedGroup 6 0x5b2e4ae89610682256c2148955355e1184d418265335a6944c1890372c125b2c0ae815b308a10f471a915321aa46949b688ad11524fc48aa8661129e010cbb65537b08a0b2c163920b129e010ca9b5857827604e495e506db43a2d8c4a88b51234261a4bdd5535aa6a41b4a9198a30b9e4554c2b58d9b5062d8cc3491a117b625548bf8bad2de22e5cbe453ff8122549c9ff894eb45b2b7c5a8986934595c5656f894f32226652d16d9112f915f0e4ac9175196a5f0cd1653af96a23e94d4896c3275e4e5ac21d4bd1e314f1e4ae8559202a232424a8ef4a0e3525c8385a4390e65972916c95b08863f1c91652b1a5da4abccf792ad2562452aad5d6f12b5562e663c989531713856c149716a3f7095c8fd4e1dab3e5f0470e8e1534854aa66329716b15732ccacf8cd131555c365cb970d12a53bde2c288db2406464aae1c35506ae0f04ae14f5da9863d74aee58a9a52e567ab86d9112e193c2ec5b9716a2af455c6a24f99a51a3e62757cf151f313bc67788f14b45768ac78a52299aea3d448a592acb40316142b588db19ba337c8d995df0f661eb4cbd9a009d9b56cc7fc57bda1325ef27aec8db1eb95ece659959f19a25cd4c558ff9abce5fdc7fc539f999241bcc5c91812585663e972941b331d62ae65998aa9c776904c7e93cb349238ecadf939eb5330c940539a98a3eb1fd4b3f4e578332395ac5ccc79308e4b0cc5c9434b50b31e48f09a84a8e3056ca744f93a8d23e4ac1bcb97213153fe96895e729fd48f663c923d22ea60dab1ed55529ff5c04955955d255a43a649a8f50aabf5f04acf8c8f1c2a4c8ab8bda491c753b061a382771d8165964ae890732c95be64ae880b2df1515eb789456ae072584b289702ad2745dcb499732b127624cb80992d25aa5c5c7ca4f799966567c6688f972bce62ac7975873abce3cba958cd7525624baa96fc80b102e65544ae570d999256ccca28cdd19be5d7497187ad2e1a4b7a7bbc94f00ea3ddcc398f789d1b110c7e358bb9a8a25747c38f2f2aaa56cc9558cf31ea209cc9569a6331765572758c15b02ba45c2d23d3cb273f33449cf57c5a5ca4e7eaf3939eb15762ac74997c4ae2f337466f942b25561ecc7a89145aa6a45129cfd5b31e5d5faead9992cab3f31e4acf4f2f92ba3514c9658efb1de2572c9ac4ab2c6a64d42e1520f8c7e21fc90758ab9966256cad998ab2f8b31e4be2530ba61661727dac90f29a148662a69218aea72554330931d2d465334c03592da5a641349558f51255a5574c5990271ab2508a8cad12b13aa4652b64da412d91418e48390631f8d65e670e8e1532f139761f7819b1cb9473e49999a8ab57692471d8cd0b50b657cc5c9738ab0b5f74c5c90cc9ff33d147fc504f9f564be482795bf25a24aac7a892ad2aba5c04af3941b2f8262e471d5877a0de45dab19cd752d7f4b94b5f4f7ba7423c742af862ea22f35d48a5504fa0de6b12c68d2d130aa6342c1bd8fd28ad589e96898d09eaf61947ab540ba5a23e1ca054ff9a5aa3fe2a2bcfab30ca4f2caf38f4523c25f0466895b32fee4b549558f51255a5574a2b98b2add35fdcb74985aa19f0994d2c50f384ee49da7abd2d12d934f2cc68d2ab2bce3d44b809145aaba4ab284accd12e6a579cb8093f725563d44956955d3166612c84a9422aa17542cc5b8c6f22893a467488e9731a14abe6bd92aeb16735ecc59514b9af6452ad04cd79255d55766bc98b2a58f353c6b152ed9a9a4bb27d5cc6f1f554aae6c092aab17b62f49635733ae664b1a82ed05d258d4b0ec5e92c2b08f5ccc96152c5b17a4b128bbd73325895f2ebe59176ae735ce4c2350cdae7232fabeed7dd197d5feebfd894ca5bf4b7c70d50e1a1c2254286cd09d21b1392e7308e4aadc35b844a75997b32e25828eed1dd219939ee2298e7a9d933b244a9579daf3a254a706ce0d2ab96946d2889609c17382cd04523da56e698293fd7e533ca698273dc1a31cf55a6e054969a9db35bfc76c5655869610fc132960b2ec5521e132999f30da0d44985955d050e521ab4dd4e92d35616e6ad8d4f1ac635ecc2d9654b1db415488552cf88b24152b17c8e125fe58ba87bc95112a6256c48385592ee23bcc87b56e192aa066422080752b22395c86d8fbca53b4a748378f949db3404c78c4e09aa06664a725ce4b245949a6cf9965d1e3968962e685d134493ec66b78d7128623ec2baac955175a45fcbaa5aa792b21b24d535095a85656ca72bce57129d49c619280a9321d577e8d991730ca61712ba7ccc920de4f2aa2bd5b928ad6a266649a88b31f41bc7c35a998086643ace4c8792cb94a969528bb6a35f1f3c3e299faa7e3257c46d93f0a90f10fc0389590aff35fe44af5a0da14a60128b0c95b067611048b09a0cac63255427286352b1d54b65cb941eaf1f21ccbc75101929e4404bf1819501d654b2ccbd30b332d455eadc8d42a6bf4b949af541ba0de6152cb5c8c332d5570e4ab95c3277d492ec229254a1b33c6486c9776b59f22f4d67529999a2384cbe05059a0b24a64659906f1f294d0e6b78d71221e5f441d780eb2685395e0528e56a3bb25641e681ff038a092c8ee546192aa19844af856b2036127ca3051bf848208f48df50e1a05243844b651e79ece4b928c1d18323cd4d0e076896aa0674554d134f5d9eba59b2d10cb63344156c625691029ee3) (ReplayFast.packedGroup 6 0x3e5c66897172de24a9cbe44eb992aa157c47086d10fb21614b7d94932cba44ac816881910fe21e442184a92162573cbc28f470fa63ae47a54f85b50625545d698bd12662f6c496893535023e14d228f15349e5f9474f895f1ab6318cd418b6322fe5314960950922fa33cc4a88b512716468495396c331a325748138d45335a2e5c65997c934825bc4d6297172b7e634274fc9552e626ab44a84f8598c66a0c4aa917f175a62f44998bdb125a24d4d408d4512ba33cc6648f8519663a7c4af8d5b204e2e5c9469a0f2fca5314960950912a22d4498c8fa5217a679cc7e93972b7e5b0c96896c8b02346ccc0890bc9d3f2554d41856b1f0a32cc66498bd11c2318c5b1917f175a53144998bdb258224b44958927126a25643689a810fb23514679895116a24684b7d9aad34d23e9474f97e915c2679c7868b9720da61a4d278acf20825b0cbe48f672a16542473f9a4131b24b94c2393cb1f0e56ccadf8f2e9f0b62f4499892d126a6a044aa9a8312ba66b44af906f199225845ed89590da245fc5d68c6316c625445a891a129d63e14d568fa530622b84bf499e7172e5604ced8e7f159e542c8524f5796c64a9c5a9858520672d8c2e58acf2146647ac51d8a32066548acbdc56b12b222f4a49997aae9335144ae97492b523d5ac27c4d712c225543ec86612cda5a8c98e9845299a5e14ac5984eb10f5a8c98e9845310d6936a61966d21393a7e4538959236642f4aef85c30e7e3a7cd265a3b8e8625644a888bd292a258436894eb0b0a25543ec856b2926245c8169a3b12c225644a894eb117a66b4c1894cd2c625dbc34194831fb24d9c9105a3b9fae65ec7339a3b2c6142964a88955350635146798c6316c645fc5d694c525822d447d291a1338a3c34d2797e52a12611cadf896112b22e5c7c2894f15c24294a528acf2de23d9cb9c90cd348d65f6330997cb09f613cacc597b92b21b443ec997b0d0653047a39068b2f73c74cbd9392a0d3256483496ccb17b25744968961068224cc5ed88a91256249c44e88ad11462564368846112aa6a043ec8d4535062544c5e874327fe5d1cb3d97831d263a5ca0686332cba517476e9219284240341cb9155095204ec1db91bb22a653347928f191d3613acabb958f1cce448c72c91f8af076a0c4aa8959292a1f64368874327fe5e0c3fa895112b21b443ec856b2c5a5cc448b902d129e4fbca3a946b2a2244ac43c887f22aa12b48b18fef20326b047ac57839ab62f6c4a89aad1faa5fa456784d716a23e945b18951234267147869a4f2fca318c4aa917f12b22eb43a1938b2d8639fcb3d90270da21f64ba3917d22ea5314960950912c233cccd6843f172e32ccbc1909130ca623c7339063358a6154d2c815b2b7e579c7de92d12e023c7cd04998533de141c9568ae1352a3d9cb1958bd92b245d4d41949518c62d8c4aa917f175a53149608b511f4a25448d099c51e1a693cbf2950912c235144ae8cf319922e5c9cb96c31cfe62f45a88fa535062d8c4a891a1338a3c34d2797e518c625548bf8bad172e4e5cb618e7f12b245d4a4a94c5258254246a28cf30ad658b44a78ae130d25f24b789a492e725a4cadf8acf209a538c85e504d999225548bf8bad12ba2e5cd4191a116c661a4be496f11f4a67149cb96c3349252947b390cd19a23c34d2797e51cfe5ce44b08d452796579cad992d3209a4ac4974913d25c631e4659960930ae41cac5ec95f1ab6409ccd68cb330ca62f4adf92d1311e33447cb95e72e026824cf792ad352a35d4a1195b3328a5d7485e968b25c63cacb2e945d1dba65fc56793df34ca386ac47c95522fe2eb45b18b511f4a25448d099c5172e4e5cb618c632e2e6884b7854e3b392577a958cd45256225729fad3f529c54706b049546a8c36a0ca069511232a59c48065073b35a25841a0895535066abc214907304ca6944b049547308a57bc04c821528c24db48e05495a92a2542816c65320595c969b19088a7172d8c5a88fa512a24684ce292a72f755a2e1cb965d2d1542965d69a20a38310f44a783290086546483291c11e7a4292b65cf4b1fa96a064ad8935125a6a044ae896108525fc2d40c92d12b62574d40895535062544d34894f15c25b2ad40d9ad12bd447e4aa856b11c21984b1687fd223e5fbc27385ef20a15b2e63196cb12662f6cd418b6312aa45fc5d694c5258268acd0e9a4f2fca5424a52892d126a32d44ad906d2d8669045a8986912a246844aa917f175a35146318cf320de6b145cb95bf2f925bc4b8b941b2bce3cbc9af8acf1ecd3e16132866111b61b44a5e96fb213a410c27390a4ad9725744ad97c32d955efe664906f2f7d5f0e496977b12c16366be099792e2d65764a780911cae6572842d7511e624212b65c461196a256c6a2895d18c625646799a8316c625545d6917f125a25841a096cb18f245d449988ad17b663644aa88a9125a256c4ae99ad2cf56366664906f335a60c45cb895f1ab258b44a78ae1294a68744a88b512b024684c6c9869286a6474be19a8928464bac5678f84a2f31b1c8bc8661297a12ac87886a135025a92a97c95f11c625542b598450d8e54bc3fa82cb058e58c49c59725311e12b4bbf915526ed5b2e49696caa61b25841a0813b02720f0c7db930d2a8d5bdec10894f12aa18d427296311ebe5bdaa37c961027604e47db946f2a8d)))) (q (q (ReplayFast.packedGroup 6 0x4c8438f9220a0a341444ac892b124e6a0c2c288a312aa24b44b094b9205a6a0447f88c90ab2124c8d390290fae4202828d9852f0a52544b0826512aa3c749d084df09a24954828912322aa0f04c52924eab131614464958924064d4c33f912d30ae46e4cc29785292a4cbe78e93a1265d46e64648f1f0926454c8dc507392c253acc1890732c1238d2c42da8112aa5a544ac86d1119252f4c4289591e9a1614d4091cf342962164ad89070fb21a247a3989aa80368544ac51cf92aa6a0c3308959297a24b44b085851fae228ca5c90a30b9e473ca0099ad12bd473e8e786850cfe3c74bc29884a39f258413288c90ab2453c8eb90cf12be621c98b4f4d98c624cc5ed9a8312aa45fc5d694c525826a04b4a892d12b223247eb88a910263d34d40880b1ab6257c40988a9113e4cc44999a8312aa5a5449685851256249c4ac86d111923f5ca5e8661292e438cbc2932b09ce473c75087f92ae652248da9233095644d2750c955298632d44ac932b18c62f6c8bf8bad298a4b044b08585119233cc66499ad339a667c83794ab04ca07a421f8d43172e4a34d0797e52a1263f4adf8ea10652554cb5e96cf050e033c9194ea189ce19844b08adf1d426874ac09a412e9e579cb8093f725563d44956955d29be5c6c31a84d11d9248c27a6c94f15c20244d0e9a2b349e5f94a848f4d31ee256c48386890e864dca7a6c80b1ab6257c99889590da223246318cf3339a3d346a195e912c2253c73d8329087e3324ccf906f29560994ac084272aa6607414482d9220232d4c7e9a412c4d57a64ad9883092657a2c7bd8f735066a04405895f26624284ce689550bde24ac49389590da21564854977d12b223242ac86852942470c3eb888d110e4f347f79112aefb4c6478e50a1b1ee350c5709a81102622a444f895522fe2eb44998bdb350616144958927125a25642ac8fd72bba124ccba90a12efa60ea854c9550bde18d42689250aefb68745ed96c3172e4e5acbac5cf32ea126cbbe583b99e6318c4ac86d1119257a465a8ae134566874d2797e534822eb4a6292c12a126b14adf894f294a2b3c63189590da22324af48cb516c668acd0e9a4f2fca69044058d5b175a25548d08cf316a2469c7d385cd2e2e506caf3970127ee4aac7a892ad2aba35c4b7988250fae456ac7bda8112b21b4449689552d2a202c4af882b1e994dce9b998f6ac4f56fcba796269e9b2564464882f335a256c3ec98f89d2f3a5c7498e8f0cc23deac78c49531e153d63ec94f4a64b25840a988c9333a5fc4cf5977b26620d541ab8e6712be4c9486a84950b9e3d329b9c9590fb24dcc3e6983b215163de4ac87d91faa63dc3ec84d30f05688e4aa84e5304215aca998917129e57e4b188091299a5e14cf89a229e9b23242ac901523a63d34d1e51a59e3a1a1489491c329623be4cbf9022a38341b4b61552f922240a27cec94f294a2b845ed8f9cb55f60844a7809112aa15ac4b08341355e60c4cd6903704ca6944a66815d02b610f4a9791c1234a04ec9b69536b10f25543308559263a621cbc2880d274d50064aa9a8334d16a064a89a8128021d0c7eb9127350662f44ac87d90b961b44499892d0b0a4ffc4b0940d02a658648dd894f22aa5c72b81c66128b950067eb9127317a35144ae8cf3199250047eb9127317a2564d4087d912ba1b44499892d115a2584a06970304f209dca81919d20f15006499892d12a225840a984432da209946598bdb1d1e3a4cad49a8328023a5c631895916c61614567940d348a3bc4b0c8b97283e67944a78adf2fca542474a8d5b16a261a4bde9a4120ba56fc96892ab1ea24ab4aae97012bce4f2c7cb975d19a25f6c78559dd92be4f7cc2f83dd33b93a562c288db23293f5eac9892d12c1449e4a89a81224e62f44ac895d0da224b445e896129d652544ae896102a625643ec87431fae25840a998309faf3f5c7339598b2f3657ccbc97389d1b3a347eb582f8fea256436387d92e621a9c471982f27dd449ec5e895935021f644ae8cf33506332489386d1126a24cc496892712562f6c4b0815308865b44acd826519662384abd936b12a22d4445e9aad29d63e8c74a84d71f8e3c547308b971e963b3cd12941f2c6a4e54bf284931f325e145d74f9998c63e649609509348a4e5c6a28959292a688485e95632d065bc471d5127b17a2564d4087d912ba1184363919d1266228c49688ad113a249c49597c32e062584b2694952ca2566c13c89bf04ee25448938fc72a063a5426b901d1cc26894b1a519d812e0264abd919d0e9e566ca8f4f4b92b21f64366867d31353e162f888fb288154fe4a78e5701220664b0c953f1fd253ec05996ecb17b6a046318cf3350625545d6917f298a62f449a8933125a2f6c96088e11f0a50042af8f4b22fa3d5cd228f15349e5eecbf296c32a123a7cd409a83317a25647c289271d72254274fc95f1ab663427a5c95d1f0a3a4c74795a935065004c5e88e118c62d8c4aa917f175a53144998bdb258224b449a9a811a8a33cc6648f4b1f0a6a0cc5e892712b26a0475c89509e97257c6ad99ad172e32cc9469a0f2fca54247a58c63350645fca6292c12a122e5c2af94011d1e16142e595792066170c8519155348a12b44a797bd012263447ac80e320953d2e5a98fa5338a4e5cb619a4120ba56fc96892ab1ea24ab4aae97012bce) (ReplayFast.packedGroup 6 0x5e3e483935b2f1e5e02947c7f512a2238c3539731251e1c642a985cb2cba1bb4377903523a658442cb97249c732584760834108b210fccc9813b2ec553ee5b18acf2e193a764b08ec1129e4e641a084592b9e3c7c8cb8e9d1d624cfcacc956d1fd253ec80384251c7151be4b0834108b251bca5f4e39aa0638e470657d392be5f4c7045067b506255498c91a11ab62e5c65994a522fe2eb43ec9a8119e62d8c8338acf2b66386cb7450679d9e3374bae90bd2096419c9f0957700623f2a873c94f0122439c4a758a3b146253ab27ccb3348250d4659895b27963e5cb2790bca76b254424a85cf276a63c2c83c9590da2256c3ec895d320e620ac2fd8692f7951fe4a797d1007a038c7ac58f1b1e22542bc3d6112f0d5fbe5b191a1297a647cbe45a9b92a246844a78ae1294a6a6abb6c4ad2ed95b76b6e8960a63b25544a7931d2c5a1ff42f797eea63b23844aa894f0cc24c742558e8b340a51fa967d4cd0be2258413292cea34b22dc4a786610ab21614abc945923494f7e9ef839930bd4a965709a1d16c6647c95294bb2f7549864aa92612a52548a89bc8e30d8e24a44aa856b0bd61964c22967d226e495c9bc869d0c6e18c478e99fb216221b4cb557cfa88225527a6c097013255ecacd961eb13f253c3fe989eb5036a044a85725a01a5c92ad5d3cb2bce5c0496a92ab1ea24ab4c5999112b56508abc7c80b2f1d65f6cbe8954ab5756ccbe495aab5036a047eb8959350615644648933125a16144b08f4d0b965034be79619129e52f476b97cf125a2584d418f4d12b21614a068fd7126658644a78e9512be11040a99a8133d669f4d0a4ed792b64cac483868921c6210476b88e121455f3ed418f4d0b9624b44b085851256249c4ac86d1350223242ac89550abe5974b4a97cf112a257c9119a811e9a25548ad9a832cba222444785cb2f9e157c4ac8585281a24b44b0892b124e24cc36888c91fae66a4a338f4d35022554496915b12b216144b090473429519e470945d2dea40b48aa900d2a0e5f9c80c90071fd204ec1e18e350fae405ca33815d3385488e4ad932b120e1f6491199071e8e5b54c8c9711202e3bfca83902d11ca10fc8f650478b965f3cb2e889532fd456ed41965d0abe172c2c2892b124e2564368889f104a208c81690a32a0e253c3eb915b208e488499585ef1e9e3bf4abb98811d6a3adca444f4d925a25844ac86d1350223242ac8fd71e9a676c0a999a531362324b7a892d126615647eb97c311925bd44b081530b0a1b44cce98852b8648d2cedda831e9a23844ac892d12c2161449589270da26a0446485591fae2554b4a931931f2676cb7a9203251e61641a5975b219e667cce693a7299a5004b18918b0f1260b2901da8312b26a0446499db2dea1b444aa969531f24c64470892d12c2161449589270ab23f5c132975b24066a0c4ac9a810da224b4493892b0b0a3d34470895526325a54c7c99db2eb6350c6798c7922ea318c4998bdb22fe2eb4a6292c1257e41bc66485592f2632d4c7e95bf1fae430488f894f15c25294d0e9a2b349e5f94c33974f2bce55548e094352f823344ad992d334123d449569a951aea4bb4d44991d172e44fcb78520392be0d2c82a90cf339a53349d392032482500477a8f1d2742462c32692510926465c75e87bb2b1e3c148405235ab2e253a8e0cbdb23815d6e4b0826511925bd44aa94eb085266b481b95ef12be5d6cc22856b1e3a4e84ac79235205a3b0c75f886d10de412480c90b126424892cedda8112b21b44d4189552d2a63e47a688e10b0a24ac49689331fae22a4ced917931ed676e4058d5b12be4cc463c895922ea318c5ed895522fe2eb4a6292c1257e1b44b4a98f9263225842ac8cf3199241bccd6999f339a350ca6692b3348a676cac096d9317250d4adf995f2e9e579cb8093f725563d44956955d1ade35c4ad095af29be224c4129359265e44c48ad4f4d925a25844ac86d1350223242ac8fd71e9a054ccd2989b12b26a044968f4d1fae669499289590b0a6852c4dc95b120e1f643449793313653ac9365325925a25840a9892b124e24cc7eb97c3264a3dac4a795c333394c964b0815333d6257c2c288c90ab254fc992844325b65fc4cce82652c3e399c8a7835506ae0f041df95c30132490483c99b310da21bc99d960d28be40a47a786f10dd21fc4ab49225095a43ea7b5c55911925f0c7eb892d12c2054ccf5895f1ed65dbc3fc8fd7125a25840a999eb12be6a0cbe188a30b0a24ac49389330ab254cc2b38e25337221b4437932120924084a2f9885244954ce27187f9297a25840a999eb12be54cca4b95731e321f5c790896102a667ac4af84432fe26674132961f1cce0f04ae18099248266cc78891b6aae752f4ab99826b10b25840a988c908864b6cbf8999d04ca587c8a783c101321ba4b069078b34b25643689331101620544af99a531f16a6e5d6895516c62d44d4d4f4d92b26a044aa86d12d2a3d34c7c5401a4064cbad11c8c90ab2688c7b5976eb1f32564464895b120e1f6434498f89e9b3d342c29a81280262144a780911e9a25544968961126625643689a81119215647eb88a3297241ccac48e67219e257c7b59051350215644ac88c91e9a3f5c368892d114641cc4b0893312aa62144a795891cce433c4af892b124e6a0c2c294b9205a23fc33f91d73116)) (q (ReplayFast.packedGroup 6 0x4e5cb618cb32bbe319463c943516c669a457098691c3a4a34a0f97e5275e3324668973524fe417467995e71e8a6a048d097c92de262ac47085850ad640b436d931d012224ac98c892712c21164bfb92d5349e0244d41856b263216144b0845935023c7cab890ab218644bc8069a092c223d449569117284659a46a25a4fa2a6566472a956d084210948aa81a3210a3dc4adb9a092f1a693c7a8577b9d2642f28c6d78d25c64ba48c696692561693e97192ad25d24b1c88b5669a626644caee539992a2256c995874327325b349da8fd512a2154cb3455df8da22544aef895b349e6a04bbd895d12c2054c7a98459333a4b6cbf8933106aa0d5ca81914f21aa68f437a9014aef75dec4b05a4fabbe256cd2793553502693c0ff95df12b6258422c83cd28de257c46d96eb101641cab75c341350207fc1e6895b03925bac214966f32194d564ae88c926aa2574464895512c21164d409a431016671ccbe826506aa0d5c1e0976f2fd2253ca5e9886b2fb2574464880b338e2554d21856b08b2666c13294952ede4e84cbe894f30ae5624bcd915333bd4d56a4a895f07ca6a044b0946908b20d2ccd4895d333e5954ce6997f02b6057471a94b52e42695c4549354afd35e6c95e5ab3a2a638d4bcd5a4fb50625544b09a812bbe256c7a99a4f12ba16144709ab312be5fa48bc894f12c20d2c4aa969535020c3422c9655259e673478f802f2ae26204d5d84ad21525cbabf4cbdb35062d8c4aa917f175a5314aef895b356625844af834b172e4a34d0797e51eca69846ad9319349e350c4ae917518f26a048d08cb508b233cc664999f2caa41bcc7e95bf16a23e9456799e734425604b789a912b3e4f2cbdf95e728464b4c96a985b255e6a247a892ad222e537cbd497e921562b7cbaa5ab3b5062554d27895d1a8645d463c917f175a2584aef895b196a11645ed8cf334d2690c860880b35662b848379a231ab26844d0e9a2b238254b46649a172fca4afcd4898fd279656fcaf392d12e0268247a892ad222e508cbdf9a9b2b3d6ace4b0834b12ba2324d408f5308b2238c405965529566734ab8914f23aa12b43759ab2b49f577c4ad99ad2bbe32d45ed9a8316c616144ad8acf1de22d447d299e7349e5f944aa917f23422eb495397bb2d866a4463c989522ea685c95f88e1263233cc4af8d5934d24c744958ae1294a3e9c5cb91e12b3e386cc3b941b26be579cbfb8f4525aa5d6c4af896108b26ababadda892562690c493880b2eb5577e4a895df12ba15644838689119222a486355df92a2258422c83412bbe054c93688a935065f0cbe991e9276622b4d408ec12a3e09e4a81956d22aa228c8ca84431f8e22743ec984f1fee41c2c27c67d2eee5054bb753b392c211641a08153129e02449df813b02724a02be9c96108b20d04aef815324da6a04d4189512fa612ac493892b1dd6565c45188ad113a5f0c37586ef0e42514cb66919128415f4e4b084590682577c0a9926d0fb255ec4a793bf027604e494055dfb502577cbe987c70e9a1d4471c895f12aa25448cb95ceafa7577cbe9895535061984a619a8112c20d0422c94b91d8238e44af88db115a22a49d9966d0b8a613ca1384ad308a55c4bb18fbd1e462544aff9454afa72554d4095df0fb25f4c4548e392cf55f4e4b0845911c2253c4a889551d8222a483997d312c23b04d41834108b2161447099f3129e0244a7b8e9d1e4217bc269950328c25e6c75895991cce3bcca1c4e3992c21164cc9813902763ef471c55dfabbe1d443a687c712aa25448cb88a93309577e4aa896106821f6422c9a813506577c25587fd0cc2249c49588e128da565c456911f21e2579487a981b202e1bac4af90711e52135c8658f25219e56648a9843f2d9a55c4a8d90fb006a435aaefc8a92bbe602c4aa99ad2cf5602e4a89a83234231e43ec957b175a258422c895522fe2b848e08bdb16c668acd0e9a4f2fca62548ba9a11342e4afcaef917d19666a4496288e13016356c454967b204e253ca528cf3172e2d44c3497c92de2567cc2a95e71e8a4b445678e1b25ca56ccbfb9a091ea24ab488b94231a8a4cac48396952e226aec3c2982cb017255422c928f3501577e45488ad350623843ec957b12aa25841a084593502577c2148265335a40dcaf7984527ca25449f8901726323d4c8aa980b261a39347f955df92a2577c4af90271ab632cc6648c7922ea2f6cd418ae1343a6844d0b92bf0fb255ec5d6896108b225548bf91c116c668acd2797e5352241745cb88a9113a22b44a794a519e646845a898692f925bc4acf8cd12e6a53ecaf397f71e8a4b54d048f51255a445ca118d45120e1a249ad92f70ab25c4442090670c023becb1155df9966332463c917517b66a0c5709a1d3422685c95f8bad12aa45fc8e08b633456693cbf29a9120ba2e5c45488ad11c224ac493894f294a33cc2b5895123424c6481695df2f1e2d446ac8d4530d2409cadf97c92de2567c668973529f6579c969961725622b3c70d92e325d26044ce49172abbf2554d41856b1966332463c917517b62b84d0e9a11342e4afc5d6896108b245fc8e08b633456693cbf29a9120ba2e5c45488ad11c224ac493894f294a33cc8d0931916a261a4be496f12b3e3344b9a94fb2bce5fdc7a292d52f1e35149589423255e3d4495691171f5e577c9748acf32c5) (q (ReplayFast.packedGroup 6 0x7fcaef896108b20f349b69a3907d25cfc4938961349e6a0ca5c9a81079a07fcd1c83e908b24db42c2962d12560914123894f2a7e55c40488eb11caa5664ab6968122aa3cc40738f75211e40a479e8fb4ae7f25540a9929f2b3255b4212819133625cfcaac831922ce4764a788031250248748ee94ed01e253e2b24c95d1172241c2ac880b2c924d4c8968e4512aa054ca9f926d2ada45540cc8ef72f731ff425598189c8b25742ac88b9335e202cd41858508b26a04bcd8f5d22a6253c0488e44af375e6cbdc9570b49f25444b08459349e0994a8f89552bbe6a04d4186db0b0a2384af7895d275e15ac98e892b10165b648169857076e0f0c0dd9311124e459c80b8f3b20921fbc3979022adb3577cd2795ef12ba6a0c4b0845904ca547c4aa931911c21b6c63c8c6517b62e5c9469a0f2fca5b648bf8bad19e669a42b5931d2182690c4058ae101224704a1a8b51344265e4ba795e720a6577cd2795ef1a8633ccd408c65318a2f6c4b0845904ca547cd418b63172e4a34d0797e534c231e4b6c939f2b7e55545709869286a25548d0917f175a44a465a8e1d2f7e4b4cd048f51255a445c9769a89159e3e72829d99f20a64224ab699df29fa6114ae48ebd2bf14ebeaef9a4f2bde350c4ae9a8318f231945ed896108b20994a8f8b63172e4a34d0797e535026314d30895522fe2eb48378cc919e6257c6ad999f225232d4c7e95bf16a268849d78fa52e9e679caf395812e0250d4c6c92d52f7e616ca119a89255e3ec491455efb506238436d896108b20994a8f895535020c341e699ad085240dcc189ab712be57bcc22815b02ba454cd34856b263a3f4c9888091202e0b04b3e92611c59693e4a8895b349e2574483896108b26a0c87e81532a3e09dc13c95032ada45540cc894f0ffa12ac36d858511c25a94b8f84d71d96549c9f39078a1fb693c4ad896108b26a0c4aa90fd12be10fc36d858511c244a482a8e1104f2540cab691551ce20244a938ef91e9939c64ae88b90b0a68f445498f2a253257448385591172453498c88e10b0a249c36d94cd2252172c2af95770b86134c7384ef98f6a5c7a894c95d299a50fca208f1d0d0e44a48e18ef9111a221c8589022a1fb25544ae855912b66a0c471856b0db6249c2c293192d2a22e4cb2892b101640b487e84d710de21b47ee919121a261ec3e384a92ec2170c2d098f2b49f2544d41895b12c21164d2781530886547c9368fc704ee09e4a81956d22aa06644a787fd09561b6c2c288e130325a92d27c96108b26a04d27895f21e662ac71a950304f24152c55da8112c2693c4af90f312b6577c6328cf3199225548bf8bdb172e6a0c5a88fa533ce2eb49cb96c30b0a6884b7898ab1ab6409c6598c79286a63645b1928d283e5f949d78cd12e6a579cbfb845924fe41747a292d134123d4495691172846351448388e10db63e840489a812bbe31946798cc912aa45fc5ed8b9735062d447d299e7175a4e5cb61858534425bc4c559a4f1ab6257c8138cb318f250d4c6c8b63251a507cbf293af19a25cd4af397f712c2116493f905d1e8a4b44d048f51255a445ca118d451172156498c88e10db60f34735896112be10fc6ad858518f22f6c5cb8b511f4a679c9cb96c3286a33246598b63251a507c93f97e5275e41744ad84590772082c8cd91532b323954ab68fbf08421094adb91552a2e5f04a2e953b19a2593cad995e72fee3d1496a985b25d24b8cbc69a212de139ae1e283e31cd652944ad8cc912c21164d409a83299a454cab890ab095a412c6ad917f172e32cc4ad8cf316c65fdcc2d9a0925d23d4497192ad222e508c6a2890728822b3cbe38ae10cc25a92735d599347a3954210842506e25b947354fa1929e19843fe84ab2d4a5c7c86494412a4e3e82879c20521e5693e49386db2bbe319463c895522fe2f6c5cb9a8316a23e94cf38bad272e5b0ca1a8cc919662d8c946941f24fe5f949d7905d2342258422c9a8119e669a498e892b15c25294c3497c91c3a5bc466898ab2e6a579c7a29a4f027604e41e18fbd2296356421f92772ec5452e8bf91a1172e2d8cd348ae130d25f24b7888e10b0a15ac81693191966256c63c8cc918ca5fdc96a914b34d22b848bf8b971966256c6648b6328464b1c6a29a4334022b3c97497c725c5452e9578f51255a445c8a591571f5e44bc97591732f2d693e5ed8b9712aa45fcd41895b16a23e94cf38bad272e5b0c65995df18ca31e4a1a8b6334d22b84c348e1d251a507cbf293af19923344b9a927f20ba33ccaf38f4535024684be496f131561b6c98e94a50ad64c64470896108b2693c0de820504ee66ec7059017159e3564be397f725c64b54ca592e92ef6598aca5d2b11016241cd2194fd329665a4a205a4f97b62e5c4aa917f3506256c5a88fa533ce2eb49cb96c31966577c6328c79286a2d8cd348ae130d23874946941f2fca4ebc6648cd12e6a49fc82e8cf32bce3d14d4091a12f925bc4c5586db263a0244495931911c21614493896108b2693c6ac90272c2e4cfcd4188e10b0a15ac816809112564c644ad892735020f346598c791992258422c8cf302b605748a99a571e3e55c485583e32186412c80696110312061c79a918ca67f5664d1e8e552ada1084212915503464cfcadb8f7109524632d27cbdb172e25548bf9a8312b62d447d299e7175a) (ReplayFast.packedGroup 6 0x2574d408f5334d2161445c894f205a249c95e802f2ae266d425693530b863c242e899f72c3553f64b093130696257c1aa835721aa0d044ae93312bbe1164d409a8312b6241ca7e895502a625442ac95c303fe161446d83c1076a63bc45c997720f24074d1e8ea931fe5b949a9915509ae45ac90090f70176566c3a892792dda55a478f95b0ab8753f44b0845926260d541ab90d512aa25441a5895f12b64cc41a0895d120e15640a995df11c616141df83c1076a249c45c99770db6570c83c9a3d2c1e4d4c495894f31fe5b94a7385cd22de1ff49ab9594a9fb25444ad896126260d2c4af8355068253f446d83c11c8953f6d41896126260d2c4af834112ba690c2b5895b06aa0d5c86a933108b2238c98c83c1225253f4d1e90c8a6272544989896108b257bc4aa8153333957bed419a81262657bc4af9a4f11c22584a34845929725954ccf9571356612b4ca8894eb49f693c98995ef12be6a0c98c896135021164b05999f124e501ad5bd15533e157be4b0931308b257bc0a9999cabdf4c4cd2795df12c257bcd5b895d10166a0c2b588db3042253c48b845935024c64c2c9475262e51a4c2b96f6b56f4c4cd27896108b2577caf79a81079a6adcc1881c903fe056c8a98fb72ba957be4b08459350264cc25695712bde2574b2a9858a62725444b09a4f262662849b6845912aa054c4af8fe335061614470895f07ca255422c95eb25e609dc13c82a31e864354a8196e1208a57929b6d36d12ba256c483931332ee1a1cd4188db0b0a2584c50895502a6693c3a184592a3e09dc13c95032ada65748aa81992f72464a9b6d8a112aa6a049899a4f2bbe25840a98459253e0f340ff8ec12b32547c13c82b905461094a81936d347255b41f4819133625564a6b921323b202d405790889ce35c5cc2a58a1b5064c4cd27895b12c21164c508e71349e38e49894e7192ba6164738895d1172241c2ac931911c216144b094cd28826594cbf9ac3296139c6738813b02723efa71cda811c7222a4b3d531392a24c4cd41895512c211640a9951f04ee09e4a81956d0332253c25591550886256c7e39a4f0fea161436d88e1334643fcb8f901328b23b44a4b531392a26a0cd2798a112b6258422c931312be3844d41931911c21b6c4ad89270b0a2584989895f087e356c8d09a4f31421fd463c917d1966577c632845917b66a046798b63079a43cc8138b9716a2501c94692a71f46566482a8fc72f965ef413c82b9057a0afcbf2927f352250d4a819ac52ada4554abc8fe91faa2eb4a8b895b0e866a04d41820b005e392c76c55179c3a3ef4c2a95172bce3d14a7992d112c2256c7e38b9711c216148d0917f18f245f46598bdb347a3fa45d697c92de25e3497295b32fee68247a892ad222e508c6a283693226546cb174e11a252415470899291ce13fa69df939d337a4e3ea2c90fe9c97134c725540791c21b6c49587f5350253340a991532ae212b4a4794070f161e24ba1958e9db33c7cab884ad2036159476c5313b49e1fd44ad87432bbe258422c9a8135065cc48fa9a6911c615ac4a780912626161449589270db64e3cc9993a9095a5d0cab895f91fd23d647de80e12a3e559c792956d200e0f0c05b80b5265957e6a49858534d2253c2b5891722aa57e4b3c84eb21b13c9648b94cd22a6563c79297e0a6276a0cd34894f012215ac4719731122e25742ac9a43120e4c4c40597851f86661478e84eb09a667ccafc94b70b2e3fcad27d5df12c21164d409a4f03fe59241868265333669447289a812bbe59244b08265349e666caa3895d3506254422c951f12aa202ccd0813b30ae38d4bb1894f33be611433096a31ded6686d419a812bbe693cb24895112c21164132951f12aa666caa3895d1016236c2c294b92f3659548a997632ada6684cef984522aa65dc9f896251dc212a4bc24e5192be66a4af5997f03d2667cb2a843f1ca238d401794b5297e476c7be8f1b2a260f247198319064e64baaa3c96108b20f34d5b9546ac9325444ad9a81349e07fc4b084592c9204ec09c8fbd2a3e2554a108961349e6a0c22c9649027604e47de951f12aa52e41db858512b66a040ff95df11b640b4cd795df35022f6cb248b5112c2116409d81391f7a547c4aa8bad349e52e41db81ff199238e47608eb122e23564bb190d52b3210f46598c65318a6a0c5b18fa533ce3c548bf99a72fca54245cb93972d86690482e8961084a4f242c288db205a256c49391a119e658b4495894f15c252940389869258e35bc84297d126860d940ca8e2920d54b1ebe496f12e2e3344b9a95e71e8a4b44a7195b32fee68247a892ad222e4b1cc0f92e8b35f257445c89070ab2202ccd7997723aa3d749a9886f10da253c896974122ce024471a97631e42094cc2295dd31e624accba99f11fde3f74b7c95f91d8e3afc3e09274a843257ccbf8e3903d210fc7df976534b22574a66817902e64d4c73388b90ab251048e19ac3284238c4a9e581fb03e4b8aa71d4e330215926d418585349e258422c96492bd63d0ca9f9a833502258422c9a4f2c92257ccc9997f12ba15640ff94bf28e6256c4839ac32bd63d0cb38895b120e5334a20973eace355b48aa9a830b0a238473895e52ce154fe4aa81532a7e55b48aa99a2ae7f16144709319296352c49345649b506256cd27896108b2236cb249a81349e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c5a8928d1f4a683ccf39a172fca5854aa198fd2b7e4b449558f51255a5574b8095e7279661947d59a212de1550e0f483292d16412ca8d91e4a9c72584aca95df3506238436d8cc9294a6a048c0895b124e16148d0917f19662f6c6798b63340615acb16892b12ba351457094e32a866844d0e9a2b172e2eb4d079a17272e5f94b61961531fa56fc5a898692f925bc47d598652796579c9898cd12f822b3ca85512fabbe6a0c47093190db656541948091350246042c2917f12b62f6c4b0895f1ab2680c2b5962d12ba2b84d0e99f923ca44bcaa18bad237e5b0c5cb9396a37f1614b168ae13456256c2b588e1124e24aca7186db34063514664917f196633cc5d69a0f2fca5854c7e95bf25a24aac7a892ad2aba5c04af393cb30ca3eacb788b972fa9550ed4188e126321b6c19480910b0a054c0cc844300ea5864b5095431eee46fccf896b9273a02d405b9a270472090c2e5932d337a185430f90bf117a1f6493399710b3a3faa8f2c03104a200f407191e520ca5ec2acada830b0a256c36d88e12b2a577cbd3927f1fae1fd44b0815301226a0c47093190db616144ad96192cfe1104831910b05720afc9ce99bd291e51049f09384acff1fd449586db124e257cb3d96212cfe4ea499884432b9e5e14ba18fc7329949fe7eb927eab2b253c330969728da3bac3fe84ab2e0656548d596a5288e43eca4b874d1dc21eec917527fb50669148d08bdb16c62d445cb927f254e5ef293fda832bbe1614d228b631e2a2f6cbd38b97283e49fcbf2896102a602445a8819933e2586466494a5263231e48d08cb312b633cca69905d1f623bec766895d1a8a409cadf98c518ca503485e93cb2bce55549558f51255a5574b808d5b2c5a2b8456798b6b18b6a0caef9a4516c63c545ed97a7172e507c93f97e518f2256c98c94a512c202440a9819933e258647d88b511df63b34c628d5b172e2d44a529a830b0a46845ed8b632c5a2b8456798b69d9b2e5c5a891a12ee243245678f1d316e3bac57058c592ba351481398c49df716145b191a112be58b45708acf316d3ec66648cb33506577c2c29a451e2a2f6c5cb941f24fe5f9463c94d320ba238498c86db12b62584d408cf323c2567c7cb8cd12bce3d14989895f1ab657e47d88c652df6503477d90bd204e3b327d8c95b2f663de486494dea627238436d89270b0a33ccd01856b12563cbca7195b2af4f3f5cbd358c5999232cc67994d3286a41747cb94ffab7e53fabd3da83175a45fcbd3895b318a45f46598bdb350645fc5d694c52bbe691478a9a0f2fca3d94d308c7929a66b144b086db11c24c4c4af95f91ab63ec463296fb1df6557c5cb91e12faa5bc27d8d31312be256cc62917d19662f6cd41917f175a5314aef9a451e2a683cbf28f6534c231e4a699ac51ab66a0467994352abe25746a195bf31b22e5cd1058df92b625746a19409120e5c0496a92ab1ea24ab4aae8d712862537c4128fd531bd636663c94351ab6257cc6c98552bce5c0496a92ab1ea24ab4aae98b31f625afaaafc95b0e8645f4aef9a8311c24c6436d858517b633cc813955f30aa579c7a292d125563d44956955d2e023514a048827105e59747ea9a2909a6135c87192690d3660b2aafcb971256249c6599a212abd6316d4189612bbe1b6c470931312be57e45d6917f2f4e33245ed9a8322fe2eb4a6295df348a3c54d0797e51eca69849898d5b12be238498c86db18f232cc4ad8cf329a6631482e8c6522ea5bec77d8b9720663514b4a932b1026209c78c965d159e42f4bf79456a06756fc6649a8311c24c6463c8585234245fc4ad902725a22e5c9558f51255a5574b8095e727963e5c85e91e10abe40cc94b58c5b5026314d3089612626257c21f8cc91ab62eb404895df3506238498c86db18f232cc4ad8cf329a650d482e8f972bce3d149f38cf33506577c664917f17b66a0481397b3172e6884b7853e792ba350c8949409120e5c04ac592d525563d44956955d1ae2537cbd488250c6a135c01880e3282a4f9c94c55f9a6620ceca04895caf4f69145ed96c3172e4e5a77dc95b0fb222f44b0843f35064c642c2895d2252241cb4a85590d124cac409958b33165054b668f191df6124cbd38f1ca5334bf49024f97999232cc4ad93cb1f2e4a6482553139fae2f6caef9a830b0a58b45709a11343a685cd159a0f2fca698436d88e1340635145d6809118f2256c8bf8cb3350233cc98987f52cfe45f43a199332e6212b4afc8b971eb24e5c07096c32d82534cc4a92c52b7e45fc5ed85852c5a2b84d0e93972d86256c8be86db11c2680c63c8cb312c24a3cd108c652de2567cbc698552f894c4e2c2962d15c26844d0e9a173456683cbf29a6111c215ac36d9a031a8a24ac5d68c7912b6249c8bf8cb319e63324a718b9731fa4e5cadf96c329a64f2caf38f2f2b663344acf97d52de1577e4b09a8108b2577c989834106aa0d5c1a5895d21aa257ca7e830d257a25540a989511ea60efc1e083b526d622e4d1e96e524024d4ccbb8e672fe14af6a7e89612626577cd4092bd12a20ed41e0834b12be6a0c46d856b061a0d541ab90d50682257422c858511725e6c86991531f6e3d04844956d1e7a58348aa816329a24a1cc229353346a65da95ed4fd12c24c4c1a5895f06aa0d5c1a093312bbe0efc1da89510db66a0c49588e30ad6) (ReplayFast.packedGroup 6 0x53fa8a2c95f2c424512c2fcb5130bd5d267d59748b42f6a0ca62895b129e530c49391a312c2685c4ae9a832bbe256ca62894f349a257c813833b1ab62f6c56f9a2b341e5f945d68d45343a3abcaca917f196633240f4843f2d164a34b618b97272d685ed41895b124e53144a794c3342e468e4a784ed0ff21d0c8d1892b0cc2161498c88e12d2e12acb81971d1c423f5478c86a1357e1e34780952eb42f2574d4195df12b653144a79a4d12be409c4b0833b1ab62f6c5b18adf3456683cbf29a11343a685c5d68d450cc26a04aca91810b0a46848bf8cb319e633240f4843f172e4e5cb6196152d1663f4adf92d125563d44956955d2e02579c9e598651f565bc4b8199a32f92546c1ca97ff2a1d5a2e2c28cdd19be5a2c3d987ad11c2546ca2a90a2b49b530c33089270b0a236c2b59493349a59b44958fcd228a428cafa926f1e8e5ddcd1291932742135cb5184e12462243ca2f54c5a98a538c4b092a51fae4322bf1c0912fc6612c26b87952cae60acca450c98332054c4ad89070e8624ac04889270b0a5864cf8933b219217442e694550d0e64ec488937aa54b3f5ca6288b90ab25a544ad890729c61d0c0488585254a1984a6187f909da52a4d4195df29c64a94a6296952b2a256cc9b858512c2257c21f81e9067619843a199a325fe3d0ca8d997321ca0d8c1b597d6a9534534c1394972952577497e8f4f1d3244d49029a3124654a965d69a8317b62b84d089a1d3456685cd0797e515c2577cd4194c529c65294d409595230246848bf8bdb16c64a94aef9a83298a64dc6ad88b92d2a256c48394e30e8645f4a529a812b2a46048d0917f19662f6c6798b632b722d448368b97159e5b0cc5b950b2c2a3eacbe0986530aa6b147fc95b325ca3d9c632868925ee4e8cb338e9b27314a9656792a52d86585473896f1323e2e5cbe44e719a866a0c4ad917d196633cc7d59865358a56fcc9b8d5b12b61d0c8be8cb319e61b6c98c88e13316637c6328e712bcd53167eb94c4a51b3d947cfccf32c2a3e7aa62d4c5033225840a98d4512ba256ca71917d01226a04aca9a83234232ccaef8bdb19e62d8cb0c99f116a206245cb8fa5254e4a34cf397cb33f25ef4bf296151fc2256ca719a831d222584a62815312ba4ed419d929f033256542208f390ad6236c048961903124d94d4085852cc94ed6d4188db298a538c4ad892b2b2a249c2c29621228a630a7f0c95f1ab6110419d90271fc2418c9da8c6534826b14adf92d125563d44956955d2e02579c9e595ad2b3a3b040f482791e2e238498c87430b0a19843fc84ed09565c0ccd190bf337a18849e994411ef54ed62c2895b117a1f649da946b22c13a4646d85850cc23a4474a91511f9a145cc375665acca535c0cc8091065201d47138f772d42653c86b85d32a3257cc8c158c3b50615ac816891703321d0c0488329318601d47bb9a272d72173c2e598a70c3e61bc34f8fd91fbe1e328a2c8db0b0a530cb3695cea98b3f5ca624f9fb1fa56fc96892ab21d24ab4aae97012bce4f2cd208f9f18c95316d418b6322fe2eb4a628d4512ba256ca71917d294a6a04aca91812bbe16148d08cb317b633cc8a29027172e4a34d0797e51eca2d447d292a733ce5ef4be496151fd65bc46ad8fab31a261946329ac5117a4ed4adf92d125563d44956955d2e02579cc2a97c12dea3b945708acf2a154516aef94e3172e6a0c4ad895f228a67e48bf8bdb2b2a2eb47d196c316c63c54ceb97e52c2a6084570917d294a6a048c091a1196633cc5a88acf140a3e9ca858fab2f826194c2a9ac525963ae2772c8e112b61f643a185852d2e5c0ccb98ee531c53fae5b1917f175a53149469a0f2fca3d94b0a8d4512b645f48d08cb319e62d4495397c92de23eacc329ac52b7e2b3c36d8eb9b0422b845d6895b0e8645f449391a122fe32cc6798b632a165f04c2a95e71e5e56cc9728f6718ca4c64b9888bd0fb23ae4d0d8fea9e2f257c73d83290122395cb508f172352553a7d1da83228a2e5c9cb5145a3422d8cce28b511f4950aeb8095b325aa337466f942b25561ecc8a290e8a9c73f5cd4191a122fe2f6c5b194e32d862d445cb8fa3254e4262a71d4e31ab62584897843f3506577c36d88e12bf24c64aca8329199202442c28cb312b62f6c679931302a6066403a90112c32418c93699f133d24e74a278b51172e412ccde8fa3251a507cbce944133f25f9478e9615302a63f46329a411cfe4f2caf38f452e92156499d91110d0e24aca1f85d10c6e5bf2989d4e31ab66a0caef93132faa4c4caef9a8311c21b6ca0488132d2a2eb4a718d5b12c244bc21f95952bf24c646648091294a6a048c08585234245fc659895b17b633cc5b195b92a862e5c5a8928d159e3e94d079a453442685cbf296f12c2a3eacc7e986527963fe4ad98cd12e2e5f04632950b265664c457057d59a86662c63295df35062eb498c8cc90b0a45fc659895b17b633cc5b18b97251a2b3cd0792b3348a5f94d0b961534824174adf97d52e0642f4d4b95aaafab2d8cc8f97d52de25deacc5c55912b6241c47085850fb21a24995998b27ae465c24984a90f8e62d476e9758aef732cc4ad97172b565dec84a5931895664c2989cbad29c6356c4b0912f087e5654d4195df0db62384afc931919920244d4091810b0a45fc659895b17b633cc4ae8d45204e)) (q (ReplayFast.packedGroup 6 0x16144b089550886054c67988e109565bd48859453102a566ca4b97670faa5bcc96892ab21d24ab4aae97012bce4f2c66e91b3054258d4bb490a2a6574caca5e90e2b07315644ad932b297a60e2d4fc961234625546649a4535062d8cd4f8baf1966256caef8bdb350233cc4a78ae10122066403a9a11343a68aca80927b2fca58544a88b5123421614493993730d2257c6ad90db2d966a4482e8fd7125658649df933b172e46cccc597e5129e01d404894a515c22584664815319e60cec7df95991c46387c1b8836d159e62dc83b923d2ce5662ecc597c9279647d2d22c951348a468c4b0895502a6110c7eb959312ba5b4415f827726ca4f04d418b6317b6577c65991a312aa2ebc4ae8d452b26256c8be91a116a23e94cf3927b1e2a540495397bb34be5854d058fd712c224ac502844302a65b44b358adf29ba608c47085850956514c15f87f9124e6a048ca91f3326a094c2e798a71d1a31947de83492b323f1c5cb84251c8e5c54b8b895512c2054c2c288e1326a173c2e887f9140a12ac8f9919528a624ac4ad89270e8645f465991550336668c9a79819210a68cca2a911929fe427c4b6963724753ef613c87f912b61d0c7de90011e3e53c497e94d90a0e427485c916726a6613484653c1b5026a0c5b18bdb2bbe32cc8d18955175e25746a2959312b645f48d08b511f4a679c93d8f152a024a9cbdd9a5f2c2a682c7eb89611256281422181532da259ac56f94dd30464604567895f2782409c19d8e5d20c65f04acc929f172e1094b8a99dd2e2e542c632968922754d964aa93650322391c86a513b917a5254a7a4e47aada391c89d4e8d92b61d0c3ec94eb1d19608ec119027358e567ab35da830956238415c82bf12aa110c493858502a60244b3581992f6e4acc9df8f432e8e391c86e95e50faa3ef481485230a32387c93280df215e5152959c95502a659ac2908f433345682e4b091a312aa110cac9895d02a6253c048966b1fae5b449df8279057209dc7239a0b2bb1409e4af8d5b204e53faac9c9512b266916d4191a123462f6c5b18b511f4a679c9539a54ab27564c8d18baf35062e5cd1095df12b62544493858516a2061c0c4898d17b66914959927b1de25404bf296151f3625844aa8443199235144ae8153196633cc47084ab28a63f5c49596d12b364434954895502a62ebcd418b632de25c54b35819900ea0ca47a199e92ba245ea954cfab25f24174adf92a911c21b6c4a885851a8a257467988bd0fb252f4a4a940d2df65d9c85e850727964274af3963ca5534aa46648d4512ba25846798cd128565cd472e95e71e665faa886c96123462554221815312ba6a0caef8f9b17b62d8c7789a452a025f94959927b2c2a564c4a8895b124e3f5cb68959b1256238436d8baf172e68845a892a70b0a33246a28cb3350233cc77595973522443482e98a92de256fc8318f7918ca1f64a06981b0dd65052ac9c95d2b2602644b091a312aa054c04b9a8335022f6caef895b19662ebc6648f9b159e2d8c7789a452a025f94959927b2c2a3f5c5cb95cb12a246840488adf08862d44d16950d24be109494f958b140a24ac4938d4519e655eca6e87d920ba3194adf8f792e2e3344a1597351cba579cc9695b3328a337466f90ed2eba4b8c3d696e334f1564ed4195df23463e6c567959315be2f6cd2292b324f63bc4a8097e52c2a25844aa8443199235144ae8153175e32cc4ad8cf30db623842558fd7124e24ac8dd936b2da24554b1a959b21ea46ccc7e895116a256fc8d094530ba253749e595e7325a56cc668910316c652f46328b9721cd440e88184d30a0e627cbb394550faa3f74bca87ab290243e477496daa2071b6c6a2895d19e664b4ad98cd12c7a12ac4708b6322064274a7b977718ca61d470a50e7ae2a5c5aa6ecb6325f23eac5cb9714ac7b257c6ad90272c79564e4b0895502a6564ca6e4f9b929e52948d18baf17b63e6c5679a8112c2468c8738c7917b66a0c5b18ae134566874a8097e5342249ec4a794a5199235145d78cb312b6577c679961512a22d448d098293522567c82e8cd11fae56fcb9a970d30e5439e4aa844302a6253cbdb8075033259ac048895d0652439cada96cb1f920d247238e411cd242dc8f856cb929e255422181531cae3ef487351f5abce3d146a198d998ca63628d1d1a312a153d6a7a895aac43257c48b962123ea64ccb3d86a7213a5e1425184eb2d964c7ac54ccc91a8a32cc4ad8cf335224174adf942b322262a2a15cd5912be35144ae8cf319a25cd4af3942b1e5d468eaef9a83234664dc4af895b298a253ca61981711721564b4a89072b2a258421f81e92e3a6a0cd408fd7326e257c0f48961087e22e42ac890729860cecb63839706d256647588f1f2bba438ca72571da29a525c4a786610b0a2384b8e99a3313e57e4a2a9ac32a355b1e45c86610b0a2384a8d96c730e2406a8d1da83298a256c4a794c3124e468c7eb9a83298a2b7cd0e91a117b62d8cd0b9a2b172e507ad0bd7e5342e2e5cc2f5a1792c2685c0a9844312ba56546648d4535062d8ca628adf343a3abc4a786612bbe16148d08cb312b62f6c6798f652c2a4a3419d81e91cba418c94f95992d162e5c5a8842531fa56fc98c88e12c5a1ff425597033346356cac699bd2a362b3c9ef9459316e5d22946da6912bd53fe6799ac530aa) (q (ReplayFast.packedGroup 6 0x9948c08ee7306e1fe4cd49695350264dc4af89611cf607a4a3482650cc210fc45c85850db6238425599a32dea63b4afc8f432a36204c0ad91532956694487294972fd200bc2138e6f268205cc97a51819fae460465a894f35062b84d0e99f917b625848d1826516c668aca9697e52bbe6794c9b895f172e4684d40931916a261a4bde96151cf651a4a5299ad1a8610fccd48d5b117215642c2917f19e61b6c47096f531da57e4567815302b6454ca5599cd316e2eb4bf48f1f005e109ca85817321c64bd482790a901ce6a8a8c0c94f35062b84d0e99f917b625848d1826516c668aca9697e52bbe6794c9b895f172e4684d40931916a261a4bde961528d24604a5299ad1a8610fc83798373352356c45c85590b0a5a548bf8cf3120e45343a18f932b222b3c03a806b316e2eb4bf18fab2a16657cb4995bf25a24aac87492ad2aba5c04af398552fba3d9c63288e12cce5ebcbc394ab2ec60a3cca0531997b625848d1826535062d8c5709a2b343a54b4bf295df33ca64dc4af8b97129e67e4cd68d43087e41bccd48d5b0b0a46848bf9a81061a31e4d3086db11c24c64c7695f9159e53340a9958122526734c8f8bad312a32d4be492f92de2567ca7f94df2f5218d48889948b06f3f5cd4198370cc2468caef99e5326e257c4b0826533526a041868ee728d26814c9b895f12c2099477381e9087e22e42c2926b06525af40679233050e52ac99896f4b40b2584c9b895f087e22e42c286db11c25bd4d0298ed27a2438a773c66112c264dc4af843f117215642c2969528da3bac36d88e10ffa12ac98c97032dea3b9c9d08f1d31da57e4a4b907b299a673492858379fae2f6cd418b6316a23e94cf391a115c261a44a794a512c2577ccf2993712be10fc8d199ad20de099466499a90b0a45fcd40830d19e660dcb618f6528d2554c36d88e131da57e40ad915329565fa4017828702e6481a7b2cb631f4a679c75791a11e2a61a4be597e51eca58545cb8d4312c264dc4af843f1ab6161463c98b90db62384c4a95bf31da2b3c89498b7252232d4d42923d31b13e4e4b08289051661b47c9802f25ba05ccca059e5b3ca25748d18951350669a4cd6895eb3cb6794a1591a312ba6a04186896104ca66b490a82b3206e4cc4b3d59e592a2351467991a320de50ac65a8cc935062d8c5709a2b343a2f6cd40895d172e6794a0f97e5061a2584132942d3222577c8bf894f335a257c2b588db0b0a40b45a898692f7a5854c7e95bf1ab20244a52892b2e9e0ca493e91e5175a5f44be48f9f2de2413c5679584ae9f1b6c2c288db19e631e4d48974f2bce5c0496a92ab21d24ab4aae98b31ade35c47d797d12846220470997bf2f8250d46329acf124e2114bf3542b92ba468cd41895128565fc4cd69144afe3468c4ae97f1335a257abf8c951124e6a0c2c2942b1256253c46d91a312ba66b4bf898c312c2099448b856b1fae02442149a8133e61a9cb98967b247e4cc4af190432dde6944758843d07aa0f4ca9b57f19fae50ac8d1895d12c210a4cd697f12c4150ae4a891a312c2257421495df350666b44af942b349a3f5cbf8542bb506577c4a8858523462574cd6895f0ad6236c8168b63124e45fc5ed9a8119e63f5c495942b12a216144ae99ad12be236c2b5894f01220ca4c51918116a23e948d099c51d5e3c5457098692f965f947b28961306e5b0cb0a84292fe22eb4a528d5920de33246a28acf1f4e3eac96195bf2b0a657cba795e72e024b5495590e9255a55746b78d71221e5f44ba883af0062038c01e8f31325e068c7b4558596a225448d0896108525fc45d68b972a1550ae5ed9a8316c62d444a88ae122fe468caef8fd7129e52945678d4519e633248378fa5234267147578f1530d25f2cbf28f6512c260dcb619615317256fc63c989512ba10a4bf88bad335a3e9cd4291e1285656145cb8e1aa4fb253c4b0826502a649f472b96dca347468cd228bdb35062d8c4a88b5123423e94ce292a734a96916aef895b12a2249cd229a831256692c47085850956514cd4f92ff0e8622e4b7a8815304e1f54b798b6316a23e948d099c523463c54a8092a7175e5eecd2f8cb326563194d20896112aa054cc9b895f08823f5c36d95f924ba497c5ed927b2c2a356c8be82bd2cd62b7ccca932b11c2257c220858512b61d0c1b6882f06e20da48f68f492fae3d0ca368eeb21461e149169454b32b350ca7f9717172e6652916c4d72459692ed418b6316a23e944a891a1338a468c78a9501353e577c4ad92a7175e5eecd2f8bdb15c2253ca528955348a241c2c288b9159e692c7d58199012249ecb0a99371ab61564493874322fa25840a98cb3350233cc36d88e12dea4be47eb892b358a5864cf8933b2c1a2e5cbb88ea90ba21734d0d8c652e2e6154af38f4531be56e44178ff9327656cc87791e6b53f256cd228907234632ccaef8bdb19e66a0c5b18cc9353e25445a891a1124e156445c8fa5338a3c54a80927b2fca58547eb892b140a60e4aef9a83348a2544c9b895f12c2468c4aa81531fae28144958bdb16a23e945b191a1338a49ec78a95012fca58544939a9f19922ebc6599a8119e656e419d9599172e0dc41b4836d11c25024d10932b18ca690482e8c651ab62584acb97d7351d565e775959726465ecac1ccd43307245346329a4120ba56fcc9b8d5b1172) (ReplayFast.packedGroup 6 0x24ac3e49a3b28823324733912332da3344a9a98baa88325644a8895b2c966554ba9894f09ae18d413994411e96649473094cd0bde65a478c9a0d0f5e1e9c7af84930cc667c487059f5af322564cfa951d326e65bcb7d939b30d5547e4968960a6c34e74a3689512bbe25549b0895b2a3e5e644ac964b125a6552a8fc92d12c14e76a3689512bbe257c9ce951f301e09cc3689799087e3f94c02895b12a222f4a4a88fb0e9e53d4a4d580592b610fc1398951117a5254c8387d9300a698ca668e6735953f9621f95df04e60274a8e939b04263f944ae96950ab224b4d3e986d2616521c9d38f213086253ac07c92d12c1547ea3695df12b25e644968960a73b2544a36895f12aa4e74496951ea937526cc0798152edd4d869b0951caa3f577c4b0995504e6054c4ae951f33fa1564c8c895b2a3a4b6c1099996a73b51b4aef89592f3224b44b053b792a222f49db546db50625442c295df013a2384a3686db273a4b84a4992df2d3e5334d419a69129e1614470856b205a524caef92e133e6027436d9651327e09ccc56815b02ba256498088bd1256527c17d895b320e65ecc8b9acb124e0d0431a98cb22462404ac794f72102137cd64569fad3e09cc0ad815d2c062564d678819235e1f243e8919734ed4b7ed418b6312a22d447d299e71e2a4684a3686db273a69a457098692f9645fc75792df175a41b482092b734c2442cd418b6312a22d447d299e71e2a4684a3695df0db64e74d348ae130d25f2c757917f25be2eb48369041256e69844a794a50b0a2384cf98c79327e09ccc56895918c645d4c3395df35062544d34894f315a256413992df0ad623842c292e1013a58fca4f892d30ae085c10c83bf3062587caf89a3d12ba44dcb3e8e67101646e43519785278d619e4ad8cb3217a592c3ec986706824fbcd628f8520aa46f46ac8b971cce5f24d6596830bd650d45ed97c12de26154c8e92e51f0e3d145cb8cb312b625648ba895118c6524c8bf91a116a260bcc7c8cc91a8a4b8cb808f9525aa2b3c95092b0a2175a7cd4188e12bbe027436d858504e669a44a7892d221610fc6ac843d086a67cc9709a0312ba5fcc4ad90bd1966601c6a292df175a45fc8d089332c422f6c66496c331fa6a449e592cd27ca2064af18e67172e5f24b788e1d235e1f44be791972f0938765ed8c792bbe02744ac8c651e6e50d470e8cd131264b8cbc695a32b4e4fd4adb53e5887e15ac2c288e133e622bc9f297f90f921f443518f1d2c0e573c25497610b46170abf9c2732c7e527c214892d2bc65fccd67820912b15a7e4968960a5bf6a0cd34894f0ad62384aef858525c2027436d92df2d3e5764cdb8199095a256ccf893fb337a170c32c86152ada46ec93380b70b3e22bc1e18feca73b25549ce8153125a25829ced5df12aa25444708585273a09cc22199333006577c9ce827312aa110cb2c895128da1ff44aa844311c2577c04e94ef313a24b4caa8fc52ba625741e08e670ab268f48229096b26724b4885539d925a2582a77d4ef0e1e253c25683232bb1600ea3695df12aa0274c01894f064601d49ce9932a8db6a0c47089510b0a577c4af946d327e618c139843f0db663b4a66815b02ba5c7c4ac97af24b66a0c470858512be577c04e82730db65c7c4ac97af087e67cc180892d206e52aca59895d1cce5a64a4f93092506253c25591a4a4b7256c92d895b0db62384cb788fb313d496e92d8e670fb26a9ac76c95f12a264fc21f858511c2577c13986db125a63b2b8fc273013a53a4b0197752506253c33087d12e3d618ec9f895130c62552c4fc95b0e9e577c04e86db350623842c2989f315a57dc4ac87d91d9e6ab2c4fc94f208a12ac3fe989f21fd618e4af84410b0a23840a995df04e61b6c49698eca8db257cd4188e112a21614aef809d28da618c7df99f3125a09cc21f86db221657e4a66815b02ba496c73394b312b6510478e938f1dd6253a9c7c2730646580c4ac87d9359552ceaef8273087e6a0c47086db2bf2496c7338585221605740ad94cd296625749c79a830b0a2384aef99f32d361f243de87d112b24e1cb03919727ad4e3e4a7866109561ff49c74fbfb0c6257c47089510b0a577c4aa8153088209cc36d892d31d9618e4968960a8db257cd4188e112a21614aef809d027604e41e083c3077651b47ed892d30c62554cf9843f1f7e5d94d2c9763299a05cc0ae93531cce0794a098e8b2e6e6384b3a8f7f12b2398c4ae8125117a156494591c32c025c84180828d285d51b649689609d1725541dd83c12bbe6a0c745894f1dd651b43308f1d202e668c9c48f4330a13a5e48a85f109da3a5ac31c96102a6618ad5bd4cd26953dbe4a88f6f356e5172c4fc94f0956627c3df93e8b0af0c04139845f2612085cc2b4e8b8606081c7f64f859f0a256a84bda83129e12ac84b8e8b292e54949f696ff1d763aca7f6c45f268a4c22cc7c95b196a5f04cc755df925a577abfdcfff2ff554963fe84ab2a4a53bc34e94971fda518c8d5553592aa15ac4a783292a6a51fc8aa9256abbf24ccaef4eb39d66181a79bc31507aa113c79b55dfabbe468c8c0896112aa110c13281530db623844a885851fae442a8c0d18112a14cee2c285cb2af24cecb2f51819fae4604d41866112c2577ccf2993712be468c1329a811dce51a4d0295df35066794c9b89612346)))) (q (q (ReplayFast.packedGroup 5 0x1a9c9a590192e154b9e4a794a523425a245678153175a2b845cb950b22ea5f7497397352c9a3a3c74995a912be356ca6481531c92253ca668f2b013a04ec71a8fdb2c823f2483592091e7a3ffcac791232aed5326a6488271a8a663c8be9693259a502acc7d50b2fba4b9cb9a895b196a663cc3b929d1e8a64b27acccc9064609cc7ac973319a2643cb018fc92e6a563c631975d308a649c78290591f0e40dc80c97f71e8a256c65992d50fb24a847c792b11e5d40ae4a788e12bbe02744b0902b07820f0c1918f592f6a4d14d1f8fc8a86351b4d4197ab32562f6c5b1895116a23e94cf38f1523422b3c95397cb2fca31e4b1a85852e06253ca528ae1328e6254b2e88e11dba12b4a0695df013a517480686631ede53348ba8eaf256e69842e593b7092651ac326864f0abe18ccb448f2b12ba350c8079a432862222444a888f2a0e25844af901902a62eb4d4d8b971c364784d4297dd24966a0caef809d2c6a25442c297ab28da3dbc2e593b7201e25840ae940d28ba403472486c911c25c7a925cc6325ce5cd4925896111c225442c2895f2f5e356c36488bd32a61fcc8bb8f870e324b34aaa9701202e1a84d0495dd1ea213ac956958f2aba61141dd91eca497492c4ad91251f1d5eae496896112b22544a369a832c6a597479585852bbe0274470970328ba3b744a79155095a5eac4ae8f3730ba2214191977504e63d64bda977f0412080c0738fc901ca572cbb181c5319a697416491fab0bb5eac4ae946d350625442c296352cba238476e84ad28ba4554b81894f125a25844ac95df12be0cec191977530ba5ed4a3857aba8da58d4d4189512f561614b8195df013a24b44b0894f11c2256499d815b02ba53a4bba58798be218cc79595df013a61e474b891522aa253cac783253019492e8aa894f06463d64130990f01c6492ca535635925a25844aa95df02a62544a3685cb0b0a0274470963533e25dc4caa895ca01f124c2c2940d117a154c7498e8f2bbe02744ae900f102223e44ad949d2d3a0c04b3097fb287151b6a3695df12a24e749b0951f2f32318cd418b6316a23e94cf38eaf1e2a256446d809d0da267d44ad964b125a6554d0792b922fe2eb4a758b97272e4104a8488bd292a42f465982730b0a15ac81694932342249cc7c997b12663514794975317b62b84b61986934825f24d6296f12e2e61549669a3b273a577ca36895126c2547cbcc89593506236c04e86d133ea256cb25892d0b0a65ec49394eb117a15ac816949328821f2c8cb8f46a88325644a8895b2c966554ba9894f0c6a09cc2b594411cce448ccb6959924ae563c0ad815d1d866a649bf96ccb477) (q (ReplayFast.packedGroup 4 0x17b430186011f823982905c64d0c9e157c31985cb0b0a3a5433090a32416257cc4488d311be6114488908b0bda180c300896d12b63f043c78e60ac33054cb0c91bb129e05940b08e9512be0cec1cb94249edf547c8079a6128da58d42af86332bbe17c47b78e97122a054c9cd9363081e10444a7925530f260fcd4c91529edf58d4a369a8312a21614bd595df013a3dba807da6112a251b42e597ab276e58d4aef895d201e690c4b0895f2f323f94c835a61b5062d8c4a88b511f4a679c78a91a128da5eac56792a72f963abcc958bdb2fca4adca35864d0c9e1614a0688bd2c6a597431996891e56577c04e8c7934c223847b7970328ba45d43648edd299a253c57091550cc6403425694a5328e3924c4a9431205659340a9815d175a2e5c70d92952a165f74d42892d1eb26a0caef895128da58d4bd585cb276e02742c28f6f281a517480694311e56157c45e8f4f2e061b248aa965d11c23b74256902b125a46844a794a516a22d8c567992b17b62b84ca38fa533ce3c5495397cb2fca31e4c4a9689172e054c5d69295350a386c33194cd1d5e4adcd30946b0c9a193c319855325ce6a0caef895128da58d4bd5809d0b0a3dbca06945d201a50c479588bd2e061b248aa965d11c23b742568e492056253c0ae94e92ee94b9e63192e7241e) (ReplayFast.packedGroup 3 0x4b8cc9396b71c6a624ab09c2730abe172c2c2895f072e584cd4788e107de0f74abc90a31dba4554bb653b7b506577c04e895128da58d4b2e97ab32561614a069a61201e547cb0c85cb276e124ca358f6f2416253c192972511b654448959155095a6adccf85725b4c2577cd41895128da58d4bd5946b0b964edc249900f013a5974c958585281a547cb0c8f6f2416253c19297250c663cac4af833b237653349b18175308a2544a369635201e5974d30951f12be0e5c4729a8eb08b3b74256927120ca563c7e480e701ca611470b8f3907ba5a0413995c6a3771934327855f0c6616148dd970722aa256cabc98892aea))) (q (ReplayFast.packedGroup 2 0x2f6c567864f0c9a4a9cbe597e5256e6984807951f2c322eb4bdd96c32c2a4edc66497990da20c7c1398c6329d639fc4969729172e5f24b789a492e725cccb0988db1d2a5444a309a43241e44accfa894f15c245543318d45207212b44ad8cb31f2e5294cf892cd24e24194be08f67299a4e6cac78fc919a2) (q (ReplayFast.packedGroup 1 0x25347eb893312ad3f5e7eb95df013a6a0c5b1895116a246842c28fa533ce3c54757946d1d1e3cacb4485cb0aa658d4319855f2cba5eacc95940d28d6) (ReplayFast.packedGroup 0 0x12a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000080001000000000000000008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000080001000000000000000008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000080001000000000000000008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 156, 175, 207, 219, 235, 251] 0x800080008008000000080001000000000000000008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
