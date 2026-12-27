import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1de1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xeddd4254)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd4da2246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1328b4)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12789e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13583a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c437869) (leaf 0x13b846))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f460881)) (.fork (leaf 0x1422644b889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10d613424)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcd593242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x420740c815)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x102dfe260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe6dc638a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x117e2826c)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a844))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb956b236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf15db256)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f63ac658ab)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd85a9248)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x153876))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10ae0e264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x120890)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xffdf825e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63d479873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe45c124e)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1622bc568ab)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x114e22442)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e88c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdedb624c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd159b244)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10915f) (leaf 0x105603262)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe9dcc252)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x10c16d) (leaf 0x11be3026e)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12b826)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f841) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd65a5348)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c63867)) (.fork (leaf 0x108175) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3945a8a5)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x113e2043e)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x87)) (.fork (leaf 0x1722644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf75e725a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x15623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xcf597242)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x103e00260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe7dc838e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1378be)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718c3)) (.fork (leaf 0x10616f) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbc5712e0)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12581a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722a453889) (leaf 0x154878))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcb58f240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe5dc4250)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1368bc)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x72064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x10e18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b924c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11161b268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x106e06262)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a824)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xb355f2bc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb6565234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x117195) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee5d53a8)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4246)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10960b264)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ea1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2444788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021c437831) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbf57723a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x10de14426)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xce595242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1035ff260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe75c738c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x118e2a26c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x10116f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba56d236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf25dd256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd95ab248)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xa213c2684b)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x133836)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xca58d240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1005f93f0)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x128820)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6604c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdf5b736c)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x105e04406)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeadce252)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x138840)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb8569236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf05d9256)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f63ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124898)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10a60d264)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe3dc024e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c578a7)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x114621440)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc31833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x4f01e)) (.fork (leaf 0x1722844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf85e925a)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdd5b3364)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc568ab) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122894)) (leaf 0x1161bd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x131832)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1298a2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc758e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x10216d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x10c16f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xbd5732e4)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x110197) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xdb5af24a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121812)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1025fd260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe65c5388)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11762726c)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x11218d) (leaf 0x145683504))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x123896)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10760740c)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1101f7)) (.fork (leaf 0x16a25449815) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xecdd2254)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xb4561234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb5d64234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee5d5254)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x2022043f87d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd55a3246)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x108e0a264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1358ba)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021c437851) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d88a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22c454889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe75c7250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c668cb)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11862926c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb9d6c236)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf1ddc256)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd8daa248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x10ae0e41a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ce31c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc9d8c240)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf83ee)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c1380)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5d8ab)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11562326a)) (leaf 0x1f637c6d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc2d7e23c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdf5b724c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd1d9c244)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a626c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea5cd252)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11c63126e)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2022043c861) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x124818)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x109e0c416)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023c4748d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11462126a)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf7de825a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3946686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10914b) (leaf 0x122814)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x103e003fe)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x13625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x129822)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x108a0f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbcd722e2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x110a1f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12589a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcbd9031e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x101dfc260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe65c5250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x116e2626c)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe05b9370)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11161b434)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43a86d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123816)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x107607262)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12a8a4)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x11a804)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11e635270)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6d66234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xeedd63aa)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2022043f861) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c638a7)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfe5f525e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x114a27)) (.fork (leaf 0x15e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b44682d) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2026a)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021c436869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x7)) (.fork (leaf 0x1422644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12d8aa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xced96242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f821) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe7dc8250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13783e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10416f) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd9dac248)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1338b6)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcad8e240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e634c59873)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1288a0)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba354668c5)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdfdb824c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd259d338)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeb5cf252)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1388c0)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202384688a1)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d638c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd7da8248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x105163) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x120810)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f73ec)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4788b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc037e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x114e2226a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da394628a5)) (.fork (leaf 0x1e61d439833) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e80c)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x5a034)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12689c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd0d9a244)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x1318b2)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe95cb252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x10a16d) (leaf 0x11b62f26e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x107145) (leaf 0xbdd742e6)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdbdb024a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10d613266)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121892)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe6dc6250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11762744c)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c678af)) (.fork (leaf 0x11518d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12781e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x132834)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xed5d3254)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7a7c7cf3916393e3679c8b1a9e4f3c9c58a4f8b9e4e2c4a7c4cf2716213e1e7938b0e9f0b3c9c5864f2b9e562bda7c1cf2b15e93e067958af29eff3cac5784f7d9e562bba7bdcf2915293de67948a929eef3ca45484f759e522a3a7b9cf3514e53cbe7978a629ee33cbc5304f319e622952792cf3114a53cee5228f3b1e4a28da7b7cf3b14653db649486d09ed724942814f69924a12da7b3c92509693d9649181249ec7249c0464f61924601ea7afc92700ad3d7635889389eb71b3442a4f59925a021c1b580f29eaf179c4dd85e49eab0b3477b4f538b0a17927a8c5610ac625227a7c9390d52219c41b4f4d80a6013433e854c9c13382477b4f4b9e0213ec3b584f69e9303dc4964f4798421b3c6114f4598063c146024f438c8a191c324864b1dfa3d063ad875d12913cfe49881f30b1e18e2790c07500e13c6e45b885e9e3b146404589309e572bac7818aec9e4f2c245858f238b22164c498813912753c7e57c897315f53cb65928155164d3ce658b8f0b16313cce55f80dd15813cf679e8ad1157e2b047998f3d1e6e3ca45688f39150a2a545538f3d15a62abc55c4f33953225bc54d4f3995822afc53d896714f93cf679e8f391e522a5c79b8a891e6629e47978a691e5a3c7c7918f271e563c7478d8dc51b8627e278dcf1b140d3c7678e8a149e573cac50f4f279e4e28b2791cf2314793c7e78f8a4c9e5b3cb452d4f399e523cdc79a8f2f1e622aac5568a9915362a545428a8714f629f453a8a6314aa3ce47928f21146a28dc5188a251cea288a79cca45147e29040758f389e7b2abc55e4f3b9e76288477f8a229e773c845124f398a8a24b2794ca8b1e122a3279bcf351e6629da79acf351e6e3ca47928f21148e29245208a35146e28c45128e7314453cde7988a569e6b3cbc5324f339e663cc47968a589e673cbc5334f31949e3c1c5284f2f94ba3c0452f4f2d9e3e3ca45254f1f9e463c7c51d4f239e4e3c8c5154f279e563c9c50e4f2b9e563cb46e18dc113ed3cb678d8a049e573c745094f299e3e3c9451c4f1f9e463c7c5144f239e4e3c8c50d4f279e4e3ca46e08dbf13e93ca678d8a029e4f3c745084f259e3e3c845134f1f9e463c7c50c4f239e463c946df8dbd13e53c9678d8a009e473c745074f219e3e285c7908f231b7636e44f74f239e3627f2790cf1d14153c7e78f8f211b7a36ec4f84f219e3627fa78fca0d1e3b249c5044f1b924627ea78cc0091366002a78bc0091362002a78ac009135e002a789c009135a002a788c009134a002a787c0091316002a786c00512b2001a785c00512ae001a784c00512aa001a783c00512a6001a782c00112a2000a781c001129e000a780c001129a000a77fc0011296000a77ec929124a251277dc9271246250a77cc9251252250277bc923124e24fa77ac00b12420022779c91f00153bc648e800a9ddf240c0054eed9202002a775c8cb00153ba6464800a9dcf203c0054ee5901a002a771c80b00153b8637380069dbf1b940034edd8dc6001a76dc6e1000d3b6636f80069daf1b740034ed58db6001a769c6d9000d3b4634b80029d9f1a540014ecd8d26000a765c69100053b26346800a9d8f1a2c0054ec58d12002a761c5a5000d3b062d180069d7f16840034ebd8b3e001a75dc59d000d3ae62cd80069d6f16640034eb58b2e001a759c595000d3ac62b680029d5f15ac0014ead8ad2000a755c531000d3aa629780069d4f14b40034ea58a56001a751c529000d3a8629380069d3f14940034e9d8a46001a74dc521000d3a6628f80069d2f13d40014e9589e6000a749c4f100053a4627780029d1f13b40014e8d89d6000a745c4e9000d3a2627380069d0f13940034e8589c6001a741c4e1000d3a0626f80069cff13740034e7d89b6001a73dc4d9000d39e626b80069cef12a40014e75894e000a739c4a5000539c600384a3000939be00384a1000939b6003849f000939ae003849d000939a6003849b0009399e00384990009399600184970001398e00184950001398600184930001397e001849100013976001848f0001396e001848d00013966004848b0015395e00484890015395600484870015394e00484850015394600484830015393e23f80089c9b11ec0044e4b88c60022724c4610011391e21480089c8b109c0044e43884a0022720c423001138fe21080089c7b107c0044e3b86f2002271cc377001138de1ba80089c6b091c0024e33848a0012718c243000938be12080049c5b08fc0024e2b847a0012714c23b0009389e11c80049c4b08dc0024e23841a0002710c20b0001387e10480009c3b081c0004e1b8406002270cc2010011385e0a380049c2b05140024e1382860012708c1410009383e09f80049c1b04f40024e0b82760012704c11f0001381e08e80009c0b046c0004e03813e0012700c09d000937fe04d80049bfb02640024dfb812e00126fcc095000937de03780009beb01b40004df380d200126f8c067000937be03280049bdb018c0024deb80c200126f4c05f0009379e01580009bcb00a40004de3804e00026f0c0250001377e0028023000d37760028021000d376e002801f000d3766002801d000d375e002801b000d37560028019000d374e00080170005374600080150005373e00080130005373600080110005372e000800f00053726000800d0005) (ReplayFast.packedGroup 6 0x18040ca8efd1e1a3bea88acbe921de2f9a889cbb917762eac5d68b9f13122e5a888cc750e8a31da887c7bd1291443631b8930a2170a0449a51099256033c4b480cca20f2304200893aa20b08cc1d85103926a0a144ae8280a18b3f3c8628efca20313ec27e893712560d1406750ff8f621eb44a44fc59f8a24f287ec50121f724ac06b895d01a543e6202814b07ad43de37c90f589621c62879c5af0b663be2878c919097143be33d893303d607cc4988683125943b649981d3208143ae49981d303863cee0d581a91ded3cce28b854c9e53163c2ee4f37875624ea79ac40b211d3cf677f84aa9ef316f42db8ef89ef724d4376889f0e413cae497862b1392189a793c9310b0e191c31d4ffd9ffa24c279cc76b0ece3be278fc319062a251a873d0e71e3e3ce47938f83160e3cac7bd8f791e7a3cd479b8f2915ce2b545748a99155e3ccc54c8ad514d602f44954f3394e62a1c7998a9b15322b5c56a8a7b14fa036c2a0892c9e672a545418a9315522ae47998acc9ef33de45518aaf156d3dee5578f7b15722b3c79e8ae89e3f3cb459850e796862d048738f1f1665439e7c18b031f163e4c798cf2d165d3e0e7c18f311e5e2b3c8738f7b15753cc65728f2f15922afc5608ae315ae25c456a4f2fa1ce2abc55b50e99eee2a7a873cf771ef22a927bbcf7721ce43a47978f3121ca3cea874d0d514e1439e8688a80a1cb28fc26a8a40a1c72fd47878bf6a1c330bc7868c30a1bf30f43858c3ea1bb43744968d0306da340286ecd01100e340a86dd0db127235bc4558d6ca1b724d46b683e91add436649c8d8b210e36227b9cda71e2e36a286bcdaf1e3236c27bdcf7915523dec8688f3715093de67bc90d721aa3dca86bd0d115054356535892f14da3f7c4954f2d964a3cb449985c1164d3d1e6118f47127608d461050d39262163c33a863ea1a329ec78e8a7ca19f31bc6418c8518ea31dc634899b18c1433649b82bd042a0bea865cefd1e123bea864c22904ba083a863c5850bc53b4e49c8ed71da620c2862c6a70e41430e84a88cf087d430632486471f9d42fe3a88948a17b1cbc39c84c9216a3bf43a48948a1771ce43998ed709923bf285ac747216942e6457889b112d42de314892ea16b1d3477e50b391aa225a858c8a1112d42be49c8ee11db220d2856c6ed2157227c44b50a9856e1d1449a50a79aa60edc6aa50a58bc23ad47458efca14724e441b89db107142864968e9f1d52153a84fc78f126d4276310892e9d6b177475a85e0a1370ae41598efaa13319f42c485dca12f331c66490310f8624da7aac2c91ea942568438938a12710ec49e5091925a14e433c854c9c530c1c714830ca11f08cc1d3508d82a60f840b6508b9032206c77c508982aa16c44994ebb9d663aec2ef508791d624ba842c3d907ba251a841c1370361420637e87031df141fe05580ad1ded41f61c483871ded41ee1ed83df128d41e649b879513b61e5a74dc92d0aa23a6c2a650778f2224da83ac833127141ce6a9886b1aa941c67df830920df1efc3e28efca0db270c3f0506b8f7e1ef43e28efd20d317ec4a45067926607b4832c1491fad418e2e4816f12f605a2830c3b112ee0eaa82fc7f71002252282ec02f1255416e3788ef8a0b3364422e8d92a0af163c49d50558bca26dc2f150538f721edc77e5051903e207477c504f8de61c627eec5891fb941365ae8b72a097142c31e50499372155a823c0fb125941163cc8936a0871b3445f8feca083070c499503f90b2277c42e503d9fe61c6a81dce991d42154a81ccd7b1e2635f281bce991d42156281ac985038540ce37587e0a063331c18e8cc8a05f3bf43538798a05b0afc21d502b8b5a225a78ec0891e3a24b2814cc99195d409e6878f111a21407e6ca901ea01f403c49a502586fa10d2811c99f0879408632089309fff3ffc6cf501f9ffe367280ec86510c6252280dc6f50e31406633e86790d0a3fdc498501790b624ea80ac553136e1552809c931035a24bc808c6470c81403e39487250e3540363578938a01715e477e50098c1e15ba7fdc8f71ff5401e2f685e4a00b27b444b50038e7226ec39b5001926a1c644f187169fff366478a8d9a9ffb19f44798ffb8b1e18da7fcc58d12753fde49981a11fd13fd62ee89d10bbd3fce39f874112913fc6367893a9fdf3aa477e4fed8e62278c3974feb838a24ca7e0cfc1126d3fa60e089329fcf0eb44c983ae9fcb3c542324fe3839624ca7f0c24f04923bda7efc0790a0224da7dec2591f793f761ff84010bb93f6e2c585dc9fb33c0c2b985af0add3f5e0e5898703893f5618d83171df53f4e332866712913f4639989df0e6d3f3e3a1873d1df93f36499846d035205940e04fcb8e0a22dc3974fc9926a12cc3a1871c9f8f0df47e2c45308693efe3d78fbe9f871fa43f189489f833b6c3ca8fbf8f663bf27dec2531ded3eee27f8fa3126d3ee62f389cd0bc13ede22984550c793ed61be893b071624e44748fac9f6703f407f8efa9f6323b446e843c9f5f115c21a4fad8d56219c41a4fab886a3ea616882cf1ded3b6e49b87911db61e527d3c4450c453e96495835300ea033a7d1c92b06a601e40674fa1858e0b1477b4f9f854e0ab477d4f9d9b6e371a7a2cf45181d3e6e7a28c0c9f333d146054f979e8a30227cacf45180d3ce679c8b229f273ce45904f919e72)) (q (ReplayFast.packedGroup 6 0x1f27c5cf8b158a434486d8adc9f1b3e2c7c68f73158d40e681c90d8a437486c86c52499aa23582923cd4f1ac149166a88d5ea487353c6af52419a5634fa91fcd2b1a7948f66768f24a477331466d52399986336a91bccc519b148d66618cd8a46732646585231993632ba917cc71190d48b66398c86a45731cc64452299efe31727a2cbd31e89489e5ea8f44a44b2ea45de5223974e2ef2910cba9177d3e0e5bd8b909f032df45c950e7a1ce2daa7bbd0e716d13e2e7c58f7715413e2e54e8ab49f3b36847ce4f939b42369290fd21f16a53cc690f8b50a1cf487c8738b549f1f3e3c59d521fa43e3cc47c98f8b1f023e0c582521f9f1e2cfa90ecf8f16793e766d18f9c9fff365c7ff50d99b0e4362898cd85226140e66b59038a43735a481c4f6f9ace3dba90ccd651edd437690b8d209e4b33fc7924f7199fa3dc2813ccfb204e43746845027a04e345a90bd215242e33d486e8d04a42f409c689521599be484e6659211996a483e650920d991e482e63c911598c63d1e86f8c4e9eff307c7bf4f87983a3e1a7c4cc1b1f11438660b8f90a1bf3e5486f90e1182a3d1c61250e1a1c230ca86fd0df18813d165f28f449f372f8c7cd4f9997c23e62871cbdd1f2d3e569048f9521c62f6c88a8beaa1c7438c5fc5209978a481e5d792059732480e5c1920196e243965ad8f7d968e3e167968b349f1b2b6c8684f2da1b63cb47c68f8515fa2b647be4f2d9e5a2ca286dcac31ee72a745584f7594623dd286bca2f1ee93e767ce90d71ee636b286bd0d71b693e767ce90db1ee636aa86dd0d71b6540e681c8d7921b635ca81cd0391b013dbe7b78d7721b635c27b7d0391afd3c9679290dd1a193c968138d1a9ee33dc486e8d0a9ee3409c68c50d5a1aa437468350d5a04e34527bfcf7f21aa3d1c61650d5a1c230ea7bfd0df18913e1e7c38f7f1e8e30aa7bfd0e118713e1e86f8c469f133e247c38f4718513e1e8708c369f13437c6224f919f223e247a38c269f13438461a4f91a1be310a7a2cf451f2244545f94f91a1c630027cdcf9b1f2244545f84f91a1c62ffa7cccf991f2244545f74f91a1c62ff27cbcf971f2244545f64f91a1c62fea7c7cf8f1f223e045808f889f1f3cb459650d1a1a23e3c7c38f7f15fd43467968b2a9eeb3dd486890d51ee23c947b790e4a3ff15fc49751fd807e24aa8fdccf319e247ec678835519e547ee3f58936a17f201c1b6892ca17b1914324864b0c8e42f43618efd09921ccc85a90bea3f324d4495803d01a2033c13d8961213541a63d887ad20d23efa835c7c320d53eae49e84511f5547de49e84571f55443e6638cc9212e443a8facf050df61b2434c51f39266054c8765121868a44828f8c353126e0d743af8794a18f17ac86351059276114488250c99e0a43228f7cf01010a01c28f6cf0100ea0b0403851eb8096013c45e85dca3d33c0c0ac81350241404e0d090129e3708b449d822f1e353cfe0f38f3ea3cf43bc0fa51e5927a0b4c7d74fc79f8e24f28f1c5f903262b5c56a855f222e04344954df9861a264c1874e019c0237e41854e039bf6380c18551e18622259418551df926641044be81c6a3bb24bc31589bd0c51476e49e843f130e10e281dd03b1259476621e893ca3af10d449e51d5887e24f28e9c3a71275474631f8930a39f18ec49851cd8c4e24ba8e5c625125d4726315892ea38f18f449851c58c7224c28e1cf0f0d1d47061798936a37f3c1434c4f139e2623328dec835127146ee42b893aa373217c49d51b79e2a24128dac855127546ce42e893a9e2f3c5c23e51b181a624aa8d7cf090a6546b63cb8936a3571e4c49b4f639e3a3d8a8d4cf05041d469e78e89290a3546963ca8936a3471c8449a51a18e3e24d28cfcf030241467617a8936a3370bdc49b519985f624da8cbcf1106f5465617c8936a3273c2c2d351919e0201c28c7c0cd1255463606b892aa317033c495518981a224aa8c3c0d51255461613e8934a3073bfc016518184f624d28bfc3a9127545f61d8893aa2f70ebc49d5179875a24ea8bbcf0700d545d6781856ea2e706cc4985171836a24c28b7cf0f040945b61428934a2d70a0c49a516984fe24d28b3c8371271459641c8938a2c720ec49c51618e3224d28afc71d1269457646c893ca2b7188c4975159906224e28abc0f512594556079892ca2a710dc49e5151838e24ca8a7c1c912653f5e7eb8932a29b154c496514b9e0213da8a4c5571259451e2a6892ca28b155449651438a9e24b28a0c661126544fe2a8892c9e333c6424050e99e06184c0d0856f0b1224c2797c9391152421c83a4f819f023cbc56f8ae115ae2b54557892b020a24b455f8ac5156643a4897ca990a762a6a797cf2f157e44bc4958aaf156643a454c80a91535414e6639053199144f612e82631ded44ee5ab85f316b144e640186eb0e6d44de07c892ca26b3bfc37784d109553d4e2f58f529f733ee475a85ef1df944ce3dd87c1129143968728a429e5f3cbc56450d9a1b2363a898d0d91b1944be7978acaa1ab435453750d1a1a229fa896c935007637cc13f512b926e1ab43f88790a25324bc27f9124a24f1c6c49a5125925e19243135123880e0fdc4a35121926e0d1c1a589350d5a1e6288fcc75055e31da88ecf0909fe1f14299511b975619345d65119998e1ed46644e2b926a09f4715827ea22f) (ReplayFast.packedGroup 6 0x4f062658efca66f1d0c99b53bf92763cdc4c8917aa77b34d46a353bb9f263e729c3cf290b1e4e1a9dccb570c022d629dbcb8117113afe49885830bca3afc81053b59262160c8e88ebf0bc94ece8238e291f654ec60f68fea9d473a8c810538ba1e64e2a9d7c99322f14eb65d58653175941be663906f19913a8e74f8e9923493aae7558ea323494eae2859142a75324c42c190211d7e177a9d3d0451d4a41da9d2c22d23a54e8e35091bea743098412d8ef6a73f06740cf8ef6a73b078c7f5539b8e66277439a539989921cca9cbc93303a605247f5539596ae17e45ac539398224034609539199e24a7c679538f9756195c5d6538d83ae07444a3538b8ae245d28aec9ed22b94e262c788b91e524e1e73e85e4a70b42fc1b38fd1099224b29a8d23b252e48f4674923f1ee24d429b4c64526d14dce9b9893aa34326d48d05383a17e0d9c399938189a624b29bfd0a123494df62bd886922b14be6498864725f13dee49a86ad1ef54dee27d8ef8a6f3114447c893a9de73b1c7798948a6ef3f7c8c5537595ae2b5408681111df54dce1169060a6e33af485b536f83de102478c536da11642b29b5ceff1e754da63258948a6cf32fc66a536580e646429b1ce6b1cce39fc852536198223d74609535f82be3fa29aece811cf2450a7fbc1e71fed4d6e7e78efd26b31b0439c53578c92472a9aac6a922bd4d4e45c8f28a6a3490c6949349269f34e49a6cd4b1ab54d2e36688b70e714d2690d92191ffe44c47c9901f1f39419e8338932a68f39fc7449142a0cf074c8335345834224c498f89c126114d0e36386a3103246fa9a0c6491df94cfe0f78946a67b098412d8f3aa67716a42d58ef8a6732e245cf5337a662277499ac4cb117a1cd2999d12713ae457a998c4cb117a1cca997c4fb2295410e2699042a65b24d47e78efd0d523dea995c4ff0f354ca6324850f238d4c9e4968805125a145c2699146a64b41d475e9162a64724cc7f4897b22a14c862578f3ca63f24c42c1864723a14c767618eb923a14c6e49a889f26331ab498bd1611d0a468a817c9371f823efc27f902ea62b24e444f881125fd4c260d0930912614c4e49b86ad11d241da988c51322954c3e1fa83d6a61b16fc876530b926607440f08fd6a613160c80953079262163c28b88f72219455649680b703ce4552982c93709fe4a52981d15b1d4642da980c7530e9e252297fc93925764b2a960d2c1126144ae49b88e922553d767ae821b126d4bf649a83e1007a46128b8d17312ea45c297dc57b10f6456297cc58723a14af60d092bca5ef3c740419146a5eb38ac954816ca5e73c740709146a5e3441c1fe872ea5df1aac8ac52ed822a044c4a352eb917e3ca2974c5b90b6a3be2973c14f1ded4b9678e8087228d4b8e34f86bb237d4b861b380a7067d4b7e74d913f1d124aea81fd03f12754b7639787331daa429296dc50b0c9e471296ccea91d56470a96bd1a9219208bc39752d589623cf2969c823127a0e14410893aa5a324dc27d88e925294b3e74e8ea722994a5649b86ad25294046498858720214b3677e8fcf0d861ce2965c93922c6459435492c98af63bf276ed1651dba41d2963c7e50fda40727b5c57b23954ae649b92b91ed54b1640988151df14b0e35191bea18b431449a52c18a16192495fd021139e471a8fac6a123e94ade40992b6a57b02bc95152bb90ce21a477e52b980f224aa95bc6a523e94ad610a91a8a56708b48d44e059c0e38148eb52b1927a115c8eb81a7034a3bda957c189031a3f52956c38307023bda955c16912f205aa954c189031a3bea953c0b706ce0cfa952c7130e2a41d2951c1e503a605240e65061a0c224ea843d08712714a86019816323054a7e1ac87f1126d4a7613282671ded4a6e36391bea5334a643f58355126d4a663f78934a52f335466b9031197632746535295926e1f9c83b5293925646344b19188a52324ec22c813723a54a3e495810d251b01dc8d8528b9a623522944cd311a8943566918cf721a94a1e6668ce0a50b328c65e5283994632da940cc7b192149fe86f8c64a403314463250e198a231aa871d0e321c148265d88bc69f2b2ec45e64f91a1ca2e6a7cbcb85173548565c28ba09efb3df45b95217966e2d3a796cf2d1691484e59b8b48a1bb437490992171a49437686e8d32a427484c86a921519f1484e908921319c548469079211199d483e906920f19714836905920d1949482e88a920b192544567a3911518f93d1e86f8f4718cd437e86f8f971f223e5460c50dfa1be314a7cbd2071f2e48245ef5207a40a481c5e45205a40648145d95203a1ca480c5ce50e5a1ca48045c350e59efa43945ba4f7d9f0a3df45af4f859e5a3e145a54f219e02373c7d08f209e5b3e347968b38a4fb372c6e48eff009a3f84016527b9e0202ac03a819f00e149e685f836ea1970ae43a587550566432a88bc5f90326445a804c5b5102a3c0c2c58575201149de3438504a4eb202425f5273918e1ada938c8ff0dad49be48d88fca4db246c36a526b92361472934c9190cd5499e0ff81fca4cb07fc097526383fe0172930c37306e1497e1b98092a4bb0dcc02d525b86e609aa92cc41b043d495e20d812aa4ab106c02c525388be0e3a928c45f0121493e23c8416a49b11e40fb524b88f2066a86cc47707d93dce23b8198a1b711dc09350d188ee))) (q (q (ReplayFast.packedGroup 6 0x47fe49c91ff22b153d67f891e0a01b0c344c7830a9ebb3d748068934a9e724dc8cc8963233953b6a7689389fbf3f7c49554f187c253a2a77d44d1e0e3beaa76d1bd138e458aa75cf07064a3beaa74c03d02d5539e09a91d2a9cb1b2c8df4f49808e3d22a71c93506a64bf2a70c6f12585537e94c87e72381537637891bea9b743bc8e854d9a3fe24e2a6bc0a90a7624b2a6acc6118fe32048888c4d2401534e49a803d07ca4612a67d1a3262e533aa68c9350d5a227c8d1931b299f3b7c77e53118a6a4c42a39d473034624c289bc92d01fa020489b4dffa31637fc8c454cd926611cc05793f0a7c719cc9f14faf927a06847d754cb857602bc1b1942ca9932d5c5ac8193032a3beaa63c16b1c1a05b2a62c92d227e26fc8a254c39e46163c79b54c189a644faa5fc1010206251aa5ec2bd045a4ad2a5dce351df54fae04291eca8d705440b54f8d9f163e34a1a8abe9efb133c96a4f2d92721a8c7975349926a46044cb916aa90b3c2c77e539192724e446a69249290a4d2286bd469168a24ac86b8aaf1e5a4134a2b8f7ca3f74e448fd946b190a325c63f93eaa6a34e448fd946b26a152e69c89348a47b47ec91e50d5a8d647ec86a50dda8d251ac8fd939326c243746a45027a3f6409a90ed4692439438e9b090e2a1bf51a49b0939321be31aa7c4d3611f114816a349393240a2f327c3d3611f0d48a69b092289e6351a47984f8fa8d23e3a90fd469243d48369c9936128d2483465b4f47a8d24d849c98f46a4ff4e4ca34936124fd482ea3493612726482a7c8d46927263e42901d4692726480a907d39326c251a49075115a72651a49b09115192152de9c994691e59481ea349393240d52d69c99469240a2f1aa59d46927263df27c2d46927263e127c6d46927263e327c5d46927263e2a872d469272643945d04f839eee3e0a7c0cf771f01486e9c8921aa0734e4481c4f6fa7223dba90cd39124314906a359240a47f51ac91f4f71a3f63dc2792d1fb19de3c92a58d46b1a4d52bea358d28a95b24ac07f8037231952ae09b919ea95308b418354a782b2057477b54a58d4241daa51c16502ce3bdaa50d11316fe2e22a4fc899113a2522a4ec6590cae3bf2a4dc93b1dfa4aec3619016a93324b41b591371e92020c0268ef6a92f51f48cb8946a92b074c0a9816a9fe308d47f85187a30e256c8d853a38d924e8aa49d1ab13ae4692a48cc75219631daa47c4d3117e1cba7efcfdf125d523612882571ded522e499814d21d94f5e49b8c9f20624f5aa44c93302be521e0f2914ea90b356c6ae90731a86351aa41cd53289a3552a40c93303ce02948a8547fa5320d1c3f0547d85520aac4a3547b898212b479e5479a23e31a46258c54a8ef47144ea910ca8eb1ba43778ef8a8e7183449754718c92142c8e7546f90d60ef449d546d8a764a4a873c6a520e93ddea348f7721ce4f145a250e79e62439aa35cd1d25a6347aa34caf9127247fc57d5391917a35d29c9d0d712554d869b09393126947ee49591fb272224d2a33c5350a22452aa32c933014a07b49cb5463814a0544a11546182a6517e1fe83d6a8bb200ca07545b8a6e133496a5459925602b40e980312315515e89d8b32a8ab24ec11983fd23a5514e2c185f90bc951460a8941c9d2724dc27f87c5213d3a5674a8e93228d513e16e82db23154176022905d23053cd679a893aa89b21ec43c8efca8970d341ab8946a8930d7c19f5447925a14d42889148a0cf24cc0529066a66b1d0c99a54458e6a3ad47e74e019c02380c8c654439e3a145c18554419df23de4a1e543fa17e1ffc18852fba5f624e2a1ec537099a3cf2a1dc227062e4782a1cc69b286f1afc8df543595ae041456a53f5a7ea46caa19c04b100624b2a18c939126a1aa48d18ee122b150be49784f9224943a677c85751ef224bc77c908b21d150b61a2833ea85724e42bd86a320e950a67468e751df1509e49694258a6a14dc77c4fd99df241442c68fd8a6534ca44985423809a5072a10d1a927fe08c4a0fc8bd0e5d507601891829cfb39f47439142a8374a641a287e0a83339d47399146a82f453473d9146a82b24e449a8efd25961aa477091a2a82724f447a915ca8233b7c76c91aaa81f22f42698f7925b9503682e80432305502e1ff83d6a81306140c0917a9ed724bc3238f6aa80f24bc323857b216d50163668860a80722ac49c50af927213242678efd1df215d48575401917a134c39753ff845646a29fec89f12714fee49c8217042a41d444f8934a7f300d48c153f7810a49ea9b2c07f26c94fd676b91b4a7e715742ad8948a6ff4f749bf53f19266074c0a98feaa6ab24d47e793551df94fbe8e9917b044e385477d53ed8bd6160c7ab53eb992a4d466568cbf26a14fa649a8fcf1dfa1aa48d151a1a342468a9f3d1070e654d7e49981e526bd3a9e74e8ea722854f962f58efca7c717b42f053e184ae09449cf53df8d3a46fa9eecea11d32450a9edcbab0ca22eb29ecc92f0c9213fc8e651dd925e199432291dca7af329c9eaccbb19a1473649791cb138a4732825c9311f9e430482553d38a2244327c5caaf1f153bae7758948a7a3157c8c453cf80ee4aa29e6c03f23153dd627c91caa1af435c01f8f74a79731546344defa362462c7018def1df54f266a9887b1aa94f1e8d88def23154f165ab819116b14f0e66383291991) (ReplayFast.packedGroup 6 0x3f3c86284b32665586e75287850f06533a9afd4f928de3beaab2c4cb2ac95226499948912d64d7a9dac9311d7e27049da55718e0255c29c7d38f125d586663a875518ed585e5db8b7f1f2d58566968d34a9df51bca775327a64e19f449656138e02134439756118f0e1e1483a560f87c6500c49a51bb927646d44f491baa0db1f9c375906cac1b509477c86f70fc1582e8779146ac131f9cafc5607899617bc2f056059fbe472ab01d2990fce4bf2a77d4f929dd5806705917cabff029449655fd8a26451aafdc4cd2b6557e63fe9032abef535c98655f58aee191c2f59192a25b0d6c89655f38b1245d2af8c90d127957be0a8927ca43f2f64ad28bd6a483490490f95ed1699487e90f8b64abdb2d5c5ac8983168957ae6468c8b05861db449b55e9927215f435695e7a2b227a483a52ef927223a4324864725764bbc77e55d38cea19f4ae98932abcb157c2b28efcabc7133c77c4e2f8a2e505a71ace351c5e4652af0c2232351577e37b9320a2831f4c8a055dd82ae508aaedc92b06a600f48844f21aa0e3c82aecc939237a27648b255d78c2224baaeac18f0316251aae9c0b712593cde6e78dcb12764ab422981371e6d57465b0913b2b99573e65f8d4b19aa55fca8155cd9666485c5b08b63278a2d1490955cb9a8221446a155c9926602bc0e99034ab8f43bc0f393810bc140d649990351fd53fde7fb8932ab8b23e422891b4ab873de42ee55c189a656caadfd0ef03ca471aadeccd119a644646599282ab7722e49f285ad0bd156e645c8ff4ab6f24ec2c788b9236956d61618769126d56ce33e8f28ab6331fc88f94d4ab5f24cc820896d229d488647091b6a44b48949108bab175a2e8c5cb8989172956b6236907d23ad3e2682f8732a95f0684a404eefa0ea3bbc8b3512f925a2afc8978f8aa28b3a2473f9144a5b7210c498901d2576211c96d523da47a52ba792cf25295d48fe792923e9f333e647c44f319e622d92920d21f16cd52bea579240ab5752bc69d4f7fa04e33346734f879f0e4d847bf8c5eab533e1c62d54b19f0e3162813d02729613dc66758f70aadf02e4ab755a7a06224dc83785ff0bf6443aad2c1dd1255509ea7b893301623fac0f69426a7df4fbc49d556d9cd255b2abad08b2ae94ffe6e893feaa9f398caa75345a8e64d12ab4ce632ad13d6e7ad893aa8b716aca2d5471a8e224c26f0c0ed1bc2038c94954238146508a9d1c6e927454ebe49d8181030a4ebca0453fd842a24d410b93fd23454e0e1b19382a70b0d8c9c253438de64d0a986c5bb26194af623792bca3eb1d9c8fa52a184b24a82ad1c811127143de87b89349f5b3eb449c4f219b923c82ad0d087088d55867329560aa470e04a91559f84a60dfca5e53118ee24c42acec74b21361d54a42551189625442a89cd531aaa429ca89551baa3624caa49d493126d51460569450ab37182427c8509229556660cf80b9059a47ba999d33312694ade3b392b6a12b550c84a88d12125565e7ae8923043956567ae89250d653d867ef8f60a42f487490b5593a1de19dc7eb528da51a24aaa92c6092a49564687781e728ef51dc498558f8e121c1c77c5265a4ca0fc28abc92d208e25b48ab50e9a1d224baac6ce41128d562e7408efcab1341f48d455878d5a23a43cd558586fa24eaac1c6ad126956063f0906d1fd602c4495557f99d23dc2abec4d30bb955b6ab68938aaf70574abcc051230555de1f38f16aaeb3be47bc85890c0e55aa9ffd2ad27fd504ea09893caae743bc0f688bd1ef255c626892dca8271d8c46e860b282555be05d8ef6aadb4aec2bd91bcaad715d48ba55699cbe1d84365954ea81f503ca005567927a11bc849515da2ba24f2a07c6c7281d55962f785e2aac743bc9c4515baac23be2a9bc92f2a6e456aa9cd5391271549627d9524aac3398472e86071fb1557e05980b51ded535ea6b892aaabb48f491f50a9989a3152aa6d54d2152251aaadcf85296641349e28b44aab33344aabd4b119ca409aaaac8711aa945c68b88930a7cb17bc9f255538f161e3483a55519bba376c9ba892aa15331d48548c76aa9f422c35291beaa9b31dc63a82b52a97444449a50d598ea266c63b5287a50e4352aa4c76d057e24da82dc6f720b5476649e915313424762aa3c8032a8b134c39953598ffa4d62aa1c471122e24caaa0c92d1006451aa9fc17312be05c2a9ed1c71396473a7adc8b71eb554ee0a681511ded461e8c3892aaa7315f44509074aa6f275484e5535998e4f0c718ce311df554ce4988b95223654c65cf8bb49f1b24ac5578f8caa5f48649a7d4af269d54b6401892caa5724e446d9162aa5324bc32391cc9ff73fec49855278ede1dc477c55258ee214548a55523858a085412493feaa4324ac05280e72525547e0b38dc904b200cc9d6551d80664612889cbbb22262e545cf551ba29e25ac7f45519a57646ca80ad0151259545e1c98395060d54561bf92b2a75b3bdc83f9182a7b74f6c9d68efcaa270ee44a355118b5644d2841c93108b2420aa87c0b32a1154365d5949d1759542e0e9816ca2d324d4885898d22d154260419190aa0f02840518ef6a25b0d3c4a34e2b9c5644b477d550599aa356c6748d4b1ee2540ea578d38aa0308cc8f054ff931a466a9dfc137277d53f649d83ff23a553ee49d83ff22f553e61dd886b127553de29f853d1df1)) (q (ReplayFast.packedGroup 6 0x3be2a1cd43926f63b6a755c9392dc615f47dc916509fe218cb018eab234a42743329132ae2724d41a39184ae23243449e4ee79d8e3b9ab46cbab2d1a2eb2b87c9cb0bc15c3649688050a2e45329efc6bf27bd5c2e165834725c15c262c491749f733d4c77e84c71f715c1e356909eae0b43bca8d5703925e23a42be9536ae0355d449756ffa7223ceab74c9cf2dd15bae5a296eaadfb1bfc40187e0adf74d8c9984f5b9eb624eab0ec5b70b125872b7cc93d08a24accb7bcf3b23ad5bd698d9314ade75b7c2ef56ab8d9a5aaab75d4b72dd54a6e352881925355bc6352929aaddf3c8ca6c919eaddb331c1928cc8add74134a2b968aadd339ac73796dcadcf4e9c7e754eb998e33249e194eb20dd5b967348e6d2db94886910949eadc724e43559682a37f1a9436491beadc31a9483b4ed79dae5b2ab6fc5f90c023bf2b6ec93b257646e481f86c30b0e3bf2b6bd0812dad5b6e5d58bb49eb723dc7ad56d99cf63a1c2f056d789a6201474d940ea2bb182c479915cadab133ca6256bbad763bf2b64d6c912655b4e49981cf03be453ab68d27f25015ae649d96b91df15b3e2699098ad9b3f3c9a756cb8e6a26e439c56c9839e07848a756c78e963bf2775d10b21923cea9cec933039e4e72773cee71dd5442e49a803523060a4488556c5a062327278dcff11276405c4e78f1aaab7192432393690e923bf29c8cfa9219148c626890e8ab1b44c480f4e39a30a442c71c958ca0b323a449c4f8d8ffe1f82b32d6651f1957aeaf590592461492682c9248ac2b4164ad5961527215a2eb4596652ab5409eaf5968b2cca409a86ed059272147eeaf5905923f5435eb32968b21ad4d4682c9350a9734164a5c521fabd65a2cb32921f21b94a06af59280a1bf5a2cb32921f21bd4816b32968b240948ceaf59232a05357ac814520dabd65994b45921f241949feb32968b24fd482eb32968b243e482a7c8d6652d163e42901d6652d16480a907d5eb2d16599490f920ea22b5994af5968b222952deb3294b6a40f5994b459206a96b5994b4594b4a9675994b4594b29f0b59947c24f8bacca3e2a826d68b20994396b45966521c93e0eb458f829eef5a2c7bb8b7b17253ffe82c8ffea03f416480f56c3abd63252b60d68b16f15afeb458b76ad7b57ac64b56bb8d864b344dc8734a09341248a656b9a0a216348da56b79f9e4e6ab5ac4cf0e5d5ace7958938ad6324ec47b88110d9a46e2b57c93b0b0a21a4b2553418c8e4d02b56c03524f95aae47b95b6ad532014a0051ff926a0d1c97e4f47ad1657acb328f4725025a3c88a4eb1a6be3c24a264ead9d5a3ac483a51bda9b246f44f591fead4f58e40b656a59faa510aa74c89f126a58e445094e8ad47134cb50ce9b25b95a7e26988bd0bc15a762609320ad373e547cc56999e461772b4bc99523015a56450964e9c2324b440194c09e330da478c4e159c2a38440b956938d5a5942b48c1310246467ab47d0d518c1416682c968f1276364447c8d92a0b34164498568f9b22116c6c94f81ad162de47c05113974a444a9b8cec326e15a3632681b912614de622893792b6d5a2e5b6947316dd52864988b971746528294fd29f126958fe6a38cd12c7d5a26a818d4aad0f1bec3808ef8ad0b3f0c82254378b7a3de479c9436aa3b0d4ca8e502b914640aab41c93910ce458a973c15725cd5a062d6964eacff4804b3ed20921c549ee04282c124f559ee77b907f1f5247bab3cd283250d59de45f86c30e02134439a56758d861cd2b39cbab036e2eb2a98c1b916fe2eb45c49530ace324cc0f380b7264559be0f3815303a6029423681ccacdb59944968ac1286a3e12b35c6ff2cc159a677c9527237d599e7c696659532535c54d55d797162e7cb0b5473a8e6575c499566389a6201439d502d88ae40b2b30c8030e75597ea588c6ca9bb1dbca6e565d8de61be477c565b9dee59660428306acaf24e444f9162acab0b7c1885653926e427c4f391aaaca324dc3f39044a8b71bdca2d564f93ca225ab26c8b91022225aa73c93b255a08cca7351e9a55a47a2b25d01713c246ca983c9310cfa4c1aa35c03128d5521619287bf2909592649580ff2c49426e63a909b18ed591e64190cf18ea31dcb0c8c550e965434b22cf99176a2f2ab21cc752b3b567463b56419ba643aa908c2bf242158feaab8d34ac7b0c1c4ce8308a4233f54a1d830d01023bea9c9d4d902d54d8614c8293221551a687095b0a04f487c813946926c24e4c9088ce69f33487c7cc50e3a43e438a7cdd21f1f35489e90f92269e8b487c7a24f47a43e3d1a93fd21f24fd445690f9114ac7708cc8015083a10606744985485a90a3beab1cd40307d224d29f3c3fd27cd58de11091a8ac6b0d4c49b56339fe21ce29e7c4d500a250cc39952499a8224ecad58d4b2722492469a94b91a5e41cc6ad5199a332466c10c93ceac63110422195d4ac5f24ec11991051c16474ab16c80325b958ae01b81952a1554ae7ae952b125d3c5e2218f16ac5324cc2369488ac4f24c433e858f0a1651dab12c92b006e4a4a6fec3111bfa0c1ab11c34305760cfa9a7cfd109964b32918cc5518de433c9158c97246232ac91a8cbf2aba3354921957f269e52e2b10c03d2929587e7328e6109a6570ab0ec81b2ad54ede5dc911322364eda7fcc45708a23fe449854db9fd640d4a6d5333926a) (q (ReplayFast.packedGroup 6 0x41345c5571fa09a3e5ab8ec3672b8224b2b3fd67f25015c6e62b8c68a90b1f14a4257198dfa42042c595c2ad335a648b957179f2e59f286dccbb1c8331fcb618ca69c7b38f47218170a66b1ab4b2b53e796ae2d64a648f092dbd487e6598ba3276e2f3c7cd94b1173e2ed49168c6d1796320c7cc96bd18aa48ccb50cc6923f55416a8294b8a263479c933841ca03f34d49ddccbb2ab14a1e5e58f98a8a741345c58b9ea9770c446fe94baab671354ad9892c9e2b08a41835207a40e24d2a9ac2292351481e8b6895f22d5527e44e893b293e407447791b2ab7b2ccc66895bd27865bb494094c92402481c871534da486540c9a694b89f2b20b482251ff902242b2ae8cff1060d432e9698ea3a15a24e28f5c91323d5580e6a98eb11aa94f8e3aa9330a3d724ac1df83cb220624d4a4483ff07fa0f341e388c512661bfc8f593e32c0600f40e9950b298e3a8c49680a52b5e52bc9f881a9035624c487790cb079624ac9f194e3193a3134b32921d24823e04b60948907fe2d145a695d12d7e2e3c9128bc31e8a48a41e391eb079a0ff449a83bf220624cc8ff9603007a074ca638ea3125a2dfc5c49113179e3e6ca57892f2a6624c488d8b95155e2b04a1a96eb1f2e3e547cc95a918c231b4915902918aa433cb5e8cab18d24824871920119025b0c6538cc12476542c6f992fd069e0d6c1fd80a5273a544c9f890ef2a6a335466e957f1e4a38e478a8b330fee20043fe8cb319763344aab95ab248a0ff46308c4d07fe5bac7cb920921c6480449a8b45078e23144868895120e360ca29949125024a0c9438d371a9a356c81c8fff2776407c8988f6f1aae5a8490f50cb912a514c86593e709aa4eb4a1cc2cf2a295a865ac85fd0c062522751c6ff079a0f1c46284d32a8e4164865889520323ad29f1c88d110252241ff83c7125647ac1e693e31266029475190ef27e13a8e49980a51fee24c449785ad118a4fb475196a128724f9499a53598e964d6299acefd09961782a1cc93911d215f476e56a1925e4f6447489389d4724cc052947321d94f8ea4491eb07fe0ff437f892b077e0f2c881893507f60fcc1e283cd078e231449695470ea60ad43a786ff0b5a24b4401892f09a64f8c499890d120e242c4a48f1511c64e34751892d09a6200c49980ad29ae5be41678f3b2d413a8e80c903520824b74498947327b15a86a8d90ef2d4147ae486893cad8b32a465d95bd2d8a3342a44c91329115bfe0ec816c9dd71634ab553a3903a4e8ab59c6ad113e5aca885c93911d24c529c8d3911ded49f6019927cae2b0b2c1a380af067d577e26195dea5af239c4718948ac370d1c44f88e92256448427d965d2c355c4649c86ad113e23a483a56d79e065b5aafed27f1e8e4a0488f8c4aadaf24b4b6b84d3100a57f2a44c92b07960f1c499948928ca24b4b019059030e4e5a82cc0af29ae5bf2a44d48920b224baa44c3cb12565224b01893303a65c4449d83bf079a231496b858f2e2a51cc0d0892f221624b40528fd721de3bac37a96ff1dfe507401884d51bc247aca8585df1d46223c2db94392dbd5bfea4492d712665c44b8a81a1125e442c495892d07960f14b7f83cd014a074c7eb8eeb0dea43bc0d494731276163cb018f3b1f5246a47f8933509fe19248108e9f2b0e24e299ad33526295bd6b7a89389d47192475156ff8352518cb7f4eeb9c9e02940d481d3078a0efc1e583cd118a24d48818eeb29e200f4720841129b2531c20a90db1ec9442e96b893b118a2254ae04eeb83523bac8858fa8ae2b0f2c49596031266074c1e683c7208256bc05794d72dfa24b296bc3cb1256580c49981d32e220f341e389310342572481a966f29ae5bf449656b38af620f28d2d20125014f7e35094e49fb319f49604eab85960d1c9535489ae2224ac1e38893112a2234a448eab125e3f644de93df234a24acb888893112a2234a44890712163aac49983cd078e546c4978fd9137a0f149ef8405034224c40d4893b079623144019467217a5accad292d6a34b519449653df92660f341e3951b034224bc49d88c527be24b405293f0a7bf24c433e93de9fb35c4449983cd12560f1c755951b125e068449881a91216241ca44889312760f141e588c51fb210148d28803217a47340e984fb25ad4696a32892c9fb324ccb8883cd12560f1c755951b034224c4a4493d9111a220444a88c51fb219f449680a527e13f6649d8f53270e5b8c77e52d79fae02b483f8fa91e0a4b5c2678fd89d573aac82c892ea7bf24c49a992c1099a519c7dc93df1fb13aae4998eab03da24b4202880303ca24c449d90ef1216241ca44888d1102225444988c5125e558485e91cd09f64692755d0ef291222344408895127623147a98eab12624e1c9ec96e31df93aae877890b120e22344408895121a24ccb88893b12560f141e583c7118a079c4968faf057e3aac4975489921a0f141e394732912421c8ec5489879a24ac1e394732a3643bc4468881112a224c499893b125e522449886070c125c540f691a4ae2b0f1ca39892b079a24ccb8a94891262225449d88c52b815c5649680a521d94696496880312725b8c2be92b722ca3be4a12886928f6133c74d8efca91324bc4858907079a24ac1e394732a3643bc4468881112a2434499971112760f141e588c52912079c4968faf057e3aaa9bdc6070c12) (ReplayFast.packedGroup 6 0x163c5a2888b1b061bd43f38cdd196623146b187e11e96566c85f8f1d155e435c7cb920921c6315c86796bd24663dcc85f829b05321caca3193792ec93dce630840f18d2105463f8f732d8632b465f923b252e55fc79292492aae5b14940927f16ae2d649ca91570b9e59d2bc1d7352efd5e064d18310aceb3f3cb3a57659f520c1a8abc92d1c865b7c2ef84d50996455c77e80ff2ec95dfeb9688e912715c4e78695e4ae5b05cca6c9074a4a7061c7bc8f05257b24cca8d8fd7015a3ceabbac90d2ee944bea9d9040aef724ec43386c323714b2696490a2aeeb244cbba5263a4c61072bbac93d2eea24c449a88c512660684bbd912f059611bc7d792d31256572495e80af2e2a05349918e4f0dfe103c44b84192c72494cb969712aee705340a897732a7544be66e977b189a2ccc7c792411f025b045bf8b8d244a2f0c7a29229127a5dd449889330342360c5cb8d41127624bc65988c51ac624e4696881120e6593cb1c892b03a6550c4f29481125a44bcae696bf29422e245e78b9f1f3652c440192df18c231b491596472d7a48ccb9b8149168a523c90986c32ede2f2c7cc8c5518d247ec9a896192a195cde49981d3290224b440189e5126a00f449c8811229e43b487781e529ae51fcb9b577d9ce239ac737949aaef724f4bba8931126616fcbbd846f2b9224aabbdc5bf111624f4aa19775126224cc0d08935127624e4495803d03a6546c87695af21de0794a6b892d2dfa4a64b9b576f972e2ed4b0b976f2a195dd64899774adff062cb7f5701ab56352ab8ac36304965c52bb5d3690ff642f2bbac90d126624f4bba846f2ed624d449d88c51272204449580af03a61bfc44b91bf2c725c4c12b82511e7643ac99191df2a7643bc7808f2909a25c02a34cc750e9e31da9a8c93526a247ecb618c7518ee51a43a582b321c64f9cbbcd71f24115dde63f8c75126a2ccca348c7f21c631dc904874b05665dda816c1a120595dde9f39202aeeb3374bb58d83127a31345998f8f24823e04b608b7f171a48945e18f45245224cc497911b126a350449d8cb3118a358c49c8d2d102241ccb2796392eea51cc0d08987172a2e8c5dc8bcf1f3652c4485892b155e599496f95cd18c25afc6368b89245654cc5cf921f1796591c63a8c772c323e64b5e874f0e960acc62a923326a25b0ca3490e324123e5c2c793e7293e4134337966d2582134ca4d85f50bd15dd6bb588c5127624e4408964f2c7241cc6968cdd1b0624f46268b331f1e49047c096c116fe2e349128bc31e8a48a4499892f223624d46a08cb31ac6550cbba892d15823e2cae696bf1712444c5e78f9b296224ac55781d3286a4b7cb4594af18c248545ca953318da591c7cb8bcb24565af49048f992466438c62a935128d25b0abbac933118a57044959731829200f40e997312a353bae3038eeaad8f31d463b96192d8d5dc67bc95538d92523abb9cfa92a695dae49e89332ed6261c0d481ab126a5dccaa9948d2e1624aaaa9c93b127241cc6968c4d178624bc88d8b331f1e4904b608b7f171a24f449981a1172a2e8c5dc8bcf1f3652c44c38d831f0248947a292291a8232cc6b18cdd12562abcb3294352b9a5afc5c4953317963e6462a9553219e31bc56096bd24565a2c9198f972ee24d42bb9c92f2aa624b2bb8d2092d86438ca34576fa7724132a34cc4d28d224d2af5cf0521d5554e49d89392e824adc7bc576b8b7e24f4aa1976b2eda24aabb5c93d2a8616fc6c189332ed65afc49581d321da546cad794d7125e24b459990ef126624ac0e98935007a31345e18f8f24825b045bf8b8d1712444c5e78f9b2962337443f8891111616fc7c092251e8a48a46a0893b1966358c49c8d2d11d241cc40196fd28fe5cdc0f2817d2a6654fc5e594d91f3241d4aa987812bd55356499907f21d94356b6190d529a95db649980af21d95daeb3395ccaed331a4b9f561f8b12587ab95c3672e555d9e6638cc906420c9c4a357659e16065ab50cc6122225a82898d13108255d8e15d8f1f06215d860c38b449daf3b8476b575f84c2518abaecf0b1df5478e826968b23c62d5abadc3671c615d660a8814d1eaa5d2ca9d5757979e3e6abaac7cb26fd493692691e6aea7354c9af8d54acb705440a6965aaea30ca4a424e3188a20e64ba392acae2724d401e9712a953114477b8fa9295137ce6fe8df31c615d3e5b096beae735ce48c2574d817255bcba5d48d2565596e7aa965aae933f849ff574785a25caaba2d11716b159661689658ae8755d4ba0c4fb28cd4ffe7d493ff1ded5cfe63f96c2ae7b00f4a85573b9e165792b9cc28923013aee7a892baa5bf0a4c14c9102ae532ed4b944fcb814a416449657378dfe24b440188c509a6384474d973705323f2caa3962d0d864b7c744887f1d755cde26986ff10062314903918505264f8cb1c954725761d2c75dd0a31d763bf2b9ac03f007a4582b99cfdf26255cc60be816cae5f4a64903572d9c460e32a33c60928cd3d2e3048f4aae57020c183572998d22f2c7cc8c54ae4f227c40889d3112d57ae6648c9d2bd55c962c388690af6191c8c9559d98da48ac8148c4d19663154af58c69198e33248fd87c52b3a31d2b91ccd52aba55fc9a6559d98da48ac8148c4d126a32cc62a95eb18d24f0cace91faaa0b32cca4894eb190648d4b5e955d1956490c65f9504ae43))))) (q (q (q (ReplayFast.packedGroup 6 0x4dd29bfd37f0f963a6ab97d0f11ecd5de666b957eab6331fcad8949121c64e54bbc55878996177ab9bc9352eea24ccb9b9587029a0544ba481ab22b9561ebba89351256550cac3892d126a5dd449589332a865cbc0d481ab1fc25d2405682a327f14576aa1890d1f55561e11984512bde4e8e1b59746ae5f24cc876829905265cbc82c5737918a4b4c49597370b7e593cb1c92deae6f5dd41c08933070624ac83f89352a8643ac12782a327f15c6638487072ae95d96bb289332e320684bba83a5073a1144497890d2a863ec47d782d1059e54ecb9b94d512555d36bb6948b2e995cde8cf94d91272227c356881120e95d964999719034224acaa1976505a20b3ca9d9736aecb550c49997192eea0e744868faeae335dd41d18451125e2314b8c97652746561c49c574da7425dcabb2d71912665d942378931125e231449686ed27465d340a4892b015e074c9cb817d0fce24e444f86ad10225e0a8dfc35f128d5d36ae08f7909f6519ab8cc9332eca11bc165977507460e742288935125602bcb8c970b2e56094412b975921d55c66bb28935125624c4bba892f125a24e449980af08de0d1c0e9803d26ee0e74462971902924e5c0c2890d2e995c66a339718ae9b11bc165845123ae06a40d5974d291a4fe4b7c57199022570433e84d31ef25c648df5765925e5dd41d18451118a5d94496915d2746561c49c515daeca2b048ae9543125a5dd41d1839d118a24ac49c893120ce163c5a29435126602940e9890d1b06241c4858b331f1e49047c096c116fe2e349128bc31e8a2e545d1892f22362ee45e78f9b1f0e3e2cae696bf171254cc5e58f992b523184636922b173e3134b2396bd2466315463486ff19ba11446598d63256e42bc49788e91262419c2c78b45126a00f4a1a8933014a074c4868d83120e242c5998f8f24823e04b608b7f171a48945e18f45172a2e8c88d8bb9179e3e6c7c38f8b2b9a5afc5c4953317963e64ad48c6118da48ac5cf8c4d2c8e5af49198c5518d21bfc66e84511966358c27d86091ed62abcbbb96c3195a32fc91d92972afe3c94a1b8c9d194e32ec76d85bf029a0544b268fa92c7222648f08e012e4e1f8c94c87c726d246248c091cb01fe4f8c417948523553b6e64e892f126213eca1a8933014a074c630911b172a2dfc7f58edb0a125b1cade95572b5643746968d349db743bc49886090b1e452cac890210f961f4c42786491db64f0439750af9ef255d4b268eff09a22264ae190ef0cde454488781a9246a3ea48ed91e105ca32746558cbf19aa55fc7928aaf2eee5b0c6538cbb19a2555cad590dd1a5a34d2ac3c7e72f023de427d92d12b0e0afc4d191e0a03f32cca75949119aa31fcabf96c32a06329c80f90dcae4f41e476d87c520d63bf4b65c4cb0bc550de15f95db05ce47828aed543125e5d94496977507461144499836b2e8e1bfc8ae8935286e24b4b658938a86f24ac05289391266074c49a87e71262163c35688111d224c6c2df85bd0b6e4c347bc8feb286e51ccaa790ef26825c9ab65c4fb0fce11449689587057e268ca80515d925657be49980a5007a57bcba481a929155ab605a96acaecb24c4bba8933125e2314ba0892b03a6550c485890713ca2434bb29775081624bc46289312e8224e4ae092b71ef15d9640190bd2eca05248ae87e727464164b7e960d2b26181c2c6902123a21514427872ea2bb231449888032eca24cc0a481d3073a114449a803d22ba0b3c95e90ef02fa05b40b996391272536440888e9256e428c424884b108a21a4b65872f28ee142c857515da3ae51cc498858f0cfa5004b93c84f23a15d96bb895c0a92713fc3e29492aeeb5dd4bb288c512761bd4b938938aecb24acbb2977512764574a39924908ea24ca924d76d0b7e1bd47488938a2bb24ac4999765015e11d48ae8187272d4576bb2892b2eea4574499847503a602bc81a85bf12761bd47488938adeb24e447496f4a2bb24bcbba9765126624ac49d893122ba1bd40e980af249243bc7eb85bf1d2224e2924c92f126224ac924892d2eca5dd449984751276457437a858f2f0e06ac0d48f73126224e447487cd2dea13fc32496752b0d4926bba892f2eca24ec498858f118a19f4960910b098e177c3e68e8324915e1e49d8933015e4c34bc2ce91127159d674f9020a2af1354a2852498dea24e4885889f0d5a1d0c3914f73a91a3aaa7a5d2c125f23bf273dc9bf1e4d457649e88dd22b94476285911c9d0f3a1c73d85deaecb244cbba893b118a5d94486893d2a863d2c7b99774aecb5e0449c5379a2362e5a7b9c933127a06842df87e71256074ca5790ed20b224b27a5cf4b2eea1bd449d8e9112715e0644f94639022593a8f1cb3323c54d3e14c95349d23227cb264f4b925e24c4486893d2a8624cc2df892b03a63d2ca32892d2e82494a7a5c93b2eea4e8c499892b03a616fc498890d127a550c37a87e7125e23142c78f7909f61824a33892d014a56bc7eb81a921de3d2c3e98e912612564481088f9218219249a7829b05320a7ca3189391f524b44bc095869e972ccc7c792411f025b045bf8b8d244a2f0c7a28b95174624bc498911b17722f3c7cd8f872eea444449d93a31ef25994ae696bf171254cc5e58f992b5248b4486893d126624ac0e985bf09f6519c49680a51fae393c87795432b5e06a49ce94351582) (ReplayFast.packedGroup 6 0x24cc237890d23ad51ae49797752e6e5cccb958e3d17862dfcb3295cd2d7e2e24a998bcb1f3224ac5ca8931118a51ac48689331256074c05786ed08de0b2c2288d6323b6421ca498367125a587c3f39741066a0cdcb7c8eff0062516477c937705e25292a49c2cb1266476c8438d83035606a45a28c6116663e3c9208f812d822e349128bc31e8a446c5d18bb9179e3e6c7c39111245e56a46368c832d7a48cc557892b08de32cc1838dfd06223c741728c9d195632fc91d949324ce24b456094351ee6435c6258f9718aa482463490e318fe4804b619281252e4a0cb628f711e4a58547bf96ed204d5d666b18d832972356c6a58d2d2a05498e4019400addb5bb4a645267926619f498490d99f9e551aa35c933015e1bb423782cb08a2475c98690b3113e24e271ec9331256074c057846f0596114446292d307320e041c18939113e1ab447490ad20ea16fc98694d921d63f5c0d58e3d006251ac727977f0826386420a841d21b2499c8f383671ee60c1c1f580df06924622b0fc67d2c3d5caeb9589352eea5cdcb99893308de0b2c462892b015e074c1a3803d2312498c0d481ab2eb252347b98fd72566534c9d68e4f030a44c2931c2cb126611bc228890d23ad44c670d9130ae5724d4bba9737126611bc165845107320e0cb95977507025cdc49983832ade0e6449a9733126211bc49788c51256074c1a3803d26ee462c8c4941103563ceca9d948d1ee6514495e94d309aa37ac72781850826498c7af572b925a5cac7b9892aa8230b2c499846f07020e0cab786ff03a624e44748451264654c4bb691df21de5d3403a8df50b7e0c2c18384d3217e4e0c75a92dd28225794753911cae9b0d9c0778306ae670b2c2288933118a08cc205840706c637f418397332e9a3c74498893308de0b2c2288f4d125602bc0e9975b267a06a40d592b329964ffcbb9975f00624af47b1808f24a243440fc8f612c82479abadc90d23ad5d3649680b72e565d34bad975f12555d36495975f2e9a4cf49598f3aae6724cc23789352e2a24aaba6c93308de5d32b20ce1b2319452626391489e9b24cc23792d307020e0c49c956f113e1ab449586f5112e1f342df930d2e6a43ac99e91830faa1f7c7a65737aeea24cc497973703425904aa197330fce24cc0d096fd1256535c9fb90ed291649fab99c92d03ce4c8c052892aa7ef24cc0d08381070654c449c907f05a24fdc04297332321590649997370342550cb2095432e6e5d94bba892f118a24aca40893512660684228823305320a4c151829f240e5144b2c87eb2e924164a45548192721bfc40194011fe2551c49589330342074ca4084d308a223a44868f37125624cc0d081d32902134c40186ff07020e0ca98907f05a24fdc99192a3261a43bc9a84f37a3ae0afc16882cf2a76546c87694d521de0794a6b8f3729564dfc70894d925ba3a24445887f1c61590649681e7264602944954e31a89a45929a8d37f2c5949fe0a8915caa6324cc1c083832a765352786d04d1e1a54c4a64573792725cdc4868d83125e23a45998f8f24823e04b608b7f171a48945e18f451262446c5ca8ba317722f3c7cd8f8719ba5d946a1977508a224cc6598d632222550c4958aaf2cca074cae696bf171254cc5e58f992b5248b493f88c52a861144499823305320a8c14f945126a224b405297471c625dccb2093fea4ff31846368c832d7a48cc93f86ad113e1f9c37a892b2e6a24cc0e988e912622314ba0867d2a8e200c82c96fd26a21d0ca0085371b9637340a88ff121164db4a6a8feb2f06494c7278e191c86104c20e926723ce1524a9080f101de4c248389692a4ff24b456080a5286a419cb458b451f2e48248718c5718d231fcb618cad197e48ec94b957f1e4a5854aab96c5250249fc9dc97771a5a47ea9a8c7e712665d0482c96fd0a6e55d49b68f050b7e43aabbbcd531aaa520c75896492609478e82691e316b15cde49c973718c231345e1892f16fe5994ae696bf171254cc5e58f9918aa31a45998f8f24823e04b608b8d244a3d14498911b172a2e8c5dc8bcf1f363e1ca588c6d24562e7cb2396bd24662abc495893519ba32cc6b1890d1b06550cbbb8d6319662dfcbba97651a8633745ca892f1262446cb9b8bc316663e3c92096c1171a2e8c5dc8bcf1f363134a588c6118da24acb3295cd2d7e2e245cf96472d7a54cc5e58f99121a360c7c092251e8a3e1c91592332a8624cc0e986ff126a11444629547100650047f89351286e32746558cbf247634b480f53519daa134c40189312e82358c6598cdd172a446c5e18b331f1e4904b608b8d17462ee45e78f9b189a52c463696652b9a5afc5c48b9f2c8e5af4a998bcb1f3231544868d83155e1bfc55f93511daa19f44998b452ec24e5ca6b913f1d1205247f88935007a24cc0e99253257a3c14aba8f6d287a5cbc36953519a5a31a45998f8f24823e04b608b8d244a3d145d18bb9179e3e6c7c38c4d296231b49159233126a350c90993511aa635549e483bb077a53ac9f393752b62524491a920b2d864834aae96c5195232b47bf8cbb197e5de4b0a5777925a2b04a1a90672d162d147cb977724125b0c8718cad240232fc91d92972afe3c94b0a95572d8a445494090af96ae2d649ca81932921407e6268c5518d224d4ace955d1aa635549e483bd203d5cee56b8ad52e76)) (q (ReplayFast.packedGroup 6 0x2dfc5a28d83189a24d486b8f972cfa4804b61902724a248dc66a957f1e4a5854aab8cd1215e32a49428c9d08a244c2857cc4d126a2ccc94090af2821513ea2795db05e2454a919c9132eea24d4919892d0ffe24ac49989e5118a550c9039775246624bc4f2961d2bdd481e49881a125be0a64149929b2c72481c3f5947f2b6e57dc40d964eabdf24b494d9425264d48ce4899493126a24ac4999543246606acaf752339226550c4958933126a524c91996ad014a522c8ae4e31a5364c9cb0f9424a6a300f41a3918a9e9b5ab47a652a3925a57949a084c922853cde49980af068e074c01e85bf261a3fac0d480e301ca52349d682d5067d38f649980af126a0d1c71e5481a682472a71ec24b240e0a34148833f28a238f2b91d0272e4549fe22891d6ac335cfcb61961924025434b3e5233a9260e0449989352d5a3cec9195717925e2dfc88d9716a51334b494456179896585a895c2bf1e3e0c32a7bd00929ed46368c6918925263f7c89553f78ffa41b2b20c93b11ee1b348dd4f6192560bac1788441297e461aa7bd2b729ed43466608cd4ac2f4384888973eaca31f9cb288f0d937a46b2bb7cb9712625dbc7869616a4a33304653845122623272ba2d74516ad5d7ea9d8fd6aee719f42a58535284a1624ae1575b9aa653bc6aa4f4daa463e9477b511d96ae5b7c5ac513192560d4ca27918b05e2476aa69c57b232548ce49a892b25a62314a4983832a860e04a6a85bf2c9e0fa496f4f939dfa3efc8d74f87ac72593449c5199926e0d4c8cc55739cbe396cab954e79b9e372ca7351e98352373c8f44f219b9e3744790551f9b9a372ca8f5227a44e3e1a7a2cf451f0d48a67a292289fff3ffc7c956bdad7a48ca813d6bd19595b06b5e8caa9e633cc4b605241a4825b027cdcbd11f355afe5b196beaddb116c49d88f908ba24c2b3dd39f2cf53c6e1168f1a9d5711bc75555adab5a24f2a20d58f28815bc63b096f0aa3b547449a566f834259baa57d4af126555b6736956caa9f397caa755c783ca571a933c70b04d14f5ead28668ae831dacba04eeb902a3baab0ec6072c3949f6051927ca37b46f449c564bac9624ea7f3cfe712753d7e26a8f5e9ecb53647b256c5ad8a4f5ab56c1512d59438eaba8938a7bf4f7c8714f999d363f3a9bac4c7227d4c862619320ae272b5c56a971326e93d6e49d858d1eb54cbe28a932ea96b52d487154939226524ab55d6ab127542ce85995d6a40b48147cc54a59272227c3569074aeb31f9c3ff972aa41324c42c68607239d5c8e654923719825c8a9a5c7fd26953dce7bc8fd70a2a56427cad04d2429418e7cb93e7209951ae3fe9612ae731fac1a990789c7b0b5c16a96b9aa7643aabc2c93303ce068499153df96fe52d2a49c90d292624ecbba93df2f0a204449c53dfa7be24ec4088938a7bf24ccbba94931256074c37a87e7127a24ec9ef95432d721bd449d87ff2e5614d47bc8e9112715ae649694af1262163c7ad5785926624ec49597851262163c7ad5785927a11bc37a80af03424c34bc25671926611bcb3855b78ffe5094b955493921a524c4974e138dfe384aa49c93d126a24cc49d9775118a24ac0e9949308de02bcb8a86cd0dfe1ff43978e1309a224b475594af04ae094449890eb11ee56dca9d8f012d71524ebba892b292624b449e8e3d127624cc0e994af1262163c47b88c50d9a5ce271ed54312795ce68dd8938a92724ac49981d3127a24ecbba91f92926550ca575493aeea24ec49a892b007a524caa1893ca92724e4a49893d12665dd449d91f903421ffc49a803d03a6231428985352e561f8c3f4929913ca242c70997392c7238f2a49d56912763de4a498935118a0d4cad1964f2c7251aaab4c7072ad1524e49d88c511d22044b279639292624ec40887ff2e5650942c590631f2a592aa49d29928d75ce48c2870b1c2538f649c87ff202a24ec47488112d5e593cb7185bf229e43bc8a394170ba63bf4b2597658ab64072b38c1a12ce156de49d88f70d962074adb5665849254d2b95c9e50fc13e062899014a0c71e743cf91ba9c271b34b5451f9926223dc28b867d0b1e51da9ead3d51ee145ce0208efaab9b5734b5f56c399025b0ab8ac46f2e295dd64899774a8232dfc49792811e8e31d463b96190e965432859d3791769596e2df964eaeeb5dd4486893c9edb3fc47b64df39be60c42b99cac11f155cdea4693f8aeeb24ccbba88c52e6e0b2c23797332cb642cc499846f034223149698381070624e4ab7889f282224aa859cfaf0dda24acae485bf2166227c49c565b92665cdc23797330596596c4868faea8231bd49868896acb724d4499973708de5ccc0d09671125a5dd4228892f118a4b4c1cc839b07020e0cab7932303ca24ac0e995c92e2a4c341a3803d2a62596cae386ff26ee46248c580852706225ca08963922e647e47078e1320c55cce499973708de24ac0579733030e4e5ab99d7752e6e5ccc6308b331f1e49047c096c116fe2e349128bc31e8a24bc498911b172a2e8c5dc8bcf1f363e1cb959111245e5994ae696bf171254cc5e58f992b5231b464196bd246624cc49586ed08de0b2cbb28d4308a232cc71e946b1fe20e5c6a99493035206ac931892d158250d47b990d718963e5c62a920918d2438c63f92012d864a0465696c5197e48ec94b8f711e4a490c4869758a927) (ReplayFast.packedGroup 6 0x513c49688032e82583284cd0990aea3abc83a4de1925624cc0e99543246647ac3569439257a583c37587e72e6a56bc0d581a91e7637849d6544f814a50ec7d9918c9f9724ccaba8eff28723f2c875561ba03a25244529166a9c3270481052c5a58a538477c5121a8e6424aaefcec12bb1571649896ed2b8a3fc48868f1d061d3cde74585e2aa4b210ca6d552da9ae54b2755cef9258a45162ba9074aa5b54b43f051eba3d648cabbec6cd0ffa4024bbe50a5a42a42cab6dd4071ed656947ef9108aefb584c77c4f9da98e3bea7ffcfff1f39590649d858f2c815ba649d96e92ef9596622b9658a467244c919576faede5b6aab7d02113824c7a802d533250d596e56b95e515a95d0e2fa85f71291452649696d9229148ce919889f118a524cbba954312665d0c498965b125602bc0e986f5206a24cc0d085bf029a225c802956f25a63f12b2dc93303422314b2d89332f0a0294495565b925a596c4955743a4665dd446295432e8624ac8529145126624bcb0e88e9035651cc0e980af0d5a227c3ef87d50f9a1f74483890b2e6a4634755889f0d5a5cd4497952511d224cc0e980af28fe3cdc9bb964f0f363dacaef908a9d57468c7559377068a4484b0d87b1268a19bc7f95145925a24cc49788e928e6074c05786ad113e1f7c3ea87cd0fba5cd48c691451fbe4ddc9a883452636513c8175145925a145c49788e90d5a1e6c7b587af1f7e57948a294c51cf21c8a852c92b2e8648cca4995432eda16fc44f88c50dea401444b92d324fd513e497867d2689577eaef8fbeaeb30e841ce91d6a2a726a48a95743926648cc356889f118a524cbba954313ca1f9c49581d3125e5d0caa1977524662794495892f11d224cc0e9889f0d5a1f9cb9a88c52eb2550cbba9493246624344f2892b125e23a449981d3113e1ab43f397351216241c4629067014a513c0d4918d0206040485285bf0b7a3fac877934522623e8c3cd8fbf1e9a4cda898c933014a074c7f590ef268a4b4481790e9266e3c14b5690eaa14b24cca39892f11d2074c44f86ad0fce5cd4462964f25a642941a991311f46112c215879b1ed655dc7df9123266d429647486ad113e4b44982965121161ebc3d887e72c12134473a96710e45513e833893303a6029449788e9113e1ab43f3973522a24c34877964f25a6513c96893052ca2422c3d7960909a239d48528722aeb324b4bac974129ae14dc845964f0b7e3facb96817d1c615d0e98d9743121a2794495889f0d5a1f9c98d9161125e24cc0e988c5014a587494d94731d5613ec27f9429111616fc2de8f792cd23fac35e90ef268a3bf2a14d61d0fce227c462964f103250a4afc529b9266074c052889f2b5e522c98681512c9e4b4c7d55743925a5d64b2d974129ae14dca39908b1d56593c27f85bf2b265874ba193452cd21af477e4eab925e23a43cd8f6b0f665342b38cff30cde4292753d6ad2a463ceab2dc89f2eb2535c29b853521da422cb2d5233922648cab78c8192de13d862218f609de73bcc8d74e3d9f16484a919c935246624ac1a3803d118a5dd4aa189331c7a3a9c4959233126624d4b3881ab035252347555671a46659c4498892b2a8638f449981d3015e24d41a3803d29265dd4bb6932302a21bfc3fe929b2c164ab4780892f2aea55cc32487b30a1e4ddcbb991aeac1748ccaa19493121a49fa753cea7034224c43ef93269d4f24b4402893303a602bcbb6932323be16fc87786ff2df6134cb548eb525ba1b047df93dd1d4e14348d795e523114946636912f99065b02ab7c93305aa0b5cab7912ea4ff0b2c93f5233989a24d446294932eea358caa18b331f1e490466e890d122627946c18933178624ac01e81d32cce48cc90b8c6125361ff492892d307020e741c8838320fe350c6968d532c1651cc0d081ab1e7624bc5bf8931172a54ec77f88e922362e345d192bd177243bcbb09757242652c4b5f8c6d17122e7ca999647250e31546348f93189a2f0c5998f8f24822dfc5c68ba3125e446c5dc975729623ddc911922918da48acb5e911920ce50d4ba18ac1155e435c7cb967d24025b0c85797229f2724b471885172e8205f40c28ef92a164eb42ba963904e63b748c493771ed64a8c8e5560b922624cc1c1838120fe1ff44f2929b03a624d401e953129aa477c8a88f010b7e43bcb0590ef0ffa5bec780929b126a52bc4988f93125d582e496945d09a63e9428693dd0f6655043e59078a4a35dd49198913126624ac4f288c52926550c928960b034224c4718914f29ae4c9a8a7c187272d582ebba9543292624ac9199251125a1ff4489893303a624344f2960b125a1ff44f2929b122624cc0e98935007a231428b8e310292453c877817d2a7e542ca6c963923be24bca6b905911d25d04aa09417099e3be484586072e5a3b743c49480ac1724c47e296a909a60b4416787ab2a7643b48a794d72c153e4e3fe88e92aea55c47368e6f09fe19243d9850f1f2647c4bb9c1052311521e4998149290d38c6718892ca4a3279494d8c611666599c90b89131266074c49a803d1786243466e8c4d223223146b18f8f24823ddc8339435014a52bc5a28931172a484cb5f8b8f244a2e8c91493b72eae52c4636922b125e2dfc88d8b892a662e7c943964718aa5af463492510ffa5dcc26985172e8219f4a07947f27a21562928cac1155e))) (q (q (ReplayFast.packedGroup 6 0x24bc6f093db23fa3a5c3b38f790c0e3ce4a398931126624ec461858f2b82134449685dd21de4c8c052892aab07560c8b04f298d5a1c8ab99d733242547f648991fd2a864f6c79487d919b93ca64988f29125e2f0cb0793db0ed63f2c6f0893b1186593449c97812e323e1c96f892aac9b2dfc5998f8f168a2d34498867d15823e2c90996bf171219fc337892f22362e549208b8d17462ee47bb92232eae489c6b187691b061d7c49d858f1a82318437f89391a5a47fc83988112c9a313490f9469293d3ca66f0893b11863f2c9ed893112763ca4497876b0ece1344871560f926624c4b0790ef0cfa24b4878892aac1f583c1f0893327b63f2c6f0893b118624c4794892b2c425364268876b1e724144b84560fa3fa550cb0753f5926224ec2c79387221a4fd48e8560f9bc224ec4618fcb126a583c9ed876b0ece378449d88c312623f2cae0892d125e24cc49580a527e243bc79484d121c5583ebc08938a1e302949f851fda7b61da449e4fcba7b616f42db8f38aeb324cc0d580b3264554ce630911123494fd674e93f4aab71d1caad4de192263782751d2d31d4537866f095432a6651cc9ed8de111ae1db4bac89331d2e23143af87671ef211447e591d721964b4cb2787d70fa258e48fe92df125547f649c8931125e3de437f957509a2584c79e87331daa47f47428f6d0da643c47b34eada8e6424c8eb8939210e4b4c356889f1d5a42aa865d0cb23ad3f2e4d3846d23ad37869ed8769127954ce5e18b331f1e2d145a6966724265afc4988b9524822e3c5d193b72eae54cc62694b1125624d401e93db126637843b68f77244a489c0e988c50ebe1d9c3b587691ef2360c2288fcb25a60e641ce89a707220e0c1c0964f1a86358c6a989391a5a41fc3ec95432c72583c7008cdd26c254c46308fa5193a5414ace8ddf250e53248264fcb9bc2550c6f093db126654cc49a892b1f9654cc9ed8de10eda11443b4893323ae476c84388c5127224bc3b3876b1ef21bfc3af892b126a00f4499893121d2241c3eb87d109a23cf4b0987331d0a3b547b39341097649d4935926d0cda3db42c795c126a6213c33791cf27ae44a48d355339bc2550c9ed88c50ece1dac7bc953325a6269c7515533aa663784495893327b63f2c49893db1bc224aca9995150ece1dac7bc86ed118a44d449c4fcb85320a8ca288fcaa26b4db426887d70fa244d43888732aa673784aa19532a09b4134aeb5533aa661f649ed5533a7b61dac3b388c52a664b4c4d389391ef242b2a99cb331f1e2d145a68aaf2cce484cb5f8931172a49045c78ba3276e3ddc9128bc32eae489c62594b1222248b46f093db0ebe11443b48d830ed61d9c66e876d125624cc8ed91d7125e2dfc5c49533250e315486796bd2a2a24e46b18b7f125e421c888845119661f9c6258bc3126623143568f7b2c1e1cf49a7822d18c231a4b9f9027197e48ec94b957f1e4a5854aab96c525024804b8b91e3209a478488e82e51d2554563b587671ef21da43b6893303a60f2c1e695152df24af477f945121de3ce426a8fdc9bc34f6c3b4893c9f971db43b48fcaac1f4dac8744fcb88a2475cb7c81ab03523f82ae9d0ef2ba64c8aa27cb892a6542aeb2e90aaa63b48ccaf853f5a3664fd498e8efca7b74504af85717972a5c5c49851e38dd62e54498892d23c6551c7cb873d0e864f6cb3e5751ab4a3faa9c0d3812a8154b6052952caa0b313449a8c612eae52c4636959d24564a1c81495d72a0a4e5482650d7a1ae3e5aa56c55f235d3cde2859020a3c724b455f91e2a6634cc42658f369bef3c1c3008196a08f0204823520584ca4812a83d4d7014a4c9a8a0d23312714fde30085dea40b24cc79d976ca08720148215379817a465ab4dd69b26f24812836cf9b244d49762698e9aa3cf3fc43ce8310a3d74e9ca679044a46748cc8f583ff2911441e7e792cd09923f42a1cd369216d3dc66688f709c9f22944319162adab5b5477c55c99266054cae456779f9e59dc77e5313ab5231b28f5d1eb24664c4c49595430fce1bac489893302a6074cb3790352b9254b2989c913262553360ed8f16aadf24c42c186472add4c4e989892f125647ac9199543291224cc0a9976d035606a494e94cd1c9e02bc0e983fd287243ac0189183220e463470d8deb23ce3d7c92e81faa62748cc9899488aa133ea4a845391a0fa4e42883c0312306038c8c65313925e24c449591eb2466550c98983fd0dd6269c47486ad220e054c0ab814f079216fc49986750c0a41b49fb9141217e200cad2892d08a23ea4a1c8ef72a0e020cba38df91fe224448eb91d51bee0b94a569651260a5d442659444a627244c91983cb126224bc495893303a647ac91986eb11d21f9c35695432626513c78292bd21de3f2cb0783e11bc25cd48d1892d0e7a134c40192f10fc23b44a36942b2bca4eac7e74fcba89e24ac49981d323d61bac49788e90fce1ab444f88192e6a05aca6c9074a62748cc8f58931125e24ac49981d30dd61f9c35695432ca24b4498983bf113e3f2cb9a881902d65364b08532b8f664caa9cdcfcf26b6132c9cd544f926224bc91988e923d61f9c3569107289e583c6f0892d09a6200cba090992c19513e495893303a647ac91986eb07f60fcc4d3892f12621f9c3569543113e5874b9a94c708a20afca2795ef121a02947b091d4a89f) (ReplayFast.packedGroup 6 0x374419b833b06720cf4496808722aa3794486893d1f5e3fdc7118e089ba3244c6e88dcf1b920cec499939f236624348fb51b3a5a646cc7f88f010e1624e43ec889f25863de445e964ea36724ccacc8fdf1ba237249cf8085066e0ce4486893d08ae24e43ec90950626559c1719294a1875bb48615617ac2e24d2b77d1652dde46cabb0c8b31e2550a6a148936aee751ccb7688d323ad55cea0b8efcac1722848055637842258daae4c93308e65722afccf5d238150a610a91c0a53757948a152a38c8e4a8a718c0fd25195ade45e96b6a71716049c54fe983ce4e7c7f44fed89a222f47f6557787c245a27a6c31b233544c644f803d1269543e03a950e9d5f451c08285589ec30f84b9e5589ab123bdaaf7c57d11b6459284ccd5b1a96540cabf903119a9584649b82bd042a46529d5cdd31b9a3ea422b8306a1b31bac86c5601ac02474a9dfc93b08a64efaa8ac8112a29539635194e4a85722fcb3152f19fe21b3418555e1842257828b9c92b007203fc8c44e299c5245cc9d94fdda1ca4a1a8f1ccd32aad5c5eab68efca5034f1c7ea56c59256531c7d99292a30f01dc8c35615a55e46629d9d3b31259411e49680fd208d3c860418f20a69f53642be8170ad0b24c433b9476a1ff43fcb425371a6064dc477e54bf926a1ab480dc935113e406a976d2ed297e5312999c9350dd64cca867c2eb05e2463a7a1c93d08a24ab48ed5489a9121d5c7a150c9870e4322aebc92b06a637fa89ac5bf2a2b22e4b2751a7926641fc99181ab2ebd419649981d320c944a677b8fe1233b529cabc54ff926e53fc8ce53b7971252845d293b6aebf24cc0e9975ea4d7376c6ea80811faa0c32b20c93b117e5902826c7fd0dfe1b343975695a1125a52b2ac2d92ca94b5677c942525a94e36495938d2525567615e822d23c154162699540a16708cc6fe5335a66a24e297ac92b126a00f46ff92f4a1cb599c90e8b4d2e9e2e2c87290b3125d54c60c693eea6c3063401b972ca1c724b495d8ebb099244fa75ed07522c63af486256a198c256a4b50569ba4065a6aa4fcb97296952de4968ac1286a52daa99cc4b2a65487e96994a4a5a324dc3b592d09f0f0d2c49552df8d924b0aa7ec37d29f942ae7ea94f2ac9b0c3485f872ea8c30f84a30565dacba553c77c5289a5123562973d2e707c20f5aaf4d5e9127152269b487591e8547b649a88a92b0540f649a86ed20794bde97b91eca4eb40a491a53d787b20aac88152699f5a3bf299fc1e1267d5cc6b9891eaa1eb43d477c51258ebe237c3d89692a6334c6449a55e991d257a28b6c5171261402e49c92bb22ca5b8c8055085a8fa42148b655e9927222a4af45001a27e3a6c75d518182be11cc1eb4e3787720edc4a350f5926a1bdc87a532b8ebe4caa93cd1ad0c3e4112786d02f1f7e3c32930c4ff2355504e0b19412a343468449a4f679d82459ab17c93b08a258baaaad5551aa543de87b908aa59f505c967944ca8f751ec77c5271889e251aa2ac93b08a25152b98c93513ce1dac79c905b21e93aee43188651d753bae2278f18a8cb23a47554ead8fce416c3f0577587c243e2a73c93b08a2539aa09c15b1ded3a5e1b1833ea14b2dfc5c490a5125d5d2eba58ef6a02f46e44e79016a4a352c492856a198da5a82b74c93b10225ba2b50ccb32d414c76462891326394f6e01e834723114afe95f8930a63b4c74aa193daacdb24ac557966ca7b724c449793db1d2e0ffca095233a8e64c8a98ec931125e4f6c74b840b07fe4c7449986ff282648cc3b687690ebe1d9c3b589e708a25dd475692330fb224ac919931d27b63a5c1ff840b0dfe24c449794130eda1d7cbba89390fa21f5c3b5876728ca00f44968eeb2e6258e4b27908b099e1cbc3998f3d298a3b5474492711ecd5cc601e94651266074c228840908160524b98973d02d6531c0d4818d02fa3d9495e812d070208b49b99261297649e41a78e3723013ab649a8ea31d5a432c8ea908712723dec98d936d113e1ab43eb87d1120e24ac39e8eff2002519479d8e73125a4dcc7f694c525f63db49f486d309fe44942ad926927ad49c67b6927109793bae9b684cf0e661c4479e57759d2e4f6c1ff931d2eea24c49ed8e9707fe24bca0992330eda1da4228839d23aa421c1d1840b263a24e47758f390fae1f44483890b1256204437f892f28ca24b426790bd1e7a1ccc93a94c4aeeb24d4bc08938a46724c49ed8e9707fe24bca0992331271504e49e94130ed25dd274bce972a8624ec49c8811125e24c498e8eeb29124f6c3b5964d080a42acb27963925be24aab26c92b127224ec40889312dd252243b5892f263a3bacac78f390ece23a474b876d27b624cc0a481d328ca509c4968803099e53143978f3d0e663fc401f8e81268249d449a9781294a0efca6c9494a4eb3a0401f893303a605243888f6724ea19b4b26893303a605241e283cb211a46a40be92bcac9b593cb1c889d29d25cc4a6c9473216e3b1c9eb4fcbaafe48f2902c2672409583e64196bc9d2f24f43b49488a92759f488d892ea9135224a494f91925e3e4474b5161a222313274bd11b2cf94c7698e876b0ece3de26f0d34109fe472a9cbc933015e4e5a98ed31d12715cc6b988932ad4324d4625911118aa320cb5e96a0a3fb3a24a6253dba7b647f43b49543127947f68fe89311bc218144974de19262)) (q (ReplayFast.packedGroup 6 0x24ac49d80ab015a4ab422890232a8624f2898c89f226157d62c195f4af2724cc495893b127a02ac05692ad2f2624cc495907f1e0a02b449e8fa129ae0294496893b01564ab44b597951e3a145c28894a9217e11447a1822d2886586449c892f05c60b7c95997192c3a55d4a2084cd007e53148c781111faa3c2cb0095e5118a0a54b098ed52a895e56496867d27015e4e49895432f21520649786a910565202b0cc93d08a23d0c1709442aed331848889768a87b50f4b0c5791927a068476d578f814a5312799c92d0cfa3ccabc6d4d70ebe5822bc5cb5716b217f430189489d5724e49688eaaaf1322f4abe567590a63502846c18d0076423297ec935015641fc7de821525f95e1e95d90169deb3bd42ad8ebaa00340044965025a04a24f2924c93d1f5e475c498858f23754f0649e845120454dd649692bb1d764dd286ec93d1f5e268481155bd84524ad2a42c6ed220d5a5ea6c92aaa36713248d95131a26258e4b4b8934a2c700ec0c6816ca9db46f4a7691632c724aaa9f1d63907c2593ab93ce7f0e715de677e93410a1e190ab4bd6972ef13b6e49e845320454e1e77c905b270d44563548efca2d70a9c8b55779ac7244c48c2520d91622264b27520ba2c627248b35673ace65c4aad8c10d00ee463a79ec7091e793ade45491589d673acc75b572f96b22d5c5d58bad2d1a196488b4f4d926e01dc7a657099df64aa401b950a9d6f3adc85b513f9d3644fc7448efcac2b58540b653a5a74a24ea99dd33b2e1150f6b47973ea03f5434b3e4de7ae7e379c63b550dad1a5432a1bc5431fa145ae10c916a9dd31cbc7748736a7d724d401a93eb1c5605b28fdd35f2cad5dde2af856526a941c685093dd213d494e49d83fd06fa4412886c2bf1faa0c4a812c45120493a768e88e9d22195e0e49684d321415dce8109773238947b625891ecaa1b446ca8689311e0e59cc77d515d92722044a9c57058bde130c2f157618eba17fcbb05685ad0a5c14a3b55f78fce56da903c4ff235d504687781ed2711470606080bd23815aee96092f920965aea9e8c0ad00664672a07d0f320a2593a891c92d09a6201433e8e558a2e450a72bce571caa448c77551f18b5a22e4b275017a02e24eaa27c1a1125e2dfca27505982925cf28a7c93b116e5deab91d0ef0cea3faa82bc9312dda114482b9476a15f5bb447a90229f271fb43f29368a70f549ca7253b5a68224ba7fdc9311ff6143c47b858f276a4e1c77e92bb0d8a2182a1dc451057e50ea7d9c3451f65591e45788bb26d147de49e8f3b22a53826704893ca5d30f847de92e8a1f344f487c51b38e863f426f2d0872bb138261be846d04ca099c79d927ea7331d0c9cc5583926a1f9cac1563b9fe258eaa82c9390afa228476e51aba3563f7c8c54ff79256074c8d854b9926654ec8765099895a131479e523b994e330491d955d24864264a5c516d925a43bc0f2916d228d379eb9f96190e9631d26e8d0ef03da4baaaabd55720623342b3bd4732a354c8615d942caefb145ca0c56f18dfa5bc28a9c93d22a6424aa7bc23306d60c4a8fac5ad2a29461e06180c523813fe6b7684511ff240fa8ddd6ed08a246ea7edc4d3117e3f6a7d9c92b1f66461c77d548f89aa50cc3975271889a49c28c8c4f90a0e452a948c93b04664a42974c14b28154fae01a94c6aacf39bc73694352cb624b2accc57910f620f2b11c3672c453cc67988b5724823e3c599898116b1439649d845b11f54e2e49b892b126a0d4c3f9574b926e0b0c3bb5403926a500c1f54f69925600fc7b44ebda62e3af287fd0ff126d38a6714892ca10b09348425731ae6224dab0dd61b12714b5682d92d4ad375a6c4974f0d9e1a24da7aacf552e953aae75589389cc339849c54fe99fd224caa59d4b321c946766e6919c9fbb52cc7ee50f793d643dab59c8e92d6557beaf78938a9fb53f449d52df90264b7ab40c8bd2d01539640994e4a26b054c89a53d7849a4f5a9edd3db12553a8e1be8ea2aeeb0934bba54cd86ae53329a8d35112554cbe3b2932e9c9f393c49c537da6fa24e293fd27f127954b6057952cad275a4c49b5763918a1042a55c383034a52aa811c93d2046475aa9ed53d12614d9616881ab01564d92a70c93129c24742864c2cf219144968928936abbb098caee51e99b9647a2b69c93303425b4a8dfd1bf2ec557466ec8dd529914e7e6ef8ddb299157262d690b09c47388471191d2a56300fc8c55155a2aa24449585155a2aa57244955651aca224da958d15504ce0994958939f04aa24d412f833706760ce419e870b127a3ebc7e3845725a60f3c83e893b010a5744acc893d08ae559c49a8939010a4fac78092e9232224baae8cfe9125a200c82195d1291d4fae96f92b70ede24dc171830ca32302148c88f0127d624e480488bf1fbe421c8fa86ad05e253dc77c977d2ada594c99096770f8a0c329f5c93727d624aa958c93322aa099c132833b06720f4448792b0a7c33fcc82f8fd0a2ab45544898932a2ab455449a824b117a0cec19e870b27c2374487781e703ca24b426988031bce4c344954de7ac5a1f7c74d4dd192264c8a8aad155122624cc6e8833706760ce419e870b121a1f7c3ea893d1f5e115c0d08de71fee4064a8289391d224c34495550592764ab4130926309a654147f892e50f560c1a6f3ce231bce38228aac9131266) (q (ReplayFast.packedGroup 6 0x5ff6b4d97fcb01f2dfcb8f523b926e327c91d5145927223a43b58f3921164512c06c2b126915b0649e845106fa4752b3fcfbd07ad5a5e49788e91e564734b4b91caaaef55dc49a550daa1a59faa3cd12f28f25b02c05cb9f250d40be3af902eb0131b24b93504d916e41328bbc18d009245dac03c44d0882476ac02d7dd17024eda72bcc551cad5ad626a96b49d6f3adc49c57a7a10e23a446d97a6b00706aca5150e198ae438273cce7922bd45e63b6876923ad45fe49d917f135245e28b5d16b12694ec649980a5276160067cb971f2aa25d12be8d0872fa13f8e4998fe312fe4542aa5cd5310ee3552859c4512165426e84d954aafff583cb4796bcaf8b599cbe28b32af872d14be157fda25e5b04b47d68f18d15fee9e88ef69eb324b40268f58aff356943319040a0bb059c82e57f78ed2552481257f5927215f447288a72bcd57b62be8938ae9f24dc79c9078af7f24d47e797bf2189599eb33974f2d7e57b4909528796fe24bcb22928722362e5cb8f5697ab4a5a5a858d1d712724b4c85857f3a10e236c84957f1a93a195432d874712915fbeb3e94c92e3d5fb69e2974eafd74f14b8f57e99ec23834a7857e7a5520c7c19195d4ad6b01542ee51eda3da24d29d1c45104664e8ab43ce5b2d0e5ad2bf2c93d08da5e42836d0bf0ffa4842aadd55b2681468e35687e723454e6e3fe939aa58743bc9c05475a8ea4b0aa0fc6ff283d3e2e7c5974f2d7e57b471e57c3afc22d34b5f97c5166638f27c1cf832f855f7e90a9241244a5f74bef529fa42a490491294a12fbd5b0664296c0a04f321481356bd990a5af2915cc83204d56a6ad4922aad3756a463754b1a96248aa72bd4b118dd4a1e5db92869e633cc45c657b39e622e3a7bbcf311eed49069208b8ea42b49047bb568bad1648527cbd68b1f2d485eb458b8aaccf599c90b521dacce48727c5cf8b242d42168428934af335e6477c548190525202b84c1492e114cee9bd933a9ccb3994bd94e519ca2395aa47c051291d52cea59969aa40b26649025707ae0e24da847d08f1275518e45b9462a32314d48c85487a90e24ca718ce31125545b60f6916ca7a3093c9e8505788ae415a730ce651cc143c68788932a0934124496504fa09e24d278bc3511e2d4f5e9eb8934a65f182499754e58de21dbca725547917a551abe1d2252f855f260e997c8aacb55945e1929f171e3d14bab8b7f276d5f7ebab8f44af875f0c7a250a5917a42b2ae6cb331f1e49047c595cd253e2abcb4590a52fbe41b2bf1d7e32482599c90e57e39eee2dfc5c692252452244c5e157e19f164872befcb8f1716444abeec931172a446c8c757db81fa01dc06c529f9eee2e3c91255bd857a56f2addc4c72b75524e46283ff0bb939ee73d96baa407480ca495533aa6624d287dc92b21f64a7c8d8549f8966449aa49d493293d5f662a385450e5d537e49a915f224e3d74a6f56739fe6417c39c538f8ed2479277acef520395c1e47497069d873ae47619020a15724dc15f90aa9f3b08641f08f9caf3b24e4474979caf975f2c49e508f88a2423ab7bd6f7127952d6b3e94b5271e59cab93d7270e5d4e6e375939aaf2f5e5c4985201925e13fcb8155d196ae2d64ae886012c05435686a973eaa33546449d55b5a64a47aa96fc6eb0ee64b7aaa4d5492b6a24f299dcef90ae64ceab61d73f2d865a3c900542986d63c52b1ad63528515f5e49685350a224e02799c92d0ffe3ccabeac81121613c4e4318f12afa724d44549354afa3236c8a952cd9f9e3f4445f84cb25995f3e197832b2ba940ce4019032aacb4904b33921ca6034c047f991689f033e0449654559e46163cac2d58528a9581eb0389cb2ac95f3666387bd199153fe219842d29fd5f2e1be8edaa33b41fc77b913d00624672975c58f0bd15ebe33e84d32f5e4baca54893aaf5f134c33e97aeaf93054c81a57c79e7611b48f952638dfe498a76ac6ff1da95f165a2913b2f495f0e9db9756a09f227c351904e9bdb3b0475c85e2af0f5e1c49d51918eea46426f4cde91bda05b2be0d08711b64762b75d6eb1f2d5efe2579126af7b5bb48494eeb881a3baabddc5fd0bc95ee66e98dcd127a0e047d5522d8d9659a278bc1d508d20f9c78b550f857e3bdc79d950ea45748ac916968f18d948462289210a983530449657b796fe4edaa15c6cd28555ed6b3395cd1226513a6ecc93704263762bd9c8030d925a1c39757b18a22414278acef71f523c52ae0c8bf2b814eae1b5808704524eaa909d66724255ebe28b88050ab15eb6376939aaf5724dc03b832d069a4652bd4c7f926d15e9e95989369bb3377c6ec90ab126d38b649c86a910ce482abb7d76f250d513e4998bc3289e4a1a76ad263117a3b54aa34e259c4a38b418857a5969a5d3a7cdd7571f36513c5e0520ba41624e2bd1c9371e3e53cabd0cf1d0a221454496836b2c795e7e31786330bb95a6649a892b007a0d4caeb8e2aa357094c8d4551d926a0964a8e5045926e41143f591aaa90f0684a435171a2e25a627f2c9471fca21ac71b893aabcf579c49c579d9272204c873579b926e1d7c82254e79276102ca73543da1c250f2bbece5f125a19f4a2087ff2ef95e6635e869f2cd15e5e33e851728ed584e9c88d62a31f2e8c5dc52b3927a114415f91daac3321bc43a8948af2b24f415f8f42af2724f449997930352) (ReplayFast.packedGroup 6 0x2bc722930b126e0afc4c3893b08a2475422189392f4e61dc1a288a10afa3bfc71b8eff126a24e44898933034224c4b47851710061bd4a399459211538de8b298651c120cfca248365060a38dc8304e478fca591ac32c93512724d0c4898933034224c4b47851712765e9c49b8345114215f415f947308a23cbc8b28f5d201e16bc8799425303e452c8ca831b060253bc830500f92722284a82891312660684498968f0a2e200c4c380af126a1bd444b87df0f9a074cac993b1228e403c01f87df122624cc0d089312d1e145c4c393b1015e564c824934328e64404c32855f231939164898149126561de49d8939114261dc969837d2d0161de48989330352261c0d580af126e0afcc2e8365068a5234a24893b127222842be8451297a4754c0396f72f4e529c221803326164eb44a398771c8a38dc723987522b161dea049396b0eb3d7414358739ac64862c38d58f28f55a16ab0958f21e651ea793c9310b0e3c9ca399684b0df0e1c8ce586d9ab63dbaa3bc93129ae5094ac9858d28ed379649b82c5042a3794a79586b8ce21a044a450e79272206487358699ede615ac33c1a112625df487454598a6a452ca0d9458ad6f34b49de532d9276112c8ea8e4920c1404ea3990131e6e4cb27cbcb9521de2abc376971f1f2e609cab38f0b09a65ada7bec5371ef94b56304860726f643cc26792d4b0af40e4c2b4de7ae7e377c6f358658a2e201449980af0fbe3f5cac9916d282e3be48458e611df9618e45b88112d2a550ca8d5605a10e5812c30d753021e544ac2fc0331f4654daa00c80528021b1c8745101a2024c428b6c8050a6e133c8b6547ba84a51eac2ec347291a0cfac2dd45b21d15a3e4899067125942a649981590352546abb4d31318aa5f34634955d2e7e490c94b9768a45748ac854968eafff583cbff90a9a22242a2a4eceff2ded56267d09588afdf32ec91ed57f2ab248f4b80924330a1478e64f89372ab2478c6638cc927864a0c19897ef2a655fc6bf88749293954be7b8952eb0b34f14bd24e51a4363942c2bd58d1ffd615665d98391c81614e91a934da6ce55749a65851a436356c728ce511ffd5da690d957f2a5e3ffa728d2192b1954bea97958cad0f34d48c1524598c248bc8b094b09eff33447bf56bf969a5afaad5d5ab1a99540ea819244a307540c6a653cf9982335a91cccbf2471488e65f8cd69eef3ddc91152259eee489290dcd83243540e66c19038ab1b360cac6514b9fbe452aa09cdcd1b92504c45b93cf2305612e7f0984ab04f609cb3655f9a14657e2978d00d25e14b2e9658938a45b48b477c5823b04624f2b9bcdc92e6d54266e49508a8eb398ca3a5821b04224e2794c6f51e513cde79b8930b00f0afcc034e5d9cba5a1a732ce631cc95df672d8e5d2ef9394e7298e50a99b119ca66505d84c64172b45d2172d15464630a9190ab7b0924ade53d19b924f42a3cd47922ed485eb339216a51f37749479048acc722f4b314fb3842a44c2c19d833126d5cee99294149bcf5cfc6f38e712e763ecabe7d029246d60cec1996312f9d54361dd887928de5432c1dc935189660eac10c6ab10f2456291dcd83127a24dc6a1893b24764f04c109768ae675cccb8f55f9abf24592c27c93b0dfe22dcb74913f1fa161364248734b09756f4bfd584785e20bac3f386ad308d4a36085928c9c07380c9464ef79dfe133c97b8ef6b0934a3c77d5847ae6a462a999c93511464ccac22c31b29dd610ea8981092eb561060c581d92e5960fea6c94aab07b5554aa58f5130614946625893518c244449285333926a1f9c999583b98aa5da2b26d325227d5a8655f8aaf1f0956d649a893925a224dc35688e90fce227c84591452b6953361ef94cca42b24d48888c6118962ccc7c7921524824894914922f1b0624f48eb8b7f2f6a4edcbab96a0adeb5bd449a52c9927223a4b7192bb25914a5e6599296ab4f24ec0998e1522fd4a5e94b968f197d5f366599239246a32fc8188c9d30213ece7c297eaad1f48acb4790269bbb37746ed8dd51256029c7d95097a12e5f34ad3569187065a42ad3d7432b4d45de6309313306d3e7e7cf91771df54bc6978964ca6e32e7c90b93712e415a9eb53972ca1ab315c63490d4ada34584b685615926e00f4b0a4ddf9bbe377484d58399cce39a4b634e719cde39c4b635837a25e4584c0857cfaf9e46628d1d1a3126960d6ba092b71df159e649b8c9f206259e27c0d3f31f0160ce49b95d52c624aa403b833323353e6e81d91caaf6f4904bdb8f9ab063354c6aa9555290660be43b93f2b05b0afc7ea900c9e6f192479b534daafe360c9a655b1ab6224aac15c37d25d160a6a9197fa9e53227c3f38f28b04f2abc4958f852ade5c4ab4bc4ff0c925a5a789c8ad11323c4a9b8d39f2e254456432886327e55ac649d88b72d61501e84395e7280e4c0c88a581faa4e607a73cd6191df939fe73f8e78a59751349655023a5a6205c81157738a165dca76ed5d91dba4dc2c12d3f3229950f6b3e943cb04738148f45821af6a3152c0fd59b1df160762848ef8b0375b0c65357ed969a5fb2c0cce691cda4bfac05cb973015605e7ae920aac1724e4408960a9d673acc9818efcb02b144495f5813ae7e409aa32c9390d5a5192afcd20b210e57e2a86d4912a1951e69899478b0233154bfe580bae42602a7cad7211f29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4cc3b972b24ee3d7440c95950d6a49cc93687f52f26396c4898933126e24ec0d481ab30525a3c49c97d31032206ca129877057e068449894732502549c7b69262a503200c37f92812dfa566c7858907110a3bf49c584c90e9a1cca952c9351efa1aa484592a5081608cc882962f2572549c74794811e0e52ec14b953520fe38da952c935120e200c37f88a10afa24cc0d0893128e64a9474791cb2902430425993991c8e449a952c9350dfe206440d94252dfa1c34aa352b9ad1e244c49981a1126224dc15f94732f264a0293bc8030dfe24e440c881b284a22842be908b30e2133c79e803f24ee3b647698736a4ef56549a086b9239649dc7ef92b922123a84a62572b90061bfc40c881b284a1c4c7be972b211622147479399290153be48981d3126537f6940959b217e1ffc6fe94eeafa724ec4898933126e261cc0382bf08a24754be9968f100624ec4898933126e261c49c97a72a7215f445091652a0a0afc22891d5034224c40d4947303a64a94766940b211216bc87993b1284e14447478e451f4e472c83f86670c964ed49b984c9282e21c46f7540b9276244c4998937130e24e4bd39539254a3b34b47845128e6068449882bf0afa541445091650dfe200c0d491d52816535c052907f2b3e4dcc44b90b910ee231445d8907274a3c8cab593cd1df23a3c7d391cb1fa6617c9da540b922624ccb47893b08a251cc0d08931126e0afc49c857d2f4e4594401835303a6502c29a85110ee23a3c71a91cb045a4dcc3248e02a8173b3448989332d1e24ec2289473034224c449b82bf130e24e42be97a722ca3d7440181d323aa110cc03940b122624cc49d81a9035660a4b4788032f4e15f4a39870f1efa3be48ba8f232e9623141ff90acae9706844989473127611449d291d31e763fc40198737099258caa05d595281649cc44b8779118a1f5cba585170f4638d49d28f232ad651c484c9526afa716b449c857d126a3cb4483968f10061bfc49d891312665e9ca9c8f5d11424594a8281a1126206a4a39845103a63df4be994d7014a41fc9b9887110ee50e4967857d122624cc0d0893128e616248ba52cf9df2144474791cb276a4b3c2648deeafa75a3c37f89351efa241c4018937088624ec48989332f4e22842be82bf034224c4a3997d31e4604ccab594251df24a047478fa72396199432593b512161f2480957d39276244c49997a70afa24dc15f81a1126251cc22897d302be53ec9858fd7076e07bc99f944b1e3e5eac8ca94ef1fbe4d5a761c9311f363b0cab954398dfe54b448587e51fa650e2940c511126e506c8a5928123295f4e37f893b122624ccbd388a1034224c40d5898728e6114444b88c511764e947f397d3294e4af41db8f11267d5f4e450857d112e42e446296471fce42dc43b8fd29bdf53143408f509c07380ca774e35922624cc0d089310356261ca39968f1e76529c01993b12b26505cb1952a5926e24ec4898933130e61dc15f845123aa601c95289392f4e54e47ae8443281624e44509680a817244c49981d306a606ac0d4898702be567c7de940b257a41fc79d83d900664cfc9a48e3b23114f36267909927e65312b19d3411f46472ac2fc4c90ac6531284cceff21325bdca269372a54b244c499893b035206acc14968f10061bfc49c857d11425e9c8b29539088651cc2288f2d254a1c3cb958535284a242c879917503a63c8cc2f94fd111258cac2fd68f122624cca96880312765e9c2be81a1126206ac4c38451112e42e446293a51fce3ceca5383b710ee617cac0933f1e223f4ac3bc93b12722284c3b92d306fa5a02c12c50b304961de4898933130e06a40d5893727421f64c3b5013896640f271bc913126606ac79d94a71dfe422c722c57d122624cc0d08931130e51ccb4785111d1e074c8e595932762505c9da53a1a742532ac3bc93b122624cc49b898712725e9c0579877126a1bd41a288a10afa0afc0d0893128e61144b4788031c8a38dc8098819103650949e6968f126e244c4998939034224c4c3b893510061bd4a398eff21161444a2c53cdadee08b49b993cd110e43cc9cc85112296566ca268e3522b21aa477e8f0b03a637ba9e6d68f1272206440d94251006244c49989350dea24dc15f81a1126251cc49d84511efa422c288914b2b3638d483381d32b264f346f794171e165f4a809ce37122624cc0578e45261624dc15f8987127611448ea844312725e9cc039877126a22842be8f2f22ca3d74809822d26e646a41db833726de46fa809ce450b5a244c4998f3b1dfe24dc49d8987127215f445097a722ca5414c3b8935057e11448ea8f2d015e1bd40d089312d1e074cac993b1100624d4450857d034224c4a3987df0f9a3e6c8098eb91f9e527c77e5013834224c4a39956b1df21444a0b90129f3719247cd4e379c8a5a3c401893b122624cc49b8987127202bcc3b89350dea0d1415f81a1126251cc2288517268638dcb7b937327f6206ca12928f0b66221c879981f2732452c0e9935b1c6a564c9d893c71e166124824528fad1e24d49a1881b284a244c49981a11262145c05786f5126e0d1445082bf28e63df4845914b1c6a3fdc83381d32b264f1c9e69049251e5d74bbb53fb927624dc15f8451122624cc4c38e372dee08b472289392f4e4754c3b857d27f646a470498650b66403a71bc9131266) (ReplayFast.packedGroup 6 0x24cc81d893129de24e44508811217624d471686ff2d1e200c8d993410afa24dc15f8913126651ccbe9947329de42ec49a86ff2d1e200c8d988b72dda5aec48990ef20c95f4e8ed90871e5a4c540e995f302be5f4a81dc1d323bd42ee49c88a10afa53bc408968f100624dc4898933116e24c415f90bb29ae029481d8933015a0294a6b8939114215f4408893712620afca398f3b1e0a427449b821506a60afc21590cd05fe46aca1b509da3b6421c8b2886310d2219485a503ba782475cbe096ed22ca5b94b6a90ef1216613c75084c90cce5b7481d9536a17742ec49c88a10afa53bc4088937057e244c4999473213a1144b768913126606ac0d49473127222842be94ef10221bfcb478803126222dc483890b217a50dc0af8fbd294e10acb768913126606ac0d49473126e0d4c49c8931057e5a3c96094712b265694795803d1fbe58d4afc8f3b275a211ca4754a7adba6024b428511238e074cac9509da3b6421c8b282bf122624cc8ed90870afa1bfcb47880329de22dc4989561120e242c85e91cb03a63e8c01996f71e0a5094be9815f2b264ec496090e2a177244c49981d323bd5b56499986302be546a750c86510c6609487150b58dfe200c45b9561120e242c85e91cb216e3f4c85a84f91d425b5285ad0b5217557ce49892c11fcf074cac957d39142204445b893128c65a548799593302950de40886ff116e5722a42c931100622dc37f90bd236652147f996bb0a1650dc8d754ef921a53bc48989332a865f4c0f290a92a3605747d48fe6afa75f4c48989331276550cb4795f31262427422894ef25a63ec48eb927f22f25ee416894a72a3643bc0f6893910fa222c44292d32e8227944858907127611442be881b1032422ca3d94251dfe3ea4a7388032dfa133c72e937f1e7a451c3998ff11da63bf4aad906125f621ec3c48f6b2e0618c42e194d2a13b24c449c88a12be623a42be89131266550ca77893b2f723f9c16894a72a3607b487782cb0eda5a3cba089e51216241cbe9880321ce428ca82953921e65354781942528f63be4b7e9341099e1f8c3c4909d26fe199473c4fe7a9de24ecaa197b908a2244c499982320fe074c8ef57d3a9de24ec22882bf2a86244c49997b9304641fc0e991de9d0b0d84188517588d2110c8494f1983de3c62a25d44b126d57ce49d95f312720df445092d32d01512e78f944b23294a863f28fd2abe72434a778937057e24ec228954323ad4a36bad928d2a253d562678f3ca9df53bc49c4f0d8ebe3c32c38d48d28914cce499898719ba5574921921b1ffe563490c8d5b2d1255fc8688ca72e7e31a4b33944f18a953be2d694eeabdf510c9a354ef922624cc0d089310352261ca39893b08a25a3ca7795ef2e8223a49ec933325a6206440b881b211661c477f944d1f523d52999c9131266068449895ef11d215f4b479741114206ac49d9333255a439c77f90e8a66751cc4898933034224c4af788e927b25a3cba094ef114215f449d933308164414af9944d21ce61c2999d473122624cc0d089312bde23a49ec968f2e82228449d84510dfe4ccc48989330afa53bcaf781a112625a3cba088e903a6200c37f947327b2228449d845121ce4a8443d887110ee5134264987122ea3c8c7428ff123a653f4be952a1926606ac0d4898728e624ec228937320fe3ceca5392bd1dfe502477c92a122ea593c7918fe6a66724d499986ad1efa566473090611e7242627aad3732ded42667f8965cafa72314b274e85914215f4b93873711763a2c85a8e851fa6172a7f3c8c51fcd57beaf792d3102e5f4aaf7c90d12765f4c450837d2d0153be45094ef102e57baa77d4ef11d2244c49981a112625a3cba088a10afa06ac0d4898728e624ec228909925a6206440d908b30e2509477f8fa92dee4dccc10915926823d748e5877d0f123bfc37f8f7d126a3d54b7e50999142428aa77c8a129de205caf754ef91425f4c49d92d306fa5a02c3bd7e120ce2afabe9c5ad0dfe5f4c49d8913126624dc49c97a7114215f40d0893128e65a3cc3b882729de61dc37f968f126e24ec4898933130e24e4be988191036509415f845123aa06ac0d4982903a642646fe88851dad4266b4788030dfe24ec4898933130e24e440c881b284a5e9c2be82bf034224c4a398451211661c426790991e7a39bc324803f239658cc750978ea9df24d47e48f7d211653bc205910510f251349a08f74a9df5a3c4898933034224c449c86ff126a3df48458511104e22847e4880312765e9c2be947308a253bc27c8e8f289a4dcca2c8f3a9bfb5a3c4898933034224c42888e5b100624ecbd3857d126e06a4a3984511bfa549c7478fa72396199c3258649276a132471a80a520fe3b0ca6293730d0221c47a84e3586a624ec48989332f4e15f415f84511c6a08b470193729bfb5a3c4898933034224c4288893706a606a4a39893b08a2452cacd8dfd20fe4dccc2296109bfb5a3c4898933034224c4288893b2f4e15f449b82bf28e6114471a822d26e60854a378dfca9df472ca9486492182221485d5877ad1e200c37f89371276244c49989392fa6206440d9425057e1144bd39877114215f40d08931035251cc8ac8f5d29de4a9449b893b122624ccb4781ab035260a476a968f122624cc0d0893128e624dc49d89392f4e5f4c2be88a122b253bc0d481ab3052)) (q (ReplayFast.packedGroup 6 0x399c73598392cb65cfc65390d1247e58940f781e1037a2abc9468f852fd6490cb3e921b234a3ffc942952ea8df50044898bc329de24cc0e994871666419c55f8f8b126e24ec2288b7f1712401462a82bf30464f040d5984b18c231a464f987724825f74bab97df2b5240a48189811246e0d4c01e94732566110c49c97a7300e34b46a181492d1e51bc0f781e1037a5534b9f8ca721a248fca9894832486486c7ff958d2432356cb44957f19ba5234a24933f2c620f9482c546f922624cc0e9893702925e4c7eb56259e0e24cc0e99487126224ec22882bf0292419c7eb92bd29ae4dcc11694171c2a5a92a98c9311e12192479b8fbb1e46472ca6c953f02fa54c2a00c9131266074ca4389310cfa5a3a880ccbb19664404a0058619e12580cc309624a9f3312c49b893312764acc2218d631a5a24e422882bf3046074c0a492bd272e4dcc66e923b1aaa429cb0194f928de37540c680372e1205cca0192651ec960ceb478803306622f49cc5833927624dc9e09473122624cc959844312725e9cc038451057e608ca7781d3290e24c40a49833126e0d4c01e89391276114415f9373042a52f470a827522c64aac7588fd529b246f46f291951fbe5202c19cf3b234e41fc0f781e130665074a0693af02f63ac482c953f237a0f94a6c9474a017450caf2946cb06707bc49b83531276114415f81d3029209d413891632e7a05d40be98332f564fbaa3bd477282d441e8d98e7b220d464649888f30a16464432492091df15a16a12981eac53614c1818cb2a8eb3d7435493412c0b5e8cb02944a9bcf31844898bc31bcd53be37f9543122624cca77947503ca0684a8d816108ae58a40ae90a91f52243445c90b0a8eb53bc49894752d1e244c4998939102215f447488a121ce428c43188652e825a1480592ef03a6563c0af846d2762142c8ad90f32ac250944018f55099e5064a6289070aba61aaac7c9310a165d0487995612b1e242c43288632faa241c41f884127e6471490387bb30d538be3ff8e2e9e4f24c428b88f71e4d618e33891c29cf739ec4984f55aac2456ca128f54a8eb244ca3a94ef126607940d0962912660684c318938a8eb2434a3a51f5914247d278cc40d1e3151d6a3a9355122624cca7789392a8642ec1c38389116e4b4cb4a94d4a6ab53bc85d92d3116e24e437f95c8a8eb244c49994ef126e51d437f89392a8622dc85d92d32d2a22844989561057e5a3ca3981a9035610b49aa837d07a20e1c83e907f2ff63bfcabd89350cfa4b0480886c90d463f24bc35355a9de1bfc49c90bb116e4b4cae45011a58200fc49a88031262244ca128ef90a2240449aa8fcf282e537c06593b0af9b604465997cd269951d6a7789312ac242ec9698937057e244cb478933116e24e42be88a110061bfcb4a954328ea24d41a998152a3643bc0f6941306fa0e1c1c496e920fe5fe4c0495f90c12554c77b5413927242ec96988a12d013bde40194251dee3be2afcc931258224e49a092bb1e563f7cafc58098dfe200c45b8e6930121324a12984eb02b51d449a8913126653bc49c86ff2d1e24c448588a10afa22dc85d92d3126e06a40d5981507a20e1c1e0907d20fe5474019951f1eba504c8b4948f2fea459c777874f0ea61d54c3592dab02b24e445090bb25a65a02a3ac913126653bc49c86ff2a8622dc85d92d32d2a5a3c4018931114215f449b82bf1c5a46cc9a09475122624c449994ef12721bfc45090bb25a638b4b47880323664d04a3986ff100624c433e9553302a616aa3ad51b21de07b4a3a8387071241fcbfc94072aa64b52a03c931280e5ef4b5d54759272241c498890b114215f445b956128c616cca3a92d5302a503aa3ac80312721b24351947522ce1f5c75050bb92722284a778811122624cc85d81a12c5247c285dc90d29de244c49990bb08da24e440888a123e142ee49b8913126642ecc0382bf29de5a3c49c8811114240ec8ec91d72f82110cb76844f22ba3d74bd888b929dd5ec6b4a951b03c25ec49eb85ad2c9d4f5e49a947d126e0d4c9eb90852692512c78f8361018e465abd8c939102222842be916510c65414498890b2ac2241c79694252f6207b487789310a22182476197a92b7d5ec6a2d8ef8a07724e4450857d29de204449b891312665a3c49890bb1216558415f9473035206ac81d8913126624dc85d893929de20440d581a930965ec4b768931114224d471694732d1e40acadd96272d1d56ee33e94552b763d2a815d4ef20565a3a81dd84b2742476c49a90871e5a3cbc37a89072bb250947ae886310ca40ecb4a95f3015a4e44bea90f30a2242d495d84b32fde4afc8e6867130d63a3c96387f90fc142d632496d589f24732af9c935120e1bd44508931121657cc95d84b32d0a5fbc2888fe792623f9c95f57efafde24d281dc935120e1bd44508931116a20fc4209471257612ccb428511239e5fbe3229489258e449abd8c8b929dd40ae37a867d2056516cbd89056a52f32cc65392972fdd5a560af9694a177550ca7788b7126224dc15f89132d1e24cc40186ff127220442be90bb126a46cc81d94d7014a02b4b6a8937126624c449c88a1102224d42be82bf28e63cec78290b528e61bfc4018935236622dc49896ed0cfa5aea85ad1db210e4594c0c886310ca42d2b6ad1d923ae5b5479696ed21de4b54b5d503b9226) (ReplayFast.packedGroup 6 0x4e026ebcdd71bb6062409983b31c2a47ec1da8e17018602fc7ae916f2895568eaa1893708a20afcad18443121a4752ad1c913126638ec0e991df280241940f29473126e5a3c87792c112725e9c98a8f0703de052498582330816114415f95a3287e3f5478f8133076a0ecaad1c913126638ec0e991df280241940f29473126e06a4b4790ef258224e4bd393151e0e052444f893112160afc22895a3305207bc98582330816419c96f8fd528863f9c73e935d268e3c4c7c99126a5bf3c1c49c8ddb02660ecc43591fb076a57643518f1f0aea510ca1294169c77550ca00968f122624cc40191b303a6521c498893910225e9c44f92ff1c7623cc30592df28e24644429884d1cb938eeb4789131266074ca4389312802114449b82bf23ae51cc33e92c0a803550c37f9400a36341fc875582992660524c2595bd27a202ac8755401921a50028ccc937057e24cc0a481d32c2a0f9401e8f17261641940f797a31e3e3d748cc972ca803244c499893b08a224dc15f9823280253341ff837d204a5b04c0381ab305243e41198f19233a3cd489e90c907b60ba417697931266074c0a4930b20ca251c0c091b106c238ec1525829b05224ec4898933126e24e4a0082bf08a2608c81281ab305624d444f947306fa0ffc0e994871262419cb47880330760afc489893312761144c1181d3290e24c4833968f1cda39bc2858f371e464e94b7b907f00624a4c2ec929ab07760ec6a98d552792520cbad88791f9e132418d807722723fc4a7e94431e46451c810935d29ae4a8c87d583b922624dcbc98c9f12262f0cc3b94ef1666419c55f8f8b248224cc0e994872fba5d5cbef8937127611445bf8b89200a56a48149031057e608c81281ab3056312cc0892371a5a60ec65390d1247e350c921893528e60df4c038931223605249e2968f261641940f78f9707fe38241a29181289241ea7cbccdd2afe5a246ad98691aae351c69a955919764a1465995331f2e59f287dd0fb224d60a6489893303a6521c498867d2d1d500664f8913178661dca778b3320ce2afc7c592411266074ca4397dd2eae5f7c49b893b08a22dfc5c490052b5240a46968939057e608c4988d4302925a3c6b1940125a60e048d394d520fe43ac87781ef03c251cc0d5842d006260a4a7789131266052449b82bf12761144c119401070241fc875803129aa10b48d381e103de43bc83381d3290e24e4498968f113e60cc8808f072732102c11995a721563f547ae943f28864c5c3e59416a733440478394ef122624cc0a48937057e24ec228982328020e0483f90eb0062469c87781d3290e24c4833968f100613243a1939925261cdc46285651fe2569cb529142b05324d46268f1706a65854c148f4d2c720f946308f1f2f46200ca7f91991eba086413782771fbe54fc90596a7275a503463a935f11ca238426a818503025d4c77d917f1c1e3fc47f2948f1dd23c44a2488bb2c8e252466e8f2b1d8e3954bb45101993e244c5e1987729de2ccc8338abf1f16490449981d3290e5f74bab97df126e24ec2288b7f17124014ad4902920620afcc1194010702469c0f781e10292535421698331896604491b8c5520fe43ac01881ab28e643bc6b18d2d127224c488d8b951a864f14b4791012742102c1198cdd2b4e5574b0b889f25a63cdc2ea85db2c9d585ea41924330a6486c6598fff2b1a48646ad96892afe434465396172cfa609cb8f5101993e244c5e1987729de2ccc8338abf1f16490449981d3290e5f74bab97df126e24ec2288b7f17124014ad4902920620afcc1194010702469c0f781e10292535421698331896604491b907f21d600c477f947321de358c69689391a865a3cc1d8ca721a248fc880968f1006244c833893303a6521c49b89311cda39bc2858f37252657942ec9142a203520c921921b1ffe563490c8d5b2d1255fc7b8910119b960ce49b82bf03a6052478b961504f20f94bd154019ac6327c4898bc330ee53bc5999067157e3e2c920893303a6521cbee97572fbe24dc49d845116fe2e2480295a9205234b449c82bf304624c488d8b951a8640c4b4792b32782110c0d59401122624ec49b845130663cd4bc9818320c960ceb478803306622f49cc5833993e244c5e1987729de2ccc8338abf1f16490449981d3290e5f74bab97df126e24ec2288b7f17124014ad49029206245dc91b8d2d306660ec65390d1247e312cb478d6310064f04a3992b3088624e4c038931057e05249e294f921de07bc0f081bd28de142c79b96f9122624cc49d8937278253bc64f8bc330ee2ccc8338abf1f1649040e994872fba5d5cbef845116fe2e2480295a9205245dcc1994f9037a07840f790ef3076329cb47880328e64acc22198071a5a24e449882bf2062052428586491e6e3c8c70e923721a248fc62594731ac6350c49d893703a63bfc6f19861248648ec90d8cdd1ffe563490c8d5b2d1244047b84e1da1d63c141168e1d1c460fe40be96050aea4d3ca129403228e0fbc267925b303e46fc93356f99e465be47378e6d0062507426a900b1d355be687596f9274a0ba41fc933f28923374c30923aa8df3e2c5bf8b89200a60ec6538d631262446c6a194832486486c7ff958d2432356cb448f7119764a1465995331f2e59f2a00c935189a00f41a9984b18aa60446309237100631a4a00946f1cd2))) (q (q (ReplayFast.packedGroup 6 0x6146b448d6330a13a1648695431d0a4b4ca0089372062327c489987729de2ccc8338abf1f16490449981d302924f14b478bc3290e24c45ca97df2fba446cbab986f015e02b405594d719ba41f495689391a5a227c71696cd210e10b4c0c951b16fe43bc5c490052b5240a4b2d90731a82358c48588032d42241cb8f8ea12cfa5ac462b8cb32ff95b36a008e8525a6244c499986f015602b449c889f1c5a41cc69692ad1a8241f46b180af19ba2f0cc3b94ef1666419c55f8f8b2482074ca4397dd2eae5f7c49896cd126e0afc8188c9f02925a3c45b91f919663baca8d96c9212607bcc1996ed18965b9455794b12cb6485c6ec57fdaffa614a6ecd029200a6044c294eeb815602b469692ad1a8241f46b180af19ba24dc15f9031193e074c0a497b5037a3cecad48eeb1c3e376481491c1230e53ccc29831b255e60440b98c4b1f3e60cc707916eb0df5b3474292d3280224e4696889f1c5a244c49994ef1d0a074c8ef986f1ac6500483997b5178661dc5999067157e3e2c92094872fba5d5c64f906503de0524985842d3066312cc0897df2b5240a449b81a903564e8466e968f1262564ca3992c1086240c44018f27196651dcb4788032802244c49981d312620524ac98e85126e0afc833839f255a00c4abc8297060e3c7495f92a3252551de6a09852b0df06ac0d4986e9e4f24c479394e511ee145ca3b8efcad9b3a149699401122624cc0e9814920ce5a3c40188b72366550ca4396cd126202b405594d712164ab449c89071bae421c21693152a36142c87795411d424b0426795a3202d375ea0088b7122653bc49981d31d0a550ca4389312d9a02ac05692ad127241cc6968d4120fa358c64f8c6122222f0cc3b8b3320ce2afc7c597df245e40a40578cdd24825f74bab968f100646cc49b82bf2062375c489893303a650047429543290e24c4969968f2dda589cb6e4dd7a1265ed48bb9853196623dc6eb55a38d924deab66c91329de24cc83281e52d1e500449890ef0292200c8d988b71d0a4b4c0e991df28e610b496096cd1e1624e444f92bb2e4a482c7ae90ab2c560f042e894629d0b550c486891312663a1405789372b46535c05580ad178661dca778b3320ce2afc7c5924103a6521cbee97572fbe38ec6a09401057e327cb478b7f17124014ad4902920964754b7b91d72b7a51cc6259811127241cc6968cdd206208a46e9908712620afc401867d25824c5471794171966510cc2982e12c25412ea00891312663a1449c88112d1e568c0e994871262242cb7694d71c7605248338803116e412ca39951b21de4534b6e84c9282e531431885610ac64be481f504bad1e5004489893329de3a1449c8811113e38b40e9948712625bb471d88b72dca596c49b95a31006242c64f8bc330ee2ccc8338abf1f164904bee97572fbe2dfc5c490052b5240a48398d2d015e3374a6b80ab015a446c5ca8d41206205249e2904b122653bc49981d3290e24c4b768e3b28023a1449c8811116e5b94b4789372b46200c44f8c9f178661dc5999067157e3e2c92097dd2eae5f7c5bf8b89200a56a481490731a5a02bc66e94d7015602b46a090310352612c62598112c4e5b747e784c92cc253143668e811966457cc298f5d2c25412ea8d97c121de412cb508f4b282e5c7c26485172cfa53146598c570ac23a04bfe98531ac65dd48af91271eba4b1cb779390a29b22dc40188111216142c74d914d0e5a156c2ae91b925f3241c80e4e85921a327c4898bc330ee53bc5999067157e3e2c920893303a6521cbee97572fbe477cbda95a9205224dc0d595a30352612c625981128025a3ca3989310292564c960906503de4c2c71d8d41057e24e46969073113e20447429401122624cca7795a303a6477c49c8811113e38b4b47948712620524ac994732dda3d2c97c9073126e601c64f8bc330ee2ccc8338abf1f164904bee97572fbe5ed4ad49029206206ac0d4984b1896604491b8c552d364e8466e8b7f20ca07bc9858e3b057e22dc8258f850992358cb3094cd233a43e486486cd07b641ec7ae8f1f06c2482c42395c49d0b4754843931530320afc8ea98072742337481888b71f9e1324b308ff10d9a32ccc298d63233a43e4864907b05c23a1291ecc692e7e329c86891fb24793e1640892f918964b04498911b172a350445b904b229e5b74b2d8aaf09923e14bf59661287a1b3494b55a39c765004b4788032366568ca00968f100646cc71d96ed1fb1568e48689131266074ca438931280224dc15f968f23ae3f64a3989cf2b4619f479b4fd9922624cc0e9948728025a3c49c8dd7926222dc40896272db9568e49b9401057e475484393149c77550c48989332802114471d840b046653bcad189392f4e3c6444f8dd71fb224cc49c881108a224dc15f81d3029204cc1d9886b1c2a54ac1da80c50186461c8ca8443085e5b2478f4fd9922624cc0e994871262182ca00968f1fb224dc489893303a6521c498860b28020afcb478fd528863ff26ebc913126611440e9948712725e9ca008937057e5a3c8eb94731fb224dc15f8e3b0466244ca77893303a611440a4840b2b4624e4a0088112f4e3c64c0391d7037a4acc2218dd729ae5a3c49b82bf0466244c49981d3290e24c42288fd52886419c9c04fd992623c1c7ec9314a3f732ec8fc8cb29bb761ac75053818cfa) (ReplayFast.packedGroup 6 0x24e447486ad113e2044af3977f29b24aac13c9665257a41fc79d96baad3b5a3c48994ef126605248fd94d701564f4401e81d31276539c2288f4304665d2484390611eba09e449c9163255653648de97111d62422c445969ca367244c49993d129de00f48fd81d302924194875966512723d7413c88e9113e5cf4955817d02ea5364af3908ead7705d48cf5209a3f6244c49981490fce074ca43968f100648243b682d113420b2c16795812a5a5bf487594b921de14dca3996bb23664b0488556bb9b9647ec489893303a6521c498968f2e8224e4474908b2d754826b4789131266200c904891320ce24cc0e99487126247ecb4787e7100639ec84389390d5a227c8bc94d72a5a4514483890b099e5314bc991b310223f4488593350e7e5d928bcc9391266074cc235209993a47ec3f381d3290e24c48339107210e482405780ad2f1a535ca968cdd19661d9c483890b22f246cc49c910b0d5a227c27f8eab2e0e133c96b5179a10e5a3c48994ef126605244018bc330ee2ccc8338abf1f1649040e994872fba5d5cbef9245205200f449891fb1276350c22891792dee5ed49b991771c2a24e469686ad113e4bec8a294eb099e4e5cc2952d79d5253129cbd83d29894826b4789131266052440181d3290e24c48fd90ed2b2651cc90491b32582442a904d4ef122624cc0a490ed085606ac0d4947303a65a3ca4389312b264194843880323f65d0401e953112721ab444f96bb21163bfc26790eb26e64bec7e788850e655aee49c889f23f61ab4a77803d122624cc0e981492efe52940be817b02ea53649d292ab04ea4eb2883d68f122624cc0a4880323f61f9c0e994871262419c8ec91d528e65bb4228893b116e242c8d991072d76142c27f864921de19c4ac99209272e5604a6b8f39099e53147e88ea90aba1c3c3a092d72ca539eeb47880323f61f9c15f89131266074ca438931029247648ea92b328e65bb449d88b7121646cc88396bb1cf6142c27f864928e243bc3389209272e56043bf877b1e72241c72e9485108e46da8fdc6ff121a550c8fd8e85122624cca0080ad015641f4bf15401ad1e50044898937057e24cca7781491d0a24d40e994871262242c969893906a600f478b906726164194876959303de51cc0d481ab085a10c496096152c720f948cc8f1f2f4623948668f5d04de43ac894920b275a3aec26a9433116e450c82692f0afc7244c49980ab015a4ab46a080af19ba24dca778149126a535c64f8c4d2fc62f0cc3b8b3320ce2afc7c5924103a6521cbee9757296240a449892d3280224e48398d2d06a600f478b90312d1e358cc0b842d0882546cb648b7f21de07bc5c4954d2c62401418a981118aa48dcc29923d196631843668e2f2e1a22dca3e83612f0e157c8cb58179ac6244c49980ab015a4ab40578cdd126e0afca778149126a535c5e198771666419c55f8f8b2482074ca4397dd2eae500449c90731a5a3c5c8188c9f2d1e58541f29817212602ac05692ad1a8202bc66e8c4d2fc652c481497b53022614c8fc8cb2a127546cb64909324e20d840f7893706a63c7cbd1919b04ee4de2c0bc937057e244c49994ef03a6358c6a08c9f189a5f8c5e198771666419c55f8f8b2482521cbee9757296240a4a00893920e634b48188c61120e605c22790932f6a4f14be65817ad1e244c49b82bf126653bc0a489351006074cb0a83e52c72327c62697e3178661dc5999067157e3e2c92094872fba5d5ca589029280224c448592d31a5a24e478b98171a8224c48398937057e40c464f97b51e76604462a8e1f246e614c91e97a3196651a4787901d2d61605ea8d96c921de5e8c7509816a5e33c7497851fb9d0a47ecaa19401122624cca7789351272204449b980720e63134bf18353007a3c5c15f8149193e61dc5999067157e3e2c92081d32d1e2f0ca4389312fba2dfcbab8b892962401481498112c5248646b192fd07c25fa47b094f1211a5dd478181a921525bfc0c88e05204a43bc0f796312e4a5bb48a798091dfa3c247ce980d2e114866489893329de24d4a00893920e6327c62697e3178661dc5999067157e3e2c92081d3290e5f74bab94b1205224dc5bf8b89200a6044b149031126202bc66e82bf0292535c05698071a5a0d4c01e8f17243256f495e96f721de07bc0f0845128fa58c46a0831506c2614c8cb8cb3022a5c3290cc913126602bc66e8c4d12262f0ca77893303a6521c5999067157e3e2c49b8b7f1712401462a8c6118d25a3c6968c9f2fc661dc92097dd2eae52c48149031302248dcaae8b95280224e483993c519664d9cabf950324363ffcac692191ab6460c69a95591976329c5578de6a78b244c49981d3290e50048fc968eac5302bc66e80ad1a5a24dc1a982bf2062074c0a491d923aa4accb0a8f3b1a820f848668d632c5147ee7429543193e24d462697e312262f0cc3b94ef1666419c55f8f8b248224cc83281e52fba5d5ca589029126e601c78b8149261607bcaa69401127241cc6968353007a0afc81881d32d1e477c0d481ab2f6a60a48bb8c5518c248dc634973f194e43448fd923f1ee2540c9e2963130e23374aac8d352b56356cc3498571aae48646a38d63305635029e2c93703a6052495996151a820f84c285631ac62251c1f2816ca6974b044988939102241349a588f709924aec7a58ed929d9)) (q (ReplayFast.packedGroup 6 0x133c9bd51fd899247f47e85877922653bc499814923665a3c4019531015e47eca6b890b120e3374056893911d2074ca4389312e822f0cc3b8b3320ce2afc7c597df24825f74bab8c4d296224ec6a1845130460b3c15f8fa9257a3274781813523d240a45bf94d917124014c0895e31ac62224a7e88811fe2439c9a555e3926607840f788031a5a24e449a95e307d20f9c1f290e72ece3be4267916d298a32ccc1e9852b04724ec2288d43122624cca9880af19ba53bc0a491b3126a535c05580ad189a2f0cc3b8b3320ce2afc7c5924103a6521cbee975718c2597cb47880323f624e44748d2d12625d04bef94b1007a475cb7b982328e65ed4782937325d25ffc70a8d632ed23e6c84d94ef236624d46308c4d127611448eb97b518aa31a448989332a6202acc1192e91ac6074c05696f7178661dc5999067157e3e2ca4397df24825f74bab94b12cbe5ffc5bf8f051a865a3c05791fb19ba24e469689312e822e54bc98c9d30222abc6f38ca721a255fcb448e511976619c659534b9cba3be2af1c935126605240bf973c9f373e6c74d85752bc55da6489893303a6521cb47867d1261426e9e191192eb6426cbb45531927246cc489893303a6521c498814920ce5a3c876959328e654c440888b725824d2c45b89391022242c49990ed28e6074cac988032dda1144b6e84c930123f442c6875129b6241cbb5534ba696337416591d529de244c499814921da51ccb4781d3290e24c4ac992c1035606a483281ef261624d440191fb20ce0d1cc2e948d30e24bd41f483e707ca4b244a39727270a392c7f895eea6975a3c489893329de074c0a491b3126a00f48fd893911d2521c498959321da51cca98934b258222dc408907312162f0cc3b8b3320ce2afc7c597df24825f74bab8c4d29623184b2f97b52ffe200c696916307d20f849648d63120e60e4b939769217a3504427885323a1458eb478913126653bc0e98149236624d401e91fb127223a4a4389312b2643b4a39953126964b0445b881120e6242c5e198771666419c55f8f8b2fbe4904bee9757189a52c4630965f2f6a5ffc0d581a920ca200c696973d255606440be94d92e4a59fc7d696c71ac63bf4bb484c92e4e35047e8884f10a621243a894db22ca2274bb5553198c246cc62694ef122624cc0a490ed2f6a2f0cc3b8b3320ce2afc7c581d3290e5f7c92097dd2eae52c4b2f97ff035251cc832968f1262564c8fd893911d224d4ba0803d12761144a9891631f523bfc845817f2d4e1a94aba51639266052487681a9126a06ac49d92e91ac61144bda81d320ca4c2c6968939007a313459991d522c624ec22891d5007a074c0a48347291a61c49d2816d07ce0f94904933ea2c7458c1f283e7127611448ea8d43126607bc9858c612ece553449d845123aa350c49981ab035207bc72c8441265a3924a898c9d045a5024c0893ad246e09b463a9332aa9b44b4aa6922b1bfe5d6a915cc612cbe3154634973f245648dc999918b05e232728b1c1ef007a074c0a491632e7a063c0be817527de45ec724912d1bfd4e960be817b02ea4e949d651b3921a47ecb4791b3308e1db416582bf0fce56d429b9032b08f46cc48994ef1266074ca43893123f60524833968f308e24e447486ad113e39ec05697410fce535cac1973520c2242cb7a88112bce3c2499a972d29b24aa495582251c9a611c8fd8913126646cc73d87e720c25bd4a77893911d2074c0a486ad113e5cd440895e729b24aacc20937d2b0602b4a43893120ce5a3cb76844f089a431449c88e910224cd443286ad1c9e24c4ba0889f28e63cec96094711e0a2104a328e772f0241ec4838f10a18b43148ec4e4da3aa3c64b7b8e4d1e0a5f9ca32943f1ce6531448391149e233c44c355061ad1e244c49991b3308e39ec8fd89390d5a227c3f39735015602b4474906703a6521c498893b08a208cc7a1906125f6431649c87e72636227c8d194d710061c9c86294c509fe3aa42af90cf2e0d39ee49c889f23f61ab4474891329de24cc0e9948712620524b47906521da564ca3987e726365cd473d8939127611441198f3520c23c8c0ba8f3702e651348de5847a366244ca77893303a6521c49891fb1666419c55f8f8b2d1e611c05780ad2f1a33743f3880329ae54b4483890b127223a4356889f1ef6451439f84cf298a60c44088ef5266960c649c931b30623dec3a0889f0d5a34b45e189331276350c22892152dee358c9b9888d1d7a60bc99a5847a366244c49981d3290e24c48fd81492d1e43b4ac994730fce39ecb47891320ce24cc0e9948712620524ac9893923f623a43f391b31ef61cf444f86ad100624ec22891d5308e56d477f8537099e43ac89f92fb26e539ee96096f4a4134cb4724822d28124eb2728d2372ab2557469a92471a8e357472851b3a3f6244c49994ef03a60524b4787e7236648244018d631ec239ec3b682cb059e54b4ac090eb02f6547a73dc913126653bc0e98149236648246b194f129b247ec73d9087111a529273dd1b31cf6441a8d9d1fb122653bc499814903a6521c498968f2e8200f49e8971523661db44d082cf057e3ea48758f3b120e242c78194e71272535c7d88ead0d5a227c40892950ff2579cbbf93350c36187480e8ef50322618a8d9c91312664f448fd94ef03a6521c498968f02925d0401e91b32d3a) (q (ReplayFast.packedGroup 6 0x48e4c3995d1277a4f7caac91fda1c2606c65d5323a1de19e49915729acfa4384889ce4122264d84b945869b0264584b6154f5ae7e4584b685737ad3660dc889955d2486486c7ff958d24725a24abf93611c824584c0d5027a06248dab1fd2852c7d444e81897cea1bf49d4b5b5729aaba4f0ac28d24330a14f0e92193c29ee3597c8979367247e490c90d8fff2b1a48e4b448f711976244c7208bc32e515adeb4d912f26ce55fc792971b1c8232ecaac9701248e486c7ff958d2d6e61cab60c2bf2d814f0e90d957f1ffe5a2491c958ca79f32ec9e7957f2d1260a490d8fff2b1a48e4c39975b27864ef2a59d4b32406315c86f5859a43a6164be257edaf865f84bf650399aba40e2c39cd5d30e53dbe6ae8f6ea46b356c81c52399ab661ca945cd3525155a6e62b969aa437358c90d5029a05248e2b07d60f24695af6b5e9234a46f5af491b5217a42e444ab90d72122255b0eb619026ada35b0c654573fae7e32a2958d2b1125557f6afe96d0af335c64bcc5825b04a24b2bbcc6052ef161c61a09870a107420c4965335a66a24f28d8c9ab236148462359210a36711b48d955d38cea574a752cea5125d45d68ba893ca7034e0449657ebafd65baa6e5cdcb2e6d601ec03893ca44f489c9224fd5aeae3e0c922521183e2394ab47c75126d1588e05b9622aa130df422882bf2b3e5bda8a9c2bf2782454c1c192ad2a120b8cb475623a91a588a836c45120da48447ea836b29ea1cbab70c93711d25b82944cd431a6e351c6ae928930d1564e81290b0a0cf11b481251b386fa5182ba4d3a32d5a5d22975d6452f8a4ce2841c93103ce114c04394f71eb2420c7d45463b0224294626550d9aa635549e4950ca8c30934a3054e787460e848f053c3a78655627accf5912593f7684b910f0cde1792bccd61d21165e62bb5ccb320624d9aa23c4c7288d59e66599678a48340c47b85667a43a599c920921722265d5cc08912f2ed63f729e8d217173d419649d88b927e95cbeb97967cad1f114404194f6ae774c5cb9d52a9a55a4f02784c9310a1e1924a9e577991ee163c33a97789d632dfc9db53d5996640c49ea4f4990d25acaa89c92d2a265d4c0f181071e914cd69568edaaaaf4a14aab5361a0624342bb0c8a52ec13d6605a8f58ad6b43bcb5a55fb9ef257ea831cddf20c55dae6ef8e7127cd435686a8ca6ac0f22f42d69606ada33184b688f46ad475a8c4965829aa06491c8398d42a9df163c45f84d3239b19f47fa53f789964fdabe2d21d2f893a963248ea5239947ee8fd890d1279521e79897dca32b24dc03b831b23295a2e4968ac1286a5a2a8fdc6ff122624cc0e991fb2a86521a8fdd1fb122653bcc14976b126a24e444f87e726324b4c47486ad1266074c0a49361266a3ac4b8894d92e6a05ccb9d8f0925525a3c499893b07060e04113907f20ca05f40ba917eaed7244c49981d32ed6550ca43576baa865dac489893327a260a4a73968f28c546c61c3838923615a3eb47893123f65d040c88939256e22dc2698f790cfa4baaa31d76b122653bc8fd8939007a60a496988e9126605240e996a727a205b41f486a51ec25a3c49894e72e823de4a3154e79266052449d94e7070246c2bb5d5432ed646cc0c8968f122624cc4019067127224c4c1488b72e4a564c05680ab29ae4ab48fe96e91dfa142c9c05593a366244c0bf9064aed746cc4898933029260a40e9893b070205fc95e51b3ad1e244ca7789330292200c83391fb127223a4498803d30524b4c0e9816d02e65a9c1f494d91c0e1a948b291b3121622dc4328863120e5dacac994d723fa3a846ed92c9137e1eec2ae9206ab27200c498893303a6564c8768ea128e6509495f858d2a4a5f628d9d68f122624cc0a491fb2e8260a449d83812362535477f90e8b053550c37f890d305146c68d88932b05324e4c1488112d1e244ca778933029246cc49a81d3290e24c4485953127a247ec474803d20ce200c8ef8933029224e495b88031022242c9e89715007a074c83381a903563cec7d48fe104525994b1b8f5d29da5a9c43592a91e124aec264927129ae53144838ebaa4e3063c0c58933007a074c832817502fa37fc3f5834f06b649c470083b30ebe3d6cadb51dfaa36477c87794d7120e3a84a768f5d1ff21db47d4947f22624594a6c96bb2a7d3fe68fd893911d200f4489893303a62044b47814923be535ca8d90ef1006419ca4389311216241c75094ed0d563d7405588b723ae5994b7684511ff25fec8dc96ef2dca60d4396887f1d365314ac58f3cb053244c49991b3126a54c4a7793d103a6052449d94e708a208cc2058fa930523c648ea96f71e6a4cb4b0082492cca61dc1f382772b42112492b8f652a7e05dcaea8361054961de0bc973caa6347ec49c88e9122653bc4998149236624d40e994871262419cb4788032a6202b4a6b9877102222dc8fe977b0eda0b3c15f8fa9257a3c0c8779835099e39749bf86c325923bf4b1c972503225cf2bbdd68f1226419c49981d3290e24c40a488032a62535cc3b91fd116e24e440891fb256e5decb47891320ce24cc0e99487126246cc49a88032a62535cc3b91fd23f622dc49c8811256e5d049558f7927c54aae489893328e647ec49c88e929de00f40e981492e7a4aacb4b819129b25c94934577baa36475c87796ed08a25decb728f4b309e) (ReplayFast.packedGroup 6 0x15f466e8cb320624f04bd38d2d28e64874be297b7289e597c8b093cb2aba604cbb5957f2d1260a490d8fff2b1a48e46a98d552a965554a418879104e4c0cb6a92a121ed43d64868935127215f4aa190f5224254e449c890d21ea550c8909779126a16b48525539ae2224dabbcc90d1226550c49e81a108ae49ec86e82bf2b5a0f4c05681d320693cde49e81a108ae49ec86e82bf2b5a0f4c05681d32069448649a86f525a6204440d893b2f225cc287ac5ad126a24e487a90a5126a43d449c8913224224c44969543121a1bd4b0e9731127a3cdcbbc893b06fa5e9ca9c893c9e9f5414b6a5779814a24c42d688a90afa5de47a795dd1df9448649c89350dea24c4b0e973121ea4482b98c935115224dc47487e70d5a5cc279bd0f50b5a24e479b9149125a029487a8931121a24f42d68913126a24e4454857d2a865154a9c90872d8224ec7a7933b127215f449a88a921ea550c37a890d111224f44898931229224b4a9c90872d8224ec485890723f616b4a2a900711c21a8c8b3961b258e1cfc8d0533ba67647ec2d688891262243449e9149125a029448995432e0a508c77e533ba6764decaee893d057e24c477e93410a1213e48e79021218643bc1e9975123915776a0893f0aa730294a9c8f5d21924dc4aee90eaadab3bf49a096d4a29324e4498961d126a1bd4454945b229224d487a85ad127244848525149926e23a43f386ad27bf3ce48f54f37a14a24d2890c93123f619f449a945b121a24f42d695431112515482a85ef22421aa43518efd26f63cda890c93d057e22a42be8f2f22ce5b0449d9121257543d66258913178647ec5a2893122362e547bb92291272587448689351152550c446881921ea24e44088d4312762064446888525a6244c8fd89312c3a24344858907126a1bd4aa1945b0cfa5094845937b25a214449ef91490ffe549ca0d914b1fee134c757514992625d0464f893525a2312c5e18b4522362e547bb9229127a16b466e8cb32f4e4f0481892b3057e08cc2288d2d16fe3cc4bee9757296249d4aae914906d65404b1e965505c603847fb51498a2219f449e8abf22925f0ca2798112ed655fcb44982924363ffcac69239290660f432484f91d4a46ba87ac92d15820294be197ed300a5d5ca5890f52e1e24dc47486ad0ebe416a87ac8111a8624ec96989350dea22a46258cdd1a5a43d449e892d24220dac2288cb3278240c495982bf289e110ca8090b305ca0c54a898c9f24ea60449e150f5926e56d42589582ae1f47ec49c881112764b4cb8797a7126218244858907126a1bd42be90f5301e24d4454857d0d5250c48ac87e510e621b49b48fd3216d603eb038efcae1f34b4560893910322234442893122362e544898bc323f616b448689352a8655d4258970520a65c3cc0750f59262182432484f923955c3ebe18bc32c8a2dfc99c57058bde5c14261970eb01f337462589350dea22a4ac18c9f168a2b04bf697c3300a5d5cc088b951eee48a4a5897cf2aba074c49680a51022350c89d8aaf296e5924b01924324363ffcac692392d1255fc9b0981b301e59f282dd05b21e94f0eaae976b278542be0e9815323e65c8c9a257979262160cbcb867d0a2e4c24857502f8fce40ba82dc9350fce4c643ed932f20b543d649a87e71f7e43d43f384fb0f354f4e498867d27a55de6498850f1cde399c8fc858f11ee5de4496959121e159ee77e86a91da64564a268ee124a6400aa4cd44f23e54cae47487e70d5a4caaa43cbc32eae2dfca435121926219f42be92c122424dec4098f2ca75719f49f650c78b5a22e48635543aa86243449e4ddfb026377cb614f59925a3d6405281e7295e4eac7e69499019259eab65d0972d9641ba823d0472d6a44da7b9c5bf1ee548ce8fc892d126223dc2c7850f1e1256449195121ac4e4b04b769120aee719f4bb9542392621924a2a815303a647ccb919473035606a48108e9d258244f478e96ed125a508ca1451e38b0617ac9f6905521de478aa67c935299e5942b42d5ff2e45401e3379006a17b24c42c788bd0cfa570440190bd2ee214443049020a77732cc81893baad9f39046ef981a9fd324b40528f591fd15aa637596a90cfa516c26996cf0d8e5a14b164f3fa3f224b449886490a1e3c2479f9676a3c743c4496537182ce0594a874f8d814a535c7c6892c9f172afc7c593711259436e49a9111193e436c8f1563790d257d28fed67d23f94586630931322c1418e86a8e4120c659f2b32c5ad117254147dc55fbae8257ecaba555f85de4c72912d7b324496166c2c97b2afdb5fb4bd952879aae3ffc7b7958c9f2b3e5494350818b6e4204bb855fb917257eab07ccb32062458488f960ea4834a149b092409b9f604480fcd2d2f9e407a8a9d6ad1d4e548c95491531b9e557a7acc1e71eb1458663096bd2c1e45849e551df98c25c6cc34553199763dfc9ea8ea0afb355fc65d95591d41376ebb58ddaaa4b327cb9b4ea1aa065a1c75058519a826142876d2431bb755fc6ed501faaba407a86fcc61244e444486f5207927234b483995031bb75a24750d21b24725634b74c9151ffd606e870981aac1724e4474960aa03f4d9cabf9850a1ab318486a4f53a55a49fa863d0c7136e3d4ac28c9391a5a41ccc284ddf9bbe39c480f53df92265e4ab33d2752cce55749b3957f2d12491c90d8fff2b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d043e49316a25724f4bda964525524ce47908abf2f85545e696903119663ddc5e19229296249d4aae893d08a22dfc15f8b331a865e4c8208feb2f6a6044bb5957f2d12491c90d8fff2b1a48e4c398d532ba2429c9de95591976606cb3e971f1c7a2b0455f80f101de4e740f895172256110c9595021a0e633748188cb318962d14498911b172a3ddc5e192291e625f74bab94b124ea557449e8b332e464104bda98112ed655fc75095591976606cb3e90210a12144488e9732a04324c42c78b95168a4084324911d24265c7a812d49923b6327c818890d1966312c8fd8b451262446c5ca8f7712262f0c91490f503a6550c66e893b1a82373c0528abf2f865fb4c0297572962407cc08964516fe4ce2a23c0a5125a19f49608efd1d0e511a6e7cd41127624c488d8b951eee2f0c914893d290e4104a5897b51b9d52668ed8c9f2062243449e82bf1966312c8fd8b451262446c5ca8f7712262f0c91489351272227c37a90f503a62cccaa18cdd11122254446949906fa5b04bd38451204a34b45bf81a92f6a06ac79897dd2eae52c4c0892752ed65574abf9289121a24f415f9543204a51cc1be97a7111a22544858907122624d444f86f51262074c8fd858f28225a0c83e9657217a4b1c422892d26820294a6d52899a865e4cb449723248e4a24a2a9253272217747ae82e11cfe5404965892d0c925dcaa4cc88d112a476c64f9031121a24f415f8cb3189647ec5a2893122362e547bb8913178648a44858907126a1bd487a8b331272550c66e893b1a8241cca08907d18c25f1485e9111245e5eccc02892d158249d4bab80a51c7a52649288b7f27965dac86d957f2e023c9492392351a5a4ef494352899a86327c6598c4b126a33745a28c6122224f2c7208cbb2ab24ef494490392cf23ffca99958d2cfa3dbc6ab95d124265c7a9c8d455272244f48ab85dca0fb24f415f8935113e24c48fd920b1c5a4b1c77e95ff284602b48d852c7926a227c37a9389262e19bc96355ff9262163c77e934128465dccaff5411912a243449e893123f65874485890712261bd40e995431eba1aa43519411126247ec2c781d321924af487793891dfa4d04a1180a5015602b4496907d2ee5504685e892d014a43c4a088dd12e463ae477e934109a2607495f51db921a24e44898935113e1bd487a95430fce1ab4b9a91db1216241c49a89310dea24e444f91a321ea1f9c356973511d2243449e891303a6550c8fd8889112a22340a996a70e7e482cbdd893b2f265b0417582f12315476ea0a85bf02a2545449d9793127a0afc0e991db070243048fb51db927a114415f90c123b550564858907126a24c437a889f234652243f386ad2e6a4c64a5f88e9121a24f4b0e891303a6550ca0a86ad0fce23a4498961d113e1bd474888110b1e393caf392ff0b7a5a9c27f8f390f363a7c899866f0bfa408430b92d8a82b5e4cb91904128e606aca0a82eb05e24ac2a0ac93b126a1f9c959979525a63bfca0a8f3909fe1e6c74f87c11ed2471c25d926f21c9430617582f123155eee2c7901d0cde5eeabb9d77312614fa649a86eb126e1ab43f388e9126247ac98b91a32a924fa48608e9309fe5c1c74f905723c255244989021257e162449d8f3906fa08b4a4e4eb9aa8651cc32f91f2a3fb5564b8f91fcabeb24d43f386ad2e7543d649c9543126a47ec2be88a9122624342d6893d21ea17ac0e995f5295e24b4a2d8eb92bea243449e91fb21ea24d42d681d32a86244ca57892d218e24ec22981a112725f2c81190a49d7324dc96888e90d5a422c41e8eb9117a4152afad1fb21ea17ac486893d0b5a242c48389350dea24e4454857d1262160cafa961d2e4a21ec49d91ed127243d449890f723f657d443788750bd65c942c189350b5a074c486893d1216241c48986f51152550cbc993ed21ea24e4498890d21ee24d42d6893d203642929f6c8bd27da5a0480390ef2e465864b398ff31fc63f340b383d530061f947f893fd035656228f6c93725a223a43f391a323da3ce4b2e921f2d263fc47729619200e2314228917ca343429449a501b8bd65c94afa887b24a543de8fd95f50b0617ac2d6890b120e24d437a8885104e209480390552c3224b43f290f7203646849688609007e3b8ca9496db1d1a3a3ca0d50f5921a24d449c857d2a8643d48909539121a244caa188a91e6e5a0287ad1fb21ea22f449a890d127a1bd449c88a90afa550c498961d2c0e5cc4c1496812a0a4e6cb20837d2d824f04bd38f2d28e63d3c78490e90f5251aaa82d1fb126a24e445498292d021bd4498961d2e62581c486893d1216241c2be9543057e54148fd893512721bd44868907121643d4498961d2e6260a46968cdd18c24444625891317862d1488d8b951eee48a49179031196615f4b888c9f24ea557449e88a92d02550c83990bd125a2b04a1a80a52f865fb4c02975724a25dacabf950329324f2c7208cbb2ab25a1c91a8fff2b1a61b46ab928b2cf254cc5bf90d72cf9541649d837d204a5b04bd394731e5a5414aec8f4f1dba3bf49a090e90cca472c25895111d321f2ca9e8eed20795266be19498b05324e449a86f523f624c4b0e973121ea22f42d6890b121a244caa1888d30525aa4b8758299022350c49d92d318c224d48888c4b17862d14498911b172a3ddc914922f0dea5874b989607127a) (ReplayFast.packedGroup 6 0x5eac8ca944b30864a647878f41224e00fc94953bda3b6312c8fd8b451262446c5ca8f7712262f0c914890d127a24e4b0e890b120e43d40e98b332a8624d466e8ffb1a865e4cb919487208252c4a3997b516fe34b49de93b91cce559c995932920a6327c47898112f9e557496589391262244c486893d2a8624d40e991db1ff65e4c8209473277a4ee4b91864929c224ec994890b120e227c444888d24160df447886490a1e51ccb0e86f528aa1e9c3d4879f2f4e51ac80194dd303e43a4746942f1dce46ba965c7a92f162064a6e53b9a77a34b4489890d127a550c87a91fb126a24e40e991db1ff65e4c5bf90412f6a2d14498911b172a521cb918d4312762ccc9dc890d127a24d444f86f511122254446939b12760df449a925328aa5e9c9658e7f0bb94ee688994d1193d444eb638c4b168a3ddc4898bc3245252c44868935113e1bd4aa18cdd3022444c9dc93171cfe4a643e58f331c62484cbad971f2e51444eb6389350dea312c66e8efd2906444c870967d1f9e1b04b318aaf158259b4c0054d1926a227c37a81d311d21f9c3af939129a25cd43cd92d326314e4649a889f0dea23a4afa53bd9a5a244c486893d2a8643d48fd89351272074c8ed8ffb2f262dfc82097b528e6312c5a2893122362e547bb8bc32452521ca588feb2e46350c49d961d1216241c5998cdd0d521ab43518c9f30224ef4486893d2a86244c0e989351272476c7fd9793208224c4b91893b121a24f41be889511121a8c7ae81ab035251cc48586f5126247ec9c897a727361ff42878649265223c43d4879f1fda400c874873f0e8250bc27c8ef2a77b4ef473395672652414c47897cf2aba5e2a9decc9f126a1bd45a28efd223a3c1c99b97bf2aa15e2e3d18c4b126a33745a28aaf24265e2cb3e981b26c255fcb44924724363ffcac6923930e65744b0193bd2c92555c55f8f46af175c7cbf5978b15821f94adb51fda6ce55fcb44924724363ffcac6923930e657448fe93bcaaa333749b0957f2d12327c49e8c4b057e40c422897cf2aba491c90d8fff2b1a48e4c399753277a554418d95572f4a2b0455f80ef29ed5e965578f46af7f312cc0d967d24265c7a7fdc93123f622e4408858f23f2539447b892d014a56bc7b9972328e63fea8edc9351272227c8fd91db0af65efc62591fb168a24c488d8b951eee244c5e1922921ea2ccc7c791db272a5e94bd998052eae52c449c93c91966243449e8935113e550c66e90312a2e16fc0a995151276350c22891a11a5a408c5bf97b51cae484cb8f967d21c25af46ef93c2aa2f244c5e191fb168a43d45998f8f23b64e54bd297b3300a5d5c4988583127215ec486893d126a227c37a911b172a074caa18c4b19ba545c486893d057e476c4858907126a24e444f86f51262550c8fd88b910225c9443485f70bea5acc22898192416421c47097a7212a1a8cb60839f28e654547bc85cd0b9e4ea4bd093e0ad6724e449a881123b621a4b598c9f23f624c4b928c4b168a446c5ca8f7712262f0c91490f516663e3c9ca97a52f666014bab94b10b0615ec659890d113e550c5bf93392c8a60448b38e6d1cd2204445c95191a8221a4b598c9f2062227c66e8f5d203e24f415f8f0b3032421c86190ab078258aaa8bc93b2f265c8c82094732a2e15ec4448895111a0df42f297a72bbd545ea8b8c9f11d21f9c356921f1ed65cd498c57bf926e23a43f386ad297e555649b89350dea56d4b8891590b7a39cc4428dec9e9320447a45319a5660bac9bb51dba3f62d14498911b172a3ddc4898bc3127258744868935113e1bd487a8b332a8633748ed893725a223a43f386ad297e4c648f5906f2a921f443b38f391ef239ccbe2985924266014aaa81532a2a24ec6a18d2d2f7e2dfc6598c9d189648a4bab94b124ea557449e8451126a24dc35688e926725914c0893672afe5a24923921b1ffe563491c95d129065c7c749967d2a02437abdfc937126a1ab4bdf5555a3b624dc49a87e70dea24e444f931920de32cc64e8c4b23f62d14498911b172a3ddc4898bc324521ab4b0e88e923d63ce4c2c97c5300a5d5ca58927521ea52fc7398eff25a21d9c7bc87d70fa255244858907121a074caa18cdd293224ec6a19555121a24f449d84510fae1f44aa48935126e1ab43f388e9113e1bd44989543111a5fdc79d822d2e763a4c27f91e125ae5c1aaaacd2d2aba555405297beaaab24f4228893711d232746599723208243acbda822d30224d9cabf9689248e486c7ff958d2472552caaa9483304a3a4c8f057bf925a19f483897bea93347ecafd968526a5476e6598c4b23f62d14498911b172a3ddc4898bc32452243449a8939113e43d4599954319ba40c48ed8c9f293216fc0a981512a2a24ec6a18d2d16fe3cc4bee9757296249d4aae912b30225dacabf9689248e486c7ff958d247261ccae893bd2ab232ecc0d967d24265c7aa4cd1db193e243449e8913178624c48fd89392c3a24d444f86f522362e5487a81d32a86312c66e8b45293240946968b7f1e625f74bab95171d2220442c78e2d23a224e449a86a30d52550c4868b7f1a5a52648ed8c9f12261bd449890f503a647ec74888b90b1e16f47bc937b288e40828e8c5bd2416211442491d1014a02ac056892d25523ceca398f0527a63de28e8c9310b1e550c49a9723208251cc81091d1258a)) (q (ReplayFast.packedGroup 6 0x5e4c9e095092b3e4fc40d481ab04b2547c9738e19117a3d9426a8de907f604a4836924c9e5f5c4449b8f2f127a11b422b82bf24f6410a797c93d23b65c4449b846d1e5e524c49c88a9126224f48ed9637102238b4ab1846d1cc5558eab18387071241fca115563927222a44088e2d126258dc2d695bd057e558aa49c93b06fa5182833d27d2a1d558e498846d23f6074c0a995ff2ac64af27facf3b300649f2a11c93123f6163c23681d302a6508c45c97c72e463bf449684c71fe93cbe8fd89312e2224dc7979793127a24ec1be88bd2c0e16b449c91db2bda11b49e0950920ce5e9cacf81ab02ce0964a8f84d5127222a40e992e72e46524c2f085c51d664c0c76994449e5f47ec45e89312c0e16b449c88a9127a476cb8889372bda11b42c78e652c6e204479780a51c5a526c9a081d3007a054c75c97231f763d5c2e291c89e5f24f41be89391152476caf6846d117e2044a8492b32f4e547c797916509aa1c3cc265711a3b65c4449e945312721ab4474846d2bd215f44549771127641d4bf292d121155c4601e83e1292a53644469710a8a7514c49e91db2bd224ec8d989390afa23a435688a920ea24c4b3d974128b6422ab3dd1fb125a029449e846d126224e42be88e92bd2241c2d688bd2c0e24e435688a922b247cc8f1947323ba4f64b3d8efd10023b4c43688732ce5514e8ed83e1007a5254a6c888d2e215f1eb5697c6a08f411c4965855993a60449e59223993a24dc9b3922330aa41ba7c8cf91303551767579188aee3516c49681d3295d5c86b909217273e4e54b8957e5927a0df4bf24e65926224b473295c110061824bb84e65917a24c4496867d2582134c73297d728b9419ea39860b127a0afc833545795825f0c5a294b727a34f44a2b9452aacf2d1471e96eb2ace60027c5cf8b272a514a869c8bf0dd62424498858f0c0a19d4b7691bb21a63a7498f86c30c96191477e92cd20be218cbb051db9272476ca5f89132a86476c486893d0342242c4838939126a3d24be594e512765e4c76d838124f652e27a4d1db121a24f40d089132a8649ec7a4954321ea476c489890d24f624f422b82bf2086312c5e191fb168a074ca578abf2f86489491497ed1d625d5ca588b7f034224e4811903119662ccc71e892d126a227c37a8cdd1d2238b489a930d2a36535c05690ef266a350498289350dea3a442de85b70fce3ce4b7e5305993e407cc088f9524ba44727a4c93b2f265ee4a5c54bf926a24dc3f394bf0d5a23a4486893d0342244c44f86f52a8647ec7a48935126e1f9c44f86f50d5a23a444693052e753d267a4893b2f7257d405580ad20fe54ec95694ab23ca5364aaa91eaabeb24f40d08935126e1ab43f388e903a652bc496889f0dea40d4a45932302a23eac96988032b6a57d426690709e9324d449b86ad0fce23a444f86f51d223d242db85bd27bd53960e9893d295e24b43ff81a1113e1bd445c881129ca3a4489a8f790b6e4c34a8d8f010ee2144c29a80ad21de56dc80a9147266a1f942e98ef52c955f2eaa1890d2f95410e49e81a12f9202b4ad657cb927a59bc49687ff2f9624ec82181a102a649ec22b82bf21ba56b41c383891dfe098ca6a9451201213549c3851321215c1e05580ad2a5a5524ad657cb927a0684be55305926e1f9c474930509fe1da43e887d72e0e24f474f8ea92cde405292ec92d100649728edc1d3127224d449886f5113e241c48591db291224d4aa1893921ea244c486893d23b6398c6a1893b189647ec5a2893122362e547bb8bc324522ccc7c78f092d7e5eccc0297572962227c66e93bd27924e542bd94532c8a395c99b8b7f2e3e59f487096c3204e34b4aae924324363ffcac692392d1255fc9b0981b2da2327ca9988e90d5a487c97d92b32abe4412a44c937224a23a43f386ad23464cac3af979b2e6a522494a94cf1f1a1eb48c6857b0b065d0c8c996190cde55bc30c91c3020a159c4964e63913e074c40891351ff54cde49e893103a6054c8578ffb2f254ef68fd9543121a476c87a93bd029a054449c85bf126a227c0a9951512764cdc6968e63126a24e48ed93371cce414c8fd89131786550c48690f5277a05442df889f02a6545449d8b7f2f26350c485890703a61a8c696912a9cc7399c82989310c92143c49e8b7f12265e4c6a18bc32c3a242c48386f503a644ac7318e5f1e0a2064b3491a72a1e483490588971fe21ea43d290ef125a23148e28f230bae45fcc1791429e132d14909512b926a4cac64f95671cce312c5a2893122362e547bb92291e625f74bab94b1127a58745998cdd22566044be7955d1e1223c4bc54f099e1251cc9bd92a91e425df299bc913178647ec5a2890d21ea4ef449c85bf126a227c0a9951516fe3cc4bee97572f26350c8ed893122362e540e98b33266e34b48899337122624349de89390b7e24d444f81532a2a24ecbc994d123b5444e64f91132c8a5f1499c5337a3f62d14498911b172a244c5e19543121a43d49de814d02a224e42df8935113e054ca8a893b16fe3cc4bee97572f26350c8ed890b120e1bd47ae86a90d5a3bf488e8d2d266e312c5a28f77178648a4a588f07193e24f47d08935113e1bd40e98b3319ba40c45bf912b2f7e60449b095512f9e55fc8a891a71ca65574b4481ab0702491cbca98072436110c7ff958d2472552c853975300ee) (q (ReplayFast.packedGroup 6 0x42bc45e893d2a4611b4a2a95092782547c7fa84d5239a24b2857d60b23f616b4b88938f23665e4c49e86ff117a581c8ed95ed06a611b48fd81d3007a0f840a991f3215e5c8ca3981a903563ef48c29577042a4d649d68efd268213547dd91c90b8a17828d9c93d271e11b48d981a121b946ce9c7960b127a46cc49c881123f6163c45c91f9125a23dc23691db2c0e5904a0292bb2a464dc479f51b3927a11b48ed904d09aa547c49c95092c814e3eb05893d08da476c49b875f271e09348d9893d2c164e3ca30915d08da24c40d0893b1f8e47ec2d688bd2b0946ce0e983e102a646cca7883d7127653648a08f5d127223a444095e6ab0b24ec1fe893108da561494882cf05a20bf4791907f2946420c80c957ca2bb24e449b88e9271e457435591fb117216b449e946112620684b05875f08da3ebc16782d12946546c7f490ef03ce56cc7dc56d7b0364342a30d38f2c16476c49e846d12725184b20538fac1624f423691fb271e24c40d08faf059e0b44a51951b21de079c8f994d529ae5b5a9c7d60b126e1d7c49e846d23b647eca83938f03a600f41f0815323e642bc9f897e9292a542c0d481ab1c3259fc8a08e431eba24e47b288e9025241149258df71f7d4e3e8fd960b2a0e24dc49e846d2a5247cab05d711127a11b48ed960b049a4e3c1a982bf2b7a601c92991db271e24f415f960b2b7a24e48fd930f08da3ebc49888112492059c9b898032dee24b4be096ed0cfa589cb325249a3f6476cb05938f261e24f423682bf1f5e24c4ade8939102222e42d6945524fa542479d96f72a364924be096ed21de457483295b91d9613449bd525392765e4cac2925304664f04a8484511c16600c019905d28be45acc168efb29760f646fd836106d24e329c7d1db2c16093449e846d126e4e3c0a990c8a71f00f41f08153236652541eb893b29b24e3c0a991db08da0f8401e949529b246cc49d81d323f624e447495af23f6476c2368153049a0f841eb893911d246cc49d803d292a53644088fad118a074c0d081a9263a3d74af3956d110649f479d8fa91e0a57fcafd9685271156bead7892d2bf62204873538f9262068422b938f1f6245047ae88812bcd43268ed893d08da582c8649461127543268fd89372c1624f42368939114223a42be88112bce3d74864979d126206847ac938f2a3643bc0f396652b67200c269937eaf3b24e42be88a12f3a47ec8ed95fb125a0294be3527da4fa56cca8f560bae2224f423691db23f6582c15f8faf2d3224f4236960b057e3ebc498971123b647ec37f85ad117a24e4b60858f1cca242c4088f17200e4dc41e183d5042a4ad448391031fe23c6c80e87f70e9e400a78bd7112c1647ec49e846d057e3ebc49885ad0dfe601c8ed8e65014a11b401e83e11e2e4e7487891f31ba207c40d481ab09aa59fc7de8e39042a4eb2b60d7112c1624f423691db06a624ecbc996c12a12096401981d329c60bb48c5569983a600f41f081532fd2542c37f8e2b1cca24ecbc9950904b25a62715c15307c200f40e9835308da0294ad797db035206ac7de8e2aac1724f423691fb02a6582c0d097c92cde546ca6b892d21de200c269925d0dfe22f444a92dcac17582c0a981d3126e24f423691fb0dfe22f48f191fb117a1bfc49891db07c200f4a4a94d902a6542c0e9893911d211b42c78e6510220294ad78fad2e4651cc0d481ab27ee59fc9a0931d23963d747dd9716a3c724ec8f197f723e656bca8d952d29ae43bc44a93d8a3c7476c1f0803d292a53640a98937127223a423681a9035659fc98e8f5d111a220483a560b927a11b48fd960b03423ebc16782d12946546c87781e7125a200c37f85ad117a5a8ca6b81d32069582e49c857d126e23a449e91fb1262582c49d84510dfe241c2d688bd2c0e228449e846d03a6054c8f191dd23e6546cad794d72e0e43bc9ec5529927223a42be88a121ce581c45e85ad120e1bfca3991dd0bd6160ca9485e309f648c29ecc7c72d45477649c947323ba4f6477e86ab1da64564770887310da417c801560b926224e42be8937127a11b48fd94ef117e163c49680a5120e16b4b03961d1142582c4858811200e428c27f886510c63f0c899974f09a237449f84f2f9cda41ba786cf0d126d5c4637a91db2e223cbcacf8dc9127a46cc49d89371ff65f2c49c4ffb82a6074c2368ffb127137261f0803d292a054c0e997e9126e0d4c49e846d057e4c3c1c3838923623d9483f94d520ce372482e812d2f9210b4218925f1e9a3d8cc16530f849a0f840a9803d2a1624f478b81d306a611b41eb930f2b7a601c20192bd1c3251f478f8947050e0d84a4b810b1be23e72acfc1532e2224dc49e846d2b3e0684be480ad23624372acfc9391e5e476c1f08153007a542c0e997e92e2224dc1a9893d08da24c4acf964106fa398c45e93372f264e6c6ff91891f4a47ccb91850f0c9237c4a3981a929c23edc77d8f9d1f7a0a1c7198e272985567e79791db02a6074cbf483e1007a5c4449b8353127a11b415f959f070e0e248d894d52a3e10b46f48f4d1f3a42aaacfd711126e24f47978153057e476c1f0803d2a1652540e997e908da47ecacf9711126e24f47978153057e47ec23691db07c200f4a85949503a65fa478b8e65014a4e7487895af03e206a40d58f652cfe04a4721924f1e3e539cbb1559f9276) (ReplayFast.packedGroup 6 0x924a1094252882570c7bc8f152a023d7497985832d3e3c7487e8e830ab2594c3df8feea5d75d5c7a292eb127a5f540e994af23f62d14a2a893712723f74afd91db16fe3cc4bee890b120e446c5ca8f771a862ccc5e192131a5a41baafdd2b72bf53f76aa18b7f178647ec5a28ac12fda24f4bea81d3125a52bcbee9757172a5f0cab28fdd1a864edc2288d2d244a2ccc71e9435196624dc49c88e922363274a2a91db19ba4ce4b2295a9120e242c837911f2d5a0dac9d196b9255a374c16782492e92540485995e11eba5324b8f967d2d3660dc814955d273e4f3c27f87c52ca54e7e88d8b45193a390455794b2a0df5d5cad48cb3193a24dc66e8c6122ee40a4aae906f2cfa5c7c5ac939f272a574484b9490a0df3274bab9177126e43549e78e6d1cce41bc79790df18995246a4894789fbb550c5bf8bc323f62d1456097ed127a5f540e9892d295e5f74bab9455126e24e40528907172a5f0cab2890b276e20442c784511a5a2ccc71e8cb311d2446c64e91db19ba4ce4b2295a91fba5ab41b593a3255a5ae46e982cf04923c54ba490b32bc23c747ae94c92ada5c7cb3e969b306e40a4aae96cb0b7e21fc7f5920b108a5642b65d073117232cc64e893719ba5e04b658c4d26ce606cbec4fdd920e242c49b92b720e6163c45c8d2d196623a488d8c9d178633746309177205255747ee85bf0b7a21fc7bc97232dc64b4427d8c4d2796418c65d985526f63daac2accb3126e3374c2a957f1d42561caac4fdd98c241cc2c788b91966327449b8cdd2f0248346268fdd27964d9cabf8ea12ab232ec7208e7120c54ede5bf9543178647ec5a28ac12fda5f0c9db97571f0624b40e9911b127a52bc5ca93392c8a56a449e97d503a624b4a5791fb1276163ca2a88b9014a32cc49b893911d2327466e8b45256e242c48391890b7e16f47bc972326f64b4427d8c4d1ed6561c6e75189927620442c788b91a8232cc64e893719ba4834a318fdd203d561e83790972b0d43b68ff92d11ef13eae7d597b902a25352a3cccdd245e51e4876561f8a2e1ffc33e9263117a587c26995070d8e53c6adb942525325172876d02926ce43b2840d5c110064202817d02f126d5f56a2a91fb127247d449d89372faa24b4ba09719114215f4b0e88e929e224f4228823321ce5094496867d0b5a22f4b4f978924ba5c449f2982129853abe66e97cf21a243b2befc0ad29715f5649e97d52a865f7ab9cc0a52ea65d6c27f87b303a65ce48b957df83a652babead543127222842be961d126e23a4bea875f014a5f7c33e97410ffe145c87395b7284a5104aba9299007e39cc75781d323115f7e5ca91fb17862d1456097e12f865fb4bef97dd2eae51548fd89392faa50d48ed94f1223e44ec88d8bc3168a2abca2b96452b5244bcb3e94b716fe5c7a897cd2d23f624dc88c8c9d19ba5a6c89797cf2aba47d46a189370ebe446464e8cdd0dfe581c45e8eb71f7e3134b6b957ead6f557464e9479126e23a4b8d96b71c82331c74993ceafab550c8fd80a522362f0c49e97d52c8a37b4bc28b949bdb2dfc6f657d5927a0294bc297d51a8647eca2a9435127234b475b8c4d28aa47ec45e86ff2b922064b0e8b952c0e32cc2d6911b193a24dc5e18cdd168a2dfc7988aaf2fba4874be297572fbe56a4c0890292aba544433e97412d3e171ca204dedaf8a4ce2a88cb45158252dcb75967d1e5d3ade2be893711d222f42d687e70d5a4b4475b936d2a2212c426887d71e5237b4b734f2f993a24dcc0d91fd1e5e4f3abead455117a1bfc2d697d512715ae605296ad2d7153c68fd85ad126e1bfc45e94f1125a19f4b0f92631daa200c26993ab2a8a44fcb1693dd214250943b38ecb0f9646b2a78d54329e143b6aae90ec9f7f24dc49c8d2d2b9223a4b44924724363ffcac692391aaa4f24a4188271f7e4982b67cc612796350c49d96cf21a255fcb44924724363ffcac6923930e65434b1f54f1a9e224ec05297c8ae234b4cae48938af9324dc49e845123f622f437f85ad2a52564cbdc82d1297153c6a2a85ad117a1bfcbea8938aeb35d64baf5455927a11b4a2a8387071241fca7897c9126153c6a78893d28aa0df449d8387071241fcb88846d23b638ac12683d307823d841e9837d127647ec45c8387071241fc23685ad24fa3cec0e990409ec33d84b10803d23625354be495772f8e3834a8f9473086610c4147828b125a4c1c6f94e2ba9e224f4a2a837d12760e1c1c4907f25a65c4423691db23f60f441e983c10dfe38ac37f91fb121622fc2c7893923b657b4a7785ad114224b480389072a1e00cca8f951d09aa3d742f18eef0be24c047c44e2b9ec25884be48e0d1c563992a78c93d28aa0e1c1c4907f08da53c4be48930a9e324f4a2a8939126e23a41be893b070e0e2483f846d23b647ec2c794f1126e24f4a2a837d12760e1cbce9636a9e3074c01e83e102a646c4a6a94f12e46542ca8f947329b222e426a8fb50bbe18046f096deac6f47ec49e945506fa24ec49c96370b1e24dc1c3838920fe4b4c23688bf2c0e0f4ca94949b2ff24802a2ad45523b64e3c8d9930f23b624f4b88938f2366054c0e997e907c200f4a858e2b125a582c23690af22464c9cbcb946d1daa5792a2ad0af126146ce9c7893d08da46cc49881a121b942be9c7893d08da068486e51b3a3f6476c9c791b31276)))) (q (q (ReplayFast.packedGroup 6 0x395c49b92b71022515c2698803117a4f9459989e51216241caa18d2d2fc24a7cad48cb311d224c40d08b97193a33742df85bd0b6e21fc986951b1e725094b7190ef155e54b49bf94c121c64b249058e691d123a1c3c0965b2cd63324b3a9666a21f5454906910f2f125a7c7ed97551d6a425ca12901f2982438c9728d412b965b64764917110a63bf4b308edf0e8e5fc491050299276350cbdc9029100651544f2890b120e550c6968bc3157e5f847ee91fb2f864a7c5a297ed29425d5cad48937127223a449e8931034232742df85bd0b6e222c43f930d2a36535479c94d721de52ac557952d29822dfca6c972f0fce60f483a969b189a1e04c1b981b19923aba814d0a5189a6044814955d2a9243bcae39755212e4d9cabf9689248e486cb74958d24725d6cb468b7f23f95526a8d814d234d429640188bd126e1f9c96890a52196206440d95492c19443e87786732646546c88780ab203e54ecbdc8d40a1db24dc95b88bd21d94f968fd893d28aa3f7449c94b528ae24dc474893123ea15f445090b1aa8624f40d0893b2f7216b44f28457126e22f440184d321625c44aa482d11f5654eca8d90ef2b8e4e8c9bf93bf30424f92a2bc93d1fba24b4a5ac931014a550cbc2572f972e559c4988b452e5e52d27eec939126e3f74a2b81d323b600f4b0e9506ab6f145c3ff867d2c3a56dca1294412aea4a64739945caa0f145c3ff867d0ebe134cb78950729e1515eaa1892d286a47ec0e9911b178624f4a578b9528ae24f40e9892d295e24dc7ee875f121624e4b0e88e9120e279445e87fd2faa396c304851509f64cbc7b587cb2e9e3f043cf87ad0f3a132ca9e968f0e755f56a2a97d503a6476c01e8939126e23a47ee892d014a553c8fd8f792aea398c49d8b7f120e2d145998f8f24265afcab28bc32f6624f4a5797dd2eae56a45ca8d43286a2b043af91192236327445e8aaf2dd659f4b4d98372f9e51ac1b592111a5a4494626981b214d51ae88d8bc32cfa24dc7ee875f2232515449c88e9193a476c66e946b21aa1e7486896932d9d429e7578d531aaa429cb9c83b91bfe44dc0f1912ca24b134445e89370ebe242c99591250d5a5824b288e750f5e59c479456cfaafe3c946968c4d2d9d553e49b875f0e0e553c352879d2089398eaa1892d286a47ec0e9911b178624f4a578b9528ae24e47ee858f11ee24b4052893d03a652bc919904d126e3f7488c8c9d12725f54a2a893d03a624b4a578e63189a47ec5a28b331f1e484cb5f956517865eccbee975729626044be780a524662e5447b858f2ad23dcc83988b9286a2b0488d8cdd06d6411cba28d2d16fe5574b8f967d30364344abf8ea12ab24a145578f46a8af59145579456a09b204445c904d280a132c95d4fddaa863f72af5c5bf2bd63de27eed1fb127224dc7ee97410cfa23a4bea8b3322362f0c49e8b451006134cafd893b25d62afcbe18e3d2a8e5c645a28abf1c7a5fb4be18aaf2e415c66bab97192c8a5ed4bdc975526ca02aca6b80ad20fe54ecaa08e11255a2abc43f8f791f16439cc1f8b94a6cb24f4bda97b923f62d145998abf1c7a5f0c5e194b926ca2dfc7ca5719a8aa5f5449c91fb2c3a3f7449b97412e32551c4858907168a4bac55f97c3244a57ec6a1893b09a6200c45e867d11d2476c01e81d317863d14ad492750156535c05695411d363844c1e92ad0b7e16f44458f791d5a3ce435292e3172a5a9c31a96f29d5b02b4a6b88031666327449b893d0b7e16f4445887f1ef23ce4782954f0d4a1aec7568aaf1e7641fc88e8c4d2d226044696932529d65c4c7c88eaea4eb515449e893923f63f7449b95471216241cafd893b04664bac22884d3117a19f447481d324ea2e540d097b922a24c34a5c948b035e5e24b4f8eb52f3e0b448f78fab061618b431a8fdf25a64e048e5920d2c9e1f5c3e5882f20d649e293ac9372faa24e48fd94552c3a3f74afd8d2d2e82242c48392eb1a8619f46598b33223632745e19275178647ec5a292eb157e5f0c9128f452b525154bea89392c3a3f7449b97412e32551cafd91db223e350c26988030cfa32cc4748b332236327466e85bd111621fc7bc8f392a9e1a9435d8b7f26fe2abc69693252ace4474b2d967d29664e7cb4d986924464f3c8148fcaa4eb5a7c84b8b7f168a2afcbe192251e8a56a493a8cdd2aba38f4ae788bd1cbe20649b69463189a47f2ae7d4251c2260f49218aaf2436559cb74967d2b1a5a6c91c98372b9d3e56ba28f94aeab5d5492e52ad9e3a24ec49e92ad0466114426988bd0cfa5e2475a96d91e46530c77e91d3289a1aac14f91bd295206a40a6919eaa8f47ecbea92eb126e24e47ee84d3100622f4ba097190cfa23a449e8ed52a8e489cbda93a3111621fc7bc930d0d4a535cb265227a3f62d149758abf2f864894bf697d516663f7471e945512722abcb908bc32eae489c49b97412e32551c76a95fb1a86134c40188bd0cfa32ccb0e88e923b600f40e98c9d19ba45dc81493a30b7e16f44458f791e721a949bf96a7223a5b7c2ef85832cb644fcb6387cb16fe480c6308d2d2d6d4e8eb5192dd2eab1f5cbaa52eba3f624dc49c8fdd2bf624ecba097192c3a23a40e9911b178624f45a294af172a3ddc5bf8f312fba4bac052845123f6134c40188bd126e5d0433e81d323b65ab41b593a3255a5ae47828dd3059e) (ReplayFast.packedGroup 6 0x4bcc98491432bca1f5c9715523ab8224eca91953b21d63bfc127908b26da4f8c9f552c189a619f449d858f0d924b042ef97871d165982c2cd15323b63f745bf81d306a600f46ff92931f462f0c8fd8b45155e616459997c52d36484c49e945512725874a908abf2e425d5c33e911b1daa3f5437f88032fae34b48408d432ace19f49e4975b2bca19242859783235d559e9a0954318c240c465981d316662f0c49e8cdd0b7e4c3481a97b5172a4c4c8b095672aba59f46ed534189a622f433e96fb25ba4d0428597832959376e92191df1bb5548601e81d3014a54847d292932ebe3f5c08280e101d23c146e68dd30b7e5094bd7569baa865a6c8a991db125a3f7456094352b9a2f0c5578b3323f62d14c2c92172eae446c5bf968b2c8a56a401e81d3014a4a4c1a99173127238c4ba98fa52bb6484ca2a893d19ba5e145ca97eb2cfa59047538c61117a5c6c9198d432a4a47eca2a893922a624b4052969b127a5e148ed8fdd007a074cb208ea72466350c88d8bc3286a2dfc5578ac116662d149098b952fd659f4ae69859242e5d5cb4596452b520d4c8b98e312ea64a4caed85bf261a5c8c7eb947301ca037c630971b0ffa22f437f890b127a337415f84511a5a5cdc64f82e706263fc4b1d941f2e4e241c2e9955b29c15496228952525a60e049f197592a765b14a6380e501be4432a92d2b31a5a0bc4a92510d844e4432919c58f11ee48cc826569baa86454c8ed892d1fba2b04a1a95cd17862abc59991fb168a616490b975722362dfcb4596452b520d4c0e980a522e624e47189753007a4a4c7d2921328aa24f466e9785172a5facb3e969b2c1e5e04753943b18c2477ca648d2d2e365dacafe955d2afe53d49dd8ea0af032f0ca1a9153166647ec5a29859242e5d5c88d8b7f242624f40529785172a5facb3e969b12723f74a2a8cdd1276350445c9781014a074c7ee893d23b616fc9868fd70352039406f94512d5a5ae478a84312b795e06bc08c4d21c2377cbb5957f1e4a481aa28c93b28aa35047ee8cdd23be5dacabf8f25240d3f8633e91db03a600f4a5c8fa528e606a479d93451fc25142753d5231d4e52e29d5c0df01b1454eaa1915323f619f449e9455127247d449d8fdd057e476c9d595232fb64daaa5cc1d3007a3e94a5c5451a3b600ccbbe87ff0a2e19f40e9945125263e8c26a931122865e64af257dba8aa47ec49c91f5127a3f7415f915327565f6c3ff97932c3a476c8fa893b127a48441199523057e19f422888a10b5a1bfc45e84d32f125a04ac997111e46530c40c81a91e764accc03908f284a419c01984431c7e4bb40dd9292a2a7550c496893d1fba515449c91f51276476c8a98bc3127a3f7415f91fb168a2b04bf697c31d625d5ca2a893923ea24ec5bf892d2aca34b422890312f26350c2d6913b2236476c1a98c61248a1bfc45e96072b262abc0d0944f2a5252dc5ca9313193e5c7cc1b967d21aa3abcb0181d322e54dae49e91f51276114445085ad0dfe22f4b4097d72b264dac84553ab8cfa24f48fa893b08a222842be85ad2c3a498c76a86ff117a200c269960727565a0476893411dfa564cb889425206e51ccbd391caafb7550c8ed893d1fba51548fd893923ea24ecbc981d3007a5f6c7dd961d22a619f445085ad2d3e5a04beb85c7103251027ddc67d23ea24ec2be85ad1daa1bfc45e960727565a7c77e97110b8a3eecbd39536afb7476c01e81d31fba51548fd893923ea24ec696903119665e4c6a1857d06a624f44968ac12fb65f84be186ff117a5c44aa197a72782454cab29473289e5edc630952922e63e8c8e58c9f2ea61924b2194789fbb24f47ee95f7172e2f0c8fd8b45296a2afcbe1980b23f651547ee8931127a24e4afb93d1296a24dc47491f50afa2284858580b966638f4bb78b7f26714f465cb8bc323f62d144968ac1286a5f0c9e88ac12f862d1489d980b155e52da9e8cb3324265dbc55793d0abef2f0c7ee91fb168a24f40e989312a8652bc55f97ed2f865284bab8c9d28aa068449c95f71276114c49693e5126e5bc496190a5189a604426988bd1a865f8494f95a9155e1ffc4f2890b120e1d7c88c88e92f7234b4aa490ef2b8e4e8c9bf95c9117a24f40e994af125a134c0d0893b2f7255248778eb525a627ac40d8fab277e50940a694ab29825364b6c98211df95726ae4920d112e2ccc5bf972f30363abc6aa954b290620b42fd90feabef34b45e18fdd23f62d1449e81d31262550ca578abf2fda5f0ca509757193a515449b893927ca24b4afb8c4d302247d45999569102241cc45c97e1253e56a455787ff13ca242c48391db007a1d7c88c88e90342134ca1592c32a2a48345bf972f30363abc6a097b92a9243bcae38eb526c64dfc8348efd1f5a1aaca6c9045037e53a2961c92d0b7e16dc7bc951b284a144c96155f7aad222e43af97810b6e57da9f2d1fb168a24f4a2a8fdd127252d455f93e5166638f448589072a8634b45e197e12f864a7cbf694a12eae56a4a2b893108ae32cc49b88e903422e5c64e8cdd117a200c269902928ae47ec269880328aa22f44f2890b120e550c5e1893d1fba24e4a5a8abf2fc25f0c94f8b452fda5284bab95a91262115c659893711d2068464e8cdd10224adc8768c4d3022443c5e18fdd23f62d1449e9455127252d455f97ed2f865284bab90ed189a)) (q (ReplayFast.packedGroup 6 0x3f5c659903116fe2ccc4868e4119764f54c28845128764f9c7f88ac11c7a5c7cb3e953325063dfc75096492c0543666598935113e444462588bd18c243647e78aaf1bba2b048d1975b2e8a327cbdf920f2a6149ae1a280af06ce4a9c7f8926b060e38a47108f3a9fe3498c7f8974c9f33476ca468935015e1bfc86597851262074c2df9723117a1f7c7cc539b92624e6c3fe8649265253843d485d30e5d523649c91db015e47ec865930d264206ac0d4948d2e1624b493197851262074c2df97232fae3de47688ecb2bd6372c269985d217e3b3c37f8ed5117a4e0cc38803d1fae16b489f91fb1cda160c2ef8ec12dbe482cb1c973ca27f44fcb70892d27b6575caf28deb1c36045c7af925502315b869a887cf1fbe5b82865d32123b60b2c49c91fb23b602bc45e9785219651cc498932127ba24d49148ea31276570496996ab2e3a10c49f890ef1d6a24b4486889f215a59bc9f453f19d4624ec9f891ff127148a691489389d6b3c2c75a8ebf09aa3c749d95229a45224dc9ee89350fce469c8ed91fb117a4b4435688e926da47ec45e86ff234e48a449b93dd126a1f9c35688e920e24c84865931b268a227ca39890d2f0a4fa475a84d12b6941c649684d3100641c496e536da6da1f543ec93a72ae14d1649b87e7268a3c32914c9392452469c865947327ba24d48ed978512624c8445e93450ffa5eb43ef87d92652566c3d489391fda4d0caba5229996647ec5a297851262446c5ca8f7717864f74625922918c224d4888922f2642432c5bf8f31231e5d5cb2f97c5289e4f2cc099031246e4ce48ed8345234e06ac0d480af0dfe243445e81d32c3a227c9708337253a47fc3e687d50fbe24ec6a196fb2d4611449598d2d29163dc464f82e505e21ab4ace8df92e6a4eacbac52e1a3b60d1405786ff23f622f40e992e1285a24b485f8ed524c65a8c94987cf284a3b2cb9a51a7a34e24e499090cb21de476c0579785126247ec33e892d18c24f746258ac12f86513c9e58b7f126a074cb91815127e2272c0d586ff121a22f48ff87cd0faa24ec6a193311e8634b449a889f189631845e19785172a24c488d91fb168a3cc48c797572cbe4444c098f77245248bc81391db068a50d448681d3015e2abcb2496eb2c0659f4a99973f26c248fc921921b1ffe563491c968924821ab417897352211469e9ee90cb26425e14498867d125a43bc8ed80af06ce06a48d38f0527e219bc33f86ff127224dc49a88bd2c3a227c8ff92d10d5a468c3ea89070fb224ec77c96511fe611447f687c323cd522eb249602a1974f7449a91db015e1bfc4869321117a47cc865845112763a4449c53dda3b602bc37f890d2f0a24c445e93dd23e6522c8eb92d3112e24e40e9803d23b60d1c05786ff23f64f74ae98e9526ee3bc445e87d50fbe242c3e687d92d460d9cc2e8f01126e22f444c88e92dc241e483b9575105e1344ab895370bc23b1489951d7926247ec45e91db015e574ca45927f23ae24ecb76858f2e3a4d4cc2e84d11e0241448da95a327e93a5601e932123f622f40e991db015e3a547d196229d2b24b42698e94a7bb476c05786ff264247ec45e81d3035206aca46985d2e1642fc496867d09a63b5496e93db27ba4d02bc2d32123f622f48ed80af2f0a0684496930d26461bfc40187df2d453a5640192931cde4b72767cecf1d2a3de2949c92d09a619f445e92dd27ba4d049495321921a24f28aad15529953f160d08fc4acdf24f4b3791db0596054c23980af1f464c8494e8267240a06a486995acaa8b51cc32e976ca13f24dc27f87b3213d3e6649684d310063e64aa25241926e327c7209240a3b72434489893d23b63f748a989311f6624ecbc995432f220e040d094b89f6724e47d9893d22a624c40d091db1fba0d4ca2a81d32a8652bc4968e132262550c49c89071f663f748a98931121624f40e994af125a1ffc4f28811117206842df85bd0b6e4c3443f951b0156535c05690ef266a5abca15892d0ffe482c916886510c63e049ba5131aa2a44c410a9549297206fc83f94e91c0e4372a15c92d2856134c76c913e9f673f747d9893b22a624c4aa197b89f67550c8ed94551fba454c4988fb3127249ec8fa8f8f2a7624f4a5a81d303420afc22b9175205a5fcc81a96d32a36535c87781e9120e242c01e893910220d4c40184d325ca400480682e11e3e44c41f2939322c93e3e8a98fdd12623e3caa197b89f1f550c8fd94551fba454c7d98bc3127247d45998f8f127a52d455f97c3253e2d14bf694a12eae49146308e3d1a5a40c46598b9719ba2dfc99c976f26264584aae98512afe5dac8ef8aaf2e5d5ee693d893d03424cd4bdc97de9f6724f4a5a892caa7720441a9953b1f6644d27d1c1ab1e41454eaa191db127a454c7d191fb2d363f7449c961d2a425e4c49e82bf0b1e22e4a6b867d007a074c1a984d32fae384492e95c10bbe3de4ad885bf222e3c14364953f20fe46ec7024fa3a3f6476c49e8fdd12725874b4d9521007a074c7d198592efa549cb0f94672b6e3c14aa18fe0b0b3550c8ed98591fba454c0e98353007a37fc9498fa523f65a6c49e945512725874a909522b0a3614449d5523a3f619f40e991db06a622f4beb952323f619f4beb84d3100622f437f81d323b616fc2de8f79261a57ac81a908b28e6093c9fc82a1053a4b04228963d1e3a) (q (ReplayFast.packedGroup 4 0x57c499091db2e2a02bc0e983451e4201d4bbe95750f9a4ac4827509f926e1ab484f5747ae8e0c44183892d1d2637d41a287df0faa4bdc26695752562413a7a9c90d1ea54ffe49c893711d224d422893ff062238947499597102e49647a184491c96568284fd09f2e754b4e969881724fd4cae49a8937121a24e444f88e90ebe4caca8a929512763f7c7e2935125a64e42749c9371272227c3568e932e754c86489932123b60b2c49c9785291a1bfc86585bd2b695e16a468935113e5e1449881d323f6476c05790cb0b7e5c8c9908fd72a8a4c347cc8f0b2ade4c7c984857b2dda3c7493585830b7a22f449697d709a6498c7bc908b0bbe3b2c7b34f99a642476c05791fb21964c340d581a9068a3e64953929d286a2d14bc285bf290e31842d697b52626523449a911118964f2cc0988bd2a8a24c40e997230dfe4e6cbb58bc322362e547bb8f45248a409c8188b7f16662434696923f21b24c848ed80af21964c340d581a9068a3e64953929d117a5e142df95451262074cb9186ff291a24d49cd85ad1cde505464f4e6f9cde399c630932123b602bc8fd90cb261a16b4bda948d18964f2c5a297850b7e521c98989352222604c5e1893122362e547bb8f45248a409c45e954503a65c8c37f834527365dac696923f035606a47cc92a7253a) (ReplayFast.packedGroup 3 0x24bc49591db122624ca8edd1db2be211bc486893cabe3244c8ed95f105964c84b8a89350dea0d8c0e980af1272227c9869473034206a40d5933d1262532c74b95b5126e0d247c38e5f1dfe16f447486ad2b064c6c79d8e7304524ffc498902f2f36191c3cf87a12a794ffe9ff893b2932204489a530da64257c48ed9715126a24e416586f506c6074c057930d23e65db48a88e9102a243bc49d823308a25f447a98f0125a64c8449c95f123b65c5449a82cb0dea3a4449d823306c6074c057915526565962969c93125a61f34ba391db2be20b2c99080af12725c5449a86f5261a3a4449d92d30f9a5f4444f909f1e02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000080001000000000000010008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000080001000000000000010008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000080001000000000000010008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 100, 156, 175, 207, 219, 235, 251] 0x800080008008000000080001000000000000010008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
