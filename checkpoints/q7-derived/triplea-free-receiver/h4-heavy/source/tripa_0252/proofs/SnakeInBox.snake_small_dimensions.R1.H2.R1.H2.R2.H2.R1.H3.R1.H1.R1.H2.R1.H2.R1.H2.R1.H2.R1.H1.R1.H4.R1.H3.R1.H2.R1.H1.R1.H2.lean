import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12b64f278)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe21b42682d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x13225c4a889) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x173ee02a0)) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1fa3b45e8ad))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x146685286)) (leaf 0x10f1bd)) (.fork (leaf 0xf21dc3a839) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844e891) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e238468851)) (.fork (leaf 0x15a2744888d) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x10315d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1622b454891) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x134e6227c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x73))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422744d88d) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x158900)) (leaf 0x1da3446688d)) (.fork (leaf 0x3105209411021441004) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x17a2c45688d) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1576a754c)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e2a4538a3) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1b235c64899)) (.fork (leaf 0x13a2644a885) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ea2d452835) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(inc h 55 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(inc h 37 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 47 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1de1fc37867) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x181efc2a8)) (leaf 0x1d636c668cb)) (.fork (leaf 0x106181) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d62b45582b) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14fe9828c)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1a22444788d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13be704de)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xea1942a835) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x1d638c51863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x19e32c6388f)) (.fork (leaf 0x15226444809) (leaf 0x11c888))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1101f7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x165ec4298)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a453889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x123816))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 59 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 30 [14, 62, 94] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x12d6534a4)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17aeee2a4)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1021f43c871) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1458da)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1f21e434839) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c62ac538a3) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1e22c454891) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13866927e)) (leaf 0x1822f45d83d)) (.fork (leaf 0xfa1e43a855) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2bd)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x15226444887) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b45288d) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x15eeb6294)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e2a453827) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c236464899)) (.fork (leaf 0x16a2744a885) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 35 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 57 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(start h 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 49 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x13e8cc)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1e21c43786d) (leaf 0x5b036))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1762744d81b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x188f0a2ac)) (leaf 0x1a2334658c5)) (.fork (leaf 0x12622c41803) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1622b45582d) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x153ea028e)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x10a17b) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2a452885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a626c4b893) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x141e7c284)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1be27c4b88f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x19626c4788b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2bc5588f) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x16ced229c)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1622a452829) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e25c49817) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1722dc5a899) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 46 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 41 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 53 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12c6514a0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x104139) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1422644a889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1776e72a2)) (leaf 0x1d232462889)) (.fork (leaf 0x1021fc3c871) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x148e8a288)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1f21e43a839) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c230450899) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1131d1)) (.fork (leaf 0x19a27446885) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1822c456831) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13666527e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x7f07e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2744d88d) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2b5)) (leaf 0x1da3346284d)) (.fork (leaf 0x12e23c43883) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1da2c45682d) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15b6af55c)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2644a885) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x16e2cc53897) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 35 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 43 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 38 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(start h 2 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x130e5a4b2)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10c16f) (leaf 0x42004))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4981b) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1857032aa)) (leaf 0x1d63346584b)) (.fork (leaf 0x11621441803) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1d62ec5582b) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1478de)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f23a454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1b235c69897)) (.fork (leaf 0x1a625c4a893) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea19431845) (leaf 0x110a1f)) (.fork (leaf 0x16e2cc51833) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x13f6774ec)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15623c4688b) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1181f7)) (.fork (leaf 0x1622bc5388f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1696cb29a)) (leaf 0x1111c5)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15229c44829) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6989b)) (.fork (leaf 0x13225c43817) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 36 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 52 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x13d8ca)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xfe1c43784f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x3605009912c25044018) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17e6f52a6)) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x2022043e841) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1e23b474871)) (.fork (leaf 0x1d62ec568ab) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c62ac51883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba354698c5)) (.fork (leaf 0x15e2444780f) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a66d280)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ea1e43a835) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce39471863)) (.fork (leaf 0x17a2744a81d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1922a444885) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1626bd296)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1131a7) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23644c859)) (.fork (leaf 0x13225c49887) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c169) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ee2dc53897) (leaf 0x125e44486)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 58 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1e21c437831) (leaf 0xc3))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x18bf102ae)) (leaf 0x1ba334658c5)) (.fork (leaf 0x18a2944a885) (leaf 0x11a884))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23d45a875)) (.fork (leaf 0x17a2b45588d) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x148860)) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13225449885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea2f45a895) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1438d6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844f899) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2384688c9)) (.fork (leaf 0x15a2744688b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1622bc568a9) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1706d929e)) (leaf 0x1ce32463847)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1131ed)) (.fork (leaf 0x1622a444829) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x124818))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1f23045c8b7) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12be5049e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0x1da1c43682d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1422644b889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x151872)) (leaf 0x1131c7)) (.fork (leaf 0x1021fc3e871) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1448d8)) (leaf 0x1171bd)) (.fork (leaf 0x1f21e43b839) (leaf 0x720d414825))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e821) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1101d1)) (.fork (leaf 0x19a2b44888d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1622b454831) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13f84e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x7c078))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023846f8a1)) (.fork (leaf 0x17a2744d895) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x18ff1862e)) (leaf 0x1a23344684d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1141f5)) (.fork (leaf 0x1da2c45688d) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x157ea854e)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1fa2043e86d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15229c51887) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xce595242))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 35 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(pinD h 56 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 47 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1306594b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x108a0f) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4988b) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1558fa)) (leaf 0x1b63346584b)) (.fork (leaf 0x10e21441803) (leaf 0x119802))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e23a458871)) (.fork (leaf 0x1762ac5182b) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x150e9a28c)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1ec3583b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a22c44888f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762dc59833) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13e6754e8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x105175) (leaf 0x9a11406805))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be33c6388f)) (.fork (leaf 0x11e23445883) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14d8ea)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22e4548a7) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be36c698cb)) (.fork (leaf 0x16e2644b887) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(conC h 3 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 40 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x12de544a6)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21bc3384f) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1538f6)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1021f438841) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23bc58871)) (.fork (leaf 0x15a2ac5182b) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14c69128a)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x820f41c835))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1c629c51883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b634c49853)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1101b1) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1408d0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21d432835) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13a2544681d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x63e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15226444885) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x105159) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14b8e6)) (leaf 0x19a32462845)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2a453827) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23846c899)) (.fork (leaf 0x1aa2d44a885) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e2dc4b837) (leaf 0x125643484)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 35 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(finish h)⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13365f27c)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021c437831) (leaf 0x60040))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c4f85f)) (.fork (leaf 0x17627c4d81b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x15787e)) (leaf 0x1a23346588d)) (.fork (leaf 0x14a25446885) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1546a128e)) (leaf 0x1822fc58841)) (.fork (leaf 0x1021f43d875) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2a452825) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a62cc4b893) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ea2d459835) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x142e7e284)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c234466891)) (.fork (leaf 0x15a23445885) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a879)) (.fork (leaf 0x17e2bc5388f) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14f8ee)) (leaf 0x1ae32463847)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1d22e4588a9) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16e25c43817) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 37 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 46 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 41 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x12ce524a2)) (leaf 0x1f22e45a839)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b22844c895) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1528f4)) (leaf 0x1d234464849)) (.fork (leaf 0x1021fc38841) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x149e8c288)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1f22043c839) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c629c528a3) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b635469853)) (.fork (leaf 0x19a2b446885) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1e2304588a9) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13766727e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x400708de1b034050060)) (.fork (leaf 0x17a2844e895) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x2b9)) (leaf 0x1da3746684d)) (.fork (leaf 0x18e25c47887) (leaf 0x11b886))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x14a8e4)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x13225444885))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2a453887) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23646a899)) (.fork (leaf 0x13225442815) (leaf 0x122894))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 35 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 43 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 38 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(start h 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x13165b4b4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021c43786d) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1568fc)) (leaf 0x1d636c678cb)) (.fork (leaf 0x12621441803) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1622b45588d) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15369f28e)) (leaf 0x1171bf)) (.fork (leaf 0x10317b) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1131e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a625449883) (leaf 0x120890))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x10f1b3) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1428d4)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1da394718c5)) (.fork (leaf 0x1be27c4d88f) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c2344678c9)) (.fork (leaf 0x19623c45883) (leaf 0xbc571238))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1de2c45788f) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x14e8ec)) (leaf 0x1151c5)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1622a452889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c6589b)) (.fork (leaf 0x16e2644b817) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 53 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x12f6574ac)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1548f8)) (leaf 0x1d633c668cb)) (.fork (leaf 0x20220438841) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1d2394648a9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba35469895)) (.fork (leaf 0x19e2bc4780f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2d459833) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13b66f280)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfa1d42a835) (leaf 0x9211404805))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1ba2744681d) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1be3446788f)) (.fork (leaf 0x1922a448889) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x14c8e8)) (leaf 0x1ca33462885)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15229c52889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13225c49817) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ee2dc53837) (leaf 0x126645488)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(prev h 36 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13466127c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe21b428831) (leaf 0x6604c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x18c711620)) (leaf 0x1da344668c5)) (.fork (leaf 0x18a25442805) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x156ea654a)) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3685d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a29442825) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b899)) (.fork (leaf 0x13a25449885) (leaf 0x121892))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ea2f45a835) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x145683286)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0x106a0b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c234464851)) (.fork (leaf 0x19a2b44688b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023e474879)) (.fork (leaf 0x1e22c4578a9) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1508f0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1181ed)) (.fork (leaf 0x1d22a444829) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x115197) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 37 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 62 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 47 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 42 5 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12be50278)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1c43684d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b22644b895) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x173ee05be)) (leaf 0x1101c7)) (.fork (leaf 0x1021fc3e879) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x144858)) (leaf 0x1121bd)) (.fork (leaf 0x1f22043c877) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c23045089d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x19a2744888d) (leaf 0xc057923a))) (.fork (.fork (leaf 0x10615d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1368bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x134e624c2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a26c4a88d) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x18ff182b0)) (leaf 0x1da3446684d)) (.fork (leaf 0x3105208c11021441004) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1111f5)) (.fork (leaf 0x17a2c45682d) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x157ea8290)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1fa2043e875) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2744c895) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1ea2d44a835) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 35 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(prev h 55 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 43 0 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(prev h 37 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(inc h 63 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 47 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x13e2744d81b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15587a)) (leaf 0x1b63346588b)) (.fork (leaf 0x14621c42883) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x10c151) (leaf 0x1e23a468871)) (.fork (leaf 0x1762bc5582b) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x15069928c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1f61f43d83b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15229451885) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea35469895)) (.fork (leaf 0x1622844888f) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13de744e6)) (leaf 0x1fa2f45d83d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14d86a)) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22c4548a7) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13e2644b817) (leaf 0x123896))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x1f23045c899)) (.fork (leaf 0xfe1c437867) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x153876)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1021f43c841) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768e9)) (.fork (leaf 0x15a2ac5188b) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14be9028a)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1f21e42c839) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c648a9)) (.fork (leaf 0x1c62cc538a3) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744680d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x140850)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1e43a835) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744a88d) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2bf)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1922a444887) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2944682d) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14b866)) (leaf 0x19a32462885)) (.fork (leaf 0x1fa1f43683d) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ce2a453887) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c236464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 44 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x132e5e27c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe21bc34831) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1b62744d81b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x188f0a612)) (leaf 0x1da344668cb)) (.fork (leaf 0x18a23444885) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x153ea053e)) (leaf 0x1822fc5e841)) (.fork (leaf 0x10c17b) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a625c49883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1ea2d459895) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14267d284)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e2384688cd)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2bc5588f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x14f86e)) (leaf 0x19e32463847)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1d22a452889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 37 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 61 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 46 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12ce52278)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1722844c895) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x152874)) (leaf 0x1d234464889)) (.fork (leaf 0x1021fc3c841) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x14968b288)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1f22043c869) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1822844c821) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x13a2344280d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1822c454891) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x136e6627e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1422744a88d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x2b7)) (leaf 0x19a3144684d)) (.fork (leaf 0x14e25c47887) (leaf 0x11b806))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14a864)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2644a885) (leaf 0x122814))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 35 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 43 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 38 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(start h 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x13165b27a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21bc36869) (leaf 0x4c018))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1762744d88b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x15687c)) (leaf 0x19a32c4584b)) (.fork (leaf 0x14624c42883) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x152e9e28e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x18220420821) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x15a2a452885) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a626c4a893) (leaf 0x120810))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x142854)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe1e43b837) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c2344678cd)) (.fork (leaf 0x19623c4688b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e2c45788f) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14e86c)) (leaf 0x1131c5)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1fa3745e89d))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1d22a453829) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 36 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 46 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c03803) (leaf 0x12f65727a)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe1c43782f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1151dd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x154878)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021e438841) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762b45582b) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14685c)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15e23c4380f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e2d459893) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13ae6e280)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1d432835) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d639471863)) (.fork (leaf 0x1ba2744a81d) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1a233c6588f)) (.fork (leaf 0x15226448889) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x14c868)) (leaf 0x1aa33462885)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1622a4538a5) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f236464899)) (.fork (leaf 0x16e2644b893) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e29c4b837) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 17, 65] (by decide)),(inc h 36 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x133e604be)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe21b434831) (leaf 0x64048))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023846f8dd)) (.fork (leaf 0x17626c4581b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x18c7112ae)) (leaf 0x1ba3346588d)) (.fork (leaf 0x14a25442805) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x156ea6290)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ca2b452885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23846c8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x121812))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x2023f47687d)) (.fork (leaf 0x17a2d44a835) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x144e82286)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1822844e899) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234464891)) (.fork (leaf 0x19a2744688b) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1f23d474879)) (.fork (leaf 0x1822c4578a9) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1706d95b0)) (leaf 0x19231c43847)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x10914b) (leaf 0x1161ed)) (.fork (leaf 0x1d22c454829) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x110197) (leaf 0x124898))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1722dc54899) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 37 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 66 [74, 82, 2] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 47 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 42 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12c651278)) (leaf 0x1722d454899)) (.fork (leaf 0xfa1b43282d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644b889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x176ee62a2)) (leaf 0x1a232462849)) (.fork (leaf 0x1021fc3e841) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x148689288)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1f21e43a869) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844c891) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1121d1)) (.fork (leaf 0x15a27446885) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1e2304588ad) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13f8ce)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x7e07c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744d895) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2b3)) (leaf 0x1da3346288d)) (.fork (leaf 0x12e23c44887) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1161f5)) (.fork (leaf 0x1622b44682d) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x15aeae55a)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1d43685d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15229c51827) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a2644a815) (leaf 0xced96242))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x17e2dc59897) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 35 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 43 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(start h 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 48 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x130e5a27a)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x10a16f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1762744d893) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x184f022aa)) (leaf 0x1d63346588b)) (.fork (leaf 0x14622c42883) (leaf 0x119882))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1e234458871)) (.fork (leaf 0x1762ac4582b) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x14785e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a464869)) (.fork (leaf 0x15a29451885) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x340580a012223044010) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xda19431825) (leaf 0x10f1fb)) (.fork (leaf 0x16e2cc51893) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13ee764ea)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1de37c6788f)) (.fork (leaf 0x13623c4688b) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1161f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x168eca29a)) (leaf 0x10f1c5)) (.fork (leaf 0xfe1ec3785f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22a453889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2644b887) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 36 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 60 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 52 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13d84a)) (leaf 0x1722a44c839)) (.fork (leaf 0x1de1c437867) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x17def42a6)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2022043e871) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762b45588b) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x14ce9228a)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf21d41c835))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c62cc558a3) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x11718d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x139e6c280)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21d42a835) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1ba2f44e895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x161ebc296)) (leaf 0x19231442845)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23846c859)) (.fork (leaf 0x13e2644b893) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 58 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 39 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13365f4bc)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21bc28831) (leaf 0x43))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x116a2b)) (.fork (leaf 0x17626c4981b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1578fe)) (leaf 0x1a23346584d)) (.fork (leaf 0x12a23442805) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1546a1540)) (leaf 0x2023045f841)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ca2a452885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13a2644a893) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x143856)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f89d) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x19a23445885) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x16fed829e)) (leaf 0x1ce32463887)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1121ed)) (.fork (leaf 0x1d22c454889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822e45b899) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 46 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x12d653278)) (leaf 0x1822e454899)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644a889) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x17a6ed2a4)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x2022043f871) (leaf 0x1fa3ec5e8bb))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x14585a)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xf21a42c839) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac528a3) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a2344280d) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1822c454831) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x137e6827e)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xfa1e43a865) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1422744a81d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2bb)) (leaf 0x1da3344684d)) (.fork (leaf 0x13222443885) (leaf 0xb7567236))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3e47b877)) (.fork (leaf 0x17a2b45282d) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x15e6b5294)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42e83d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x17e2dc53897) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 35 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 57 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(start h 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 49 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [54, 46, 30] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x13e84c)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21bc36831) (leaf 0x5602c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1887092ac)) (leaf 0x1d636c6588b)) (.fork (leaf 0x14621441803) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15369f53c)) (leaf 0x118a2f)) (.fork (leaf 0x104a07) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a2a452825) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc958b240))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x17a2d459895) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14167b284)) (leaf 0x1822f45683d)) (.fork (leaf 0xf21dc33837) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1da394718a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e2384688cf)) (.fork (leaf 0x15626c4788b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x16c6d129c)) (leaf 0x1181c5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ae2644b817) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 46 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 41 4 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1de1fc3786b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3846f8db)) (.fork (leaf 0x17627c4e89b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1816fb2a8)) (leaf 0x19e3346584b)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1e23b458871)) (.fork (leaf 0x15a2ac4582b) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14f69728c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea354698c5)) (.fork (leaf 0x12223c46889) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762d459833) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13be70280)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ea1f43a835) (leaf 0x11221404805))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de3446788f)) (.fork (leaf 0x1922a44c889) (leaf 0x11c808))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1656c3298)) (leaf 0x19a31442845)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a4538a5) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16e27c4c897) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 39 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x1346614c0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1e21c436831) (leaf 0x70060))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1422744d895) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x158880)) (leaf 0x1a23346288d)) (.fork (leaf 0x3105209411822042804) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x17a2c4568a5) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1576a7290)) (leaf 0x1822c450841)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ca2d452885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1ea2d452895) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x145e84286)) (leaf 0x3783005e8ba1682b04e03c)) (.fork (leaf 0xf21dc3a869) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744c821) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e238468891)) (.fork (leaf 0x19a24446885) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1736df2a0)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1422644b895) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1f22e45b899) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 37 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 47 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 42 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 55 6 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc060cd910183368c060cdb30183370c060cdd30183372c060cdcd0183030414ac63f185909fe706827f9c1609fe728827f9c9e09fe6c4827f9b1609fe061827f8c8230b2006c20f001b0034726420f9c7e083e1078e40801b003413fc27904ff003c13fce3b04ff38f413fce2504ff389c13fc27f052b375414acdf3052b0a4414ace1d0527382c149cc7d1c190a466fc8e0684ff389c13fce2504ff372c13fcc771b99003e13c800f801e376a13cc27904ff0a0c6e2427984f209fe13d8db484f309d413cc27f1b490036064800c84eb032413ac2791b2503260648275841635fa064c2750193007c064c273019335a4064cd6b0193357c064cd6101933544064cd3d019334dc064cc5f1a71003600680c984f2032613f80c9801e032614180c984f6032671180c99bf2032670380c99c42032670680c99c1603266c980c99b4a03266da80c99b8a03266ed80c99be603266ea80c99bae03266e580c99b9a03266e180c99b6603266d180c99b2203266c480c99b16032606482918c8630b2007c00f05230a0c6e3400f801e0a4613d8db6801f09fc007c00f1b4d09fe13c827f8522365a13cc27904ff082c6c0427984ea09e613f8d6e84eb007c13ac2791aa5007e6a5801f84123532006c00d003f37e4704400d803e0036148800d801e0036141800d84f60036105800d84f200366fa800d9bee00366f0800d9bc6003613a800d9b0200366cb800d9b4e00366db800d9b8e00366ec800d9bb600366e6800d9b8a00366da800d9b4a00366c9800d9afe003600682939aa60a4e6b482939ac20a4e3008c2a801b352c006c00d1a9909d613f827584f209d66b682759ade09d66b082759aa609d60508d4c803f09d400fc283003f09ec00fc00f003f0a4400fc20b003f09fc00fc279003f09cc00fcddd003f377c00fcdcb003f371c00fcdb7003f369c00fcd95003f365c00fcd89003f360400fcd6d003f35bc00fcd5f003f355400fc01f052734dc69e429184160a461488d82841735dc105c20b1af109d6141827584ea3722141cdbb0507000c6de427584f609d613a8db884f736ac13dc20d1b5909d6007827584ea36a2007c295001f0a44007cd99001f366c007cd89001f360c007cd77001f003c6bc427584ea09ee14a8d9c84eb09ec13ac2751b0d09ee141827b84f635d2141c29305070a0c6ae429385320a4e1498d488533454c14cd1511a690a5613a82958522361213ac27b04eb09d46b9427b850609ee13d8d5a85070a4c141c2831a8d0a4e8a88293a29e34ca148c275052309fc6b8427584f609d613a8d5884f70a0c13dc27b1a890a0e8a78283a29a34c213fc27504ff09e46ab427584f609d613a8d4284f7453413dd14b1a5d09e613a827984e6350213ad14b04eb45246964273a29209ce8a38d2a84c34424130cc412209002e0058fc684b7002c7e2424f80163f0a11cc00b1f8108d60058fbe84673ef4005cc371f750026004800b997a002a118c009046332ec00540078012001e65c800a800b0014003ccb5000d089600282259966001a10fc005043f32c4003421d80120876641800a80070014001cc75000d0006000800398e6000a10dc001043731c4001420f8002083e6378002841b0004106cc6d0005082e000820b98d2000a104c0010413319c00142079886081e61c8c5484033104100cc3718a507ee61c81fb988631420fbcc3703ef310462741ed957a002a0f2cab90015075655b800a83a72acc00541d19562002a0e6caaf0015072e543800a838f2a1400541c59506002a0e0ca7b001506fe53c800a837729d400541b994e6002a0d6ca71001506ae537800a834f29b4005419b94d6002a0cbca6700150656532800a8327298c005418b8016062e53080088307002c0c1ca5f00110606005818194ba00220bfc00b02ff2964004417d93de001a0bdc9ed000d05de4f5800682eb27a4003417193ce001a0b7c9e5000d059e4f1800682c72784003415f93be001a0aec9dd000d056e4d9800682b326bc0034157935a001a0a7c9ab000d051e4d48006828b269c00341439346001a0a0c9a1000d04f64cf800682532674003411b9336001a08cc999000d04564cb80068227001c089c99500090446003811193260012087c007021f2644002410d800e04364c780048217001c085c98d00090426003810993160012083c965000503de4b1800281eb258400140f392be000a078c95d000503be4ad800281db1da400140e78d36002a072c6950015038e347800a81b31a3400540d78ce2000a069c5b5000d03462d98006819f16c400340cb8b5a001a063c5ab000d02fe2d48006816b168c00140b38b42000a055c569000502a62a580028147152400140a18a8e000a04fc3e90011026e1f38008812b0f8c004408987be0022043c3dd001102161db800881070ed400440818762002203fc3a1001101ee1cf800880f3002403cc397001501de00480778726002a036c3690009019e1b3800480c70d5c002405f867e001202ec33d0009016e19d800480ab0cc40024053800a014e194800680a30654000404f82260022026c1110011012e08680088093041c004404781e20002022c0ed000100ee0448004806b021c002403381060012018c07b000100ae03c8000802b000400ac0770005004e027800080230134000400f80920002006c0350001) (ReplayFast.packedGroup 6 0x612173c2e7187511c661684718cce11c666d866a88df2c24237cb0b040d02ae61980ab985a02ae31580ab8cca02ae055883c88d7187c235c62b18990e0e361838288cb25e4232c97d088110262048c4688c730fc231ca4b08c734745294461988e118612b846188a6137222ccc4708b3141c22cc23708b3126c22cc4dd08b332bc26d4411983e104222bcc8f09b5115668f8455954a115655484559876115620084558342115628e844d8636110221fcc31087f30cc21fc797087f0b9421fc719108510f60d0843d87fa10f628a8440887709c421dc26508770fb421dc797186510e61f98448870f30fc1c3c96b070f289452942e598620b961c387e885c70b8c172c2e5088110de1288437834210de1fe8184853f311414fcc05053d10d66028435983610d6624843587e6112a219c4df188d009e0138c28886330ec218c8d308631564218caa5086325c4487442f985a10be503842f8d061982211c42320f910b6211907e8853108c840423184624362213cc2d084f27dc213c62f0cc9108e83b8423844a41e2118d0d3046308c486a43a38e320e8a210c269084330c4210c26908430994210c271084330cc210c7970fcd0ed61da9094883f0ed484b4417876a426220ad0f3082b107487a4411986a10466028411989210460d0841184ca0ab2207c507081f1464207c2ab1891100e1218403986a100e2048403918e100e44a84039892100e28184028813090c204cc2708133034204cc4908070ff4201c49b09b90ebe00383ae87ef0ff426a43f388260fce206820087db210461943e98b7e0fa62e981fa87cf28541f3cc4707cf0de461e43e5988e0f9628a83e587f6136205cc631017302e461943e3986a0f8e33d88c087c30f7c1f0c515188d0f7e59c83dd89aa311a1edc49b09b10ef661a83bd8d060ef660f88c085db0bb461d405f9096017e44388c880b7312402dc05b00bf017c27d43bb89b6311a1dccb39076f135c62341c39866070e61881c38f4a070a09dc6d1027704ec61843b5a11e0ed60029090876715541d9c6a30e110ec634483b1901e23021a6c72506990eb61e583ae87572e1462243a9945607ea1d3c9fb074f283c0fd43a597ea31221d1c711040d0e8604983a18b920e862e183a181be0e7e0348c28873b2e0c1cecd2316fd0e6e602839b93aa2e12043c08707370254224439981fa0e6633f8c2c872f11241cbccad08850e560ac8395817e07ea1c9c15903f50e4650f81fa871707ec1c5c79b0717176c3f3438786860e0e367820686f72a441bdca9b040d0dce38983738e3a081a1b8cc3f06e3287c1b8c9f714a10db64be8c3e86d32d5c1b4cb4f06d330c41b4c47b18910d9e1be836786ee0d9e525836592e230f21b1c3cf06c70f441b0c55f0dfd0d7e5268c3e86bb1ab41aec69f040d04ce099818486b712741adcba118910d660c68151829205460a8820086af30ac1abc5db06af16ec30b435189fa31221a6c729069b05341a6c207069b08c410043478b9218421a2c4fb18910d0e61883438d860d0e3cc87e8858330d4160c2c111810d064608c34867f306c61f433d988a0cf65c2833d9a3e2e0a178c2f118750cee8a191548003000482843398002413a19bc00120990cd6000904a8437086c77d433384363be2198c21b1ded0cbe10d8ef4865b086c779432b84363bc2006c00d1d0903060608e70865303047374327818239b2192c0c11cd50c5e0608e68841f083c7254315841e3922189c20f1c8d0c461078e44861f083c721400f801e38e2186c00f1c6d09e613c8e1a861709e470c427584ea37b2184c2751bd50a6614c8dd085ff0a646e742838506370217ec2831b7d09ee13d8db085f709ec6d740c98192368203ac0751b1d0be603a8d8c8417082c6be42f7841635ea00fc01f1aa10bbe00f8d4e84e709cc69f42eb84e634f216ed1471a510b6e6218b3e85ab30e447f42cf98722392165cc410955070e62081c2859304a4164c9f303f50b1661f82c594960b1652682c582520b1668d81fa858730a4161c0230587315c01242c18d1630aa15cc55505731584016c02d18510ade04982b781220ade30882b78aae30a2155cc4505571ffc14fcb4d17010a4636382918daa081a0cec19d030909fe208827f882e0802000d04500030004823421b9dda086e10d8eee801f09e4007ce1f001f003c148427984ea09e613c827e801f09e4007c00f1be509d614c827584ea374a13cc27504f309e46eb42999b960a666e6809381260a6661682998b8e30aa049c093053330a414cc5cd185509fe6f7827f9bf2381213ac27504ff0a0c6e1427584ea09fe13d8db284eb032413ac2751b45032603a80c98192364203acd8900eb362c038c07500e330b4038c58b00e330a4038400d818200360068e7281833994060c21d1ccd003600680c1801e030613c80c19cc2030672880c19bf20306060827f9c0e09fe6f8827f9be609fe6f1827f9baa09fe6e6827f8bfe30aa060c20f01830034060c0c9018309d4060c27b018309e4060c28301833984060cdf90183398c060ce4b01830a54060ce3701833874060c27f01833644060cda30183030414ccdb30533370c6eb42959ca20a5672782959c4a0a566408e2681830324060c275018309ec060c28301833944060ce4f01833874060ce1f0183382c060ce0d01833814060cdef0183)) (q (ReplayFast.packedGroup 6 0x188e2cf8f628c43167c7b2461b84be3e2a30ac25f1f19184e12f8f8e8c1f099c7cd460b84ce3e722fdc59d20e517de2ce90748beb166c85145f38b3642922ccc59921a1165e2cb90e08b2b165487445f18b423c2a2b5c2671f3d152e2b59128801f003c74145498a924442236c54b223100360068e9e86c3201c1b0436988da0da61b48c448bd3311c2f4c49b0bd30ff42f4c50509b9149e622852793aa149e3ff8b848a47149c291c5231899179e03985e7881606122f1c45f0bc7114c5bf45e1987e17864e88c2a8bb3274c61f45d78d6a175e35885d7873e10da06cc70101b3036437f45cd954217363c686fe8b5f30ac2d7c5af0b9b275461f45c78aaa30a22dfc55b0b7f154462645bd80e216f603485bd8cca16f666f86628b6b0e0c2dac2070b6b1a8c38145b3954216ce55484408b6304842c745af83fe31120c3c6b1030f1aa40c3c6b5030f30a40c3c069030d16b61c187088b5731242d4c49b1865169e61885a78f46169e2ed85a78ff61f9a2d2c7fb091512ee4b984bb987a12ee03584bb92e612ee25d85a5856630f22d1c6270b4718bc0fd4541825630a2186c541185109ae135830d915230c2175c205188903f607e82eb8d0a30b214acc29052b008c14acc59005109ce61582738c2a09ce3098273812609ce1cc827399be11da107cc2b041f19f4107c7fb041f1844107c4eb041f171428c420b92ee082e4b9843c818302c40fb40759bf2380a006c00d001f0304007c00f00eb09d403ac29900eb0a0c03ac27b00eb032403ac0750417082c107c01f041f3594107cd61041f357c107c5611855003e007820f84f2083e6fc8e02801f003c107ce5f041f0c54107ce5d041f0a54719401f803e083e139820f85ba083e693820f9a4a083e175820f9a6e083e62d8d38801f083c007c00f061b0c2c186ce0d061b382c186c30d0b4738942d1cc7d1c4d168677e85a183463bfa2cfcc2b0b3f205c7ac425f988e097e7c0825f84be3e0a133c59f04cf30cc133c5a104cf30d4133cf9304cf099c7c8459f8b3e168e62485a39f26168e4518f908b433e4c2d0c2771f21167e7c9859f84e23e422ced06b0b3b087c836459b988e166e2cd859d985a167684d859d86fa42722cdd09d0b370f9c84d4599a196166600390cc8b2f43742cbc3d121b516568718595801243922b5c56b0b2b30cc2cacc470b2b44942cac35b224515ae892856b8946448a2a4c549188d152e889854ba22a152e2a5847388e631222a5c54b0ad715ac6224593990a07a22c7c1b303d1162e2dc81fa8a6f0fcc1a844df80e614da26ac45f09a901fe220807f831a01fe222807f80fe137e08e84de8b0b0da42c2cb4d0689160e7e4858391aa3f2a2bacb4d07550fde12183f68ae71aa41b14571993a12522b7c7e718610ab61568c348a9b30cc2a6c8870a99159627a85648adb00140fd456ba22615ae23691148ad330a42b3c11f0acf04c41f9456587fa0f522b1d137227515363cb83ec8a97444c2a5c36922291526885854988be44322a3cc490a8f12142a3c5250a8f30d42a3c8a9055908ae1158c328a7f00d40fb453b8c2a30aa287cc290a1f1514287c6150a1f0344287453788160622299c1a10a630ff40c645258a4a31220c7c12b031f01a40c7452f9bc214be2f68de2896339d4258c12f1ced0e3e222838f8102110205ec0bd071f0e3c258452d9d0e14b63688e8889b71b3462643d589b606321e8c3d107ab0f54296cc450a5b2a9c61d452b83fe3112294c53f1851098e132826384c614a61338529989214a66188525969a1472290c1ff0a432a8462242f197522202174c2e905e33174178451f841601d2280cc2d0a0301a4280451d97ee312216ccfc905b3237c7e542cd9fc60b367f282cd859a0b6616c8c4a89ef13dc27645198bb6143e2f581fa8a17061c285cc8d031d1426038850980e613b2280c09108ed13f65fc8c4889f72d2c1d541a3834613ee3c78c3489ef30f427bccd312b113d639484f582a630ca276c955187913ae3098c2a89832324260cce9118509de13b84c089c71114271c44109c7022426fc0810401136e631818889b32aa426ccaa1089106be44681af912a06be61981af835e30c226bcc3109af1fa426bcce30fc1134e03484d3823e0612268c55f09a32a9437f4363879a0d8e1b18c3a815b0294056c0ad03ed133662284cd93aa13361b48b848997136462344c9923a13264938c4c84ef09dc264c88f1865131661e84c582ba13160b78958898730fc261c9f30987288c527427d8d1230fa138c27104fb09f4261cc350983225c61840df80e6037a05bc0b7098302e40fb4145987e05165278145828a292a120c849048322344634229986608a6120822888e711cc260cb5d186112fe61684bf80d6038225dc97309772604181c303187904fe09f8200896f19ac61644a9985612a62af84a993b61842217c071085f01a4217c06f085f10bc61e44a3894612a62548c4889472e84251cc470947128c6194305860a30f2239c36908e711cc62240e981d230b225ac61b185512b63448c3e89572dfc62244a78f2e129e3ce819d845230ca092c125033912961be84a586ee129661f84a5949612764b98c3c891f04ac247c12f091f30a4245c5550dfd12166248485980e12165a68485912a2fda23dc069086d11e6159830288ef037c61644758802) (ReplayFast.packedGroup 6 0x32620f80c88613107c1844075883e01d236cc41f0ca918d620f86348467107c1194235883e08d212fc41f04bd167e20f859e8b3b107c2ce459b883e166a17bc41f05ed152620f85488a3f107c28f446d883e11b2216c41f08590c9620f83248623107c1884275883e09d22feca37143512ce51b85fc895f2c444c4447d962223aa212cb110db10f665b18b42850f0a1c2594323850e0c8a1c0c28707b105a6212816886ab11f41aa4279895e0e020b2c4af02c901d603a82788cab01d470a430986121952064c0c91c2119560648e1684eb032413a454b8a9644c2130d0f904c108c611890f08c9f193c87843338666195238ac3332169192e32590b4800340b40004647a05a191a389d02b0c8d1c3e7fd90128e173fe480946fd9ff64052315c62b1fc1002e0058fde8c1f18ac7ef432d8c1e0cb2310c60f0c41182e30586208df33c9479d46f59e463cea2cccf231e79086e768821a88533b442cc400d801a3ada18ac00d1d690c2e185831484f309e421446f1861610a2064c0c91bfd1bae89a913a85bb34dc16e465b9a720b721dacd370769194669c83b486630cc43284655866242da329c33121610cbe19790ac8ca30cbc85940c98192379a03ac0c900e9152e890854a84c344041304231a18a08c2327d0c304610cce83083328c97417c1994001a0860002323d04100010ce681f83388c8b40f419c4337a0760cda320d039066d0cd681b83348c7740d419a46358c6a3faa119c2331fa118d61198fcc80173ee4005462b9f6e002a12dcfb504b5188e7d9825a849f3ebc12742399f5608e211ac623046909ee7d38234846709ec119462384f63ea2196cf7f065918867be832c86573dec195461b9ef20caa18bcf77062d18567ba831684cf3dcc13346139ee2099a12fc61304bd0c3e7b6825e84f709ec187461384f63dba307cf570c41182e7aa86208bf73d4c31145f79ea2188a2facf4f0c5517ce7a6862a8be33d2c32845a19e9219422cfc5a10b3d0bfe7a2859e84f709ec17f45a19e8e09ee13d8f288b3b3cb413dc27b1e21166e13d8f1484373ba410d45999dd6086a17ecee705f9165e77282fc85f73b8c17d45959dc20bea17ccedf05f115ae76e82f885ef15ac17b42ef9db20bda13dc27b05dd15ae76d827b84f63af22a4cec104f709ec751451f9d4e09ee13d8e8a88db3a3c13dc27b1cf110b613d8e7c8653396c19443279cb20c9a192c42d06490a6672a832484f709ec14c442d84f6395a18ace35062910a67198314862738c418944239c5e0c4a188c42306210a0e715831084f709ec14144239c5a09ee13d8e0e84eb09ec709407584ea01d2184c30900e909ee6fe827b84f6379200fc01f0a3d107e32d851e867744fc19d4417a2820cea16ecd2505b90ed669382dc84c311b4130c2610a9108c62ca82318b2e08c611883b5a1921662199c3330be50cc619885f4865f0cbc2cd43338666105a198c331083d0cbe19783b486670ccc84643318662422a197c32f21110cce199842886630cc4216432f865e108a199d0690bed0cc683385fa865f41942ce42339f4a08ca196c6130ad50cae30a860a862f186c30742678c96191212fc25f04cd0c3e320830f9ed6191a17fcf430c9d086e10d85f085fb0ccc31a42fb866218ea17cc32f0ca50bde196865485df1684177ced706550a667298316850738a418740c981920a6213dc27b05fd0326064828284f70bbc17e40c9819209ea177c2fb05df367c177c2f905df358c17b42dd85de0b7616e8d3a8dd3176461d46e588be311a122c2450dcb30cc372cc470dcb2184372cc2d0dcb2144372c25318691b7640b8c2a8807100c623450f8a1e30aa21acc2108690fde1fb8c468baf1aa42eb448f8246123a120c24118690eb600383ac80bf017c61a43b1876230d2208cc210821103e289840e87370e6c62243d787a20f5a2b8c571188913062608c348117000c045422d845a30ca113c2271865045e10e811683df07bc61846d5908a30ca369c8c718691b2e4658c348d8f230c61a46c5907630ca360c83d18651afe41f8c328d7b2fc462446bb97de3122333c667185900a60148c28804b009461446b58fc630c2359cb8118891ab65c48c448d4f210c61946a58fd630c2350c7e918611a7e3f28c308d3b294c61f469b949e30fa34cca55187d1a5e5288c3e8d2b255c61e4693800a27c2348c00915851a3e4898c3a869308941a444f989f2312227fc4ff18911a364ac8c3c841b245c61d407d841a01f224ac49518890e761ce8c448d0b2e0c62244dd89ba311a332c665185919863308c2c8cd319a461645458a8a30a22a1c543185118463088c2a8c3318646154307860e30f2070c0e1185919fe5258c3e8c2f185c6154023804630a233ac91118750d364878c3a82ab05541a64673834219ce1fc8184836306c4339c7a5186119c6124867182560612337c95118790d6e251835b86b630ca336ca9d0cdb2a4c103466b843e2692331cb0f0cc72c3462644738fde11ce1c1870686d30da4239465d8e3219765678766803f007c6b3465b803e35922d0c5a11e0119562d08f028ca71684782459f8b3e3d72328c59f1ebd193e2cf8f5a84bf097c7c3464b84be3e22323c25f1f09099e1338f968c8b099c7cc464184ce3e522cec59d20e1166e2cd90a08c77168478346358b423c22315c59f1ec1))) (q (q (ReplayFast.packedGroup 6 0x20c438348618cc2218606386648fdf0e3c3f7c4450fdf0f1c04a471580de19c2172c7ef05c90bd67fb82f5a01e0bd632382f5987e0bd640d82f5a1720bd67f982f5907e0bd680582f5a0320bd680b82f5a0520bd617a87158c8a1c561008715a0ba1c5616b871490bf0c6c42fc401088111361e6844c90bb43d442ec77521e520fe61f883fa17220fa3bac77504fd216e3a68c3c907720ec61f48579fca215e6538fe290a33f24428c2c71f951efe78687bf83623c3a38acfed0e2b1c543dfd0070f7f193c3dfd0250f7d213e706884f8c62382a422ce89108b209474348439d76210e0aa8eb89083429c420d0a9070b0e241c2c38503ed20fe40d8750907b406441eccab202d20ee518883b8cee1a6a41cc09d0d3520d67e4883591ae3f2a419ca8d10672a5c10342919d120a461488e8685a73f94169c2d31fc51fbe3f78c309063335c384482f8fde16b2416c705105b33cc37f40818102025604a820081d711dc075cc7d01d520ae384882b99ee1c0a414c16f1053288c414d0191053429c3a8481f9142207e5a686a08c673cbc40f46298c6618a23f6cc3d0fdb25c43f6482780d219c2412c291104b002409d481f8b42207e30982388e970c3c3a5d00d0e9740a43a5c6450e9718d43a5d0090e9740943a5480d901a3112314c0b70c5318a440ec22503f5206e853881b946642a240cca910d65205e04e83a4901b0eac406ccf90d59202e1c1880b96a61a82135c26b189120163fe880587061f8a179d01905e70bcc80b47f591ae0d323f5cc490fd7189c3f5c7eb0b450e4e0ba83928fdb234c33747eb813a1fae5a583a48fd330fc3f4c9710fd3273c33f47e798921f9e1328c328fcb30fc3f2cc450fcb26ec3f2c6b30fcb055c34b47d58faa30d23f1c7070fc7333c38047e198661f860d987e1829208aa3eec40118791f6e16b820081a71ad4069c0d30d411f5e7e487d7856a3f2a0a9cebb02a7054c75c47d583421f5628682ac8fa305d40fd44db8d92136a3e3c3d10f8f11942d9446b8d9211ae366846a8f7f19043dfd0bf0f7f416c32943a187421efe2e18c2c890b0fcc242c27f09091ec639487b18e4a081a0cdc19b09551ebe2aa87af8abe1ebe61487af8f4e30ea3d6c4a50f57275461f42e985d230ea3d3cc3d0f4f0c6c3b847a5966e1e964ff879f91b619aa3cecc3f0f3b02743b2479b985a1e6e2c387998b8219823aac37d0eab0ddc3aacc3f0eab30f43aac9d50eab0d9c3aac4a50eab19fc3aacc3b0eab25dc3aa462d987e18b64b7867e8c4b30fc312c09d0d2d15ee616857b8af6189633486258c4a18b631681fa85cf1584308405d85da017602e82e68f2b056416242a985520d023c9c5e70f2701bc3c9cc2d0f271704614478f987e1e3e4b98734873f170c1cfc5c9073f0e7c6164789a1ea1e2613f90f28f0f40643c3d0170f0f1da43c3c91f18991d963b28c3e8f0b222c3c2c89b0b550e4661483918a9e0e4625a839181461d3209cce89027304e4743409d944e0e4204cc09d013302640fb413f88be0f7209dc13b027d1dde22f83dc8eeb08742374773810608020b6c0e102db05b41164771987a1dc603784788edf31143b7cb350edf2a6c25541c7988a071e54881c78d66071e0e387068edb024c3b6c0910ed7171c30840af9c1a02be0578e0a8ed340643b4c92b202d0b5e7f282d785ae3f8a3b2c6970ecb34541af447988f230f23b1c689187d1d8664981e88727033c1c9474d98521d36186874d99a6151239ccb4d0add1bc628c86f196aa15ba2fac0710e7117c661d85f18aae17c6469834c8b17172c2c545cd877e17361e382008b3f1d04618446d958e081a192d0f5064b11bc87941c1895607060e083aa862315542e6401f864a007e00f831188460c4619383119cfe0c46188846d853211b6754846d8a9211b62b5846d8de211b6194846d9d0211b674a846d9d5e11b6007846d862a11b674d846d9d6211b610d846d9d9611b62cb846d8df211b6236859f9d8e167e2ca859f9e42167e78e859f8b3e17c679b85f19e6617c679785f18c4217c62fd85f18bea17c62f8874d8c1e1d3630d874d8c2a1d36309874d8e161d36311874d849e1d3611c874d9fb61d367eb874d9fa61d367fa874d9fe21d367f6874da01e1d36805874da00e1d36323874da0521d36812874c8ebf0aec1d7475d87d61d76044844a806700d4019c03303dd1d6e80c875b924a405a3a8cff70ea33fcc3a8c7130ea11d561e984408ea3403c3a8d00b0ea3409c3a8d0230e9b19143a5c6410e9741743a5d05b0e971c543a2c6530e8b42fc3274741910e1d0644a85aa8aef15dc626473f892e1cfe24f873b98921cee4468c328e731d4c0c2473791321cde44485aa8e6b0d7c39ac15705890d3e1a7873593ae3112232c4650e670c7c61d472f98561cbe3fd872f8abe13aa395c6b70b491c8680190208e3f400c80d46359f9e3fa2119c2331fdd0c3e7e78fee84f70c3c13d45f19e5617c217fcf2b05fd0bde17b8f1285df0bbc789459f85ee3c62216c42d1d7d16767528ebe8b3710b476245499d4a3b1228fce7b1d190a6673d8e9285070a0c14c425f8c6a08ce1198235846a097e12f851f8b3e147e2ce846d8b360bde17b846d8a9210b628f832588da0c96216831186220c9238ec24510f519564ea8c3e862309d4188441f83e230d200fc01f0ca9) (ReplayFast.packedGroup 6 0x22de1ee88b7899622de40688b7895622de0ed88b7969a22de5aa88b789b222de2f388b7989222de61f88b7987a22de27488b793e622de4ff88b7855a22de2c588b78a3222de3b1861c9167145462348b1969a149a457cc47115f0d6c457c377099522b66f088ad8132378a455c1550d8922a662388a986b61372451cae51145229e61e88a786ee222618d8888876730a41d9c38307650ffe1ff8c46914b2b3c451c6af187922264448c3c912f3f24449c2bf1f95064e0c981a08a8730a42a1c5550a870ecc2a1c0e50a85222603584788eab0c7c33f46af988e1abe1bb83dc8d47066c351c4e90a49150644388cc8a6f14dc624452180e614862aa85218a8214862af8521987614862aa85219852148604881d18ac207462aa81d1985207461598022832707fc0c9cc2b032722240c9c1d10327311c0c9c75503271abc0c9c24b032731140c9c6dd0327064c290c1fd0a431484351c1f10d47178c351cc310d470f74351c86f0d470ddc351cc3d0d472b7c351cac70d47209c351c2070d470e0c351cc290d471a8c449c5550e0521f661f887d8d1219fa3f3cc470fcf0f743f3c76309491ea60f88c308eab0ffc62346af83fe1abe62286af93aa30fa0e8c1ff03a307f40e8427f988e09fe1ee827f8ec61d520e8c24b03a330ac0e8c88903a331140e8c6dd03a3311c0e8c65503a3064c0e8c3ff03a3074413fc6af04ff201413fca9104ff2a9413fc5b304ff136413fcc3f04ff1a2413fcc3b04ff0ab413fc31b04ff07c413fcc3d04ff30c413fcacf04ff0e0c13fc37b04ff0d7413fc21d04ff1f9c13fc5ff04ff181413fc87d04ff087413fcc3104ff066c13fcc4504ff311c13fc24b04ff0eac13fc4d704ff0d0c13fc6e504ff1e8413fc0e704ff1ea413fc4dd04ff30cc13fc74d04ff0d6c13fc26304ff024413fc27f112704d40f447e798621f9e0cd87e78d4a1f9e35a87e78f421f9e5a687e68d5f092c357cc2b0d5f2224357cc450d5f1b74357cc470d5f1954357c1930d5f0ffc357c1d10d5f1acc357c5e30d5f0f74357c4dd0d5f30fc357c3770d5f30f4357cacf0d5f224c357c77f0d5f1d8c357c67f0d5f223c357c76d0d5f0d9c357c9770d5f30ec357c38f0d5f1114357c3c90d5f0224357c2010d5f0874357c2070d5f071c357cb530d5f1aa4357c6af112f1d846184893988a224e36e88938d66224e156889383e2224e61888938706224e5a6889390de224e624889386ba224e27488938e06224e44188938abe30ea1eccc3f07b31a2444741d19112074661581d18496074620281d1904e074661481d183a20f6615683d98dba0f660fe83d983fe0f660f883d9988a0f6661883d98caa0f660c983d991260f6662383d98aaa0f6662283d985560f6635983d990de0f662f183d998920f6626e83d98bd20f661ad83d98e820f663b183d989d60f663ec83d987b2225e45e87e2912712b440244b1809a07a204ac38f012b0254222407f888a01fe206807e87b330cc1ecc7d907b31f341ecc70307b31a9c1ecc12f07b31ec40c641d183fe074661581d183a20f6662483d984d20f6661883d98a5e0f6613283d99ece0f6661983d9882a0f6613783d984da0f6620b83d98ac60f6685c83d9987e0f660cd83d9880a0f6641383d998520f6687583d989620f6676a83d9a1fa0f6644483d984960f6672783d9988a0f6688d83d993aa0f6636e83d9a10a0f660c983d9988e0f6689683d98a960f6613083d983fa0f6614783d99d420f667d183d99bf20f662aa83d98a5a0f666b083d987b2224e33e88939c4e224e448889383b6224e22d889383c6224e2f18893830a224e0c688938bce224e42188939e4e224e26c8893954a224e3e3889380ca224e02c8893987a224e817889389d2224e278889387e6224e61d88939ffe224e82a8893859a224e16c88938996224e8538893809e224e066889385ba224e705801e9123311c448c3dd11231374448c377112313a4448cc3d112310c4441c445110732a422443d98aaa0f6662383d9987e0f6662283d993aa0f6634b83d989d60f6640283d98c220f662f583d98d660f6625583d98bc60f662e583d98b920f662e083d98b160f663e683d985b60f661c983d982e20f661ec888387da220e441871c83a307fc0e8488f88ca110242dc3cd1875074661f81d1880a074644481d19856074662281d193aa074636e81d183a2216e134885b89e6216e618885b89b20a7a0e8cc2b03a310140e8c82703a330a40e8c88903a331140e8c55503a330fc0e8c9d503a3092c0e8c6dd03a3064c0e8c19b03a307c40e8cc3103a32d340e8c29f03a3074442dc38310b71ad442dc3d110b7201442dcaa510b70dec42dc4d710b717fc42dcc3b10b71a8c42dc0e710b7217c42d46379c1a18de31b8e0a911730ec445c9710be1222628a8c46902f312440bc0d3102d2216308888590da13aa440d055110325dc829487f986621fe1d186a690fb2d3443ecc4910fb13a443ec3f310fb116c26e454786ee30f20e8c1cd03a307442a3426b863616ca0cdc27104d5064e0c9819a90f70e0c43dc7a10d4121e62ac834c90ef0d6c1db480587a2201243ac84d186521c63fe829e81bf0ddc06f48058b66119661f846588ca19fa0d5c6ff035706ac402486f988a21be3fe886f96a61aca436c0bf10db050c3124869825a218e08e83f29063)) (q (ReplayFast.packedGroup 6 0x44b4025cc1b009743f4025cfa300973464025ced5009710dc025c5330097179c025c827009701c4025c05900970194025cc3d009740bc025cc290097312c025c881009710c4025c2d900970824025c2cd00971554025c04b011719f4045c39901172924045ca4701172914045ce270117393c045c41101171f54045d0b9011742a4045cf67011707fc045c1f10117066c045c4e901172244045d11b011730c4045c4cb01171b94045c45b0117078c045c1df0117152c045c52d011714bc045c0cd01170fcc045cf2701170984045ce0b0117013c045c14d01170d24045c2dd01173aec045c53b0117007c045c5cb011716e4045cfff01172a94045c8d301171a14045c91901171a54045cb5501172d4c045cca7011703d4045c2d5011707ec045c903011705dc045c17b01170bc4045c71d0d7d012e461804b8fae012e2ec804b906a012e614804b983e012e623804b986a012e0d0804b84a2012e615804b8aaa012e032804b980a012e624804b81f2012e02c804b8836012e166804b8832012e625804b9bf2012e750804b8a1a012e19d804b8ac6012e1fe804b882a012e896804b9836012e87e804b9f46012e68c804b9ca2012e0ad804b8eda012e793804b8c22012e275804b8b82012e713804b8692012e061804b81aa012e85c804b9c16012e265804b87ba012e24d804b8932012e273804b89ca012e22d804b88a6012e22e804b9ece012e853804b87e6012e88d804b83e2012e0e7804b8096022e027808b829a022e2a5808b9862022e743808b85ba022e75d808b84c2022e297808b8bda022e00f808b81160b421a4c8c306931f5c1a4c5d9069320d41a4c0650693307c1a4cc35069330141a4cc490693311c1a4c251069303e41a4c0590693106c1a4c2cd069310641a4cc4b069330a41a4c1a1069337e41a4cc2b06933a841a4c50d06930cec1a4c56306930ff41a4c415069344b41a4cc1b069343f41a4cfa3069334641a4c41106931f541a4cf67069307fc1a4c1f1069313a41a4c4ef069313c41a4c8910693446c1a4cc310693132c1a4d0a70693116c1a4c45d0693073c1a4c54b069314b41a4c52f069317b41a4c36f069303341a4d0b906930fcc1a4c2610693382c1a4c04f069305341a4c2dd0693022c1a4cebb0693007c168c1f705a33ffc168c2d106930b8c1a443478d3a0d1e276834782b20d1e0b781fa81af056406bc0d7068f07ec1a3ca1d189905961e4875e82b730ac0adc555068d01de01e8077857201de0118077809e01de15d83f280870df4021c36500871cbc021c3930d3900566158015983e005661a801583420056602801598920056286801598360056623801587fa005644180159876005626c80158892005612880159a3200562af8015902a005600a80439852010e4458043987a010e2f3804380e6010e1bb8043915e010e35780438082010e1f280438dca010e24380438936010e0188684802b307c00acc35002b068400acc05002b312400ac50d002b306c00acc47002b0ff400ac883002b346400ac4d9002b205400ac449002b094400ac01500871abc021c6e50087121c021c685008730ec021cc1f008730d4021c1a10087311c021c3fd00870944021c06900870614021c04100873014021cc4900870ddc021c3e50087126c021c50d008722bc021c8150087157c018cc1f006330d4018c1a10063311c018c3fd00630944018c18500630644018cc8b006334640184041902a00fe3a1803f8e9e1342018cc35006307c4018cc31006309cc018c7cd00631f4c3534015983e005661a801583420056623801587fa0056128801580d200560c28015832200566458015980a005662480158a1a005660d80159106005668c801598760056222801586da005626c80158abe005633a8015869a005640a80158892005661e80158be20056467801591aa005600a8031882200c63ea8031892200c61368031812200c661d80318abe00c60128031804600c61618031809e00c60088031806200fe01f8041808601060208077870201de0b2807782c201de03b815b80f20f5a00acc3d002b312400ac0fb002b03f400ac611002b13ac00ac093002b02fc00ac15b002b009400ac023002b0b0c00ac1fb002b0b2400ac04f002b004400ac03f002b1a7400ac043002b010400aca23002b0c8c00ac165002b0c8400ac01509f30a2c27cc4f90fbb026c3eec49b02c11e9e37287a786d21a1238fc8d5069903e607c871f84de1f5219ac63b066b0cd438fc83d0e3d0d961bb836586ca30fa18ac515062b0fec26a430b87261a5a149c7dd0f4d06de0db8293836230ca006c00f001b0c54006cea1001b0034149ce870527321c74440758fae01d603a82939c4e0a4e712829385260c2a41ed02f107b20f481845d9a10617662ec88c59876231684288c5869e30fa2ecd0830bb3176484248c3a1da230e1ff90ea801f003c41ace75106b04bc73b47d798561f5e6b087d78ac2357a006ce9900190c2e36c830a82531f5c094c835187504660948119823214a2460c55f0c2122f62aa88bd8d561bfa45ccc4711730df445bc45307b9210e0a98843908630ca459cb4b0d6510160c98405849610160d08405880a22ce41388b3985222ce36e88b383fe22ce0f888b3988a22ce61588b3986222ce2aa88b3916622de62388b786fa22de26a88b78caa) (ReplayFast.packedGroup 6 0xbe020802f859200be1a3802f8e9200be57285ac802b004400acc1f002b311c00acc35002b068400ac251002b30ac00ac01b002b346400ac555002b184400ac5cb002b13ac00ac15b002b1db400ac04b002b0054017c3fd005f3014017cc49005f1434017cc1b005f0644017c02f00f701ec045c3f301170f24045c45b011710f4045c3af0117217c045c3dd01171d84045c31f01170af4045cc3d01170df4045cc3101171634045c69d0117146403ec16f0d2901ee2dc807b8b9601ee355807b8aaa01ee623807b87fa01ee60f807b986a01ee128807b980a01ee624807b8a1a01ee0d0807b9a3201ee10e807b809a01ee0f4807b83fe01ee0f8807b8dca01ee618807b8bd601ee01c807b8f8e01ee22a807b86f6010661e8041859201062c68041959e0d1a01cc70300731f64342403188b60592017c011005f311c017cd19005f30ec017c431005f151c017cc47005f3014017cc49005f307c017cc35005f1434017c251005f0ff4017c3dd005f114c017c6e5005f132c017c49b005f0d6c017cc2b005f0044017c555005f3464017c02f0095004660f8011988e004661a80118342004612880119856004668c8011803600463b680118096004660280119892004600a80118832004620d801181f200461fe80118a1a0046614801180d200460c880119916004601c801186b60046274801189360046156801183fe004607d801180fa0046008803187ba00c6372803188b600c61f98031809e00c60168031857200c662e8031987600be552802f808200be01886848023307c008cc3500233014008cc490023311c008c251002303e4008c41b00231064008cc29002301a4008c3fd00230684008c19100231434008c4e900230ab4008c0fb002301f4008c49b00233464008cc1b002312e4008c377002330f4008c011005f00bc0164011987a004620c801188360046206801187fa00460278011802201ee1f9807b82c201ee0b2807b80f6022e0b5808b887a022e105808b86460c8203ec02500fb0b0c03ec011189500e66148039988e00e626e8039899600e622d803986ee00e61f98039987a00e60278039805a00e6012802f857200be62e802f987600be552802f92e21c7a00dcc1f0037311c00dcc350037068400dc251003730ac00dc01500370ff400dcc050037312400dc50d0037346400dca49003703f400dc7d5003713a400dc4dd0037132c00dc45b0037077c00dc37700370fcc00dcc3d0037006c017cc29005f01a4017c191005f013c017c02d005f0094017c2b9005f3174017cc3b005f2a9438f401b802a006e602801b9892006e623801b87fa006e60f801b986a006e128801b8a1a006e07e801b8faa006e274801b89ba006e22d801b87e6006e10e801b8996006e1bb801ba05e006e61e801b8342006e0f1801b9e4e006e60d801ba1fa006e20a801ba25a006e19d801b8ac6006e0ff801ba236006e2a5801b84c2006e1b7801b83be006e22e801b8dca006e615801b83e2006e618801b8a5e006e296801b9e7e006e208801b9866006e3df801b9ece006e522801ba152006e85c801b9492006e82a801b8cfa006e523801b8096006e6fc801b8832006e20d801b9d42006e07c801b9f46006e68c801b8aaa006e218801b8b1a006e00d802f80d200be0c8802f809e00be0a5802f807200be625802f806e00be017807d857e01f634a807d8cde01f60e9807d8e9201f61bd81aa80730c7401cc03900f9006e006801b80ea006e007801b906a006e3eb801b8bb2006e461801b9c9e006e194801b9d02006e74d801b9d62006e74a801b9d5a006e766801b9c4e006e184801b8846006e193801b9cfe006e748801b9d52006e764801b85fa006e78f801b9e6e006e2fb801b8c36006e311801b85b2006e7ed801b8852006e37a801b8c16006e315801b8036022e0c8808b81d2022e645808b809e022e0a5808b9d76022e16e808b9d86022e13a808b85f6022e141808b9e36022e28f808b9e66022e2ce808b8be6022e17c808b8c2a022e78b808b849e022e797808b9fae022e2d0808b9fee022e309808b8dfa022e11c808b9fa6022e7f9808ba022022e323808b8116030e17b80c385fe030e13d80c38e96030e7f180c3859a030e18e80c38882030e16f807c81173834045c637011718f4045c0a7011707dc045c225011707ec045c58b0f3d006e006801b80ea006e007801b8bb2006e461801b906a006e3eb801b8652006e740801b9d36006e758801b9d2a006e756801b9d9a006e184801b8846006e193801b9cfe006e748801b9d52006e764801b85fa006e78f801b9e6e006e2fb801b8c36006e311801b9fb6006e214801b8dea006e305801b8c56006e0b9801b80b2006e032801b819a006e75c801b9896006e166801b9c16006e761801b9fea006e064801b85f6006e37e801b8506006e78d801b8a3e006e799801b8b3a006e2f9801b85f2006e30a801b9e2e006e127801b9e5e006e7eb801b8b42006e7f8801b8c26006e808801b8472006e323801b9fa6006e3a5801b84f6006e17f801b85ee006e1da801b80360b72025c8c300971f5c025c5d9009720d4025cc1f0097311c025cc3500970684025c251009737e4025cc2b00973014025cc4900970054025c4190097106c025cea1009703e4025c50d00970cec025c56300970ff4025c4150097)))) (q (q (q (ReplayFast.packedGroup 6 0x3f5403bcff700ef3fcc03bc23300ef403c03bd00b00ef401c03bc64700ef40a403bd02500ef1c8403bc64500ef190403bc63b00ef417403bd05b00ef416403bc64b00ef194c03bc32f00ef43041184055988e015660280559892015600d8055893601566198055897201561ad8055983e015661a805584a2015628680558342015624480558dca015615680559856015607e80558dba01560088055985a01561fe80559a32015660d805590b20156020805583b601560ef805588b601566188055808e01560388055884e015610780558f5e01562af8055940e015661d80558cc201564308055910601562e2805587e601560fd8055843a01565aa8106808f30cc023c859008f30ac023c191008f322c023c02b008f18bc023c20f008f1554023c55f008f30ec023c883008f01dc614402b986600ae35f802b9a061b0200dcc1f003730d400dcc470037094400dcc050037312400dc50d0037068400dc48900371b9400dc2ad003730ac00dc0fd0037018c00dc6dd0037004400dcc2d00370ff400dcd190037132c00dc3e70037015400dc01b005703ec015cc3300570104015c1db0057077c015c45b005730c4015c3f300570874015c10100572164015c79b005730a4015c02b008f0644023c04f008f00b4023c2b9008f0094023c20f008f3174023c427008f30ec023c5f5008f1d1c268402b985a00ae1f3802b985600ae42c802b8f3600ae614802b80e200ae015804780de011e2138047987a011e023816b841e05ae2c281078d0a041e1bd81078dee041e379865c82030034080c7d7020301d4080c8350203003c080cc1f02033e8c080cc0502033464080cc3502030044080c06302031b74080cc4702030944080cc4902031434080c1a102030ab4080c0fd02030ff4080c4cb020303ec080cf67020330b4080c6e502031224080c01b020330cc080c04102033cfc080c1e302033c9c080c7bf02033a84080ce5102030ca4080ce8102033a6c080ceb102033894080c84f02031b64080c42302030c9c080ce7f02033a5c080cead02033b34080cc31020314b4080ce9102033aa4080cec902030bf4080cf1f02033cdc080c5f70203186c080c623020337e4080cc2b020314bc080c0c902030a0c080c51f02031524080c2fb02033c6c080cf33020317cc080c6150203093c080cfdd020310a4080c6f50203182c080c62b0203116c080c3f302030874080c1db02030154080cc1b020343f4080c415020344b4080c33b0203158c080d11b0203152c080c26102033b54080c437020314cc080c56b020300ac080c14d02033c5c080cebb02033cbc080c59d02031684080c2ef0203184c080c2ff020308e4080c27b02033f64080cfd502033fdc080c6fd02030404083c715020f1e4c3b541038aaa1842080c5d90203230c080d0b9020330f4080d02f0203011c080c8810203429c080c58502031a14080caa502030dec080cfff0203012c3a840fb834203ee62480fb8a1a03ee62380fb84a203ee1fe80fb891203ee00d80fb899603ee61680fb87ce03ee1fe80fb83b603ee22d80fb839e03ea00dc4d9003503ee61680fb882603ee1f980fb86b203ee0a480fb8fc203ee0c880fb845e03ee42c80fb80e203ee318866480c7307c031c1fd1869011e616804787ce011e023806380c603ee08080fb86fe03ee13c810281f301c407cc5f501f3061407cc7c501f31cf407cc6430da9022e3f9808b985a022e330808b884e022e332808b8ba6022e1f4808b8726022a07ac07101eb16440c240cd882603361e184488023307c008cc35002307f400840c38a32030e0fd808b96aa108203dc2bf00f7235461d401b89ba006e3d3835080233014008cc4900231b74008c0110037006c03dc07b011704b41f9407b8dba01ee08e801080371b7400dc0110037006c03dc12b1851012e80c804b9252405a021cc3b00870554021c72700871c8c021c8d100873134021c1070419005600a84dc805f1a9c017c43f0ac9006e017801b983e006e61a801b8342006e602801b9892006e286801b9836006e623801b87fa006e441801b9876006e26c801b8892006e00d80438dba010e0088043825e010e12880439a32010e21880438ab2010e4488043987a010e3728043890e010e039804386ee010e01c8272805f307c017cc35005f0684017cc05005f3124017c50d005f306c017cc47005f0ff4017c883005f30ec017c445005f0db4017c4d9005f1124017c01b005f1b74017c011005f04bc017c251005f3464017c2ad005f1244017c0fd005f12a4017cc2b005f1cbc017c55f005f1344017c039005f0d34017c703005f117c017c143005f06b4017c7c9005f1f3c017c3dd005f1abc017c8a9005f17a4017c383005f010c017cc3d005f0fb4017c6c5005f10c4017c743005f1594614401b808230c200ac4970401004660f8011980a00466248011988e00461fe8011986a004612880118a1a00460d080119a32004661580118096004600d8011802200562aa80158d560056308801589d6005600a802f80e200be039802f987a00be218802f808200be618802f805e01ee105807b8f8e01ee1e6807b917a01ee381807b807201ee398807b8e8601ee3e4807b8f9e01ee22f807b915201ee2f486a68083307c020c1f1186900be61e802f8b7200be2e5802f8d5600be2aa802f8bd6) (ReplayFast.packedGroup 6 0x158c03bc41500ef44b403bcc1b00ef43f403bcfa300ef024c03bc5c300ef171403bc1e900ef3c9c03bc76100ef06dc03bc1ff00ef1efc03bcc3100ef3cfc03bd11b00ef1bd403bc52d00ef14bc03bc54b00ef182c03bce9100ef032403bc26100ef3aa403bc28300ef3b2403bc51f00ef0bf403bc54900ef3c7c03bc2fb00ef3cdc03bcf1b00ef17dc03bcf3300ef186c03bc5f300ef188c03bc61500ef18ac03bc24f00ef3f7403bc07701572164055c5bd0157109c055c0ab01f7187c07dc5a301f7083c07dc51901f72d5407dc38701f7156c07dc4db0d3d01de46180778bb201de4408077a17201de61580779daa01de1ea80778ad601de02680779e2e01de79780778b4201de3098077847201de7ec80779fee01de37e807780aa01de61d80779ffa01de397807792e201de2c180778a3201de34e80779fa620a202ac88300ab05941f940299a3200a60088029985a00a636e8029983e00a661a8029834200a6623802984a200a66028029989200a62868029855a00a607e8029808200a6614802987fa00a60148670808330ac020c5c1020500a60208029986200a660f8029986a00a6623802984a200a66028029989200a600d80298bd200a66198029802200a661680298a1a00a61fe802987ba00a61f38029915200a60d08029855a00a6615802981fa00a636e80299a3200a660d802990b200a63cd8029985200a60958029832200a60238029812600a6254802985ce00a63308029987600a62c88029910600a60b28029987a00a61f98029856600a602780288037307c00dcc350037311c00dc2510037068400dc3fd0037015400dc01b00ef076c0c2401b80aa006e623801b980a006e624801b803601de24d8077986601de1ad8077983e01de61a807784a201de2868077834201de24480778dca01de1568077985601de07e807780c601de36e8077802201de616807787fa01de68c807780ee03ee30880fb89d603ee2e080fb985203ee02080fb88b603ee38a80fb87aa03ee61880fb987a03ee10780fb8c5e03ee07d810198760406552810192e204063428101807204061a681018f9a04063e98101837622aa07dcc4701f7301407dcc4901f7006c07dc49b01f730cc07dc01101f730b407dcd1901f7307c07dcc3501f7094407dc50d01f7068407dc2ad01f701dc07dcc2b01f703f407dc6dd01f7184407dc04101f730c407dc20f01f718bc07dc05501f70ff407dc5c101f730a407dc3d501f7116c07dc4eb01f70d6c07dc48901f71b9407dcc1b01f7220c07dc3f301f7053407dc0fb02033ffc080caa502031a14080c7cd02031f4c36240fb801a03ee3eb80fb80ea03ee41a80fb801e03ee2ec80fb918603ee60f80fb986a03ee0d080fb988e03ee1fe80fb84a203ee60280fb989203ee28680fb855a03ee61580fb802203ee61680fb81fa03ee68c80fb80c603ee36e80fb80ee03ee30880fb8b8203ee61480fb80aa03ee2e180fb8e2a03ee81780fb9f4603ee00d80fb893603ee7b380fb808203ee79f80fb9e4e03ee75080fb9ca203ee19480fb9d0203ee74d80fb9d6203ee71280fb986603ee42780fb8db203ee21180fb864e03ee73f80fb9d2e03ee75680fb9d9a03ee76a80fb8b2e03ee3df80fb9e3e03ee79b80fb8bee03ee30d80fb8c4603ee61880fb8a5a03ee74880fb9d5203ee76480fb8b2a03ee78d80fb9e6603ee2f980fb8c2a03ee12780fb9fba03ee21480fb8df203ee30580fb8c5603ee6fc80fb8a5e03ee06480fb850603ee28f80fb8a9203ee2b580fb9e2e03ee79780fb8b4203ee30980fb847203ee7ec80fb9fee03ee37e80fb87aa03ee22d80fb983603ee44180fb87e603ee0a680fb9d7603ee02780fb8cb603ee11a80fb9faa03ee7f980fba02203ee32380fb987a03ee44080fb89ce03ee85380fb846603ee80680fba05203ee32280fba0ba03ee32580fba1fa03ee20a80fba25a03ee19d80fb8ac603ee24480fba23603ee2a580fb84c203ee80380fba04a03ee32080fba0b603ee85c874480ef311c03bc01b00ef12e403bcc2b00ef0ff403bc56100ef1ebc03bc55500ef157c03bc88100ef30a403bcc3b00ef3ffc03bc06f00ef318c03bd02f00ef003403bc07500ef003c03bc7d700ef20d403bc5d900ef230c03bcc0500ef312403bc01b00ef307c03bcc3500ef068403bc50d00ef306c03bcc4700ef0ff403bc88300ef139c03bd0a700ef015403bc25100ef30a403bc3d500ef018c03bcea100ef0ab403bc0fd00ef394403bc32900ef3a0403bce9b00ef3ac403bc01100ef389403bcc2d00ef126c03bcc3300ef213c03bc6d900ef108c03bc32700ef39fc03bce9700ef3ab403bcecd00ef3b5403bc59700ef10a403bcf6700ef43f403bc41500ef44b403bc33b00ef158c03bc48900ef446c03bc54b00ef098403bcdf900ef30ac03bcfa300ef010403bc1e300ef077c03bc45b00ef1efc03bcc3100ef3cfc03bcf2700ef0fcc03bc6f500ef3c7c03bc52d00ef14bc03bc04f00ef053403bc60b00ef3cdc03bce9100ef009c03bc65b00ef3aec03bc5f700ef3aa403bc2bf00ef10b403bc59b00ef08d403bcec700ef186c03bcfcb00ef0be403bc2fb00ef188c03bc60f00ef3f6c03bc25f00ef3c7403bcf1700ef1c3c03bcf3300ef3cbc03bc5f300ef168403bc61500ef184c03bc24f00ef08e403bcfd700ef)) (q (ReplayFast.packedGroup 6 0x2ac013c6e5004f307c013cc35004f3014013cc49004f006c013c269004f0994013cc33004f066c013c6dd004f0044013cc2d004f311c013cd19004f114c013c0fb004d00de61880378d4200de34280378dc600de36180378dbe00de32e837a804f01c4013c427004f30c4013cc2d004f30ac013c041004f083c013cc29004f01bc013cc3d004f281c013c029004f1994013c5c5004f1804013c5a3004f2d54013c685004f1b9c35a401f8022007e616801f8dba007e68c801f81f6007e00f8027808230a200fc8c3003f1f5c00fc5d9003f20d400fcc1f003f30d400fc1a1003f301400fcc49003f143400fcc47003f094400fc011003f30b400fc01b003f099400fcc33003f215400fc0fb003f394400fcc1b003f43f400fc415003f44b400fc33b003f158c00fc0ab003f114c00fd11b003f152c00fc261003f116c00fc859003f3b5400fcf27003f339c00fc071003f018c00fc269003f30c400fc52d003f213c00fcf67003f09b400fc26f003f1b7400fcea1003f389400fc3fd003f3e8c00fcd19003f01bc00fc057003f318c00fc061003f0f5400fcc3d003f40bc00fc881003f281c00fc043003f208c00fcebb003f19a400fc093003f01dc00fcc3b003f3ffc00fc883003f0b3400fc419003f13c400fc3f3003f312c00fd0a7003f013c00fc037003f30ac00fcdf9003f010400fc52f003f196c00fc027003f0afc00fcfcb003f42e400f4077985a01de03b80fb8cfa30aa03bcc3d00ef25c403bcc2d00ef281c03bc66900ef30ac03bc72f00ef171403bc51900ef05c434e40438022010e616804380de010e61e8043940e010e8178043983e010e61a80438342010e60280439892010e00d804384ca010e619804390b2010e623804384a2010e1fe804387aa010e030804398c6010e02b80438156010e229804388b6010e67380438dca010e038804384d2010e61880438336010e36e80438a1a010e68c80439836010e03b80438c9a010e02180fb899603ee27480fb910603ee22280fb89b203ee4bb80fb8d0a03ee61d80fb986603ee61580fb8e5e03ee2af80fb8f9a03ee1a680fb8d8a03ee46881548087307c021cc0500873124021cc350087006c021c26500870044021cc2d008730cc021c85500872164021ced500871934021c09300870684021cc4700870944021c3fd00870f54021c4530087116c021cce700871b94021c4b90087230c021c7d700871764021c83500873944021c8810087306c021d0fd00873014021cc4900871054021d12d0087307c021cc3500871434021c33b0087158c021d11b0087152c021c26100873c9c021c0630087006c021c269008730c4021c52d00870044021cc2d00870994021cc330087213c021cf67008709b4021c26f00871b74021cea100873894021cc4700870ff4021c1a100873e8c021cd19008742e4021c04301f730ec07dcfff01f7220c07dc2cd01f7106407dc4f101f70fcc07dcc4b01f7429c07dc04f01f7053407dc03701f73aec07dcc2b01f737e407dc04101f714bc07dc65b01f7009c07dc893003d010e0088043985a010e5038043983e010e61a8043980a010e62480438036010e13480439862010e13280439866010e0cd80438dba010e623804387fa010e28680438342010e68c80439836010e552804392e2010e34280438d3a010e1b48043808603ee36280fb8f9a1cba021c97100873124021c15500870534021c8d100870fcc021c883008713fc021c34d008728d4021c55d0087154c02140ab80e202ae60f80ab986a02ae60280ab989202ae00d80ab84d202ae61880ab84ca02ae61980ab833602ae00880ab985a02ae62380ab87fa02ae12880ab8a1a02ae0d080ab9a3202ae60d80ab87ba02ae26e80ab915202ae1f380ab89d202ae44180ab888a02ae26c80ab987602ae18080ab86da02ae61e80ab886202ae61480ab98c602ae03b80ab812602ae05580fb90aa03ee32680fb90b203ee67380fb83d203ee1ea80fb836e03ee61580fb8e5e03ee36280fb8abe03ee2e280fb8b6e03ee1a380fb8aca03ee39280fb8cea03ee1a680fb834e03ee10380fb870603ee0e284d68157024c055c269015730c4055c265015730cc055c19b015730b4055c08b015707a4055c1b7015730ac055c3ed0157157c055c62f041d022e134808b9862022e132808b9866022e616808b8876022e31f808b81161a7203bcc1f00ef30d403bcc0500ef312403bc26500ef30cc03bcc2d00ef00a403bc67d185500be01782e4805302ac616401b8022006e616801b988e006e1fe801b983e006e61a801b84a2006e602801b9892006e286801b8342006e156801b81fa006e00d802987ba00a62f4802987ce00a66198029805201de038807780ee02ae33480ab99ce198203bc00d00ef01d403bc00f00ef1f5c03bc83500ef00a403bcd1900ef004403bcc2d00ef018c03bc6dd00ef307c03bcc3500ef068403bcc4700ef094403bcc0500ef312403bc50d00ef0ab403bc0fd00ef010403bcc2900ef01bc03bd02f00ef30f403bc07100ef318c03bcea100ef394403bc32900ef3a0403bce9b00ef3ac403bce2500ef006c03bc5e900ef30cc03bc84f00ef1b6403bc42300ef0c9c03bce7f00ef3a5c03bcead00ef3b3403bc42900ef3d9c03bc3fd00ef0f7403bc3e700ef22a403bcdf900ef30ac03bc33b00ef) (ReplayFast.packedGroup 6 0x2f6685869e817702ec05ec0bd05950e063ec84ea86ff30ac1bfc4eb06ff337c29d434988160f72125cc3f0497311c125c5150497092c1a4c971069330f41a4c3fb0693078c35743438d920d0e366834389920e0a199d0fd06671054130433198620cc63cb86a4865f04ec743432998560ca62e183298cfa184204cc5dd01310c8e1fd8c3c813317bc04cc56d01310c866228321954a0c864ed84aa863b11d418ec189063b01240d54319874e1992184c0bf06131e541af416b987e05ae332816b90c205aa17bc86705ef01a461642f587a20bd624384aa85e330d4178c81106810b7e40a848a85bb311c16ec45708650b5661a82d5909a1b4a168c5d905a3230c17a42c38bb20b0e461883e857b230c15ec5d90ea10a662ec8299918620a212fc5d90661086e41a821b8fae097a006c00d043509e6006842881931f5c06442758fae0c22139c835053101d603a8328846b1f5c36c4233906a08ce3eb823284631764199422f918608c2106c8350a3d0826461864e83cf176432541df8bb2194a0e9c7d703a720d417b41c5906a39fa0ddc8351d01003e0078e9a8363013410040cf819e06c60b381fa83571fbc220417b985605ee3fd804082ef311c0bbc3eb02ef1cfc26e417386d205ce24186b282d719fc0b5c14502d71a6c0b5c9c70fa1053604487728297024c0a5c0910297199c0a5c67d185504ce22f813386b60eea083c09d020f07ec083cb9f0749040e40481039862040e5a68342820330ec080c8d310f103f661680fd8b46199a07ccc3f01f325c434e40d1916e311a055c71701571c34626408b80d6022e1bb8476810f0f44043cb23111d01de27b80639246018e48d8c4c80c31f4c27540579852015e50f8057944e015e2c580578a8a015e29480578c3a015e46d805781a20272023c499008f0dbc27040439856010e40a8040806f22a436240278782080200fcc49003f2d3435e401b9876006e2ac87f48023307c008cc0500233464008cc3500233124008cc4700230684008c3fd0023004400dcc2d00371b7400dc01b003f099400fcc33003f007c013c0fb004f009c01bc859006f19c401bc0411851009e0088027985a009e07d80278dba009e68c8027804e00de0208c28804f3014013cc49004f307c013cc35004f006c013c265004f30cc013c269004f30c4013c037004f1e84013c027008706c4021c1a100871434021cc4700870944021c011008730b4021c0fb00871b74021c3fd00873464021cc1b008704ac021c043008f07fc023c04700af1a1402bc45f00af137402bc1e900af13a402bc09300af220c02bc4a91875011e623804787fa011e00f8047983e011e61a804784a2011e0d080478256011e0c880478ce2011e60280479892011e28680478022011e616804781f6011e00d804784ca011e619804784da011e13780479836011e1e88047954a011e2d980478f8e011e26c804788aa011e1bd8047810e011e61d8047863a011e18c80478826011e61e8047959e011e01880478402011e503804781ea011e33780478296011e01480478a7a011e15f80479896011e04982c28087311c021c3fd0087307c021cc3500870684021c01f008719c4021c03700873014021cc490087006c021c269008730c4021c2650087018c021c6dd00870044021c25100873464021cc1b00872dc4021cb5500871f2c021c043008f1d1c023c7530e0d010e61a80438342010e33880438256010e61980438f46010e2868043985a010e07d8043884e010e0fd80439406010e33280438052010e41b80438126011a01bcc1f006f30d401bc1a1006f301401bcc49006f143401bcc47006f094401bc011006f30b401bc0fb006f007c01bc01b006f09a401bcc31006f099401bcc33006f066c01bc063006f1b7401bc3fd006f346401bc043006f30a401bc671006f04ac01bc191006f322c01bc6d5006f1a9c01bc35b006f22a401bc4cb006f118401bc3e7006f00dc02bcb7100af2d5402bc5a300af015c030c02900c3171461540578e8e015e32180578ea6015e38380578fb2185a01bc6e5006f19c401bc03700af1a1402bc59100ad010e0088043985a010e07d80438dba010e68c8040805f0fcc4414027803e009e60f8027986a009e60280279892009e00d802784d2009e618802784ca009e61980278336009e36e80278022009e6168027988e009e1fe802784a2009e28680278342009e42a80278f2e009e0218027805e009e6148027804e018622f806196d6018659a8061915201861728061887e0186353806189ea0622017cc33005f30c4017c797005f311c017c061005f1f14017c45f005f2dac017cb35005f22a40174043980a010e6248043983e010e61a80438036010e13280439866010e13480439862010e3cb80438022010e616804390aa010e00f80438336010e36e8043988e010e1fe804384a2010e0d080439a32010e60d80438ba2010e6148043808601de372807781f601de0f3807781f201de01b8077884e01de5aa83e880c31aa409940378dca00de338803788a600de01b80618d0a015e22a8c3c80870994021cc33008709a4021cc3100871e5c021cc2d00872154021c19b00871434021c3dd00871374021c8a900870f9c021c4e900870fb4021c88300871114021c643008730ec021c36d0115009e2e880278d621f1200fc01f004f))) (q (q (ReplayFast.packedGroup 6 0x10b63ff842c8c7f311431fc7f90c7d1ac61558c308d5b3fb4356c6410d5b403481146a589361a9611b84dc8c6b30b431aca070c69030e13480c3818630c2172cc3105cb060c172469f98661a7e1d1869f82fa21fa347c31b08f11a2e1ad868b89360fb219fcc3f067f0e6419fc33f0ceb25cc33f466d8f5630aa335cc3f0cd730143ce4669988a19a6008865393aa12aa327c0710c9f164421b464d805a193662e802482fb05f436a4531834614c63bf85308c970ff4441464395361dd2154c3990553068c154463f988a18fe5a6863f980e0eaa31dcc330c77312431dc49b0c77141431dc7e10a6d07462aa81d19852074601e81d1804607460e8863b857e18ee61e863b93fe19aa31bcbe30ec9147e615851f93aa147a2aec8670ab918d62c8866082b313ac0acc61102b305642c5436d86da1cca318c07308e918ae0fe8c3487cf068423a437d87ce0df61be8c2c8c3f30c430ccc2b0c33146430b460587ba037603880dc8c030ffc26e423f8e8208fe26e823f847e30ca06ec3e701bb037433045f1986617c611f83ba845b08ac116c06d045917767ff85dd90ae3ff22b2c1ff0acb1e3461a44ad988e12b61fd86ae8427084c256cc45095b0f84256c4ad1855154e1ff86ae8a13311c284c1330a1332bc45443e183fe30d2047c097011d0e661cc8c2a814f03a4053cc2d014f097c053c1f7014f029c1f6421384260f8661a83e187c230aa172cb5305c9128662484a19862128621484a1969a12861c983a489331264250c4a10e750f863448c3e83ab07541d2428d83360ab2109c213051b004461f4213988e084e12682138aa6084e372821384260a361ff828d851a0f861ee83e18bce0f8661683e1987e0f8633e8c2a851b1454623421384260a360f88c3084271774109cc4704270934109c5530427084c146c19b051b1454146c2ad0341084e2ee8213988e084e12682138aa6084e109828d8a2a0a3615681a0842730fc109cc4704270934109cc2b042719f4109cc2d0427084c146cc3d051b0ddc146cc47051b0fec1f04213987e084e61582138cfa084e61682138d0e084e33c821399ca084e6238213849a084e2a98213966e084e59a82138f86084e3e082138f6a084e3db82138f7a084e37282138342084e0ff821383c2084e0fe821383e2084e0ee8213851a084e2b2821387a2084e5b682139522084e35082138ade084e1a182138a32084e4f982138be2084e6168213988e084e1fe82138416084e284821389ba084e454821381d2084e109887e8be310dc2f8c20b0a1115966158565988e159615585659892159613285659866159630085658a76159635285658aaa15961c18565985215962f885658d4e159638c85648c0318142c645f58a7617d637086a48be3311c2f8c3fd115117be5b685ef8dc61a822f6c1d1187517762ee8c2a8bcf0df40c945dd8d1230fa2eccc2b0bb3270c2ecc5eb0c2d021e043867e801f003c75941bb801e3ac203ac0750375154e1cc8c2a86fb0df462343998d160e661cc8c34820f041c624402f8a0e00ba1c8c3911855106e2a98c2c86f3106c615408b811630b218ac379062900c61fa80308ba72b4445245d195ce228a2dec81f1861037e12e80de8b5b271c3d2431190260c4217ac6e505e90b1e1638c44827f091409f459b825e17d22c6c6b30b1b1f64381402f834200be1fe802e8b0725c42c1c58318750e76550839c88db2b542364583879a082a22bd00708af402422bc4571ffd15b661a856d8f1a15b660e84c08ac3158461a43a994460ea22b0c78d0abb20041a04559825215662c18c3c8aa719ec2a9c5c30cc10c7e552831f98760c7e18d831f863e154e61f8553987a151e3418547940e19fa2a2cc2d0a8b19f4330453d986a14f6344853d986a14f644386d2828330ac0a0cc3b0283157c0a0c72f02831fec0a0c66d028318440a0c519028305041a64529986a14a6344852990260d0228fc6890c21140661585018abe1406403832889f31fdc46644e78abe083a248cc49092309c41a2448b986a122e3fb848b912a1b4a1f2c3e50c21121e4588c4489073c34241c1b71e1d117e220845f998a111a22bcffd08af215c31a44558d1e115668986748183029c060443f867210fe1aa843fa0b60cde3208337866e10fe41e901e826f30b409bc2550a01049e0938137826e1c1a219cc8b0ecd10b628c86b488531ce4618441b8cf6106e2e08610883330b420cc67b0f350c9e6158327902a1842163c6ad058f3414359425f985a097e23b825f81d2097e1ba80ac84630c6c118c3cd089508be389822fa04e08be322822fa0ba08be811822f8c8208be82d822f846208be80f822f8c7608be82c822f84be08be11782c7a17242fa05cc235017309d405cc0b9115902de70680b79c1602de42780b7816e30ca05cce0d017302e470540179852005e32d8017802e19420e2c3270389006e1a6801b80360b1e1638c28882b25b434e44119d76104638d8eb886ab41741aac23106ab077c1aa440d8b8a07ea1f4c70107d333bc38142cf93760b3e4e381fa856b30ec15acc3d056b0ad416743e599c61862094c851025304a4614408f811e07da1ebc23107af097c1aad0bf041104161aa810487871844184c30909d502fe30880bf817e13aa1c3cc33070f2d541c3cb53070f168c1c3c3a3005502f661880bd8d4a) (ReplayFast.packedGroup 6 0xec419ec4a7067b21242d542b9986a0ae6424853c814f30fc053c0a70573309415cc1ff18690a9608f82a583220a9602782b8814f0df4053cc3f014f25cc053c005014f3384053c5cf014f16ec053c5dd014f3124053cc47014f126c053cc33014f029c152cc31054b0a9419ec1ff18690afe1a5871e854b1a24152c741054b1e34152c8491199029e0fc80a7986a029e3c680a790920ec2002c0a7000b0014152cc35054b30fc152cc1b054b07fc622422384463d9a151ce0d054702bc391425f88ce097e1e284948453113c114c3cb04530aec114c407045304c41d74225958e089656a82259636089658b8472837b141c62440a7800a029e05381bd873e06f661f81bd988a06f64ea81bd92e606f661a81bd99c206f62e181bd8b9e06f62dd81bd812606f60de82258732089623b822586fa08962ee82258d32089662482258752089662382258a0e08961a2822586d2089655082c6837b30fc0dec973037b024c0dec67f037b1cd40dec37d037b0cf40dec477037b1b940dec2a30775029e00280a783fe30d2002c005014f3114053cc1d014f16ec053cc3f014f25cc053c689014f2754053c735014f2a841634005800a029e6128c3e800b311c002c4c5000b170c002c5cf000b16ec002c093000b30fc002c973000b1a24002c4a7000b0894002c005014f0a94053c1f9014f30c4053c39f014f097c053c477014f30cc053c37d014f0dd4053c36f014f2124053c887014f1e5c053c2dd014d001661f80058d1200162b08005873e00162e180058126001642480059866001612f8005857e00164248005986600166248005987e0016344800599c200162e180058b9e00162dd80058b920016049800586fa0016252800586ea00161b78005818a001634d8005828a00164e880058c0600160fb8005845200161d4800583f6001661d8005837a00161a2800586d20016240800588ce00163008004844b3124112c225098711a4261c1fb0987130c1a244a7987e129e4b984a7894e15622a6c9bd059113162e784c58b76131662384c58a06131613e84c5987e131635684c59892131661284a78592129e4de879c88a3378406440059852001617b800485bb1a6c16ec14505bb05c40fd400582e200160ba8005986200162a6800584be001600282bf85ba0afe22880e0800b05c4002c175000b30c4002c54d000b001415fcc29057f031415fc377057f0dd415fc4a7057f131415fc1f7057f15bc15fc2bf0e43221c390c2290e43089c390c03b0e430544390c13100491536619854d90921532356cc250d5b1a24356c9730d5b21f4356c5590d5b2754356cc490d5b3114356c503188d177604e85dd8ab2177630686988ab3156461f445188a202b22accc091071135e1bb84be857b1b5415ecff7057b3fcc15ed011057b409c15ec645057b000415ec355057b0af426bd05b09af1774356443f988e10fe28880d087b7311c1edc50507b50a060288280866b30fc19ad0b9066b206c0c0432f865e3a2216cd00703031b540c0427980e606220ddc2550377048c31841b58e420cd20c5c07503171cf40c5c483031704a40c5c6d503173a540c5cead03173b1c0c5c59503173c6c0c5cf33031717cc0c5c2750317108c0c5c1c503173a440c5cea903173b0c0c5c56b03173c5c0c5cf2f031716840c5c3170317093c0c5cfd7031730cc0c5cf69031702bc0c5c613031703240c5c23903170a0c0c5cfd3031708340c5cff3031716740c5d00b03170bbc0c5d02903170bfc0c5c001031709ec0c5c30f0317401c0c0d025087d029661980a5836a029661980a5814a067209cc52f027322b4618400d801e00360c0800d82720036619800d801a062e2088ed48273003c09cc18102a5003e03a800f801e04e674a8139831604e66188139837604e609c8ea0831701d40c5c00f031714b474a41298ab204a661d81298252062e16c8c3c83033b2c13c40e78316039e0c080e7870620aa072c0e501cf039c26b4747987e1d1e51382c48e8b30ac3a2cc450e8b276c3a2c6b30e8b1f4c397473f830a1cfe0c4873f8092025203ac0750e7b394439ec3991c9d1cee615873b83f61cee28c873b937a13aa16cc2d90e77225c61442919d8e0a4676482919d760a4675482918e520a461488e908e730f4439ccaa110bd0f9e03783e68e670e64399c68305591c9e04981e886670ccc2a541ed833607b644382ac83cb07b40f2c1e50a39196e619865b8f2e196e2d1865b90aa0fb2328c6c90ca31de438440198cb6006600c86508e4b429c392c3a921511c8e31e8c328e3f11a424a471d85f61c760a98ec28e2b3fdc38ad00f0e2b404438acffd0e2b215c7f843498692311a37cc40b0d5d1406615850193a21402264c4c909d9155e08e8557825a155e100855787e6155e1df8448856f1a2415bc9d1056d0de62ab83788db330f436cc3fb08991b5682a86d586da414a2f7c7f70d95092e61f824b9876092e4e7824b954a092e008824b9012092e0d0824b8956092e623824b8dca092e28a824b87fa092e1ee824b86fa092e615824b8a02092e2f7824b985a092e624824b84961b561b386d590fa1b561cc87d48bdf30fc2f7cc2b0bdf157c2f7c8850bdf0e642f7c68905590a360d1828d851a17ba361c77f0a83212c2a046bf87fe22a235ec871188910b6618842d96aa10b6087842d8212)) (q (ReplayFast.packedGroup 6 0xe60c38039988a00e66148039987e00e64ea80398bae00e60fe8039854a00e63e18039988a00e60ee8039806200e661d8039954a00e62af803980721cba152c025054b07c4618427f897209fe25e827f86fa09fe61f827f988a09fe4ea827f855a09fe60f827f8efe09fe1ec827f84fe0a961b382a590fa0a9604382a58dfe0a9661d82a586da0a961e482a589c60a9603482a485db311c176c02505db1454176c25305db0ff4176c1e309b909fe60f827e858b3114162c253058b11ec162c11f058b04c4162c02f0495089e04282ec839730fc0e5c9d50cd5067629e819d8c6613120c3c1ff0049053e624814f87ea053e1f5846681b3089c06cc04d0339009662380258b9e00962dd8025986a009636a80258a9a00961e88025986a00966238025800a00962e480259852009667080258b9e00962dd80258126009661f80258d1200963788025804a036606c814f80d2053e1fe814f829e061e1e681879952061e1e481878cd2061e39f81878f72061e0d18340829f30fc0a7cc3b029f27440a7c55f029f25c40a7c765029f11540a7c14f0589036604980d98b9203662dd80d98b9e036667080d9988e036661a80d98a9a036637880d9804a036661f80d98d12036643280d98efe0d02012cc3f004b1a24012c3d1004b30a4012cc0d004b307c012cc45004b0f3c012c3cd004b15cc012cc3b004b2744012c55f004b25c4012c069004b0ff4012c455004b0d34012c8d1004b2354012c3a9004b068c012c361004b0364012c701004b04bc012c187004b072c012c02508ff081c23fc04f08ff00242e643a9879a0ea661d83a9878e0ea662483a9987e0ea630083a989a60ea626583a989ba0ea61f983a986fa0ea623f83a989fe0ea61d480f88de3311c12e454d8f761532356c11f0d5b052428540f981f230fa2a6c5bb0a9b173c2a6c0050a9b311c2a6cc350a9b1b542a6c6ad0a9b30fc2a6c6890a9b17242a6cc290a9b33842a6c3fd0a9b1bc42a6c3410a9b068c2a6c30f0a9b11042a6cc490a9b0db42a646f1800a1bc662386f1987e1bc635686f18b761bc62e786f1986a1bc636a86f187fa1bc634486f18b921bc661486f199c21bc660686f1983e1bc662486f1988a1bc618786f18d961bc637886f5910e1bd661886f583ea3112378cc490de330cc378c49b0de3114c26e46d5987e1b5634486d58a221b5628286d5984e1b5662286d598921b564ea879c8a9b30fc2a6c09d0a9b1e742a6c54d0d3503e64e880f88d5b0964623430f83460c3e3bf82c883034044094c30f02534034094c129030340a40c04019803230a22b1cc310ac71bc40fd418180020602151ce0b05470304151c2a310390b2603482c9859210e2199c3330ac51a6612783ca8c9b3aec326c7b11d71030670680c18182382a307c56b0a7918363978c3a88cf14dc233c467040110e626984388c0708e4262460187aa18062698601813617322eec36d0cdd15ce3bf8572890722742df443b8a9210ee2b5843b8a7a10ee797843b8b4210ee18b843b849e10ee1e5843b857a10ee262843b847210ee309843b84ce10ee7b3843b85fe10ee0a9839f8b3a0bba19ec64d18510b760348184859304c40c2417d82fa1a9a002c0050593311c12e4005987e001600282c9984a0b2661a82c998360b260ff8c4482eb09a40bacc3102eb05d416e4005800a0e7a0abcc3f02af27cc0abc69902af05bc27640058f76001661f800592e60016002815799c2055e2e181578b9e055e2dd81578126055e19e81579892055e13881578bba055e132815784d2055e61981579862055e3cb81578592055e1cc81578c1a055e2ff815788ee055e07481578ade055e1be81578d32055e0ab843b83f610ee31e82dd82e210ea164c265059330cc164c269059330c4164c797059309c4164cc3f059325cc164cce10593173c164c5bb05930b74164c2c9090726f4241c5eb09050b7613482dd98620b7616e86018d3618060a286018fa210ea2eecc350bbb09f436944838f1e15ba22bcc4508af2a8433441298252115a0e2c73d03890d5636a8354845f1b5411742d18daa0b42161c6d505850a6636a82988437120c10dc73d043704a410d42838e7a0a0a005c129001508ce24182338e7a08ca187c129061d079e36a81e68b5704a430741d38e7a074e24181d285df120c177400d801a16ae24186f48b33120c2ccc00d0b3114f62418f16898b04a47e944c38daa4162007c00f1d9501d603a8e96894f003c766448189063c6a227c4831e3d0f2e0948fd6869704a47ed43458daa416a163c6d520b9029e03a8e94800b0e7c002c005014f30fc053c0a7058f3114163cc1b058f311c163c5bb058f173c163c5c3058f0cf4163cc49058f3324163c2c7068b0e641a2c763068b0ab41a2c1a118690b1e61f82c7988a0b1e4ea82c798360b1e2dd82c78f1e0b1e55082c6867b30fc19ec973067b024c19ec5dd067b129c19ec37d067b0e6423b40a7814e0e7a16cd00b05b33fb416cd02905b1029e61f80a7814e0cf6612833d83fe30d2053c5bb014f173c053c093014f170c053c0a7067b11dc19ec399067b0d1419ecc49067b001419ec33d069730c41a5cc3f069733841a5cc470697126c1a5cc33069707fc15c4345987e0d1660484a6867b30fc19ec5cf067b16ec19ec1f9067b30d419ecc25067b311c19ec78d067b) (ReplayFast.packedGroup 6 0x3da4065c00d0197003c065c5970197113c065cf3701971884065c5ab019708d4065c42301970714065c07501973ab4065cec701971654065c48101973ccc065c5fb0197186c065c62301970d2c065c5f301971854065c24f01970f2c065cff701971bf4065ce9101973aa4065cec3019715ac065c53d01973cbc065c5a10197184c065c23901971314065cff301974044065d00b019740a4065c00101970b04065c18b019706d4065c0cb0e490b161a184f6842b08f410ac12b042b07a410ac069042b03a410ac2150a150b0632282c186720b0641e90228437095410dc1a3043704ac16e41b5858e06d610d81b5846606d680481b5a04a06d619b81b5836a0b061a282c189860f5a154cc3505530e64154c2c104f73434363420d841a09ee169827b84f60a0a152cc3f054b16e4152c5cb054b162c152c9bd0c490a5e3ff873a8513108c0e2427f85e60af2065c0cb076909f613b827d852e1b1a13dc0c10191092e66483b6848f1d6c15e415782ae30f2120c25d09bd061e3a3835e82fb21040bec0030e49022e141808a818701a4356408b84f6022e106808b873e0bfa035c1c500d7108c035c31300d7389c035c84f019100de320834480370a0c1064005803600166228005800a00de61e80378b9200de6148037806e01ae61f806b93aa01ae3dc806b99c201ae008806b895601ae623806b86ee01ae1fd806b82ea01ae5528c3a806f001401bcc3d006f00dc035cc4700d70934035c51500d7078c2564037800a00de61e8037812600de2e480378b8600de6708037803600de0458037989200de6228037986a00de6038037988e00de1bb8037985200de035803787f600de0ba8037987600de0618037806e05f623b817d897e05f61a0817d848205f6154817d986605f63bf817d831205f6110817d87720c82061c01b01873114061cc350187022c061cc490187301c061cce10187311c061c247018730cc061c24101871a2461f408b8036022e622808b8b92022e614808b800a022e61e808b99c2022e04580c3818605f6623817d86ee05f6282817d87f605f60ba817d87be05f61908c3a81870964623408b986a022e00d808b988a022e60f8c3e806f1a2461f401b83fe006e2e4801b9852006e002801b987a006e035801b99c2006e2e1801b8126006e61a801b988e006e1bb801b8186006e00d8037848a00de424803790ca00de26b803784fa00de6198037881600de0be8037893600de3a08037844200de6248037831200de0d180378d8e00de6068c3e8037030c00dc005003730f400dcc4700370ddc00dcc350037172400dcc290037338400dc5cf003716ec00dc24b0037097400dc40b003709f400dcc3f0037061c00dc0370037312400dc5050037022c00dc1a300370c3c00dc3c70035092e061824b800a092e61e824b988e092e1bb824b986a092e670824b987e092e288824b87f6092e3bf808b986a022e344808b8d96022e3a0808b910e022e04584ca830f30d40c3c689030f3034245417d876e05f666384ca82eb222461e4037986a00de6128560803730f400dc2790037134c00dcc3f00371a2400dc06b00370c7400dc44d00371ebc00dc36d003730ec00dc9d10037006c01bc439006d006e61e801b87a2006e2e6801b803605d604f8304818707d4618408b848e30ca01bcc49006f303401bc09d006d00e66f080398132378a01bcc3f006f0db401bc31b006f0d7c012c9d1187500162e480059852001667080058b8600162e780058b7600160498005800a00966238025804a00de12980378a2a00de61f8037830e00de622803793aa00de01c8037873200de30480378bfe00de33c80378d0e00de045803782ea00de0cd8037851200de64d8037986200de1258037989200de061803784ca00de2108037986600de19880378f2e00de0be803788f600de034803787fa00de0088037826200de0748037859200de1ea80378ede00de31e803785ea00de0aa803682fb30cc0bec79702fb31140becb5302fb27cc0bec19b02fb214c0bec69f02fb2b940bec6b902fb07f40bec65102fb1b340bec76f02fb2a6c0bec06302fb29240bec82d02fb13b40bec72d02f9092e618824b988a092e670824b980a092e214824b8f66121a0bacc4702eb00940bac25302eb00e40bac39902eb30fc0bac68902eb14540bac2ad034100e60128039834200e62dd80398b9e00e60c38039988a00e60e58039989200e661f803993aa00e66238039800a00e601280398a2a00e612980398b9200e66148039807205d6145817582ea092e23d824b8742092e008824b8ace092e1b3824b8c9630ea0bac02502eb16ec0bac5cf02eb33840bac18702eb00e40bacc4502eb072c0bacc4902eb09940bacc3302eb030c0bacc3f02eb27540bac85302eb05d4125c765002100e66238039804a00e628a803984a600e601c824b849609fe0f183dc8497311c1fe41818b3a060611c818185de0606262818185fe06067f9818184f6060201cc005007316ec01cc5cf0073061c01ccc450073072c01ccc490073311c01cc0250073145401ccce10073172401ccc2900730b1401cc2530073024c01cc5d700730bb401cc4bd007309fc01cc0d5007300e4125cc4504971454125cc290497092c152c64b054b159c152c02f054b0cf4152c04f032100e62e4803999c200e66238039804a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1166228045938622ca01ccc3300733d9c01cc64d0073184c0c04033807200ce01980458a22311a01cc239007330ac01ccc350073203c01cc6590073170401cc3e3007330a401cc77f0073086c01cccc3188d00ce622803385ba00ce11c8033986a00ce6158033988e00ce12c80338a0a00ce6618033987e00ce344803393aa00ce01c80338efe00ce10d8033985200ce2dc80338b9600ce3128033813a00ce1be8033808a00ce0198c30808b311c022cc45008b121c022cb4d008b2254022c6e5008b21dc1d240339f4200ce6158033800a00ce7938033986a00ce01c80338efe00ce76a80339c4e00ce1778033834600ce16e8033988e00ce6618033843600ce61480338b9600ce61f80338d1200ce62280338b7200ce0e58033987a00ce0dd80339d4200ce12c80338c6200ce0968033848200ce11c803393aa00ce312803386fa00ce0c3803386da00ce0398033860e00ce04f8033865e00ce05380339d5a00ce25380338b2e00ce22780339e6e00ce0068033812600ce0708033808a00ce31080338b5600ce0248033840200ce87e8033a23600ce8968033882e00ce28280338dd600ce2a580338f1200ce1308033860600ce81880339e8200ce01980678bee019e55280679536019e30d80679876019e7ff80679086019e3118067855e019e16b80679d8e019e1a580678546019e38580678b2a019e11a80678902019e21180679e66019e0e280678be6019e74880678c2a019e7548067849e019e76180678796019e2b58067833a0b42022c2231ed100ce16e8033847200ce6158033986a00ce01c80338efe00ce6238033998600ce10d8033985200ce2e58033987e00ce3448033988a00ce4ea80338b7200ce312803386fa00ce049803384b200ce0e58033987a00ce039803381c200ce0c3803386da00ce183803380ce00ce0d18033848200ce04f803381be00ce02280338c6200ce0968033825e00ce0dd8033999a00ce2828033901e00ce2f1803382e600ce35980338e0600ce1db8033969600ce09d803386b600ce11080338b1600ce6198033859600ce0b38033911a00ce143803380da00ce1428033850200ca01ccc2b0073311401ccc470073389c01cc2ef007330fc01cc9d5007330d401cc6890073446c01cd12d00730b7401cc2390073105c01cc50500731bac01cc54b007342e401cccc3007343f401cc0050073096401cc80f00733e8401ccf270073024c01cc27d00731b1c01cc8950073223401cc1af007330c401ccf41007330cc01cc0af00730c1401ccc290073333401cc5cb007302a401cc76100731b9401cc45b0073117401cc5e3007337e401cc4eb007307cc01cc3210073133401cc03901330264059ca9b01673a84059cfff016707bc059c15301672094059c0bb01671c24059c6ab1da902a661a80a9987e02a634480a9988a02a64ea80a99f4202a640780a98d8e02a644680a9800a02a644a80a9986202a618280a9985202a62dc80a9830e02a62e580a9999a02a67b480a9986602a644c80a9913602a609780a9861e02a60f980a99ffe02a661d80a9825e02a662280a9987e02a64ea80a98c4a02a61be80a9839602a681880a9813a02a661480a99e8202a661880a9a23602a689680a9882e02a637580a98a9602a687e80a99c4e02a675080a985be02a60e380a9953602a60a980a9815202ce1cd80b3859e02ce5f080b382be02ce87a80b3a03202ce13080b383b602ce79380b3801a02ce30580b38b5602ce05780b3846a02ce21180b3838a02ce03a80b39d5a02ce25380b39d8e02ce17e80b3889e02ce79b80b38bee02ce30d80b38c4602ce1a580b38e1e02ce38980b3987e02ce40d80b3a17202ce62380b384b202ce1db80b39bf202ce24f80b3816603ce75480f38e3a03ce24080f39e6603ce2f980f38c2a03ce12780f3879603ce7fb80f3a01e03ce81380f38c8a03ce1aa80f3868a03ce32080f3a04603ce80580f39fe203ce09680f3823a1f6a059c2350167108c059c1c501673a44059c27301673a1c059c283016707ac22840a98e1202a661480a985be02a61b680a986fa02a661880a9988e02a612c80a98dca02a65b680a9876e02a616d80a989d602a625180a9968a02a65a380a9815202ce27e80b388fa02ce21280b3895e02ce25980b38bfa02ce07980b3856a02ce4c180b3943202ce059810f821e0c4e2a183138bf20c4e0f586d6861f30d4187c80f061f1a24187c6c7061f2254187cc31061f3114187c1f309a10c166228305987e0c164ea8305800a0c16623830584b20c16049830582560c163b083058dca0c16190830587360c1661d830597c60bce34b82f38eca0bce1be817485df311c177cc3f05df3114177caa105df30d4177c78d05df30ac177c00505df0964177c2dd05df08e4177c80f05df024c177c68905df2754177c7ad05df1b1c177c5e305df1acc177c1af05df2f8c177c59305df07a4177c12f05df0c44177c4d105df30a4177cc3b05df330c177c4bb06bd0bb602582bc80c3018435942dd98920b762828c4684f704ac2e340cb8d12032e13d83b08117032404540bb90ba02ee42280bb81960982036cc4700db0ddc036c07300db0904036c0e100db0edc036c01300db026c036c06d01750b3e62282cf83f60b3e16784fa858304c40b242398a2e311a0dac12b05b903de07b86948197) (ReplayFast.packedGroup 6 0xd8667e86c686ab31241aac03306ab09dc1aac49106ab02941aac3850ec909c6623827184b209c66158271867209c6372827188a609c61a58271986609c62438271989209c61bb827187f60f6a066cc49019b30cc066c123019b0b54066c19f019b0ff4066c271019b0994066c359019b1b1c066cb2501990d3e344834f83fa30d21a5c62b06970d2c1a7c19f069f311c1a7c259069f0ff41a7cc2b069f27541a7c033069f1a241a7c7e7069f0ccc1ee434b83fa0d2e623834b84aa0d2e19c834b98560d2e4ea834b8ffe0d2e443834b8d120d2e2f1834b8df61b1a1a2c37d068b0ddc27640999ffe02667fb8099a01e026600080999fe602664208098867307cc6184337954a0c0a19ac6e5066b114c31f41a983520cd61ee833386fa0cce1b3833398760cce1e9888e8663125c198c36709c10bc63bf82f0865f30ac197c689065f1fdc142409981e60262192c1f118690c761998c4886271554189c55f062730a4189c175187502c611a80b184ea02c670680b19c1602c605888ac85f330ac17cc55505f31fec17cc39905f30be4189c5cb05090be661582f98ff60be62aa82f987320be617c873a861f1794187c54f09d501de61e807792e601da158c40105630ac4184c12d06130f241d742bf857e3112183cc2b060f024c183c091060f30a4183c555060f1f8c183c7d902cd0c1661e830592e61322181cc450607205432942fd8e5e0bf62af82fd8fb20fa217dcc4505f72a4443742798d2e09e650f8159985605662aa815882030f1c080c3cd020108f61b6867e820330ec080c23d02030f44080c3bf02031734080c15102030fbc080c2790203063c080cc3d0203040461442f98b720a12177c34f0dd10b9e1b684f6812b0b9c615407f888201fe03f80958792025604a82ef823a12c2176c41305db218c1ac42e78aaa0b9e1c087e285cb04742c7420987e608261048200851f09dc147c28f0d8d0a9655282a58e7230ea080c9710201028e61480a381460a9634b82a5943e0a92165cc2905970b2c172c5b90cd50b76184851e84130f04221409983ee0266420809883cf079c10442db894e0b72007c00f05b50b7e25382da80eb01d4757428380ea3ab2053c0a71d5909ce141827284b7096c1a542dd85fa113a16dc597089d0b6617d848085af1654240428d96f20a320e8c9c903a10a5e14b8c2a85ab095c31d414f9986053a168c547187d0b161628c3485470a8c61540bb81763112059c0b318550ae63f882b884bf097c62242c78aba30d2160c17f05c90aee28386a4856b0e6417340ff873203fa0b3c16718550a061fc82c084fb1b94284425583fa30d2018c1350061037e06f8c2c849f17542d6415f86fa1352019c033185503ce61d80f39ffe03ce16982d8806700cc079cc3101e703cc0afcc4702bf14140afcc4902bf08e40afc51102bd06764de819d939207ea019c281006700cc0cec689187d00ce0fa80338dba00ce6228033806606763b6819d93aa30fa019cc3f006707d4019c23900671b74019c0f300670c84019cc3b00673114019c2b500670a04019c033033b13340cec669033b27540cec51f033b1bdc0cec555033b14a40cec6c7033b30a40cecd0d033b04ac0cec069033b00f40cec023033b0aec0cecc47033b0a040cec239033b1b740cec6f7033b09f40cec1f5033b03cc0cec80d033b09540cec2c70c7501e60068079801e01e62cb8079889e01e679b80798c4201e62d5807980ea01e675680799d8e01e62ca8079890201e679980798bf601e630d80798c4601e61a580798be601e630a8079849e01e61e580799fee01e637e8079a01e01e6000807980f2067616b819d865e06767f8819d9d220676805819d9d520676814819d866a0676761819da00e06762b5819d833a3fb2165cc3f0597275405142c7856a0b1e11c82c78dee0b1e29082c78d8e0b1e31b8c3c858b19ec16a40a39852028e30e80a38e9a028e3b280a381460b1651882c5945a0b162bb8056856b0a9c14042af8ff60a12151c9d5064d0a0661a828185020a8e2868c48850f3114143c81508ad0a0661a82818a360a02142cc2b050b059c142c611050b272428c428198560a0661f828181e60a0661a828184720a06243828183e230c213fd00f04ff1c547ff424185f214f2079cc4701e703cc120c5111889085661e8215858a1f8a079c0f31855075604e801f9892007e5a6801f83aa007a079c0f3042b141462341ef84aa07be09581ef81221d82079cc4901e70854079c1ef01e72044079c23901e700cc079c48d01e703cc120cc3104832254120cc3f04831a24120c51f04832754120c6c704831bdc35e40f383de03ce40880f38dca03ce12a80f3806603ce61f80f38d1203ce28f80f393aa03ce2aa80f381e6088e614822182561d8210ac2a703df30d40f7c515188d07ae0488214839709540e5c48f039722f431841c5969220620ddc3250377081c0ddc2ed04c1062e32282c6830f188c1a541818eb606060648181803610ea0b9c3e51855059e29d816799ca12d20afc487187d04ee1cc8616821f225446640f3902a1db2070caa105bd02ee40a839c816719e4059c5df0c2d02a662480a99142149204fc7f30ae9000632380018002027e41e9026813330f404cd03104fd01ce2be866e80db04e40c5406793e6019e4ff81fa806700cc033c515188d)) (q (ReplayFast.packedGroup 6 0x132c036c65f00db152c036c49900db389c036c06d04c100de6188037873200de5f2803783e21b1a017cc47005f0ff4017cc2b005f2754017c815005f311c017c5e3005f00bc01bc6f7006f068c01bc0fb006f0e6401bc033006f1f1c1e1402f989200be615802f988e00be229802f8dca00be40a802f899a00be22d802f83ce00be0178037986600de13282d4805f0334017cc2b005f2754017c815005f311c017c5e3005f2a6c017c453005f1b94017c1c1005f1934017cea1005f079c017c1df005f14b4017c0fb005f37e4017c52f005f09d4017c06b005f3a44017cea9005f3b0c017d0b9005f062c017cc49005f0e64017c337005f3ffc017cc3b005f2a84017d11b005f0eac017c2f5005f1174017c45b005f0964017c033005f0cec017cf27005f0ff4017c43d005f00bc01bc367006f0c6c01bc755006f087401bc541006f05d401bd02f006f0dec01bcfa3006f0c9401bc9ff006f281c01bd12d006f0f6c01bc04b006f3cfc01bc17d006f389c01bc31d006f3d9c01b41e781f6079e61581e7902a079e61a81e785520c8a0efc1f11861062e615818b902a062e4ea818b81f6062e1cc818b988e062e2f1818b8066062e1be818b898e062e1b0818b810e062e14e8c3482eb05d40c5c313031730a40c5c4eb03171aac0c5c7d90e1104de0f88c3481f704dc07dcfa301f730d407dcc2b01f7311c07dc45301f7033407dc6e501f70cdc07dcfff01f730ec07dc9d501f7205407dc5e301f72a6c07dcaa101f7446c07dc3ab01f70bd407dc45d01f7116c07dcea101f7096407dc03301f70cec07dcf2701f70ff407dc84301f710f407dc1a101f707c407dc44901f70c6c07dc2ad01f742e407dcdf901f730c407dcf3f01f730f407dd02f01f714bc07dc52d01f72d3407dc27501f7312407dc02f01f7099407dc4f101f713a407dc21d01f730cc07dcf6701f7429c07dc37b01f701ac07dc04b01f73a4407dcea901f73b0c07dd12d01f7132c07dc31d01f70df407dc03701f71d5407dc0fb1c4d00de05380379d8e00de16d80379e6e00de2fb80378c3600de0c3803785b200de79980378be600de30a80378d3200de7fb8037a01e00de8138037831600de00680378c4200de2d580378e1e00de3898037857a00de0f380378c0600de85f80378c2600de0ef80378b4200de01b820d9e5e0836811820d84820836805820d8b3a08361068ff0852730f4149c4050527209c149c437052730a4149c07105271554149c1570527162c149c1670527176c149c5190527019c3cf4137985604de623813793aa04de40a81378bc604de550813785ea04de12c8137806604de3448137826e0a4e14982cb83460b2e37b82cb8dde0b2e3bf82cb8f160b2e3bd82cb87fa0b2e15282cb87b20b2e0da82cb987a0b2e4ff82ca8527311c149cc2b05272754149c13705270cd4149cc3105272054149c36105271a24149c76d0527114c149c6e505270cdc149cc3b05270eac149c1f105271b1c149cbe305271d94149cc3d05270a4c1aac0df06ab010c6144137985604de40a813793aa04de3448137988e04de2f18137806604de09b835583460d5637b835587fa0d563e383c28647311c191cc49064730cc191c49b06470d84191cc2b06471a24191c81506471b94191c45306471334191c45d06472754191c25906471b1c191c35506470c8c1ed4137806604de6238137985604de1b081378d1204de22981378dca04de19b8137987604de40a8137899a04de4ea813785ea04de2f1813788b604de09b83818d8e0e06065838184ee0b5209bc3fd026f2a8409bc43d026f068409bc36d026f0c6c09bc31f026f119409bc35f026f30f409bc137070327cc1c0c15918510d9e1fe836795420d9e40a8367887a0d9e0d08367904e0d9e1b6836798520d9e2aa83c286c330ac1b0c68906c3311c1b0c45306c31b941b0c9d506c320541b0c5e306c30eac1b0c03306c30df41b0c4c706c31a5c1b0c08706c3068c1b0c36106cf0cd41b3cbe306cf30c41b3c1f10d8d0d86019836186fa0d86615836193aa0d8640a8361988e0d862f183618d120d862638361810e0d86150836180660d861be836198560d864ea8361902a0d8662383618bc60d863448361898e0d86043836183460d861bb8361987a0d8625c83618dca0d862298361899a0d8622e836184b20d861d883618d8e0d866868354869f30c41a7cc49069f16f41a7c0a9069f1e84237434b987a0d2e3bf834b87fa0d2e0d1834b825a0d2e0f4834b8a620d2e0c2834b875e0d2e0db834b8f620d2e038834b91be0d2e353834b8d7e19ba19ccc31067321ec103433390d60ef2138c15f0cfd067e618819f8efa067e61e819f8aaa067e381819f8b1a067e366819f8bea067e2dc819f8b16067e0338076819b07f4066413f86ee04fe1fd84e0819b30ac066cc35019b1a24066c0cd027f0d2c09fcc33027f0ce409fc7ff027f275409fcc47027f096409fc033027f067c09fc3fd027f1f9c09fc333027f138409fc49b027f1d0409fcc49027f1b4c09fcb4d027f04fc138c2030a4d03360fe80cd8066033662380cd84b2033661580cd867203363ff80cd8696033622d80cd93aa03362f180cd8dca033622980cd899a033624380cd9866033662480cd869e03360668271893609c622e8271986a09c61388361987a0d861aa83618da6) (ReplayFast.packedGroup 6 0x5b6017816d84b205b6019816d8c6205b661e816d886205b603f816d8eaa05b61be83dc812b205404ac4d9012b111404ac4ab012b0db41384035988e00d61fe803582da00d60ff803582ea00d6623803582da00d66158035812a00d601a818b84b2062e019818b93aa062e0d0818b83e2062e402818b9862062e0af848682eb05b40bac1ff02eb30ac0bac9d502eb00d40bac16d02eb0aac0bac1f1186105b6615816d902a05b64ea816d812a05b6623816d84b205b6017816d986a05b601a816d8d8e05b644a816d986205b6019816d87ba05b61be816d84f205b661481ee812b033404ac09502db2a940b6cc3b02db2a6c0b6caa102db30ac0b6c68902db30d40b6c39902db00d40b6c02f02db20540b6cc4702db09640b6c03302db06840b6c64b02db0ab40b6c1f102db30c40b6c4dd02db22a40b6c6a302db1dd40b6cb0902db11bc0b6c031076503ee61a80fb834203ee3ea80fb89e6192a058c1f11869025601a8095985602563448095986a02560ff8095985602564ea80958d12025661a8095855602560f88c30806f02b401bc5a909b900d66248035805e00d6623803584b200d60198035806a00de24d84dc806b311c01ac02f006b096401ac033006b0f7401acc2b006b205401acc33006b02b401ac037006b275401ac035012b00cc04ac37d012b20140d04037989200de0178037988e00de12c8037806600de01b80958936137201bcc2b006f205401bcc33006f02b401bc1ff006f311c01bc0cd006f30ac01bc9d5006f00bc01bcc49006f00dc04ac035012b30cc04a40ad819630d204ac815012b1acc04ac4ab012b22f404acc29012b1db404ac259012b00cc04ac48f012b07bc04ac069012b07a404acc31012b017c04ac1a1012b064404ac2fd012b013404acc3b012b015404ac4a50eed01b612c806d806601b62f383dc806b311c01ac259006b0e6401acc49006b30ac01ac689006b30d401ac02f006b00cc01ac7d5006b068401ac03500db1364036c4e909b900d60668035985600d64ea8035988e00d612c8035873200d662480358d1200d609b8035986200d661a803583fe00d63ea803584ca00d6619803584da00d60d080358cfa00d601b8035805e00d640a8035806600d62478035917a00d63598035985200d6183803580d200d60f4803581d200d60c88035806a01b6026806d802601b638d806d838601b60e4806d82d201b60b0806d892e137201bcc49006f00bc01bc0cd006f30ac01bc815006f275401bcc47006f096401bc03700db1db4036c06d012b068404ac827012b30a404ac095015b0f441b34095891e02563b0809583fe02566188095812a1aca036cc4900db00bc036cc2b00db2054036cc4700db0964036cc3500db032c036cc330bd100de0178037985600de623803784b200de0198037873200de34480378faa00de61a8037834200de01b806d89b201b627484dc806f033401bcc2b006f1a2401bcc35006f068401bc827006f30a401bc03700db1554036c9d500db311c036c25900db0e64036c13700db30c4036c1ff00db0bec036c40500db19e4036c68700db00bc036c81500db00cc036c4ab00db1acc036c1cb00db1694036c30700db1f8c036c72b00db16d4036c15f00db166c036c6cd00db1b24036c30500db0854036c36d00fd00de40a803793aa00de61d8037886200de5528037839630f2017cc47005f0ff4017cc2b005f2754017c815005f311c017c5e3005f00bc01bc6f7006f068c01bc0fb006f0e6401bc033006f1f1c1e1402f988e00be1fe802f985600be623802f88a600be372802f805e00de2438037986200de0f880379e4e00de06680379d4200de615803793aa00de40a8037988e00de2f18037953600de22d803788a600de3728037805e00de2438037986200de4228037814e00de42180379d8e00de16d80379e6e00de00680379e8200de2fb8037865a00de0198037867600de12c8037875600de550803781f600de1cc80378eda00de01b806d8dd601b642e806d903601b687e806d866e01b67ff806da23601b622e806d986a01b67d0806d8d8e01b6154806d86c201b62d5806d84ee01b65f1806d835e01b6619806d9ed201b66fc806d815e01b630d806d816201b60c3806d8e1e01b603680ad866602b689680ad899602b671380ad8a9602b624c80ad851202b613080ad827202b674880ad819202b675480ad803602b676180ad8b3a02b616c80ad848202b679980ad9e5e02b62f980ad8b4202b630a80ad8c2602b634c80ad8c0602b67fb80ad9fe602b680780ad800202b661980ada17202b61af80ad81e602b63e380ad815a05b2036cc2b00db311c036c45300db0334036c6e500db0cdc036cfff00db3a84036c9d500db2054036c5e300db2a6c036c45b00db00bc036c48700db30c4036c84500db210c036cf4100db03ec036c2a900db1174036cc3500db0e64036c6c700db37e4036c3ab00db2f8c036c36100db0ec4036c03300db0cec036caa100db00dc036c6eb00db2174036c81b00db43f4036ced500db3e84036cf2700db029c036cec700db0b6c036cf3700db17dc036cf6900db186c036c18700db0b5c036cf3300db17cc036c61500db1a64036cff700db403c036c00d00db0cb4036c5ab00db1c3c036cc3500db446c036c25900db00cc036d0b900db1a5c036d12d00db))) (q (q (ReplayFast.packedGroup 6 0xcc028c02f00a30254028c6ed00a31bbc028c81500a31acc028c05100b31db402cc75500b31d8402ccc3100b32d3402ccb5500b3312402cc07f00b3184402cc4eb00b30c3c02ccb1f00b31e4402cc77d00b3162c02cc5df00ed01460198051988e014612c8051805e014601a8051819a0146015805199de01461fe80518dde01466158051902a01464ea8051a23601467b380519e4e014600680519daa014675080518db601467448051814e014616f80519e6e01463108051834601460da80519852014635b8051825e01463188051987a01462188051830a0146032805180b201460c68051812a01462cd8051a05e014637680519866014619d80518732014605a80518d12014633c8051803e01461568051986a01467d1805183e20146624805184de01460288063880a018e2d580639bf2018e61880639e7e018e16680638fda018e297806385f6018e2da80638bee018e7ff806384ea018e03580638c9a018e02580638c36018e38580639d22018e1488063830e018e754806385ae018e7fa80639d86018e7998063a01e018e30780638be6018e79780638c2a018e2d080638d32018e30980639fe2018e3018063a016018e7f68063a00e018e117806380c6024618e912c80c71bb4031cb2700c71df4031c30500c719bc031c5e500c714e40b3402b806a00ae015806380c6024604880a98efe0f82048cc2b01232054048c9d5012300cc048cc4701230964048c0350123068c048c0a3012300bc048c3fd012306d4048c1ff0121028e34483e080c700ac031cc3300c700d4031cc2b00c72754031cc4700c70964031c03300c7007c031c0630147028c054c0a9018f30c4063cb4d018f2284063c2ab018f121c063c5a7018f1bdc063c6e3018f05cc063c42d018f050c08340a9806a02a63bf80a983e230d2051c0330147311c051c259014730ac051c0350147007c051c1a3014700bc051c81501472754051c3fd014706d4051c09101470254051c80501470a7c051c1f1186102561be83dc80af1cfc02bc07100af015c3b24091985202462aa8091986a02463c580918ef602461ee8091895a02461be8091814630f2031c03300c7311c031c25900c70334031cc2b00c700d4031c01f00c72054031c9d500c70254031c06301231dfc048c325012330c4048cb4d01232284048c2ab0123121c048c5a701231bdc048c061012305cc048c3fb0123050c048c79d1879018e1fe8090803f205400fc9d5003f071400fc1a3003f0e6400fc689003f0ab400fcc35003f07c400fc19b003f30c400fcb4d003f0aac00fc487003f0f4400fcaa1003f2a6c00fc6e3003f0ce400fcb9d003f018c00fc817003f0d3c00fc0a9003f007c063c1e5018f046c063c13d018f0e5c063c1cd018f290c3464063954a018e61d8063954203ea015cc4900570254015c1ff0057311c015c3fd00573124015c095005700d4015c02f00570334015cc2b00572054015c9d50057311c015c0330057018c015c09100571dfc015c325005730c4015c061005501b62e8806d8ba6081a015c1a300571d0c015c731005501860d180618dee01863e383c280572054015c76d005730cc015c259005700cc015c6b3005712ac015c06d00572d54015c8a900570184015c7d3005707b4015c02b018f1484063c13b018f30f4063c0c701b7050c06dc7d10ec9024640a80918346024612c8091836a024661480918aaa02460f880919862024627580918b1a02461e8836680c73124031c09500c700d4031c1a300c700bc031c0cd00c730ac031c81500c72754031cc4700c70964031c03300c70e64031c8bf00c704dc031c2ad00c730c4031c0630123024c048c09101b730a406dc55501b7059c06dc58d01b7136406dc4e909b9018e01a80639892018e04a806380c6036e62380db84b2036e45f80db8732036e09b80db8346036e01980db855a036e06680db806a036e04a80db8336036e61880db8346036e01780db9856036e40a80db93aa036e62380db84b2036e01980db8e86036e39880db80da036e26c80db89d21372036c6b300db22a4036c6a700db06dc036c7cb00db07a4036c27b07d1018e623806384b2018e01a8063917e018e1cc8063826e018e61880638346018e0198063855a018e6158063805e018e0668063902a018e4ea8063836a018e61480638aaa018e031806d812601b60ec806d82ce01b621b806d8b1a01b606d806d89b201b627484e080c7311c031c25900c700d4031c1a300c706d4031cc2900c700cc031c39900c722fc031c2ad00c7066c031c13700c730c4031c02f00c701b4031cc2b00c719e4031c67d00c702d4031c0cd00c72054031c9d500c7037c031c06301db1b8c076c4d901db1f1c076c42d01db21a4076c1e901db0a4c076c1b70519018e4ea8063987a018e21880638aaa018e61880638346018e40a80638d66018e25580638e06018e2c6806396aa018e0af806381da018e36680638f96018e2fa8063833e018e2c5806380fe018e03182e6812b00d404ac1a3012b00bc04acc2b012b275404acc47012b096404ac033012b30d404ac689012b1e3404ac3fd012b05b404ac869012b192c04ac09502eb30ec0bac3310aad05b661a816d806a05b63bf816d988e05b61fe816d843605b6614816d985605b640a816d93aa05b6344816d8eda05b63c6816d8346) (ReplayFast.packedGroup 6 0x1866158061901e0ada02dc01f0021016600f805984aa016660f80598406311202bcc4700af007c02bc45300af3114008404b9862012e80c804ba02e012e3b4804b8096015e48f80578706015e19c80578e12015e44f8482806f30c401bc183101500be567802f95ca0e0a012c1b5004b18c4012cc29004b222c61e401f988e007e12c801f803e0096622802583fe009661a80259856009601b8025834600963bf802587fa0096012802f986600be0178057878e015e1df8057879a015e1ac80579876015e08e805793a20402017c01f005f3114017cc47005f0ff4017c453005f0964017c033005f00bc1ee405185de08f2017c01f005f3114017c037005f1594017c033005f07fc017cc35005f1dfc017cc47005f0ff4017c1a3005f1104017c36d005f1124017c025005f30cc017cc2b005f086c017cc29005f1554017c1f5005f30c4017c02f00a3114c028c25900a30df4028c36f00a30dd4028c88f00a30514028c69b00a30bbc028c49500a3014402bca1f00af312402bc4ef00af11a402bc1f700af126c0524051985601462c5832e804b007c012cc45004b07fc012cc35004b00dc012c77f004b311c012c565004b0ff4012c21b004b30a4012c1a3004b07d4012cc2b004b114c012c259004b00cc012c0d1004b22e4012c4dd004b015c012c3cd004b009402840579862015e443805787b2015e224805785de015e4e48057937a015e24a805786d2015e27280578b4e041a01bc01f006f311401bc1f5006f30c401bcc2b006f07fc01bcc35006f1b7401bc02f006f311c01bc453006f096401bc033006f0a3c01bc6c7006f032c01bc895006f1d0401bcc49006f029401bc03700af0eec02bc36f00af0dd402bc1f700af016c02bc46900af125402bc42b06a101461bb8051987a01461e88051879a222a01ac553006b2b7c61e402f803e00be622802f814630aa015c477005703a4015c36f00570dd429f401f806a007e00f802b805600be3bf83e08057007c015c3e10057311c015c3fd005700cc015c01f005700ac017c035005f068c017cc2b005f2754017c815005f0964017c0a3005f1db4017c02f00a30b94028c10100a31e34028c44100a30db4028c1b500a330a4028c55505b9007e01a801f805e007e615801f902a007e4ea801f988e007e12c801f803e01463b6805180b20146028805780ae01866248061825e018637780618ec21ac202cc01f00b300d402ccc2b00b3205402cc9d500b3311c02cc03300b31dfc02cc41f00b330c402cc05900c3121c030c29f00c31bdc030c06100c71844031c0bf00c70fec031c14300c71e7461e4059985601664ea80598066016601a80598346016601580598efe016620f80599862016617d8059988e016661a80598ef201663c080598f06016640a8059803e01663b68059805e016612c80599892016624d805984ca016609f8059987a01663b28059857601661ff805987ea01661f5805980b2018e35980638756018e1e880639536018e55280638dee018e61d80638c22018e05f806389d6018e1e180638286018e2f280638bbe018e1b6806381e2018e14b8063989a018e22180638412018e0b8806382de018e1b98063883a018e10e80638d220dea02cc36900b3161402cc53700b3288c02cc5b100b3056461440579856015e40a805793aa015e00f80578eda015e01a80578346015e0178057988e015e12c80578066015e1fe8057836a015e61480578aaa015e02880579892015e02c8057987a015e04a80578862015e40280578eaa015e15580579862015e3b08057883e015e09680578f1a015a02cc02f00b3311c02cc25900b300cc2564051988e014612c80518056014601785e8803f446c00fc02b003f02bc00fc235003f00d400fc1a3003f00bc00fc0cd003f30ac00fc815003f275400fcea1003f311c00fc259003f00cc00fc33b003f3c9c00fc00d003f0e6400fc0b5003f1a2400fc67d003f19e400fc2ad003f30d400fcfa3003f02c400fce27003f066c00fc265003f30c400fcf3f003f37e400fc289003f312400fc6eb003f44b400fc4ad003f14bc00fc52d003f0bec00fc487003f032400fc283003f3a4400fc81b003f007c028c29f00a32d34028c54b00a330f4028d02f00a30654028c01b00a33aa4028cf6900a32a84028caa500a31bdc028c6e300a31bbc028c0d300a31ad4028c15300a31524028c59d00a33b24028c60b00a343f4028cfff00a310b4028c06700a317fc028c5e500a30b64028c24100a30b6c028c5ab00a3064c028cf3900a33ccc028cf2f00a317dc028c5f300a31684028c61b00a31854028c61300a3061c028c69900a3180c028c70f00a3014402cc77900b31e1c02cc05900c70fd4031c85d00c70b0c1304059987a01666188059989201665a680598336016626e80599152016626c80598f8e01663518059902e01663318059827a01ca028d0fd00a307ac028c74d00a342e4028c0e5037500ae01a802b834600ae017802b985600ae4ea802b988e00ae12c802b806600ae0158051825e014667780518c62014661e805187fa014604a8051836a01466148051886201460288059814601661e680598aca223a028cc4700a30964028c03500a3068c028c02b00a333bc028c12f00a318c4028cc3d00a330ac028c9d500a30ff4028c1b500a330a4028c43100a3)) (q (ReplayFast.packedGroup 6 0x4c00bc883002f0f3400bc413002f139400bc441002f125400bc2e1002f005c012c6cb004b1dfc012c557004b0634012c1e9004b0eb40d84017803e005e60f8017988a005e0ff80179f42005e62380178066005e02b801784b2005e26e80178936005e7b3801783ea005e79f80179e4e005e02c80179d42005e61880178a5a005e05380179866005e6fc8017808e005e615801787ba005e1ba80178272005e13a801780d6005e74880179d52005e764801785b6005e79b80178bee005e30d8017830e005e00680178c16005e2d580178006005e6128017879a005e441801789ca005e24a801785c6005e7ff80178e1e005e1778017857e005e06080178192005e85c80178676005e8968017981a005e88e8017863a005e3578017a05e005e61e801799da005e36e80179096005e42680179daa005e0da80179c4e005e6148017803600aa009c0330027015c009cc4700270964009c01f00271374009cc1f00273114009c1f5002730c4009c7410027126c009cf67002730cc009c3dd002742e4009c33b002744b4009cc2500273034009d11d00270c74009c1ff00271abc009d02f002730f4009c37500270df4009cced002737e4009cc2b00271b74009c00300270164009cf27002730ec009cffd0027157c009c9d100271cbc009c365002703e4009c173002717ac009c01700271b2c009c013004b212c012c04b004b06d461440178066005e623801784b2005e02b8017803e005e1ee80179876005e1b280179856005e4e8801789ba005e60f8017988a005e0fa80179862005e3a080178936005e6198017892e005e1be8017984a005e35780178006005e45d80178efe005e0da80178aae005e6148017804a005e0c6801783d2005e1e88017953a005e5498017809a005e224801786960fca009cfa100271b2c009c84b00272134009ced50027389c00b40038342000e36e80038026000e0d180038066000e623800384b2000e02b8003808e000e02c80039d42000e00f80038676000e7938003801a000e61a80039f42000e6128003981a000e60f800399da000e896800387ba000e357800389ba000e6228003a23a000e1ba8003987a000e81780038936000e1e6800383ea000e18e8003a172000e61980039ece000e15f80039856000e6fc80039862000e79f80038c16000e060800383ee000e297800384ea000e29680038e82000e2d580038192000e0018039811a00e60358039814e00e636580399d2200e64258039909a00e675480399daa00e671380399d9200e616f8039803600e616b80399e6e00e62a480399e6600e62fb80398c1e00e62f980398c3600e679780398c2a00e60c380398b4200e634c80398c2600e67fb80398c0600e637e8039807200ee015803b985200ee095803b80d200ee0f4803b80760cf2015c52d0057029c015cec900570b5c015cf33005717cc015cc2b005715540154039947a00e64e48039937a00e68548039848e07ea015cc2b005713ac015c173005717ac015c58b0057172c015c75b005705f421d40138346004e02c80139d42004e02b8013988e004e12c8013803e004e01980138676004e7938013801a004e61d80139ffa004e02d8013988a004e88e80138dba004e0ff801383ea004e61a80139f42004e61580139bf2004e61880139e7e004e6128013981a004e676801380c2004e4e880138abe004e29680138a5e004e397801382e6004e896801387ba004e357801389ba004e45c8013863a004e053801384ea004e2f5801386ea004e1b28013987a004e81780138936004e24b80138e82004e85c80138d3a004e61980139ece004e365801380d6004e30580139096004e42680139d22004e2d580139daa004e71380139d52004e0cc8013834a004e16f80139d92004e79b801385ae004e2fb80139e66004e30d80138be6004e0c380138c2a004e38780138d32004e7fb8013802e004e097801383d2004e0db80138096004e614801380d2004e2858013809a004e2e68013802600ae062802b9c1600ae064802b803600ae2a4802b8c1e00ae797802b8b4200ae309802b8c0600ae14c802b872a00ae467802b869a00ae54e802b952600ae36f802b807200ae350802ba14e00ae1b4802b871200ae1c6802b892a00ae1a9802b820a03fa009c04d00273ff4009cf3f00270034009cf670027182c009c5ab002730c4009c52d0027029c009c2df00273cdc009c5f70027186c009c18700271c3c009cc2b002714bc009cdf9002709d4009cc33002701ac009ce9100273aa4009cec900270b5c009cf33002717cc009ce27002700ac009c0e90027014c009c01300c7070c031c84100c70724031c16900c70584031c4f500c72084031c0e300c70504031ce0d0301012e61e804b91a6012e2c5804b8a6a01f200bcf3f002f3a8400bcc31002f14b400bc0a7002f0b7c00bcf37002f17dc00bc61b002f061c00bc52f002f09d400bc06b002f3a4400bcea9002f3b2400bc2d7002f3ccc00bc5f3002f185400bc699002f1c5400bc00d002f182c00bc5ab002f1c3c00bc5eb002f157c00bc831002f20b400bc6cf002f1f6400bca9d002f193400bc04b002f3b0c00bc60f002f3cbc00bc5a1002f184c00bc603002f3fcc00bc2bd002f0a6400bd00b002f429c00bc841002f162c00bc22f002f0e2400bc01700c7401c031c0c10465) (ReplayFast.packedGroup 6 0x16243cc40a1985a028608680a1822202862db80fc81133fdc13f40858472021662380858a06021628980859892021644a84c080db311c036c3f100db127c230405f80a230d202cc05f00b3221c02ccced0d950146623805180a2016628a80598006016661580599006016661f805980da0166344805993aa016602c8085988e0216028808584720216053808582b6021661480859986086a036cc4700db0144036c51118890166623805980a2016628a805980b201b6001806d985601b6401806d987e01b6344806d80a201b611c806d8d8e01b61a0806d80da021600180859856021600280859006021661f80858d1202164ea80858a3e02162aa808598520216039808598760216623808580a2021611c808599860216282808585e60216624808597c602163de839a80db1444623405980a2016662380598a22311201ec555007b00f4614405180a201660018059988e0166052805987fa01660f184dc80a3311c028c08500a30ff4028c00300a330ac028c80300a330fc028c00500a3014402cc51f00b3155402ccc2900b31a2402cc07300b330ec02ccc4700b3028c02cc8a700b3175c02cc05900db307c036c0a500db156c036c9d500db185c036c0a100db01a4036c1a100db220c036c08900db02a4036c86500db078c036c77f00db06a4036c09500db0a04036c8cd00db071c036c87d00db0f64036c75500db1e14036c73700db25ac036c3c100db138c036cc4d00db0194036c21d00db15f4036c19100db01b421940a9987e02a600180a9985602a640180a9800a02a60d080a980a202a628f80a98aaa02a661480a980d219c2042cc3f010b0144042cc1f010b30ac042c689010b311c042c003010b029c042c3fd010b000c042c1e3010b30ac042cc3f010b1a24042c051010b307c042c0a5010b000c042c803010b0014042c51f010b1554042cc29010b028c042c069010b01cc042cc3b010b311c042c8a7010b2754042c059010b0254042c281010b1d54042c765010b1cfc042c1a3010b0184042c6c7010b02b4042cc33010b126c042cc49010b2f8c042c7bd073501666158059987e0166344805980a2016660f80598146016600180599006016600280598a3e01662aa8059985201660398059987601664ea8059988e016604280598bb201661ab805980b202a60d080a987fa02a61e680a9914e02a6033888e80b3021402ccc2b00b330fc02cc68900b3014402ccc1f00b3029402cc0a300b3000c02cc80300b3001402cc51f00b3155402ccc2900b301cc02ccc3b00b3311c02cc35b00b30ae402cc059015330cc054c1a301531dfc054c0c3015308a4054c4850c950216618808583f202166238085810a0ff2053c86505e102160288085891202160018085985602164018085987e0216002808580a2021628f80858aaa021661480858d1202160398085987602166238085814602161e68085983e0216052808593aa021604a8085911e02163aa8085834602163ae8085889602161a08085815a0216432808585ee021661980858d5a021611480858402021604280a789260ba2052cc4704b9028e00180a39856028e40180a3987e028e02880a38d12028e4ea80a3983e028e62380a384ba028e3d680a39542028e05180a5895602961ef83fc814730ac051cc4701470144051cc3f01471a24051cc1f01471eb4051c25d01470344051cc4707f90146622805183fe0142048c5eb00cd01ae337806b827a0d1a028c05100d73114035cc4700d70ff42304051800601460f1805080c704f407b4051988a014661f80518006014661580519006014600280518d1201460398051987601466238051814601460528051879a01463a0805187fa014603e805186fa0146048805198920146606805180b201460d18051888201461ec805186da014602880639392018e0358063937a018e34d8063892a018e50f806386d2018a048cc45012330fc048c003012330ac048c80301230014048c689012301cc048cc3b0123311c048c091014f028c053c0a5014f0f34053c49b014f30cc053c849014f016c053c1a3014f1dfc053c449014f0b24053c4e5014f30a4053c495014f0bbc0ad40a5984a02963c68058814730c4051c1f51889024612c8c46811b084c3e240598ec6016203fc76300ff1d0427c407d988e01f61fe807d84ba0f7203ac96b0d3501ce615807393a22302035cc4500d70bbc035c9d100d7216c2b84065823e0196098820080c70e2c6184061834601860d085288007000c61f405b910e17ba02cc7410d8d015e43583e280a7085c0c6404b88b607a200fc31d003d011e375801e80771f641bf403993b600e655282aa8067221c162402b93b630ea012c12f004b048c012c12b004b0c44614401f8676007e11c8416802f3a4403a4003988e000e1fe8002802730f4009c66f0027236c1a34003803e000e00180139892004e6068013980a004e61a801383fe3112001c01f0007000c009cc35002707fc009cc450021000e0198003988e000e12c800380ae000e0238003803e000e60f800387ba000e622800386ea000e0018013811a004e030801383ee004e61d8013879a0afa001c0330007015c001cc4700070964001c01f00071374001cc1f00073114001c1f5000730c4001c741000707fc001c49700073094001cced00071b74001c0030027)))) (q (q (q (ReplayFast.packedGroup 6 0x860288021985a008633d80218dba00860d180218072008601080a3954a028e37180a38dde028e37b80a39876028e02b80a3816e028e0f880a3854e028e45a80a39862028e21680a38e72028e5a680a3987a028e06980a38d42028e05180c1874e03060db80c18256030605780c18c9e311a05bcc07016f30ac05bc051016f30b405bc67b016f122c05bcc31016f30fc05acc2b016b275405ac329016b0a8c05ac043016b024c1114057988a015e60380579856015e0288057985a015e33d8057987e015e4ea80578546015e1bf8057817e015e1b880578b8a015e32b805790da0b3a022c88d058900e612b8c4680433114010c02500433124010cc0700430034010cc2b00430144010cc2d004319ec010c6dd0043008401cc9db007312a401cc379007300e4022c093008b170c022cc29008b088461840218dba00860068021804a00866248021987600866158021988a00866038021808a00863c680218efe00860d1802180a2008661680218cf6008661f802193aa00860218021855600861b88021985200866188021816200860958021864e008601e80218042015e1fe8c46804330ec010c281004330fc010c185004310bc010c06f0043219c010c84d004330f4010c761004330cc010c2d10043008402bc35900af0db402bc3c100af089c223402b988a00ae012802b989200ae603802b985600ae028802b985a00ae36e802b83fa00ae0f9802b986200ae5a6802b912a00ae260802b8df600ae3d586b2804b0034012c051004b30b4012cc47004b095c012c02500572134015c5e9186500960288025985a009636e8025988a0096012802b834600ae150802b877a30fa012c057004b0034012cc45004b311c012c257004b30ac012c051004b30b4012c67b004b1b74012c5e9004b1414012c3fd004b30cc012c4dd004b0f74012c0b5004b04ac012c869004b0094015cc290057192c015c02b008102d602880b5985602d661680b58cf602d61be80b5814202d612b80b58dba02d60c280b580e202d606e80b58cca02d605780b58b8a02d631780b5836e02d664980b58b3e158a058c5b7081902262af85ec80ff311c03fc74100ff221c2f84057988a015e02b807f983e30fa02bc6dd00af029c02bc0a900af30a402bc77f00af003402bcc2b00af014402bcc2d00af19ec02bcc4500af0d0402bc8cd00af0a3c02bc29b00af0a8402bc1f100af0a9c02bcc3100af1b0c02bc05700ff30ec03fcc2b00ff30fc03fc9d500ff30cc03fc77f00ff029c03fc05100ff30b403fc67b00ff311c03fc45900ff01fc044cc3d01130b44044ca0701131644044c63501130db4044c973011305dc044c0310113106c044c5c501130824044cc33011316c4044c0d90113025c044c6290295015e6228057954a1d12019cc07021d0036623800d801a00ce618803383ae00ce372803380a200ce6168033985600ce36e8033988a00ce22d8033987e00ce3348033983e00ce4ea8033899a00ce243803387a200ce044803387fa00ce05880338066015e150805680670ff4019cc49006730ac019c051006730b4019c67b00671b74019c033016b30cc05ac2d5016b09dc05ac28f016b1b4c05ac1a3016b029c05ac2ed089102c637280b1987e02c61438c2a81130034044cc3101131b94044cc45011330fc044cc1f011330ac044c48701131414624407f80a201fe616807f985601fe24d807f90ea01fa006c6dd001b3114006c1f1001b0034044c0890163307c61f408b816230b2044c051011330b4044c84d011330ac044c2c501130f8c044c88d0113068c044cc4901131b94044cc2b01130144044cc2d01133114044cc4701130ff4044c5050113015c044c9d5187d015e62280578956015e18f85b2801b07c4006c1db001b075c006c6e5001b30ac006c051001b30b4006c67b001b1b74006cc45001b30cc006c00d00af15b402bc08900af1b4c02bc4c100af0c8402bc00f00af068c02bcc3b00af311c02bc45b00af0ff402bc35900af0f0402bcc3f00af19a402bc9d500af0c7c02bc6f700af117c02bc61100af02fc02bcc4900af171402bc6570c49003636e800d98560036622800d801a015e02b8089983e30fa02bc6e500af311402bc3ab00af275461f400f80a2003e616800f9856003e3bf8056801b0da4006c277001b1b94006cc2b001b0144006cc2d001b19ec006cc45001b30fc006c669001b307c006c9d5001b2a94006c31f001b010c006cc3b001b30a4006cc47001b0ff4006c45b001b0b54006cbe3001b1d94006c697001b0df43b8400184ea0006144800185060006763800185ae000679980018be6000630a80018d32000674880019d52000676180018c1e000679780018b42000630980018c0600067f98001801e000679b80018bee000630d8001830e000600680018c4200062d580019fee000637e800181120006000808b81e6022e094808b816e022a029c05309b902c62d18318815f30ac057c051015f30b4057c67b015f1984057c41b0e4d02b64e080ad8bd60dfa051cc2d014730ac051cc2901471704051c5890147028c056c0ad08e102a661580a980a202a661680a98cf602a620c80a98b0e02a62e080a98aaa02a602080a9896e02a625a80a9822a02a2056c4b5015b1844056c1190153051c06740a790d6029e43280a5800630b2051cc2d0147) (ReplayFast.packedGroup 6 0x1ae001806b985601ae002806b8fe201ae1cc806b827601ae1ab806a806b0ddc01acc3d006b0df401ac003006b214c01ac03501db0424076c78301db19bc076c76701db1974076c1ad01db1c4407640eb800603ae62380eb81ee03ae0f180eb8a2a01f2070c67f01c305741af408d811a038662280e183fe03da046c0e1011b0234075cc2b01d70144075cc3f01d72a84075cc1b01d70f8418140e180a2038600180e19862038662380e1821a038604680e181c203ae3de80eb986a03ae00180eb842603ae075810f987e043e60d810f8f5a30aa075c25d01d7000c075cc3301d71e5c075c3df01d704cc075c6a701d71b04075c1ed01d705e4075c1e101d503a662380e984ba1be2070c10f01c330c4070c00301c30234070cc4701c3012c070cc3301c30964070c0e101d301a4074c12b01d32a84074c0f301d303a4088c111022b068c08ac473022b1ca428540e98e3203a2088c12b022301a4088c2590223063c088c1850223101c0aa40e19852038602880e181c204463988111834604460868111988e0446001811184b2044608781119862044661981118f2e044661a811183da04460ee8111858204463d8853281c30234070c04b01c30144070c62b01c30384615410f811a043e028810f8006043e59a810f87c2043e615810f850e30fa046c05f011b000c046c08d021f0014615408d988e0236129808d821a0236025808d80060236618808d98660236046810f8186043e429810f8dba043e0d0810f87fa043e087811183c604461f08111904e04460ee8111895a044603e8111987e04466228111985604466148111886e044661e8111849e044600881118caa044618181118aaa044603881118bce04463e3811182ae143a087c7bd00050236623808d84a60236086808d80960236001808d98620236619808d8f2e0236028808d8dba02363e2808d811a043e0f1810f895a043e61e810f8342043e1fe810f83da043e1f0810f855a043e0af810f81fe043e61f810f89ba043e622810f87da043e008810f8fd2043e59b810f9876043e250810f89d2192a086cc47021b145407b40f98fe203e600287c48097311c025c0f90095042e001810b8732042e0b9810b800a30aa084c3770213127461f40598dba016204bc097188902a605380a881e33424078409f961e027a02cc0a700b1025e6028096820b0fe418440618022018202dc05b186904064ea82ea806f05fc01b4033806630d2054c6dd0151003e0078c3481ff1b9445440fb8576311a07cc5d7000503de0288c34802f14b400b40f3840603ce00080f383fa30d2078cc2b01e32d54078c0b10c3103b641980e98f0603a63548472800b170c002c005185903961778c3e81c704c43394075987e01d6516807481bf1fec06fc5551055036e61580db81b2036e10780db937a02c206cc2af185500ee01d870081a71c14069ccd50e0d033e0f88c34819b30ac066c8150951032e61580cb8ffe1762063cc47018f0ff4063c251018f181421b40c58216031608480c598560316058861081872134061c849014903063478c3c816b02d462340b9985a02e62c880b9987e02e661680b9940e05aa05bc9d5187d02d612185e88147090c1ed409f88de027e5868522812f2cdc04bc9c7013d01e61be83dc80df0914037cc9709b9015e0fa80008097014461a4047985a011e3338047940600e2022c37d008b0d6c1dd4039985a00e60fd803993ee03f2019c0a705e100ae096804a804b311c012c24b07b9008661f802192e60b42006c12b001b01bc23a4001807200066228001804a00066248001804200060158001985600060288001985a000633d8001980e000636e8001801a00060008033891e00ce0198045898201161638045988e01160d7804583d2011604980458952011661d8045808a011e02180478d66011e614804797c6011e1fe80478eca011e61e804780de011e34b804786be011e1be804786da11e2022cc45008b30ac022c9d5187d00ce6158033988a00ce0128033989200ce6038033804200ce0158033800200ce0f88033986200ce155803393aa30fa015cc07005730ac015c051005730b4015c67b00571b74015c0a70057003c015c0330f5100066228001954200061e88001804200060128001989200066038001985600060288001985a000636e800180ae00063738001800200ae618802b969a00ae44a802b8d6a00ae260802b988e00ae303802b863e10f2000c02b00033114000ca9b00030094000cc4900032a94000cc3b00032a84000c00d000330ac000c05700031554000cc2900030a04000c85d0003210c000c12b00031b9c000ce8900033b54000cfff000343f4000c051000330b4000c67b0003301c000c6dd00030084000c28f00033a84000c04700033894000cdf90003446c000cc93000307c4000cfa100030114000c4c100030b1c000d12d000330cc000cf6900032254000cf27000307a4000c54b00033d04000c09700030984000c0b900030a24000cc3f000342e4000c0790003206c000c00101470544051c22d0271015e62280579856015e0288057985a015e33d8057804a015e62480578dba015e0108057801a015e02b80a39862028e05a8c3e80af311402bcc2b00af014402bcc2d00af19ec02bc6dd00af015c0194021988a008601280219892008600680219856)) (q (ReplayFast.packedGroup 6 0x8a4030c51300c330fc030c09500c31374030c58300c3004c030c07100c30624030c4d300c3026c030c20100c3097c030c3c500c33124030c49500c32284030c36900c30534030c5a700c31564325402d986600b6046802d986200b61cc802d81ee00b6615802d800600b63f8802d90a600b601680619852018614e8826805b056c001402398fe03da009c00300270784009c0030027078c009c08d002730cc009c02d00270184009c0c3002730d4009cc47002730c4009c025002730f4009c03500273114009c51300270194009c06b00270f74009c09500270354009c01300470814011c08d004730fc011cc4700473114011c5830047144c011c003004730ac011c005004730c4011c7f100470e64011c04b00470894011c073004730ec011c1a1004710dc011c883004703b4011c4630047056c011c5691891004e04680139866004e016801380c2004e0618013986a004e62380139862004e0128013987a004e01a8013988a004e289801380d6004e1ee801381aa004e61f8013812a004e26e80138b06004e00180139856004e00280138fe2004e1cc8013868a004e33780138026008e03980239876008e03380238122008e0b38023807a008e2aa80239852008e03d80238256008a048c08d012330fc048cc2b01232724048c0e50123000c048cc3101231fc4048c39901230014048c073012330ec048cc4701233114048c5130123012c048cc330123181c048c51901232484048c091012f065c04bc8dd012f20b404bcc29012f068c4134091986202463cb8091905e02461c180918346024641580918e060246441809187a2024624a809186d2024627280918d4202464508c4880cf000c033cc2b00cf1fc4033c39900cf30fc033c00500cf01cc033cc3b00cf042c033c13b00cf0d5c033c067068d004e61f8013812a004e00180139856004e00280138fe2004e1cc8013824a004e08080139852004e09d801386ae004a035c3fd188d019e61580678aaa019e614806780d2019e0018067800a019e61f80679392019e035806782560742032c02d00cb311c032c3fd00cb30cc032c06100cb030c032cc3500cb0094032cc3d00cb0234032cc3f00cb311c032cc3100cb00d4032cc4500cb160c032c51300cb30ac032c00300cb0014032c7f100cb0e64032c04b00cb1e5c032c3dd00cb1374032c09500cb19fc032c14500cb1a6c032c0e500cb1784032cc3b00cb0194033c11300cf176c033c2f900cf0a14033cc2900cf019c048cc4901232284048c0bd012315bc048c6e101230da4048c3630929019e62280678452019e2898067892e019e12f80678402019e14e84d280cb311c032cc4500cb0234032cc2b00cb30fc032c10100cb1784032cc3b00cb2724032c0e500cb0354032cc3d00cb160c032cc3100cb012c032c1fb00cb0274032c16f00cb3124032c34500cb1a54032c1a700cb3114032c51300cb097c032c49700cb0684032c3cd00cb10dc032c49500cb0194033c4e500cf30a4033c44900cf037c033cac7070500d60018035985600d600280358fe200d661f8035873200d662380358cda00d60658035802200d61ab803580ce00d633f8035867e00d63f4803586da00d61058035987600d628a803580fa00d61fe8035834200d2012c003004b0234012cc2b004b0014012cc31004b1fc4012cc3f004b0e64012cc47004b30cc012c797004b0ddc012c0e9004b102c012c025012308e4048c51301233124048cc450123025c048c8a101232d34048c4290123032c048c5db020d01866238061800601866188061986601863cb806181ee01866158061987e01863f8806183c60186030809186ee02460748091881602460128091876e024611c80918a260246624809186b602466228091812e0246450809189420fb2030c04b00c3000c030cc3100c30234030cc3300c303dc030cc2b00c3078c030c79700c303e4030cc3d00c30184048c063012307fc622406b987a01ae001806b985601ae002806b8fe201ae61f806b873201ae09d806b86ae01ae048806a80c7000c031cc2b00c70014031c7f100c730fc031c39900c719b4031cb3700c70044031c0e10c31018661f806198560186623806186da01864b980618b060186105806192e2018662280619876018628a806180fa0186030806387fa00d61e4803581aa1cfa016c08d005b0e64016cc47005b012c016c003005b30c4016cc33005b1e5c016c853005b03dc016cc2b005b30fc016c7f1005b0014016c0f9005b078c016c0f3005b01cc016cc3b005b1454016c0eb005b0df4016c0d5005b0ddc016cc3d005b00d4016c0ed005b042c016c13b005b0d5c016c0b3005b056c016c2b5005b156c016c551005b00b4031c6bf00c7013c031c69d00c70424031c71700c71c34031c0ab00c7018c06b41098006042636081098726042659b810983fe3112027cc2b009f1544027c55b009f000c027c7f1009f0014027c0b3009f30cc027c853009f1e5c027c0f9009f03dc027c96b009f02ac027c6a7009f1b04027c89d009f16fc027c639009f1864027cb37009f07fc622402d800600b6429802d81ee00b6615802d985200b6018802d987e00b63cb802d81da00b661e802d81f200b60d0802d80d600b6325802d87fa00b6095802d841600b60c8802d805a013e027808081db19b4076c1ff1889) (ReplayFast.packedGroup 6 0x121c01bc4d9006f03fc01b40678342019e623806780a6019e028806799360ab2031c0e30e7d01866248061980a0752029c25300a7014461a403f80fa00fe0f18002806f2a6c01bc46f006f30fc01bcc0504c500ae2738c2a804730c4011c7fd006d008616b802185b2008676a802188223b0a00ec23b003b311c00ec021003b30d400ec061003b068400ec3fd003b145400ec41f003b30c400ec6dd003b03cc00ec1ff003b30ac00ecc45003b008c00ec0b5003b0fdc00ec4dd003b312400ec063003b0ab400ec065003b00ac00ec38f003b138c00ec151003b047400ec1b3003b0074299402b804200ae61a802b80c200ae0d0802b988e00ae28a802b87fa00ae615802b83fe00ae622802b804600ae1fb802b816a00ae624802b847600ae031802b855a00ae032802b888200ae1cc802b81e600ae36e802b825a00ae1e4802b987600ae066802b812600ae3dd802b805600fe01f805280cb0e64032c37d00cb0db4032c0b708c5018e62380638042018e61a806380c2018e28a80638046018e1fb806386fa018e11d806387fa018e26e806383fe018e62280639856018e07980638dba018e0d080638422018e0318065825a019629980658eae01963ac80658e8601963a7806589a2019661d8065856201961408065879201960828065987a019661480658882019646f85dc80c708ec031c06100c70084031cc3500c7008c031c1ff00c73114031cc2b00c703cc031c6dd00c7107c031cc3100c7018c032c12b00cb0774032cc2900cb000c032c0b700cb30b4032c17b00cb19f461f4063988e018e1fe80638a2a018e26e80638422018e05a80639892018e4548063988a018e0d080638a66018e3a180638e9e018e26880639876018e4418063816e018e61f80638022018e35e80638c86098a00ec74f003b1d0c00ecc47003b0ff400ec191003b137400ec5b3003b138c00ec0d3003b22f400ec6d1003b30a400ec117003b01a400ec01d00c730b4031c87303d1008e0108023986a008e0ff8023988a008e61580238dba008e03080238342008e62380238a2a008e20f80239862008e11d80238dca008e22d802383b6008e0e780238046018e156806384ca018e6248063969a018e1cd8c3e80471b94011cc4500471b74011cc4700471454011c3fd00470684011c39900470a2c011c02300c70df4031c4b900c7018c032c38f00cb0db4032c0b700cb30fc032c0110cfd008e6228023988e008e1fe8023804601966248065969a01961cd8c3e80c70d64031c15100c700b411540618042018661a806183fe018603080639856018e61f8063988a018e5508063988e018e0108063986a018e3fd80639836018e4ea80638d7a018e2f180639892018e1fe80fa80c330c4030c02100c307c461a40218042018664b80008043018c010c06500431b74010cce90043311c010c23b00430004010c057004307fc010cc3100430084030c56500c30214030c6c700c31d04030c3fd09b9008602b802198620086031802190ce0086032802180020086615802183fe008661f80218dba0086001802199d200860308021814e008662380218476008605a802187fa00862888021887e0086624802180f20086037802180da008644a8021898200863bd802180ce00860298021831a00860c2802183d200860a48021835600861808021812600862e6802186da008661e8021804201ae41d806b828a01ae34d806b80ea01ae4e4806b943e01ae2bd806b8b7e0362033cc2b00cf04b4033c12b00cf0474033c4e300cf30a4033c36d00cf1704033c55500cf1a6c033ca1f065d01962048c3e80c70144616406180c2018e0288c2c80c30004030cce900c3325c030c06100c7102461f40618dba0186150806183460186363806180c2018e02b8c3080c3325c030c89500c302d4624404f9d56013e296801a809706843254049869230f201ac9d50ce900b6429802d90b20292012c0ad185500860288021985a008661580218dba0086020802187b200866148021804200960068c3c8047028c623401384d2004e13280079862001e046800781ee001e003801381da042a003cc31000f30cc003c08d000f008c003c003000f1e5c003c04b000f0e64003c0f7000f30ac003c005000f1fc4003c1e3000f0094003cc3d000f001c009c7c5002730fc009c013005b19b4016c011005b00d4016cb37005b018c016c765005b1864016c171009d004e07b801383fe3112003cc47000f0ff4003cc31000f30cc003c08d000f0e64003c0f7000f311c003c023000f000c003c853000f012c003cc2b000f0014003c7f1000f078c003c025000f30f4003c035000f3114003c513000f30fc003c013000f01c4003c8a9000f1374003c095000f00b4003c0e5000f1784003c9c9000f0404003cc3b000f0184003cc29000f0e44003c57f000f334c003c555000f0be4003c30d000f12d4003c5df000f0194003c1a1000f0f34003c437000f0624003c883000f1254003c09b000f0124003c4e5000f020c003c369000f0804003cc49000f001c033c8a100cf027c033ca1f0d7501962aa8065987a019606f806581ce019636780658d920196236807680c303dc030c1a100c3311c030cc3100c30234030cc3300c3008c030c39900c303dc030c00300c330ac030c1e300c30094030cc3d00c300d4030cc4500c3))) (q (q (ReplayFast.packedGroup 6 0x1560268055833a01566188055985201562f5805580aa1832034c1011861013e615802b820600ae622802b8056013e4ea8c3e8057084c015c7b700571ef4015c0f7005702e4015c0fd005707c4015404580ea0c2a015c045005730c4015c103005703dc015c7b70057084c015c7bd005702e4015c0fd00573114015cb3700571f0c015c6e50057013c015c02b18910116618804580da0116081804581ee01163db80458d66011610980458f7a011605c804581fa01160348045988a01166238045849a011659b8045966a01163e180458f6a011661980459142011662480458a0e0116022809d9522027607e809d986602761d1809d8d82027603780f080db084c036c7b700db1ef4036c0f700db02e4036c0fd00db040c036cc4500db311c036c24d00db2cdc036cb3500db1f0c036c6e500db2dbc036cb6d00db0274036cc3100db103c036c06d0187011406f409d842602763db809d8f7a027607b809d817202760f880fc80db2d34036c04f189101a60818069988a01a6034806d93aa30fa034c10300d303dc034c7b700d31b94034c7c300d3084c034c7bd00d302e4034c06900db30cc036c0fd00db3114036c04f00db3124036cb3700db02740784045988e0116372804480d3084c034c7b700d31ef4034c0f700d302e4034c0fd00d3040c034cc4500d3311c034c24d00d32cdc034cb3500d31f0c034c7b500d31b94034c06d00d3030c034c0d5008b09f4022c04500d330f4034c09f00d1035662380d58a2a03f2061c0fd01873114061c5af01871acc061c0c301ab07c407340c381fa030e02780c38a3a030e0df80c38746030e42380c3818630fa036c0fd00db311c036c24d00db3114036c6e500db2db4036c06d01ab0354082c04f020b3124082cb49020b2d2c082c3a3020b02d442340d581fa035662380d5849a035628a80d480db3114036cb6d00db311c036c0fd00db1b94036c10500db01b4083c1bd01a904161f6810590fe04165a880b481ab1b9406ac04501ab1f9406a406d986601b6623806d820a01b60368107816a041e4e181078c4a041e623810786b6041e1be8107876e0ff2082c0a5020b145402240e79866039e61880e78ade039e28c80e78bd6039e073810582c60352081c21302071edc081c7bd020703dc081c0b9020707fc07ecc3501fb1dfc1a04035987e00d604a803481731ef405cc21301731f0c05cc6e50173311c05cc0fd017330d405cc5150173077405c40fd81ee03f602f8c2a81ef1b9407bc21301ef1edc07bc7bd01ef03dc07ec0fd0207040c082c105020f3114083cc35020f08e4083c7c3020f311c083c3fd020f095c083c0d1020f1184083c0dd020f30fc083cc0d020f3124083c497020f041c084c6cb0213068c084c5570309041e11c8107988e041e1fe81078202041e02b8c30820b30d4082cc25187d040e10981038f6e040e3de810381fa040e61a81038efe040e36581038472040e3728103988e040e1fe81038202040e02b8c308203311c080c887047d03f607b80fd83fe311207bc011187d03c60f8861e809f1164027cc3f009f039461e402380460d72015cc3f005730ac015c08300572754015c09d0c31001e01580068027004c0274025804a001a06dc0f1000d00ee01d8006818b031400340c781b6001a05cc0c7000d000e00180b8816302c400340a180060282023c003008d022e001808a8073000c01c401b8026006a07ac01304e503b6009828881d71ccc00340e98a02001a073c65b000d0396001863481bb037400340e380061512070c37f000d037e1c3800681b303d400340d5800603f2021c043000d010602080068053000c01440cf909e001a061c7eb000d02f62358006816f004c0e940b58b46001a059c003084d02b61de80068157160400340a78af2001a052c0030ccd028e3408006813f1644003409d86e2001a04dca03000d025e4fb8006812b281c00340918b8a001a046c855000d021633b8006810719f4003407d8d06001a03dc5b7000d01de2e0800680eb1924003406f8c5e001a036c627000d01ae673800680d3000c3304049800e01261be8049940e0122033c0011869019630780658482019676a80658822167202fc00100bf001c02fc6dd00bf19ec02fc03700bf325c02fc1ff00bf015c02fc6d300bf30c402fcc3f00bf221c02fc4031865014e0ff800080a3001c028cc2b00a32754020403f83fe000201bc0c3006f0074619401380063892003cc2d0007001c001cc490007000c009cc3f00273034009cc05002730d4009c1ff1889000e02f80038006004e0ff8c448007311c001c5150007004c001c0370007000c01fcc2b007f0f4401fcc47007f145401fc03f00a3001c028cc4900a3019421e403783fe00de6158037987e00de4ea8037800e00de6248037855600de0f88c30800730fc001c003006f30ac01bc1ff006f311401bcaa1006f0c0c01bc213006f311c01bc1ff006f311401bcc2b006f30fc01bc9d5006f129401bc515007d001e6238007806e001e24d800780a2001e0678006806f000c01bcc47006f141401bc053006f00dc033c1e309b900de62383fc802707fc009c0670027001c009cc3100270684009cc47002730fc009c01100270ff4009c0530027000c009cc2b00270144009c9d500270ab4009c19b0027004c01bcc49006f040c01bc6bd006f) (ReplayFast.packedGroup 6 0xae004802b80320042013c3fb04d5008611c80218a2a008661a802180a603f200fc04f0f89006e016801b813e022a00cc019003700cc00dcc3f00372a9400dcc3b003730ac00dc9d500371d5400dcc4700372a8400dc3d1087900660198019987e00661be8019812a006604d8019812e00666238019987a006661580198a2a00661fd801993aa00661268019862a00660688019901a006606d801983e230c200bcc35002f00dc0564015800230d2009c9cd0189000e3718003987e000e0568003988e000a005cc2b0017020c15140039542000e28a8003987e000e54d800387a2000e008800384a2000e21e80038342000e02f800386da000e61e8003812a000e04f80038006002e042800b8146002e075800b9936002e618800b805e002e1a184ec801330fc004c0f30013311c004c24d00131454004cc2b00132754004c08300131ffc004c00900170384005c0c700170314005c0bf00170fa4005c5e50017177c005c06f0017025c005c0b300171b24005c7d900170ff4005c0a7001702ac005c0d700173134005c69d001703bc005c693001703fc005c8a90017114c34240099856002661f800993aa0026004800b9892002e0ff86bc80130024005cc2b001730fc005c083001701a4005c0e5001730f4005cc4700170fec005c007001730ec005c7ff00170144005cc290017032c005c9d50017185c005c5db001700e4005c09b0017038c005c07100170304005c36b00170c6c005c047001700f4005c55b001703cc005c03100170934005c5150017002c009c3f300270054009c013002f08c400bc0bd002f306c316400b8012002e615800b987e002e041800b80d2002e003800b8ffe002e028800b8196002e4ea800b8c2e002e2ed800b8072002e04d800b81c6002a009cc3b00270acc009c31b0027311c009c3fb002700c4009c24d00271454009c9d500270fcc009c0150027015c009c3cd0027016c009c05d011d002e61f800b8106002e072800b987a002e623800b87f6002e61d800b9852002e038800b8182002e1b5800b8566002e18d800b807a002e4ea800b8242002e032800b811e002e02e800b879a002e3598010801330ac004cc3f0013020c004c06900130394004cc3d0013311c004c3fb0013001c004cc3b00131ffc004c051001330a4004c0cb00132754004c6170013176c004c0390013026c004c0e3001301c4004c0c100130dac004c21f00130acc004c31b001300f4004cdf9001314bc004c275001303b4004c0170013033c004c0c9001303d4004c01300133b24004c2db00130084004cf3900131664004c52d0013006c004c0f300133a84004c05500133cd4004c5fb00130cb4004cfff00131044004cb5300132d34004c7df00131f64004cc4900133cfc004c5f300130cac004c00b0013002400cc1210033006400fc065003f0a5400fc0b7003f023c00fcf31003f0b4c00fc05d003f168400fc70b003f0c5c00fc25b003f007c013c3cd2235007e624801fa172007e896801f8ea6007e015801f81a6007e793801f8efe007e3c1801f85fe007e7d1801f803e009e13380278d32009e3018098801330ec004c2b300130c6c004c3fb001300c4004c3f30013015c004c7070013016c004c35d0013023c004c009004f009c02e4069985601a661f8069810601a63ff806980a201a6614806980d204aa02bc1a300af1e0c02b4015988e005635980158d0a005621a80158dca00561e0801480d330ac034c09100d3024c034c9d500d3020c034c7ff00d30194034c0b300d3036c034c1ff00d31acc008406580e2019604f8065811230f2003cc2b000f30fc003c083000f1ffc003c9d5000f157c003caa5000f001c032c72f00cb0314032c0bf00cb025c032c0b300cb1794032c5df00cb029c032c0ab00cb0194034c0f307d1019661f80658d92019626d806581ae1052015c797005700ac07c405f83420a9202dc70100b7049c0444059834219c202bc50511050136026808080ab15240324001807e0002029c07d187d00fe01b803f987e00fe03e803f985600fe02f803f8dba00fe11c803f984a00fe623803f807e014e02a805380b2014e0028053806e014e61f805380fa014e61580538dba014e02f80538472014e6128053988e014e01f805380aa014e02c805380a6015e02b8c3080b301cc02cc0e500b31b6461d4053807e014e61f80539856014e02f80538152014e61480538efe014e6068053988e014e11c80538dba014e03e8053992e014e01b805380b2014e029805b8d96016e13b805b8e82016e0a7810080b3024c02cc05f00b308e402cc6dd00b3014c02cc77f00b3311c02cc07d00b300dc02cc6cb00b3016402dc07f00b7040402dcc3300b7133c2d84055807e015661f80558efe015636e805580fa015601b80558542015636580559856015602f8055988e015611c8055992e01561fe805580ae01a201fcc3f007f30ac01fc05f007f01f401fcc97007f00dc01fc409007f00fc02acc3300ab015402dc1a300b7016c036c0571861015661f80559856015602f8055981a01566248055988e015611c8055984a01561fe805588c2015624b805584ae015664b805580f2015601b805580fa0156204805598660156050805587ba01562ab8055831a01560c2805580e2015606e8055815e0156059805580ae015603b80558162)) (q (ReplayFast.packedGroup 5 0xe0248003900a006a000c03300030034000c0090003002c000c01300030ff4000c003000304ac000c00f0003011c000c001002f010c00bc03d002f01c400bcc3d002f30fc00bc083002f275400bc095002f004400bc029002f1d5400bc093002f00e400bc04d03d1003e005800f8006003e004800f8256003e0078017808630f2007c01700150036046800d801600361fe800d80620036001800d806a0036006800f8256003e61f800f987a003e06c800e8027004c025c3fd009700cc025c035005f30fc017c083005d009e01386a6805f1b94017c815005f30fc017c9d5005f0044017c01b005f0bd4017caa1005f0a94017c02f111d006e4ea801b8022006a007c095001d000602c8000808f012c000404583e20002021c3e7000100fe07d8000807b14cc0004039887a000201bc40f000100d60d0800080671454000403184a20002015c9d50057004400ec02b0d65006e01584aa803300ac1d5400b8a560002004c24d000100160748005987600160048005989200160058005800a00660468019803a30ca002cc2b000b3114002c9d5000b001400cc04f0175001600c8005988a00166028005800a311a00cc0010033093462340058002001628a8005985600160418005800a00664038019988a00664ea80198c2e00660108019985200661ee801986fa006606e8019801e00660528019808a006659b80198eaa006600d801980320c0a005c1ff00010026004800b8002002e046800b81f630ca004cc2b00130014004c03100133114004c00b0013013c004c033001330cc004c009006b201c01ac6f30cd100260028009900e00260048035803e30c2019c00101f500c60ff8001800230d2017c095187900ae01f802b83fe30d2013c06b0d890086615802193aa00860418042802b08dc00ac0011869003e00280e2800730fc001c01100070054001c02d00071b74001cc2b0007003c001c08300070924001c0030043008462340158342005200bcc3f002f020c00b401f83e2007e0fa8066803706840314017987e005e60d80348027114c62240098f2e007a003c00700133114004c1ff0013000461a40079856001e0018007810630fa001cc47000730ac001cc3f00072754001c6dd000700ac001c02d0007005c001c77f000730d4001cc9b0007066c001cc310007001c001c009000730ec001c0030027009c009c6f7002710b4009cc3d0027004c00dc0bf0035005e61f80178dba005e0158017805a005e00b802f993600be618802f801200be00c801080570004015cc35005700ac017c1f1186100ae016802b800200ae61a802b855a00ae1cc802b83fe00ae622802b987e) (q (ReplayFast.packedGroup 4 0x30cc001c81500070054001c3fd0007000c003c00700130064004c15f001300d40434007987e0042001c005000730fc001c03300070004001cc3300070054001c3fd00072db4001c035000700bc0014005987e00160088005987e00164ea8005902a001600e80058bc600160008005986600161fe8005808a00166188005969a0016624803e80030024000c001000b30ec002c00b000b2a94002cc3f000b1b74002c00d000b020c002c005000f002c003c001000f30ec003c9db000f004c003c3fd000f03cc003c01f000f0334003cc31000f157c003c041000f024c003c037000f1cbc003cc29000f03fc003c007001f04ac007c02b001f07a4007cb53001f00ec007c7cd001f1f64007c7d3001f068c007c703001f0f54007c1b9001f1ec4007c219004d001e00080079876001e2af80079862001e01280078106001e0058007819a001e0488007816a001e4ed80078e5e001e01b800780f6001e009800787fa001e0168007800e003e1f4800f8346003e3e4800f8f9e003e26e800f89a2003e011800f8d160182006c00b00350016009800587fa00160028c3e80030004006c013001b0ff4006c00d001f30a4007c13502c90036005800d804230fa000c00b000330fc000c001001b00846144003902a000e4ea80038106000e01a80038022) (ReplayFast.packedGroup 1 0xc47000330ac000c00b00030014000cc3f00032754000c083000300cc000c0010007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000000002000000000000020001000000000220200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002000000000000020001000000000220200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000000002000000000000020001000000000220200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 57, 96, 113, 169, 252] 0x1000000000000000000002000000000000020001000000000220200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
