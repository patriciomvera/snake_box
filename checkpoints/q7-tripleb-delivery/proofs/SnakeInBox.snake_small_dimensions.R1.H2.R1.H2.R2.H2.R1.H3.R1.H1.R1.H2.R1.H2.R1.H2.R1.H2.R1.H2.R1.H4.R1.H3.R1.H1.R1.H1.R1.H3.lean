import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc758730c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14620c11803)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfcdf23e2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13583a)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xda1ac3284d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd65a5348)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1328b4)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x110a1f)) (.fork (leaf 0xf21dc33857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11b806)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f637270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21a432829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcf597242)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x19226444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x102dfe260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x117e2826c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394668ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd219c32863)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5b036)) (.fork (leaf 0x1021e42c839) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12d82a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc05792f0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x126645274)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de39c53867)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xcb58f240)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13a2340e80d)) (.fork (leaf 0x18622c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc31833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb212422809) (leaf 0x128820)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x114e22442)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12581a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10ae0e264)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x85)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbc5712e0)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12363f272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1422741081d)) (.fork (leaf 0x19a2744688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x105603262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeadce252)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb355f2bc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b62f26e)) (leaf 0x1101df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1101ef)) (.fork (leaf 0xfe1bc2782f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdfdb836e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x110619268)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 5 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d21a433865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x120890)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfedf625e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xea1cc31833) (leaf 0x144858))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc024e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac568ab)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2043e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd85a9248)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x109e0c264)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf05d9256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb956b236)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12163b272)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x103e00260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1298a2)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb155b2b4)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdedb624c)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c440871)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10e615428)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf85e925a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11e88c)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcd593242)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xde13c1780f)) (.fork (leaf 0x13224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc29833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5388)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba36c6a8d3)) (leaf 0x10f19b)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1368bc)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1da1b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x4f01e)) (.fork (leaf 0x1021e43a869) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf45e1258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11d80a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125643274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61ec3582b) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x19a2b44e88d) (leaf 0x151872))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14785e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xecdd2254)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb5563234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1388c0)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x10a16f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe0dba372)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0x10815d) (leaf 0x11161b268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c638a7)) (.fork (leaf 0xd219c32849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc8589310)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3b86f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12f8ae)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61d439853) (leaf 0x146685286))) (.fork (.fork (leaf 0x109147) (leaf 0xe35bf24e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x124898)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10960b264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xfe1dc39867) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12b826)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb8569236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x139842)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122894)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x13623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1035ff260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11862926c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12681c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14426)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf75e725a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc157b2f4)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b846)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x18624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc31853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe5dc4250)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1da1b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdbdb024a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x87)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbd5732e4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13a8c4)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123896)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda19416825)) (.fork (leaf 0x19a2744888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105e04406)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1d439865) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12a824)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11c63126e)) (leaf 0x2023846f8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023c4778e9)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4d82302)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21a433829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xca58d240)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f725e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf61dc39863) (leaf 0x148689288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe45c124e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc5a8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x114621440)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b42682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd95ab248)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10a60d264)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c460881)) (.fork (leaf 0xee1cc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf15db256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba56d236)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12263d272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c64869)) (.fork (leaf 0xf61b43584b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2444688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x131832)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14685c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe9dcc252)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb255d2b8)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f44087d)) (.fork (leaf 0x13e2744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1348b8)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x73066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12964b276)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xce595242)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1025fd260)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14585a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe6dc638a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3ac6686d)) (.fork (leaf 0xe21bc2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdcdb224a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5702e)) (.fork (leaf 0x1021e434859) (leaf 0x14a864))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf55e3258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbf57723a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x125e44274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b435865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x19a2744680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10760740c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023e4748d9)) (.fork (leaf 0xf21dc39867) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb6565234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e635270)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021c437869) (leaf 0x145683286))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12789e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c268)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x11620c05803)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc6d8623e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc7d8830e)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12f82e)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1d439833) (leaf 0x145e84506))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xe2dbe37a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da394568a5)) (.fork (leaf 0x17627c4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124818)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x10f18d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x108e0a264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xeedd63aa)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb7d68236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11fe38270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x122814)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xee15c1b817)) (.fork (leaf 0x11e23445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x102dfe3fa)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de3ac738e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x117e2844e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b3364)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10de14266)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5d03a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12d8aa)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc0d7a2f2)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x126e46274)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcbd9031e)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0xda1341680d)) (.fork (leaf 0x14624c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e61dc39833) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1288a0)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xda1942682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdb5af24a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1498e2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbcd722e2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13a844)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec35863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x105e04262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21d439865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11a804)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11be3026e)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1bc2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e2744d81b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619430)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1ec3585b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4581300)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc9d8c240)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19222424809)) (.fork (leaf 0x2022043c871) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfedf63ea)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xea1cc29833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc037e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11462126a)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21b43282d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd8daa248)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16626c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x109e0c416)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc60881)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb9d6c236)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x121e3c272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b435863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1962ac45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x103e003fe)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe95cb252)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdf5b724c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e440879)) (.fork (leaf 0x13e2744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x134838)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf8dea25a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc2d7e23c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128e4a276)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcdd94242)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13a2540e815)) (.fork (leaf 0x15224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x101dfc260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe6dc6250)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac668ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b1360)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x5602c)) (.fork (leaf 0x1021e43a859) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf4de2258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11d88a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x125643484)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd55a3246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xde19c17827)) (.fork (leaf 0x15a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x107607262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x112a23)) (.fork (leaf 0x108175) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb5d64234)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11de34270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021c43786d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12781e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11161b434)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc658523e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c63867)) (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120810)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc3783f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x146685508))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf37c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x113e2026a)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd7da8248)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a224446889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10960b414)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023fc778df)) (.fork (leaf 0xfe1dc39857) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12b8a6)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb8d6a236)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1398c2)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15623445883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1035ff3fc)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd613425843) (leaf 0x129822)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb0d5a2b2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12689c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22e44c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615266)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11e80c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b8c6)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x130830)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe65c5250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac668cb)) (leaf 0x3342e84f09c1362484501a)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1b42682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb035e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x4e01c)) (.fork (leaf 0x1021e43b869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf3de0258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbdd742e6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 77 [78, 79, 73, 69, 93, 13] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239454869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd45a1246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x19a2b44888d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x106605262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a8a4)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x138840)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x108a0f) (leaf 0x144681286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe0dba24c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x110e1a432)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x640a813024043084)) (.fork (leaf 0xf61cc3585b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c63867)) (.fork (leaf 0x1d21c434867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcad8e240)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xba1340e80d)) (.fork (leaf 0x14622c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148689510))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c1380)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114e2226a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1b43284d) (leaf 0x141852))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd9dac248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10a60d418)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbbd702de)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x122e3e272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 3 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xf616c1d81b)) (.fork (leaf 0x15a2744688b) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1318b2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea5cd252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb2d5e2ba)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11ae2e26e)) (leaf 0x3bc3f8700df1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x107145) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc4087f)) (.fork (leaf 0x17627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10fe18268)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12e82c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f2fc)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129e4c276)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbe15c0f817)) (.fork (leaf 0x15226444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1025fd3f8)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3945a875)) (.fork (leaf 0xe618c29833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1d239c728e3)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11762744c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4b817) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x1021e434839) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf5de4258)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x125e44486)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 33 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b435865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd5da4346)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x132834)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf21dc39857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee5d5254)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb6d66234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11ee36270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c437851) (leaf 0x145683504))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x111e1c436)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12620c09803)) (.fork (leaf 0x1021f42e83d) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfcdf225c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc758723e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12de54278)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a43ab8e750eb53ce617a82fb1d313cde6bb8d869dd33ba45e84f359dd22f3a799cee917993cc67748bca9e5f3ba45e44ebd9d7a2b7a796cebd15b93cae75e8ada9e533af456c4f279d7a2b5a75cceb915a13c9675c8ace9e473ae45664f219d722b2a78fceb915913afe75f8ab29e3b3afc5584f1b9d7e2aba78ccebf15593c5e75f8aaa9e2b3b745514f139d8e2932788cec714953c3e7638a489e1b3b1c5234f0b9da628aa766cecd14353c267668a189d9f3b3c5064ec39d9e282a76bc9fd1dae3b0c4f74f079dae27aa782c8d10bcd3c0e46885409e03234c1414eff919e04b277ec26b0dc223aa77dc8d900ee3be61c780de9def0c4474a4ef591ce117c779c27f05cd3bc62da85b711f53bbe07188d89ddb2f945f38eeb8502239a774cbc51d462f1a773cab50bc62ada772c6790cf619f433f8e9b0e421c9447d4ee3835a23726d1c8d901be368c0724ee191ba011c4734edf8fb61f7474b4e418abe01ec4704ebf954e3a845544eb9958a2b1c75dc8dd0286051447085f111d93b2655a8937156d3b165708ae31d8305d446e4ebd95a63aa456a4ecb8afe02ac4714edb95262a44532893114cd38fe53d80d914f93b7676e8a8d14f629f47688edd1daa3b1c5468e3f147a293452e8edd1d8e3b4c5468e3f151e29cc53a8a6514ce29645258edb14753b464968a509c7f29f453d8a33124228d276ecedd1c7e3b1c5278ed514823b445188ecd14423b2c75e8ec11d8a3b2475d8eb91b0a360c4d84eb99d7226fa75dcebb13993b2676489d69d8b3b144f24ec19d8227d275ecebd14093b2e7658a129c7f3b1c76a8ed31d9a3b3c5308a6314a2293451e8a3f146628d45168a1b141a38fc7618ebf13da27bc4f489dd1c82276a71fc9fd13ee27e406e8e3e9dbb3b1c76a8ed314ee29e45328a671db229745268a3f1db728ac511891b14493b665338a651252294276bced713b23a744ed4ed79d7e277271fc5a711b13b1e5218ea714893b567698ed1145d3b4e7698ed51d8e3b0c75f89ff140227e44f689ef13d2277471f89da9dab3b3c5074ed39d9a2872768ced11d9e3b2c5084ed19d9a287a767ca071d4a2822766ca151d3e285a765cebd1d8e280a75ecec11d7a27ca760cec51d82278a762cec91d8a2752764cec91d96360c6c089ae9d973ae44de4ec99d76272a763cebd1d8627c275ecec11d7a2782760cec51d82274a762cec51d8e36046bf89ac9d8f3ae44dd4ec59d762722761cebd1d7e277a75ecec11d7a2742760cec11d8635fc6be89aa9d873ae44dc4ec19d76271a75fcebd139e3afc7608d7b1af2269a760ceb913693afe75d89c29d7b3af475f8d7d1af626a275fceb9136d3af64e28ebb91a6270275cc8cf13653ade004896f00153ad6004896d00153ace004896b00153ac6004896900153abe004895f00153ab6004894d00153aae002890b000d3aa60028909000d3a9e0028907000d3a960028905000d3a8e000890300053a86000890100053a7e00088ff00053a7600088fd00053a6e46a88d111ed3a6646988cf11e93a5e46888d511e53a5646788d311e13a4e00588cd00113a4600588cb00113a3e463800a9d1b23140054e8b917a002a744c87900153a1e43b800a9d0b21d40054e8390e6002a740c7b7001539fe3da800a9cfb1ecc0054e7b8dee001a73cc6f5000d39de37980069ceb1bc40034e738dde001a738c6ed000d39be37580069cdb1b240014e6b8d8e000a734c5fd000d399e2fd80069ccb17e40034e638bee001a730c5f5000d397e2f980069cbb17340014e5b8b96000a72cc5c90005395e2b380069cab15940034e538ac6001a728c561000d393e2a580029c9b15240034e4b8a8e001a724c545000d391e29580029c8b14a40014e438a4e000a720c525000538fe29180029c7b001c29080049c77001c28f80049c73001c28e80049c6f001c28d80049c6b001c28c80049c67000c28b80009c63000c28a80009c5f000c28980009c5b000c28880009c57000c28780009c53000c28680009c4f0024285800a9c4b141c0044e238a0a0022710c5030011387e27f80089c3b13840044e1b89be002270cc4dd0011385e26d80089c2b13640044e1389ae0022708c47f0011383e23e80089c1b11ec0044e0b87460022704c3a10011381e1cf80089c0b0e740044e0387360022700c399001137fe14c80049bfb0a5c0024dfb852a00126fcc293000937de14880049beb0a3c0024df3851a00126f8c28b000937be14480049bdb0a1c0024deb84c200026f4c25f0001379e12e80009bcb096c0004de384b200026f0c2550011377e12980089bbb055c0024ddb82aa00126ecc1530009375e0a880049bab053c0024dd3829a00126e8c14b0009373e0a480049b9b051c0024dcb823a00026e4c11b0001371e08c80009b8b045c0004dc3811600126e0c089000936fe04380049b7b02140024dbb810600126dcc081000936de03f80049b6b01f40024db380be00026d8c05d000136be02c80049b5b015c0024dab80aa00126d4c0530009369e02880049b4b013c0024da3809a00126d0c04b0009367e0028023000d36760028021000d366e002801f000d3666002801d000d365e002801b000d36560028019000d364e00080170005364600080150005363e00080130005363600080110005362e000800f00053626000800d0005) (ReplayFast.packedGroup 6 0x3a9c2a787850ad1427e5b5868116d94276644877b1915426e47282c91bea0b2a84cceab1d31425e5d5906f175142565bc8b7b16d62db45af894b16ad424e3bf88faa12319b4470508f859a2392846c8d701962494064508b8f3a1e5c47282a10591422613f83fca10f05041fd508591ca0b4448782cca10723840fa905b07f636e480c5081815213ec110507f836a237283ec7770ee623ea83dc8d701a6243c0675079899e416a7b8c8e10aba3dc283bc46502c210ea83ac70320e714cc38850718c06182c74b506fa0de41c412888dca0e31afc46c506f91c6091412588e10d86236276bc8e3044e3f6278ac8e3044e085c71fc1e903ce3a5276cc2ed11cd3b1e306860f1d2d3b5647583b108820f9a769c3f711d93b7623590289e23237c33189850cbd3c4e46f888f0bb2196a6e5cdcb1bd63a5275fc8e10bda19ec3384eb98e6a1cc474b4ebd91b23bbc48f80e89d9330e41858c3aa0d741ac7648ebd1d723c745618ebf1e263c4476e8ed31daa3b1c5518a91154a294476c8e3f14a22a4c5488a23144a02c42cd88d69c7f28ac51f8e3f14a22a4c5488a33146a03542d188d89c7f293451d8a4b14be29cc71f8a889e233c4452c8f151db629ba789cf151db63c4c5398a8b1dba2a92764cec515d941ae5808aff20d62bbc7648af0a0d73c7455f8f251e5a3b3e7628aea9e3b3c747678ecd151641ac7898a749d9f2a847668a8514f629f454f8a9312662a42766d06b14e229bc76c906d9e1e2952835cf0f1e22296a787cf0f20d641b47668ecf20d23b5a836d05d145141ae8298a38a0d3239c46e89f9009227da833cbb71d5a2ee2832cbf31d562fd2831cc010e12300a80fccb91f6632ea830d061203e23ac68e88631a3541864729061203e23ac68d88651a39418646d8d1b08b2347280fcd1b200a34727f5cfeb1a8e407c6a24feb9fd623ba785cd671d6a35a282fcd6f1d6e35c2789cf1114be3c4c8298ed514793c46788905f20ba3c2a82fd0531475417651188df1eea2892762cae11d8a238c3088ae2a0b707bc470505991be223c82bc5e10cb5415646e81bf00763d8a829ca331c8228d2828ca911526170c2df8e9aa09f239438087a10a621c426e7c8dd035a373c0d8504d9d4e3a62825c2790562098a824c8591081411e46f85e111be223c3588660a08b198446f504399fe1074680504199fe103c680503f91d61fbc4ca87f0a07b1d54474503b8cb2237a81cc06f1d3140de5b58b6d0d1a237a81acc8919161e0c474503391de22044cd88869def0c3477b503183ee238280fc4b7203e23aa817c4ab11dd40b647788ad0f9e22026f8c3311be20cda815c8d91dc23be4473502984fe0fca813c7c50f8e3a5a812c62711b5408e02182e6a0433b0430488e2a03f227c46f501d911a1ef4444501b8d4a1a8c35488d711b600cc0665019880a101c74c5017812e026474a501587820efc74a4e1b8e3e1c9c74d4e1d9d56387470d829aa02723a43ad89950eb9404679c82caa01f1d5c474500d8fd623aa805ccff104e3402804c7810f0a3a6a803c83f200e40241d7883ea01320fc3ea88eca00f1f24475500588aa2174472500391d6101c09483eca003238c1238fff82ba3d927fec48b090a3e327fdc8ed04ee10147fcc3fd12760fda7fbcb6b04122db27fac5c50b8e23ea7f9c6310c6a23ea7f8c8dd11ce3edc2328fad05ce06b46f78dcf1d313e263a28f889fdf1bec74b4fed9a9a13546a74feb9a8a351c44988e89fd31bf43ed88409fcf24e40d94fe58fa61f4474b4fe385d6239a7f0cb1d16653f7e36b8e9a9fbb039c46c4fdb8ebe23a27ecc21711c53f5e21188f89fab23747cd893b1ec53f4e2eb85ce9fa334bc7588d309f9f251c10b4fcd91c609047ce4fcb99fe3404416882f1d353f2612680e89f8f03a446c4fc59d361b5c3af4fc391b224740714e4180f2390446c4fc198ba31c27dfccc51d5e331a7dacd511f693ef646c824701c53eee1db84a49f7319dc4704fb791ce11941754fa99f52356a7dacfa91ab13ece1c888e69cb71bfc3884e6d9cda396a730c8db0c4e39843124fb191da205c4d2881a9f5f177474d4fad91ba11947b14fab99fe10246804fa99aaa3acc6ab4fa788be23b27d2c6530ca23a5a7d1cf5b11013e862f788ec9f2f3e5c46b4f9f8f9e21227cec8e303be3e327cdc1b711b93e664708677132219ba7cbc9790b41396e72d8e969f2b2dac0ff8b6c9f27050423081b89f23238c303869e9f1f08644714f519ea223a27c6c21511c53e2e1fc895507f53e263a18e969f0f1bfc4214f8585de239a7c1ceb309c53e064718247043d3dfe10f88e29efb12a44774f7b8da21c427bcc57d11ad3dde151829d1d293dd62a988e89ee723ac1f383ef1bae101474c4f4d855a3d327a5cf4b112223a27b8c8e1116219b27b7c14107e53db647786491ed722444414f698c5618bc7a74f679d42175430185ce9ecb087c4a482189ec706c446e4f618d0a18c43624f5f8d561abc47d4f5d910e23ba7adc7d70fb23a5a7acc3a909613d5e3d387a911f53d3e3ba8f4e9eab1e643ca88fa9ea70c6418d8e949ea339d43ad8f4f8ef23a6a7a6c2a71d293d2e032865a9e932384265807103dd3d1e2a9855111ae034c7a2c0ed01de3a627a1c8e1099a01d40f74f41899a129279fc72b0e5e3a5a79ec4a51e770c5c18a8e949ceb)) (q (ReplayFast.packedGroup 6 0x47b667d8d0aa3d7336c67651e999b633aa8f3cca91d8547966438c9aa3c7321464d51e1990e32628efcc851931477662e8c72a3b730d462551d9986e312a8ebcc371899475678c8c209dd32e4c77451d3972a3ba28e8cb6916f9473e5b38b7ca39b2da45bf51cb96762d428e4cb3d16a541ae8358b2aa38f41ac5944f0f95023c9a78ecf1d1e1e295a78eca5314d93cde6af8f369e37357479b4f259abe358a796cd5d1ac547168e28b129d9f4714588506ba38a41ac58a4f299e522be28e2d1c51d9e3cb47928f1b1e3a2b028e2cf2915f9470e7948afa9e6f358479b4fa99aa63ea27f5cd431fd547066a08feaa16334fc85851bf9a7a42c27e8cd191fa146f668b8fd0a0d33454834501f9a2641a2783cd111e0d3b0e65b8ec29e1332d47844fbf99663efc80f8cbe9f7f3efc66551bb98ee46e663191b798a646d661e91b3984e46c68318c129e332f8c78c4f2197c23c82791cbdf1e453bb65ee8f22a0cb2f6479550639e5e418c8328bd71dda2fa2832d06517ed418e8318c049dd32e9c7744f35974a3cd2799cba31e65425e5d08f32a0cf2e747984f2fa35e3cbc8338b9b212e2eb2833d067177546be5c291ad96de46ae5ac91a99686469e59891a596363c5e5838f1f9d8a2bca793ca9720a53b168308ec51e4e3c7c55c8a951e2d3b167628ae4a0c329fc785ca5314d13c364f48f0ca0bf279c7864f379e6e417c7858d6ca0bf417c6ba4f379e6e41847858d6aa0c3417c6b94fd19fa234b48308d229fa33f4469b5069a0d234ac8308d20a0d33f4469a4f079e0e34a48308d1e9e0f3f446994ec39d86407c6614ec39f7e333a784cf09203e3302784cfbf1999417682e901f197941767df8cc89e333c6482e8eed17e141768328bfe9e33418c6064f219e423c647768bee9e3341945fe4f21a0c6302a791cf231e423bb45f64f21a0ca2fea791d06318113cae7958f231dda2faa791d06517f13cae8318c069dd33ba4795909717693cae8338bc29e6b3cd4795909717653cae8338bc09e673ccc795909717613cae8338bbe9e633cc47959097175d3cae8338bbc9e533ca47958f1b157a3c8a794cec515d1414e8298f291e423c6455d50539d8a2b9a786cf0d20a641747848ec31e0e41a28d1c5e511bd468629d90af11ad467e6578cad0f3a23a279ec8ef09923cf2849cc89191640d4849508991da1324844519d908e11b4473504b9d46412a8cdcea1075a049408f4fd39d423f4a8ccce9f00ea018280ed01d11dd465e75182670756098a8cacea102da04fc08f5193915a23b445888b31ede2382758c45b1d62102c17f8480a3230cdc4aa83389d6f118c75b838709e614228c7c33b123e0cd28c6c97f0f25462e4718fd91286086a8c4c8df0cc625d4330518791d637d46fe83eaa30b3aa42038139037604a40ac518391de12b44ae84a8a30323bc257894909513f0e7e18fdca2ff12b4477517d894a23ba8bdc4af11dd45e61f988eca2ef19d447051758ce223828b9c65f11bd45c632e88dea2df19cc470516d8cde23828b5cead0d8945a675186caa2cf1fb44755165903223b28b1ceb3117d458675586f8a2bf2054476515d903a23b28adceb50a01456606788d6a2af168446b51559d4e15a28a9c75d11d145463ac88e8a29f3a8c131514d8eb623a2757ceaf0f71452e38c88e4a2931c5c472514787ce23aa8a2cea1023d450e75783a4a2833aa42ff513f9d3e018289ec0c911ad44ee06988d6a273032c46b5137819a235a89ac0d111ad44ce16488e4a2633a74012512f83662372896c2c711c944ae755829aa2530fbc475512787ca23aa892c3eb11d5448e1f488eaa2430fd4476511f87fa23b288ec3fb11d9446e1fc88eca2333aa40ac51179d62120288ac1af11b9444e0c788daa223062446d510f9d4a016a886c18511b5442e0c588daa213063446d51079d42173a882c1f111c1440e0f988e0a2033ab412b50ff83ea238287ec2e911cd43ee16888e4a1f30b3c47250f78596239287ac7ef11d543ce3f888eaa1e318a446d50ef8e1e2392876c62511b543ae3f988eaa1d31c4447250e79d6a230a872c71511c9438e17888e6a1c30b9c47350df910e23ba86eceb71191436e44088eea1b31a7c47150d78cb6237a86ac7e911d5434e44488eea1a3221447750cf910623ba866c0e111b1432e06f88d8a193129c47750c58436238a863c21d11c53d967b288e2a0db3adc2844ed18816104447c50af806e00d4472853f11b53c6e78d90af15362a745498a911db63b448578a9b1db62a445498a9d0b5a236453e8a8114d641b47658a509da3235c07a88d914f62a04535906d1d9b163c52850afa15e3b3453e8a7b1da23b3453d90c7215e43148368a6d14a63c34829905d1e123b0c8348f0713ce24444f450c79d9a29ec85788d714ce29ac862906c9da329945358ed120d9431604a8a50a187061c46d50c185620adc74a50bf91de22bc3279032a17b23b426788ed02823b7285dc0a701463a5285cc8dd026e06ec7cd4f939b5e369c7c950b781ca236285ac8e705ce0bac1398dad1d3142ce4238997107d41a683489fa9d9b3b345424feb9fd6352a858cfeb1a9142be7668a86a0bb41745135053a0a628da856c869108d42ae4708077049a416a854c71311c9429e474836d06e2239436e875ea14b34944368d26a14730e417e8c3aa143) (ReplayFast.packedGroup 6 0x403a99ed04512e6492299dc4610875492646f867b2491411646f867b0bbe411299cc863266f40144754e73a15239cc87453358a7a14e4898816711b54cce46e804511ba11ac0a081711dc54cc647186b50d5a3e3c0ae88daa65f09ec8a7532d805644c2995c069256539c6738915ea6531a0476d53278b6216bc47d5325848e2362991cc59254731bc64092a2a5974b2c8a5532186023a6298fc43d11f14ab6471824125594c7667c91f325364c6e6838d091f5633bc67a53198d9e45a298bccf51a054c5658b81cd16313e2e4768139080e3e2a989cb05236d4c460ce9260a61f237c33e854f1db5414e6348c7d19213b6e46f9171130245ca78ecf1d1db6414a986d0af0a7244e2985d05f215e3c32984cc43183230b2983cb170c5a2c62982c8db02ba4bfa981cb1703862c62980cc89069a322a97fc8db1d32489497ec02d24c13b4e4768ed312a64472726c5371c9a4a3297dc8e91dfa233c13652f99e5a3c6a97bc4d10992434297acb4116914bce7ee8df11e894bc607788d8a59f41c496752ef8fb64b9a804cc892012322a976c85b10814bae46f85db0d56411272acfdb1caa403a974c27d22f14b9e3689168a5cb11bc46e52e39dfa3f12970c2b5055e3a5296fc1db03ba3a5296ec8e3044e05747c752c391be19ec96152db91da33c47d591ed19ee341c94d52d9915a134c47652d797a63bf45ea529988064a6296ac6dd0fe94b4e5b5868916d94b46115822511f14b3e2e89106a547479490991e7194a47a478492a2a56f19e495b52bda57a23b2966c6d7229639e47ed52cb92e24522964c5df104a4352932c8e10cf64992963c54d1d2d4b167ba855122714b0e46f822d044e41142ed88daa5832a4c5488107021a3a6295fd1071d2d4af613e8ff89cc7398c82252b9a572236295dc24908d241b295cc24721954ade33f88faa56b320464a52b380c644fa958cc9519494abe4718247255b05cc7c652ab808a48d27cec2431f394aa670788f89c9343b472490f0a54f213c42c88faa54b41c442052a3a3da336494d92a199ce4a7e67b8d06a53b34942378d26a53746f480f8fa9237e3cb47da8f1aa52f4a5c4715299880223e294bc22720014a5633e8e9aa527092447c5291856a0abc71f528f96922d7a946c8e50a6e216c872d0a913264392945c85b11b54a262a78760a50f3a8c74b5285a01a398c875528391c63e344a090c4a04b14dc8548e4d9c9a4092940c6d11f8949fe7348e5f22ed49f6472885324f71b747e2d0e91c96452a7a8c8e91ea23d3c2a78fc4a4db23ac42987bb24d949e62219076a4ef23a436e889d201d49d6472853910c243a2939c8e3044a08dc7b2527191b202a412190caa4df22844744e53a1ae394c822526d91d648ec9265243a4862382935c8e5088a00cc8995269a20a24e488152678bbe20dc86a52658bda45da91fc1df247d498e4268848a4c3236c88889352225497e46d909b244a444292ec111021e23e292dc38501260d9292cc6050c023a5a92bc5570d0645b292ac3ad07563a52929c7df11de49461de87d511d943de87b894f21f1493e474854d113a483a7e9c6011fa5483e47486dd241d493647590eb21e61b64925c5df1d3539de8798e77201949262ef9170a48f1efc3e08e96a48b1b4c8b452438aae19f4920cfb9130e45ba91fc09d244148f626684d521b548ee41188251d3548e644790cea063238487f892320613f9e46e8fe71ec548de3038855109548d6013809b02be44c2919c27d229d48c609491089b8f37246e3917ca45f23bc266917d03ca078c74a522d9d2a04941da81e3245704f48a2522987760ee474a5227a21a24fc8615225837606fc74c522381520e141b252218482089c0ae82209ff33fe4476521f91b600c40df910aa43b23bc44687c3219d486e0148177226148663e587cd1d2d485e31e88dea42b1e744744efd9dfa1b7c4725213992e484663e8c5f18d1483e4748797201d419e47684030982447a799d1af239e2ddc9008ee917163ccc90191d516c6419c60d906523b62de47918c45240a3f045c78c5918d63cd47908c1d1862311c62d8c6d23c2320c8f38c9523d232948f68f09237a33647d48ce71e4a33dc79b8d071f6a407c8df520d99c233ca82eccd519624172905cc8d193d46d68da8c7ea413319463f520798ca31e2902cc3f18a9418e8318c28a0cb30546144f23982a30ba833d0671e453cc67989064a407419c832520196e22e1a8ffcb711719469e8d28b5aa35f2d145ad4f2f968a2d8278bcf1716653b167628b0e9e572bd458751b39d8a2c228dbcaf5161146ee8dc91bb191d46e68da91b918f546d68da91b718cd46d68d891b518ad46c68d891b3188146c683191b11855418e8318f311e563cbc5ed5063a0c6305a798d1ad1e6246bc5cf51ada35646b45c451aba35246ac5b951a9a34a46a45ae51a5a34a469c5a351a59e2e469459a4f179e3e3c5c58f4f1f9d8a3c7c5854ec59e4e3b1457b51fd9b16362474e80431eee00928fdcfb30f5d3d863558ead1ec13ad63578eb50f46219c44d88c2a3f322ec2f451f7918221c28fac8c10f613fae1cb82849e170e5c08a506188ee09ba787c477025d3c7678e8f0ea0a73c74540905320c22a62793cf1d1e4e3c2c5414fd19fa23faa8e0cfd1238146f68de91c0a3e733f468651f199f634328f7ccfd1a15))) (q (q (ReplayFast.packedGroup 6 0x3fdc7ca88f8a8a745e46f9911ca8a3237c33d8edaa89f1cf43a08e96a89b03c40798ed11e894c7e21f931ea12b2dec84a8b5516bd512e86389271f1951260ef81e121b5511e4738ed912a23f8aa22ce95202e44c2a21c41511f1510631e8fa29faf33fc68090431fad50fe5b593ad16d950f646d822722214f8e7ad93e2a02323942209010a87707540eb88f8a7b74f6c2f188daa87302340478e94a7fb102421288ed1d3220b49fe543786e623e2a1ac273225550ce9dc8ce6a86309fc8c7542f80ee506aa16c4651dc550ae353885f21cd50a6476846122f1509e20b882711d950962c985911d2d508e8658925219950862c988e2a34723ac8d190d4a83f22c4445541d9dd6463aa0dc33712a20cd2a0cc125024e459aa0bc38f11cd50560238fb6a81b503447553f191ba4fc47d6c8e711ba00fc2328fe31b5e3eb2a09d35f1d4a3a62a08c03d1d31503e3228891111550368b3898321d5502e32788af111550263c2923b280f3a941a38e98a80b00cc861501191ca0a84808540191d213e4471848f093a162c2c9859128023d6c46f88d90e66238c3228891111622bc470940521562372a02c13d11b9500e01e8fdca803125c247940111da04fc46e5401a6ca239a9ffc13f22f14ff67528e9aa7f71ba48b453f98dd23e9c47353f791c243fc48e9104a7eb011c46c53f391ba44bc48a907ea7e3011c7f852458df649126d0cda11d794fbe7208fdca7db41bc8bb53eb8d4a165497893e0a0b3416446f53e9849a3b8a9f3c8e71db2438c48b858b11b14f963de93e3915a222a978c57d0b164bc446b53e191ae1a8c35488db005a44da9efc8db27b6442a82cc64520b14f767778db721954f6e09591a311d54f6604a858f11b14f5e4728033089a44ca9e9d14b1f8a4f4a9eac8e50dba214c8a5927d27a739e474d5379a6f2078447053d191b203b403690b69b7b44e46de91369e8323bc0ef8f40a79f2c5c58c81d303b23a629e6c38f00ee0cc29e5d0c31baa44429e4c0f101e623e29e3cdff1d314f1646d85e110aa43b29e1c16721853e8e47788af1f454f0678e8f2722ba29ea991d2151f660d3c3c94f0d91ba04e40dd912ea63b3aa474d50a5a432491294dd29b214a4c7294dc8eb214a33e48f993932535467e852919f1e1a312462d8c4326453ca694e8b0511ba236c57893031e522c3459052a3a14a467c78692a2a5b7429496d53bfa14a4a6a8f3d19f23cd4176786919f20b93c1e8528f069f7f467c7df51c3a53a470a901d2d724053bb696b8eec9e434b5c79051d5a5ae4752767d29d1d9d4ef694e8f289d8b4dcc94e8ec4a38b4a748e24f31a6e64b5c94e8f30a0c74dcc94e92d720c5469e94e9373234d46a694e9373235146e69b992d7253a46e28d8d373253a4b5c8d88c54a3674dcc94e91b2a35b4a749b991aca3574dcc94e91ab170d3c5e94e93731e2d3c7e94e93731e3d3c9e94e93731e4d3c7694e93731e393cce78692d7214a467c79951a5a53a4dcc8d28b60a397471c8e551c9a38e47228dad29d25ae4dcc8da51bda14a46f27e8d0a51fa1470685291c0a0d34294834501fa14a407a8f5cf0d23d547a678691e89e13467c7844ec3a33e32ac76153bb9e1a335a9dccf0d19b13bf677e88e8a76f05b40b88e94a76b23b49d9c14121fd4ec647190c7125e3dfa9d7d095167e2d229d6c68b0d123a6a9d5cfb30f56239c13f8330a75323641c790b71dde01cc0218e94a2b344d44869158a2a345444c9914ca74f1ce439d8e96a67f1e6c99f53a58c9e3e429d1c341069223e27bacf7511bd4e8615282ab1d294e7e18f832120b54e7654985ad15214e6e3de923b21e54e6690c8e970daa1fd29b7d21926de3a5a9cbc8e302e64e5612090c6a727341c684900b19e233d29c8c8db0a5e4e3e35690eca18b238c121809121894e369b9929d160a3c5a9c5c2f705f223e29c4c63d0c8a23840f082411efd4e1e61288e7188e31249c2d0a3185a303c60c53839e1a467c66f88eb184a239c60d8c2d1892316c6368c81192a32947848cd919ce4dfc6718cd71f7e32846488c7d18d231649c0cc43188a428c6079064a6ff429467c931b23e6470480f937d9f5246fc7da9370a6f745b44c59090a6f318fc46f537790b64a929bac67d0aae45d2819c4fb20654c2e413841911d9417e23284730dfe41ae4298848a6df23ac44691a18daa40328e3d29d238e46845818ee726de41aa8d0cecf20d53b9e9818aee9e1b33449298cd2a53b2ad494e8ab5156e3c3477388de9e1b04ac46d529d91d6468c55b50a5a14a23b494e88dca6e74dcc78691a120bd4dce46d93731e1a4c2c46b853d20bd4dce472905f00723c3296bd2d711d14dc66b28f36a6df3ca48e2536d91c6024412392dca6d736dc6da9158a6d302440b39348a6cf117c21d536591da09fc9b1c45f22f14d860b393449dbb3b74476535f906e20d474d535d82e605d44205231837648c294bc8e301224a5a9adce410aba0cd29acc8af0f9e222a933d26711d54d5e237846110914d5636686e522d1457654980f5152139c6738915ca6a723ac47286d9229639ec86a535184fe0e0c19d534f91b24d362c285891d2d4b3647492cd11c94d2e74b8fe50bde3d9a971c8e50f2e4b8a9a4c04326894d1e3e1888aa68b009c898534391d6239474d924d0db239ec8a5534191de22c4868533f8aa2) (ReplayFast.packedGroup 6 0x249c956556d962e18cc58c556ba5a6237aab4cb77167e46baa09d30b2825399e7248e6721e1559e223933911c95596a928cef11da3cbc5ba8b8b212e30646168c4318b231a463e8c91291e539c67b91f3235e48049019065240a481c9058ce519ea342480f8fd11f524be47da90b11e0e48366818d052016337c906556399fe340441793fcaac330e461d8ec926414f9644693e4aabf451c9edd3db11bd557690a879724d5556e7558e9aa827509ca094dd191c2090c8818dd120b54d8e476936308be55666e9911eaaaf02f40609132aaab41f4757555388be0ffaaa8c7731d5d553ea6e90d6aa9b090c82d5363a6c623b2aa5c8e302ea3f32aa4c06b2925551e37f87972319551675d8f66aa87239c87189171db15506324864b1d2d54fe61c8e1b187554f6473846b008e4382a9dc57b1dbd54e61ba9436aa6354c488355378bde441aa9ac5911d8d4d6631e9358aa5f54bc4765533a9c610a442355319d7617bc46e88ed08d645e2a97c46b1edd54b6802845911d6215446d552b80ee0e1419854f191de1f0ca78552991ae170429a9156aa4f23641c48043226202f47775525973253745cb51c5a38a2c145864fa79d3a0adc21d8fe51f4d548e6288c4f0e6e23a29feccff27fa3402a71d4e311cd4afe90c92beaa4323ac2f086dd2a3f43544cf900c9cbb16cc2dc8e9a9c9f393c72e8e96aa3b0c04473551b9d7650b2a8cc7c311d5545e1b2836f06d223e2a8ac8e50882099c8994f6f91da132c7b7534982d64d22a89c64711bd54462c185871d2d543e473804707124382a86c1c1037a23e2a85c849131220faa84c8ed1dba11ac13f89612241541e71f949f228954166368d07190233dc64a94b92865540e5788f2b11b62c845919303160646daa80c8e3013a089c7e7c8e31f9e3e3aa7fc8e90f3a4532a7ec8b521b93e767ce88e2a8831b4475c91689c633a8c7188e3f25be23bca2088e0a9f73244649909d18ea481aa7ccee11dc553de1b588f8a9eb1d3480654f39a0641a2a78c733239953be62190a311cd473644691eaa4a323b426492511db94a9642a92a4a3a347448e68b6b16da2d8c5ab894b16a953b6475888f201953ae3838840a18b077c86254e99f660cc413c88e6a3d723bc867899121a53bb62c185871dbd4ee646c8a7b1d9a3c72841d08311d9479e8f393b89d873b0c9dc51e99d8647a284bd0971dd93b3e7678b24a38b471459353b9a77247aaa73d3b919d13c667df8c8d19453c8679092d71e32308aa72cf21183d4eee7908c1c9f7f3efc9dd4f09994e3c22a56c0ad2959538e23988dca9c34f642b988d8a9bf4f642c788d8a9bb537446f86b50466235aa6ec8db0d62237a7f8d3d90b1a23629ccc88d27314d3ea1288e3013e3e3c123934e9f5b3eb47f8532f9b224cbaa41ce312905429671890a4a7374e6c475536fa6de23aaa6dc38f0ae223629dac733281d52fe3d294bea95338c4a5454a18e5a52829f0c6a527c14b6645888e1115a4b649da53a5a74a238a918d23111b54dd69ba88e0a693023c9a4533da67a237a998c6a526614bbe37e92eea47f13ec91f521b855a486a83ad07511c9421e47684cb210d510e93784b89c5738cc715534580824d12820ccff1a024104a2153fd884e4ff2a25d44b11c545468a888e8a6c302649b050e5a1ca2392a6cc8ed1bde37f41fa50f7a1ee2392760d3791d821a647c64f2ba3863caaa6bd06f0d763d929bdd37b11c1535612188e0a9a71c1c3828e96a9a31ca4929949f24aa23bc4768891299f22b486954cd91b23f7449590cc9ce7216c73954cb8dba214c87454c9889e112447c54c791224342a62ce1111f1530e32290cea983453c74a54bf8aa252f636e889d0ec152ee36e88e4a973329478454b791de1f747b654b582e252ce0229130a963115c8ad532fa4524cbaa57c8eb08961004894534191de1cb4448863d2681528e39694a2a95b02bc74a54ab8bb2441aa54ce2d0e561ba4a4154a7a71643eaa52c8ef09f640ba873c89b21cd528e76f94a1912244f631e941ea26b44d4493913ca93f0ecc1da8e94a8cb237ca3290d6a8cf519c475534b87120d92715ce2f1c5618e49a54ecb8142029474a53d9a7b23b2c46b549d8dba49d285bc8d9216e24547ee549ba3ce47a2a4cc27f11d9525e37f88e4a68b023c0af9344a90b009c89d5481a902521447c54959e3e3c5c7f093031605524e46c90b7122e3f1aa48cc91291f4eec6508fbe9fe72c5c7f98b18a91b23640238fbca4d349a44704e679cce3a6aa45cd9d1b362a4c54892c101f2235c9ce88d8a72723ac66e8ce319f247cc8de8fa926e23ed48df9393203d522644b90e6a90f3204958d2b11e11521661c947f1875520e81386d522d1520661d8c39060a239aa3fc30911cd482e905905ca8fb23641c780471fb951ee39b88e8a8f323e422e81c11ec551de3828ec69fdf1c047f7547591de43244ad917ea85b23740b9942ca8e7164c2c88fe4a8e318343e9883ea8df236c8898913221149be93788dea8db23b4203813b1da551ae2c093d911ad51a60b281671d2945668ac88d6a8cf178442a900ca8cb262c81d5463a53204140859018a8c337ec74c545f91c22d5484f8b5f16e94e3e46d8539271d4f0646b8a6727814a8680f93b925415176683901ea8b71e5c472545992f61e4a99fc891267d515e99f88e8a8ab)) (q (ReplayFast.packedGroup 6 0x591e187836d24b5398646d853910b6398282ecd0920b9583e894912524de583ab22c68711f540f636e903cac8741bca25564191be2274b1fc5e128c958f646e846511cd58ee46f8e9711ba18e42ec954f200158e62be85711f3a2362a62c8e500725312984cc2511ce239460890a3261158de71f917cac6b49f493656198aa25862b19c53d0f4a1b748745631a93647b2b17d5dd1d3158b69808e992c5732241a38c8aa7cb1cb49f25381984a239c60d8c2d270153ce6838cf529e64df2a03cc8919164c04a039008abc704d4af156298dba403a9cdc8eb1c6e38ec2ef939aab8f23ac36d95c6a03b1354266901cac4f3a9c74d56258c7a22bc86850c7a18e238ab11d063240946ee644834319154a76414882b11f5457e476915f1d2d431e1118237218d380e36a94569f1f238c11182371f1d53de47294f711f243ec7018364a6e72394015913105b6423a96bcc5f2a49565e548948b2b2e3a6282ed069238246fc7d48fb525f1525679d904aa41b23b46778cf5241955968df8fb4a98b44cc8478e0529894dc625984b511f14f06937889d228d3b3676693c09fdb3fb49b8557f9fda55faa91cfed2a465592aebd5d71d9a52527dfd5232bae3b347df5525aa463b34aeb952520ba4b5c9b9929d2376327a774d5231fda3ba29c9cfed27254a6e7f6929aa6ff3fb49bf519faa463fb48cf53839fda548c9c1538dabae3b349c652a39fda4a8a96dcfed25b54efe7f693bea40b548c90251ddaa4647727e0d5231f813b167668ec49e63575c7668f30a0c73b34aeb9062a34f3b34aeb91a6a3533b34aeb91a8a373548caeb8ecd2a4a46e28d9cecd236546b676695d7235946ae76695d723553c5e76695d71e2d3c7e7668f1e9e3b3b3478e4f339fda548c7994fe1abae3f828d2d5d71d9a46928e5d5d72395471eaeb91c716762d4a8dad5232bae3b34a9291b49f533fb47d44fb59fda3ed2b10d52318b1587eaeb8b38ac3b575c59b561baa46316ab0cc7a524ed457e7f285ef22bd585e47685350a623a6c7f28e70a2e73c448b9561591de12cc25f917aac27170c8ab54a7a9ee529a94ac67b2529557e01591fca28b04948a25173a2e64624937955eac2300acabd560fa7b6435a954d125255258368a38e15224949ae472836d24d5384e47588ef096645ec7099128a363575ca918ecd184a46c29becfed23824df2b05d4271d4e4d7ab04cead11f1468e9ed91671342468ab03cb77168246bab02c8550c0e2102b01d52d2221501642988e52a5a2154a0288daa43b23bc399921ca5cb4b94230883eac03575c76691b31fc23b9c78b55ffa35e57f68ff9096abf7236c01995f4abf354b442055f791ca3a6479c826521f157d646d81252be7114c86155f190aa211aaf7c8530f862102af6cdc11b5a5182af5c38d20d957a61ea83feabcf376c6eb9112abcb1b74acd55e382424512af0c8e508a644b2aefc8ef0e66531a7f6cfed2bbe23b46a688b91a9d3fb67f688e0abbf35342688d4ea393575c59c91c8a12b2d9484a5415a82a239a731ce691cc55776340820711c1576e0b188dcabb3049491555d7965a4de459753af91c22d5c5b193aeabab23bc18784cd2b3f23bcacf917caba7523c80f94e7253d57466d58e98ab9f3244ac855cd89f6434aae5cc952b515726a198cf6ab8f23ac41190eaab8b4804901501191ca3a640179010ab873a5480b8f3b233150364758823281957065b5820316d94e2632288e3013a05741139388ab7f238c12180a9250556f647184fd272d56ee9128129221556e65498a910b7a16ec47d55b79d9a236453e915d1e3d56c6473838f008e56c2adace97289e45a2ad9c4cd215556c6473846505424382793cecd1e4e4f02766ca511d9a4f6446c551396962d7cab45379a6f2544c47155af8f2e56b675c918caa9b01dcaa655aba77630c2ad4d4b92541569e37e87031d2d569674a95a380ea0cc2ad0c8eb10a643aaacfc963205d567632086431d2d3c9e7938f1d273a29f2acdc8e90f2e3f6a9ffc8ed245209fc9ff5195a4524652accc60d220d565e6d48dad211d53de1b394f6a787236c01393c2a63b0d1c3c0931ca29342bc0199148ab2b425c5ba8b8aab27376474c5591a91e338aac7c8e30486089c7b28f7f11be4de47b553ada75a436aac6c06d1d31562e8d792012406541679194eea67f4cfc4744f35824a451a7dfd5251f7e4a7496b93732376328a84bd525212d3ba6a9291d116ca3ba45bc91d5171e476c79a8fc12776477c618949b188e47b462d9505277d480ea929202ab13549479a51d3aa4a474aac3d5251dd1418ea929062a36354948d84f33aa4a3cca9d6c98d21a54c7698e8e98aa5b4ce4a9688e4ab0b56149d6867b2061561674d93ad0cfa40c2ac1c271229d56061bf80fd01d555fe67788ed29ce33dc94d91f319c64efc66f900b1a0d55f647182411f1955ee0538041226155e6476827f2112374c8bc553b8aee54eaabbc8e309f24e5aa0fc73f283d55d60a083fe9b770cec6dd8330aae730cc9c34f6b91de1ccc7b5557191b2011c95c556f8f8e52aa9b8cc6919064794a4d91ed237a3ea49b88fb5237e407c6838cf7286652e4956cc952426427463a52f596f2425484f92f49f4313342648fa111c14fb646c80471d793f3e7c78fcf27d94c2e98090091d4a4062a13d42726163a629cbc8e3272e) (q (ReplayFast.packedGroup 6 0x576c69d88ef18222bc49de91c52392587c59f8b4d23a22e0cac391d511c6237c84f8c752e1a5c4427d95bf2baa540453d93b911d6337446b8a652a064e74b0e95d716923cbc84a8b75171e2e2cac4909727763064ab98c332c36475c8ee971cae23236caed8d3b11c6237c84f88e519de2cfc794961d16925c44b8b971b11b6576c1e485712e2a235ab8dccdf2e355c4646f8b3f1e5258745a48c9d1706427c2b88ecd2d115c3646d95db11de238c46f88e52e1a114c4b183b3076a5c4418784fb295a5294b878ddf1fb2388c25f88d729ba08a42a894c5053e239ab88c8db11ca30445c188df213e2bc49de91c52c3e2cfc5a68b5516c62de45c795892776576c69d91c923a2561c8ea88e319de343c64e8f292c3a2d24a2f8b8b212e3064ab98c332c36475c8ee97172e22236caed83c92e2a15c446b571199be5aa49849620ae1b237c59f88db2bb623bc471970d09f65c42b8ec8d7273a23b48058a65213e30444728cef15e2236c68788e7184a4c24851962118de32048f2921323d247b49df8d0719ee50cc7849653240a4194901920111ba2c1498191a8ae3730445c18af1277a4714b0f8b4d212a2e3cac493bb193a34ec47791c923a2561c8ea88e511b6343c4738c252146476c6188c472c3623748ee96a92c424c2484b8b8b16ea3cbcb709719a7723c9c94b8a64ad13304457893bd238a587c5a69095171e56249dd91c923a2561c8ea88e51a1e239c61290a323b630c4b708c471e5e586c5ba91dd2d125b0ab70caf111b6237458293032dc1531646b879b298a3e5ab8bccff078a5c542b888d6ae2b236c11395f2ae27238c80b8ed6ae23236cb87857111ad5c3e471809d1dad5c366088b83213e2bc49de91c52c3e2d345aa8b6316f22e3cac493bb1a7647248e8958723aa343c64e8f292c3a2d24a2f8b8b212e3064ab98c332c36475c8ee96c326125882b85cc2d2ddd5b4e1c296d2ae133224645970786860d2c47c55f391b600ccaf957058212518ab81cb8f2b115c068c688e72dff4854b7256fd85b2536c84288d6a8c32394019964c9b5f36ec6d79460adf72c84b0e56e5adca44cab7cc843134220fab7bc09926e55466a9684532a32211aad2cef72b49473647787c323995bc67bb96f0adeb238c8c688d929be090c7b256f3862e5b4aad1c3172b455bc679d932f1d295bbe6219620addb23bc448864b219d5bae019943cadd3031407556e7849a3beab72c2d322595b8e46c92ff1e8a59da778cef124755b868db8fe0adbf36e46e1941aadbb3ecc1ad8792adb748d49a288d90dfe1e5c8c65683a44a5a0ca86537391ca0a8c9b956d9a15e00cc874543791ca4e2ca1b56ada28e449c24696acadaf06748885437a86e43eaa1dcc89191658b41a5834328755b5617a912aa707337c9c3961b18da31d464091e5293633bc4769381270658846448c8b26025aa43c29562ada701cc19856d1827a42aab3ed67d1a015b3e2f688250bbe450633d9140ad9b54b481f56cb9fc22d2a780cdf106623bac78056c999fe5aa2b63c7e50fc2403ab62cfe1235d4c766448c8b26024c72b61ccef11da23ac66e900b2d515b068588fb4ad7f480ca479065240a594a98ec78526395af68d795c4ad77588463456b983d607b419856b7a7025882b14c88d2c51568636e95a0ad6b239c13982f51f095ace2668ecb00ee0c54b498de706615ac68c688d929c24002b57cc7516c64bd45c7958927762d7c5ba91d918622e2c62390972c3630648ee8c2d233d5a265c59688ac0f2d2cb0356ad9bb64f1ab55d4331a765a62b03cb5528be2d7cb0356a998ea31bcb4d56a798d2338cb52cc7d292140e619d833704e640e2b51cb8b212d5a8674c8f3922554f1e19d8dbb278d5a7e472803105f6423ab4ec0771ba15a6e64091e52426526ca5c91ed28665a6667b96979a0e407c9be569191de55047b54e1985ae0cec70c9690a1f743ec47256959d2a5a4e13c914ead23382447c4e19897e386419d568f8f7641aaa53c8e5053e529ab46cdbb1e715a2e472829f26e600ac1aa9132ad13425cb43d3092c4143ee87d891321f15a16a968848ad0712fc6dd51ada35a480ab40c0a300e6432a94fd1ed28664a7c9df567f876a527c9d09610acfb10942138e98a46333fcb058d00aca731ac63e8c5f29f5496e475830f11b2496c1b78369070a024c46d93451c26594ca8693c9047e08bc88490b727a248c497f812500e6560c74a567b845e4442b3cc5ef295559de03690b6a4370104047921aaceb08fc777526da4da23aab39c1e32bb149b644e926cace3176c8c45495a92a3a52b37c89126b147f601491fcacdb0c3c1b6809d06c959a646c8fc32cd2508ab35c0772845599ea6f858b1f86599c46c56699c4a4f22b33cf452aae4f2ab32c89b112a23eab31c5831d2d5986475965f8dba214c44e900cacbb52a474b5063a0c646c4902965ba146303ab2cc7cf115a503ab1ad63511d5595e8329204acab1b449fd5653861e0e147099516aca30c3c1b69222ac9f18e431d8e96ac9b23941b69132ac971b6c3fa5649a8462362a61c8ef1122530a905c6ff1095415e46f889d20ad57765b595dd16d9377e7c68ddf1fb1535647193790c7a53547c64f9d8f9e238c448935911c23e741218f6b26f23e328dcd525237231d484e920aa0bb33bc672920d19ea417298cc6e52631) (ReplayFast.packedGroup 6 0x5766a7188ed2d1252b4aec88df11da5a24723879b0aa2538c3dd96c7108d576666f88db11be391c7fe857114fa239c64e8d3b1706238c84f8b3f1a1e2994b5f88ef29b6252438496b302ca0ed4aec88dca95b20fc2bd971b8aee3f92b59c243099a5acc77d804305ca3cec9e64ffd8ae22362723d68929c623bc46d8e471ffa237c47688eb0f7659e441f857729a53ff646b929711b9453ea6f85770af658eab6bc15d0066089cb6b944a9c8f237c47688eb0f7659e4a7188d90b0a534cb7c56798c7259e2b86d12512c6449aac5cd07277d5a2647788e32d12236cac5970d2bb65a2c47354ef982223944738c252146595ab45c8e503ce07a49d0830f08a65a2c71f949f2d255c3647788e32d12236cb8695db2b16239c472845303ce07a47bb94ef062a0eccb4954ef83ce38fc7659372ae1b237c84f96892772304457893bd238a4724b0f8b3f169a47445c1958723aa23bc47181df16aa2d8c5bc8b8f2b124eec46f95032c3a2d24a2f8b8b212e306461991d72ae6586c8ee8c9d129234ec4728c751a1e239c6129309214658846378c8123ca484ca5c8ec32afe523cb29920520ca480c90096e1235d5c7647280330e12421447382db2dee5114951cf3b2d25562e6088b8311be427c57893bd238a587c59f8b4d11de238cb4481df16aa2d8c5bc8b8f2b124eec4a481e703d24de469d91c923a2561c8ea88e519de23b463a88db1a1e23ac66e889d2016562c95193a12c8e235c5328c5f28ae4cf479386db2a064144b0e8b4928be2e2c84b8c192ae630ccb0d91d723ba31b464091e52e3a15c446b571d94fa575c8d7920124065414b108c69242631f48f491ed277e341c67b94331e12594c64893012c564f3c58291b0a54723b4475900b11be337459f8cef18ea4a8aac5cb8311be2cfc47788e303be2d544a481e703d234ec47293b92a0658745a4945f1716425cac593a111be2cfc5c18d3b16aa4ee4a81961d1692517c5c590972b16304457893bd238a4724b0f8b4d23a2561c8ea909f16c62de45c795892776306461991d72ae6586c8ee88df11b229ec4758cdd1a7623bc5c188e311ca2cfc47383832cda5c72a82cc112a0a2392951cc9d18222e0c84f8af1277a4714b0f8b4d11de238c0ef8b5516c62de45c795892776252469d91c923a2561c8ea88e51a1e239c61290a318624764623961b23ba4a8cb109309212e2e2ca2f8b491e525872ac5cc1115e24ef48e291c92c3e2d348e8958723aa427c5b18b79171e56249dd8c191866475cab9961b23ba23b4475900b19ba23946778d0f193a4a8cb1096e12b155b2667b8f0928655a2646d88ef11c65a2427d96c911b6576cb4488e311de13ecb87857111ad5b2646c80a92506091c46e568991b623bcb4488d92d925a2446c88db11de5c3494b88dcae1b236c46f970d29de5a2472394e311b21544a6f88ed0af615dc7f28849229e343c59f909f2bb629947fe56c991ae4a5c46e571191ca00cc22988ef26e65b9479d837326e223e425f8f7cad2b04a49544ffd99be1e6ca6f8a7d11b2236c4728453193a34ec4778b8311c6239cb5f84cd2dea090c77d82db05ca0b8c84793cd03023ff48a356bf98222bc49de91c52392587c5a691d12b0e475478e95032c3a2d2484a8b8f2b124eec47288e7214647646128c31188e586c8ee8cef11da31d446d8b5528be2e2c84b93092c4231bcb548c8119fe34048f29213105e20b4a4d94b920a25afa8a7c8ef11be22743f3946529ba400446e4e47ad1229f446c94ef193a5c3446d8d3b11de2e0c47188df213e33bc59f8d0f0e12391c47394db229e239c382870911be154446c88ef11c6236c44e85772c76534c05280a11d423cecb4a514f99be15dca698ea111ba246494b824714ca5c4cb598efaae27304457893bd238a4724b0f8b4d23a2561c8ea8f1d2a0658745a49095171e56249dd88e511ce428c8ec8c251862311cb0d91dd11b6114c63a8b5528be2e2c84b93092c4231bcb548c8119fe34048f29213084a109ca4d94b92b2e5afea1995d726fe46bc67192012d7d5a2646d88e529de114cb8695db11de238c2b888d70066089c93095f52d12576c47187092d064214473971305ae0c548a75689a31a4854b7288e6ad0713a471095db11ca1c2484288e705ae0b6417b82f52dee237479d9682a9df53bc64e8d3b1706237c84f8b3f1e5215c4b0e8ecd16925a22a77ca7d29dd5c5eb1091dd2d8553be5c18b3f1e3a540cb0e8b4911be327469d909f2d115c3646d95db11de238cb8688d929de13ec0548f8d048e2372a77d70d14fa3c7446c925311b6576c47788e329de563c46b9717193a237c59f95032c3a2d2469d8b83213e5a22a77cc9d18222e0c57893bd238a587c59f8b4d2e1a29f478e95032c3a2d2484a8b8f2b124eec46c88db2bb634ec8e491d12b0e475447188df213e23946778d0f16aa517c5c59097183255cc619961b23ae4774a7788db11de5c345c188df167e29f478e95032c3a2d24a2f8b8b212e304457893bd238a587c5a69095171e56249dd8c192ae6586c8e491d12b0e475461991d723ba5c44b8b88e2a9df235c533915d2bae46bc90092031e4653bcb1096c32e2a0f241e28cdf2d91563e47180912b1d5c5e1da88d907663b2c47284532bb6239ca6d9373293e01ccab888dcae23327469d8d0f2d864c24b10570d91b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc5a691d12b0e47545b18d0f2df21c244738c25210a5bf489990a305b6391c8ed8b7918be2e3c7e09589277630c4623961b2d525884984909717162dd45af8b492c3a540c9dc8ecd28d601dc12196e89b7f304457893bd238a4724b0f8b3f169a47445c1958723aa23bcb4488e111c6077c2668d3b16ae33bc47688df18ea236c68795db1b7e0c3c27d95012b3e56fc46b8a6511d6337446c8a7b2772402c9ce95032bae5874a8991af275e2e445c59589212e4eec60c95731866586c8eb91dd25a74c24b108c6f1902479490991e923da4efc6838cf728663c24b2994ef240648045b58b6d25a6080ca0392111921414e829948e9b7f236caed968911c2238c4728dbf08a64dcc0198227287a57d447388e3044e239401984532bb623bc0ef84cd2dee5b9479d879d2b3e5a0cb7a537391b636fcaed88ef2d12238447181df099a237c46b879b29be15c446c8077048637448818f6511ce15444728453099a536c9b98efb1b460b6c17282e3211e568c0c0949f27815a5e67b937f23e6338c66f900b2d2d391e5b58b6d040e080c79c4dbf91b6576c5c18d3b2d12238447688eb0f7636fcac793b918225a2457893bd238a587c59f8b4d2a0658749d78b8f2b124eec5ab8b4916be47248e8958723aa391a6dfcc1115e24ef48e291c92c3e2cfc5a691d11706561c8ea8d3b16ae299479395032c3a4ebc5a48b8f16be56249dd8e469b47236403b94db29263bec6d18dbf05ca3a6419983472299391e64e88e51a1e239c61290a318624764623961b23ba5b0cb109309212e2e2cb709568ad1323b446f966f11ce5a2447288db11ae391c1b694e300665b94a9688ed08a623ac3dd87911091391e4738e4711da538cb5a95d31c8e237ca2b96b50b1629f446c94e311da5c5c47288db2d12235c01984532dca1e74b8987bb2d8e5be4b3c8ffcae27337c64e8b8114ce34ec84f8cef167e343c38490852dfa0b6cb8980772846093446e55d3a8e620fa7fec54d29a55ad66088af1277a47148e4961f167e2d348e896891d9a540cb0e8b49212a474c8ea945717022e3cac493bb11ca428c8ec88d711b600ccb8b84532dca317c7e08c251862311cb0d8c6d18ea32048f2837306ea391c64e8a671a76237c84f8cef1a1e576c30688dd160a5b8498184711e5e2dd45c590972612588490994b91d865ad464e909f19de23b468787bb20163ff48f688d914fa46f48ae8fa923523c949008f3724063ed4a7791bf2ca6574ab5accdf2d523f5cb3dc1bd2cf55afea738cf6ae2f239c47688eb0f76391c6088af1277a4714b0f8b3f169a5a2476695032c3a2d2484a945717022e3cac493bb239247448e991d511ca237ca7190a323b25c5cb7c96790e0a5092b8bc8ed11d61eec7238c9d18222bc49de91c52c3e2cfc5a696891d9a540cb0e8b49212a515c5c08b8f2b124eec47288db11ae00cc5338d3b11be427c687860d11ba2c14b708ffd26063cbc46c8a7d16ea45745c591a9212e480460c92032ae65414b0d9716a8af2394b4488d711be391c31b88ed29c6164434e9473107e534c2f794ab28ae23aab36c383053e59b27fed4e30b0a534c424952d2e01515e38388db11da534c7f2953727b65c540ae88dcad5b049474a56898afa391e47688df2cde238c4778e4709f6236c47396892d5a02a4b459283048e2372b56c8e31c8e239c47788e5053e13ec1c1966d11ae15c446c568b91ca0a7cb458167279d5a2646f88ef11c6239472388e7053e13ec1c1966d11ae1544b4488ed11b6538c47587bb113a59e4b5680a9108e515c3f1946529ba400446e56ad91ca239c47788e3053e13ec1c1966d11ae538c46c856b29a65be2774cfed18d2484c67f8d0118fa52e4213882f2866501cae7937ea18715dc2bd8fe4a79f07a40f38e3f293e4a8aaecd4dd28c9391e46d88e51c8e114cb4488ef11be2cfc63a88e72bb2235c5338ecd0066540cb72961d242a2d249e795d911ae236c47790c3252e23729e7d3cf252e23729e7cc5f11ca239c8518c25193a34ec5c1909f182223b457893bd238a587c5a691c91a1e236453d8585279e2a4c54885b90b663f2c8c68c9d213e33bc4768d0f0e0e534c7f286392a6e59e42e98cdf20123ba2861c8ef11b62394723845311ce576446b80332dca4854471822714ce3274b448d3b1706237c84f8cef11da2cfc68788d914f616148c694d30e123a843e986392a6e5a7c84296fd2cf24f6c16b8cdf21864f0c88697131e765ab426695a312c65a4ca3455d991b623bcaec8ffd14ca4a5c46e4ffd91da5a24a7194ad1a1e31d459f88df213e32747238ffd11b623bc47395d90ae229f478e95032c3a2d249e78a91071e23942298d3b1706238c38496bf0e0a237c2a8889d229d5afe66f96bf03be090cb5992831b1e362c6c98165024a035ca8396b5026a565aaecc57111b15b1e3dd96c7108d4f3e6088af1277a47148e4961f169a47445c1958723aa309447288e72146476c84a8b8f2b124eec6188c472c36477469d88db2bae3cbc5ba8b8b212e4c24b108c6f1902479490994b91d8655fca47965329de480c9008c5f18d231f464893012c564f3c58291a89ffb239c46d88e51c8e114cb4488ef11c623b4a718e21129213a4a6d8ffd0ae252b438495d90066089c9b4908501225b9470882db018a3af4a66820f047201ccafa949f2e21) (ReplayFast.packedGroup 6 0xd7ca17857111b14ee6adf857111b144ce47288e309f659b446b81df2b7e15c446c4fb191ca236c7d880331b8a23b4475900b19ba2e0c47187cf2d122d5c4708cef11be538c473913311ce236c4718fb1044e23940198dc511da1f3cb4488e129c64ee4384883f1092576ca9696ff2de94ee647388db11c63ec411388e500665a2447088ed11d6371480e87cf29c64ee4862958f092e126caed9454a773238cb4488e103be29ec9dc95032c3a38945338e4718222bc49de91c52392587c59f8b4d23a22e0cac391d5184a239447390a323b65a249d78b8f2b124eec6188c472c3647745ab8b4916be238c47081df11b63ec4113803311da23ac6e2901d193a237c63a94e3092e126cb4992a32a32576caf194e311da54b47cf88eb201633746778c5f18da32048f2963111ca1e7424d88e7092e5a4c47184e91c42077c11388eb29c654649cd95db20261534a698ea111ba405c1208f64abc743ec16b82db05b236ecad18f392bc65112723cc1115e24ef48e291c92c3e2cfc5a691d11706561c8ea8c2511ca239c85191db2d12540cb0e93af171e56249dd8c31188e586c8ee8b5716922d7c46d88e31f62089c0198dc5193a33744708c751a1e317c6368c8123ca526c72388e511c6538ca8c95db2896090446e4e47a11e391c5ba8b8b212e4c24b10921329724404980948b2a45440647388e311b63ce49e5815d11b944ce69c96ed1eda44cca6995db1092563ca9688d92dca1e748c65455aa324a8aa91d5d72a454a8e47288db211e5bf416b8dbb2b463ce495193caa737239462f837311ce238c11388ed11d6402c66e8b83112233bca718d0f2a5a3834a8c939b28aa576c5ba8b8b212e4c24b108c69242631f4a5c943319ee341c80f8fd11f523c9479b8fb521623c1c6818cf519c6523c6488c89280e0d2ca1b823503f6073c7bf80b3220138962b888d89f635a2446b88e111da23ac6e2901d11c61f3c46f88db11ce3ec4aa688e1048601dc3cd855111224874b768f6d26f2534c6e89103231a537c6d14fb191ae15c446c554d91c6238412188d70f36237c2a888ed203a538c0ef942f09364f64941542f91c223b403b93cd285e55341218dd11dd63aec88190131f625b7ca044dc5ad12238447288db29c623bc2668dc5061e3894019836d1b7e114caf094612dca384415582a525a638841ab847508f23fac78080752742527c46e966982b659ca925d24b207d5b1e0ce905a9b7f23946e28e2506da236c01988ef061e36fcb4488e1099a538c473829f2dca43eca9682d72a5623642c188ed11d61eec4249477108d38966df857d11ad5b0e12690caa5a723bc18795d5245e07946e555d391de077c27d959e9b8b37144768dbf29c6574c47288ed2d1223844778dbf25a6236c01988e729c6237c59f8b571a763274afa8dc52d86114cb72879d06e60dd45c08c750e12423cb7e8e1105ea0b6c7238e2518222bc49de91c52392587c5a691d12b0e475461288e511ce428c8ed8c5f1f822d8c5bc8b8f2b124eec6188c472c3631b464091e519de23b4687900b2d8e154476695032dc258745a58f2f235e55a490091ff2406425ca7793092c42484cb2996989c4b537c2c58fc311b23bec07880771e8a38949b89669025210848935699a972523c76194e723da5a62b61cc1115e24ef48e291c92c3e2d348e88b812b0e475461288e511ce428c8ed88db00662d8c4768d0f11d61eecb7c88470e1254b48478e4716f2317c5c78fc12b124eec6188c472c365b0cb109309212e2e2c5ba8b5f16923ca4b0e4dc5982223b4b4488ef1b7e57d45c08af1277a4714b0f8b3f169a3ca4b0e93af171e56249dd88dd23924744ac391d511ca236c47092d30066327469d8b571a1e239c61290a3123230c48ed8c472c3647746e28dbf0c1a1c14a124dc58afa3b34b7095131716425c98496212d86114cb8096e511b24c8ca02c077049a508aafac8e711c24b4ca71869d2bea1a7447288db25a600cca7187bb2df2211c384952d211e5bf416b82db26c250140ae88dcabeb23acafa9473107d5016a9688db044e23840ef8033099a50149e58f391b7601bc79d83331b8a370c88256e9aa5a5bfa969c57d11ad36fe47788e511c636fc27d92d32cda239a969cc1117065a2457893bd238a587c59f8b4d11b623846df88ef11c6077c27d95bf2772540cb0e93af171e56249dd88ed2baa23ac8058cdd14f623648e491d12b0e475469d8b5719de237c63a8d0f11ae29949ce95d72a2646bc5c59097183255cc619961b23ae47749694dbf9b7e5ba4477968911c2239cb59c8db11c6089c472803308a61334b72879d2bea5bd48c6932302ca059c46c8f3b2d660b749e655f591b6089c472803308a6133438490852dfa0b5c16d95a326c2527c95195f52e3936fe476968911c2238c6df88d729c652b438488e729b623bca3492110ae2235a908d6b31d4215dca69546991ae15c446c52a382ca059c9519468add336fc5c1968911c2238c69d8b5719de23b44758cdd0f76402c89988eb11da402c66e8b832d1234ec6778c1115e24ef48e2961f167e2d345328f272a0658749d78b8f2b124eec5ab8b4916be32748e491d12b0e47544728d0f11ce30948518c3123b6311cb0d91dd2d525884984909717165b84ab4513391ca236c01994e3108e54b464e8c1115e24ef48e291c92c3e)) (q (ReplayFast.packedGroup 6 0x3fd4473562591b6430c47182272d62027446f962526f245cc46d88e309f623bc9c488dca2e7462c46e562591b6430c47182272d620274b4488ed11be5c6c46e815d26da462c96e81ab2a02236483788e1248658944738ff58dfe4a44b368797246a4f3cb1ac8eb113a58d2861d0c30afa235a973c60d1d8e569c97351f99fca42ca7cec89128155c6e27d90cf112223ba938c8530dba17643fa562591de2244b12531191b605741059310a1875a2437f88d711da538c86188d711da49c4722971aa4e3538cb4486ff11da5a3c47588db11c623740ae88df11ae15443d296b1109254b442b884d29be1e2472285770ae223641c2824724e23e7494193311d8223bc0ef81e911c247e47de95f5114e22d47fa91570e1a45cc95b8eaf2a5145ce46f855122e6527c99a82b511cd430e861883eabeb238c95c8e411f7a238446f88d70aa21e9447695f521ba3afc782867d0cce39c4b0b9613252957d647088e311be235c2a887a51f7a4ae47208ebf1e0a19fc95b95291fea1c6c75751f99232239a757c77d1d5d3c1646d88e302ba46249ed8e591e0a184c8fc8616a4e3236447184fb06be23bc448966f2b9a238426a952b00ee239c1729270a70723bc187959e9e633aa4ab05529a52a54a495b56b1ad1223b457893bd238a4724b0f8b3f169a474446f88db29c6343c64e87970dfe5ac42be968f231a235c5338ecd29be51cc46c8a7d2a0642cc8ae961d11ce309434e88dd160a5b845a4891917024c0c79790952b0e46a45c78b772b122e2c790909729ca30c48eb93872c364774b7388e11e6259bc69d56e7adce2362798c8eb11c22d5484f8f3118be4e0ab59d09f16ad56fe42987bb108d413667f8d011f96109c212904ca3f749846e2889d11d53aae7558e5ca3eb47d48fd4dc5a4c2444c9ed900cad53238ca258f65013238fab58d6892d62239ca6f87970dfe463446c80770f263ecc47182432196246446e56b1ad121e5c37f918d11da236446f88db11c259bc47796b1252e2372b58c8d717062bc49de91c52c3e2cfc5a696890f2e1bfc8c68a7d1e3a540cb0e8b49212a2e3cac488df28be2e2c84b94e511da2384b378d3b11de427c5aa91c923a2561c79094e32d1e337c47587931f662364a6f88e3193a33bc46d8d0f11ce309461891d7270e586c8ee88dd2dc211c448c95712d623ef48d7806d0452088c900920327025884b548cff1a023f5c212842701fa3a62b44c8ed11be236cb4488e11b8a1f3cadf8645298648f4b5995f527ae239ab39d49f2ce54f5e472836d061e00cca718383053e5b949eb90fb2a5a114c22b951905ae0bd416d95db0c1a183ca958dbb11ba236479c922508e2160c85c813726de08ecb5c93db1c324462afac8e511b65acc0198dc511da1f3cb4488e129c6239cafa870905c60b84424952d2e02501446e55f591ce23b4b4488df1b8a56fc3e794c32bea239446d96b300661914470901d2dfa23944768dc52b7e1f3c46d94e32a5a5464424859128ed5bf684796fd05ea0b6c77d88e511b600ccaed96669df74364a6f858b20de3beaa02d40511b140766088af1277a4714b0f8b3f169a23b4b4488df1b8a56fc3e794c32bea2e0461288e511ce428c80e8c9d11b65acc0198b5711c231d43528ecd2a0658749d78b8f2b124eec6188c472c36383484782db29be162c46c8efb049a2372b35d66b11b138366088af1277a47148e4961f169a4744ac391d5184a239447390a323b64774a81961d16922d7c67788ed11b6343c2298e0d08ae23ac66e900b11ba5b8423891af2ad22e2c84b93092c4231bc64091e52426526ca5c91ed286633dc683901f1fa23ea497c8fb521623c1c6818cf519c6523cb2994ef240648047cacf951fee50da80ec8df1b8a56fc47687cf2986126c47288db2d6600ccb4488e10c8a48f4a7188e7203a239c46f8dc52b7e23b43e794c309365accb4488e10c8a48f447288db29c616442c588d9279a0b5c842952d2a3251dc7cf501d8e124074b748848ad6756fc2be88d6ac5f2dac5b682032c5d56feb4488e11b8a237c44888ed0f9e56fc86984d5219e4de446d96b311ca3ec422988e7053e518446b855111c61e6c6e888db11ce5acc4728fb108a60a7ca30857111ad374646c807701523742adfd68911c2236cb598fb111ce238c27d81df2b7e23644728453053e51842b888d6ad6737147d888ed0f9e237c448968911c2236ca7188e72d66235c6d1879b1eda239c6e2968911c223b43e78fb12d66368c46d88e303be5354b4488e111ce371447687cf1f625acc2b888d6a9ab236412193d925053db686796ed1eda534c41f918d29be576ca6a88d8ad67236c472845311be538c01996b32dca5bb47b6879d29a620fc8c695db2b1e23626d1cdc511c623b43e788df11225a2447088d70aa21e6c6d18dc511ae536c3cd88df0aa2236c4728fb108a62244b4488e1099a125c24d8487203a5a7c81c96891b8a235c46d954d0ae2236281cd147225204a49e3903904e6453474c4da3a19e434c9bc84d529be15c446c80771ba3090c6e88da3220545361a6914ca03b1c2416e918d279a23627d8d68911da23ac6e28fb10f9e237c44888db11ce40744738fb12d12238489988daa03b433cb768f6d26f2239414f88e111da407447187cf29c6534c424952d28c2235c2a893b911ca0a7ca3088d70f36) (ReplayFast.packedGroup 6 0x236412390011f1a4cc4114937903ce07a49d0967f2c22583c7a98e0f1c2653dc23888e6acbb236c475914f913a235c2a888e111c613ec47685772c0e2364123933128ca1764a6994a9229d581e2b888d6a403538446b550591da5894a8288db2402238c11388dd2c0e09040ae94df1ec9541647788ad0f9e434c44888dea403235c47388dd123215c4b0394df2dcd38862bb857b1d2d581e476962511c2581c3e794a111bd581e46d88ef11ba581c94b962511b2239401988e3044e237c470855d11da22dc46d88e302ba1614a6f94d71eca4dec0ce85ef24c24d34a6994a911d5581e6088b8315e24ef48e291c92c3e3ca4b0e8b4f23a2561c8ea88e116aa2d8c97a8b8f2b124eec5328f272dc2581c5c59097183230cc8eb95732c364774b12909d1c42237c59f909f235e480490195052c4231bc8f08d3b193a427468794ef18d6320c64a94b91d8655fca478c9118be4822710cc1117062bc49de91c52392587c794961d169e4744ac391d511c22d545b192f5171e56249dd8a651e4e5b84b038b8b212e306461991d72ae6586c8ee88dd11c6589458288ef11b6427471084e92612588463791e111be238c46b857111b2239447390a3184a29f45328d3b11de2d544708c9d18224c0c5c18cef11da4274687909f29be4004a6e8223167e46bc900920329de31ac6418c9529723b0cb2e88eb19be50cc67b937f23e6338c8de948f1f52324479291b51e6e2a4c5488fb5020246fc7eb945cacbb15dc2a8889d28ca1764a69857b2cb959165b58b6d206e5912782d4b919de23b44758cdd20164a7a86ed5a72caa3a5a7cec7a510ae3e72a5fcf4f297d4cd69028c3918763b24a94c72720993abe7f08f2ea71315ec7f2517398be414a9f7cb3f23553e7635990e6a5531e5c37f8792ad5b407c8585533aa5a114ca99936d8f7623aa91ec29d2d25458637386db22c158268dd960921254e0646d83cb07aa38c6884890d2215456e794961caa07540cb0e56d3988a588280dc8d70066406cb6951d9a0de4362b69d137044e4362973cf45216d59b627d966ca5b750cc96d522f9eea4562b44d2992d113fd692983a929855b6e46d822702ca57eaad1c59129a55aceb598b749c2f385c47c4e579cae1d82a95c8dd160a4c0c8d84daf9b5e0cea861c8db044e05747fd92feabdb57b47a28277231d5aee98496baad1b09fcb464f97a6623e5ab44d3712245569654980ff15215896b1288e6a1633f447838fa921623c947da8f36ac4b589423588dcad630e3cb794f4191ca00cc1ba84572dc94a6e36b87812b35448e4759129126a448aaecd3db2bb15646ac8929aaabf0294aaf562591be23b4b128f412d625694b4490c311ce0c3c26688d92a56024c17296e711b93d0647787cf29855a26ad288ed2d1258947a090c32d62237c46d88e7061e1bfca7188dd099a5a3c47589192b465b6c7fa92530f9e48ba7fad4e31fea42ca92dd26f201d48beb49922eab4b5894a7188ed2d121bfca3895a50fa25092b39c451096a59caad2caf1277a47148e4961f167e2d348e88b5516c6237c470909f16f2474cad28a7d1e3a540cb0e8b4928be2e44ac48f2111ba5b848d791ff212e539447394e32d123d0486196b10dfe5894424952d2166183c46d95db11b2024c1c288ed11be59bc69d8637213e5a3c66f88eb19de31d4687847108ba246492d88d901260e141878963246a3a7c03992e7216e3bacb6984bf2ce64f2292dd25b053e0b4c15a8c0f1872309460c91d92ae630b4b0d8c4323ba58846378c8123ca484c8f485911d8e456c1138e312459456e5c092012406419490296531e1250cc67b91f306a24efc68393fd096a456a916c247044159ce1b7915b8462456a91ac3b5246956962c59624a46b527c9709234ab470e0c26682dd056a0abcad195a502b659cab4ac8eb01e203ccb4a8f449e8358947a0947311d93d06b58962521865a2447688df11b6538ca6190b30c1a23747a086370c862384ad384cd2d1e239c475891924593d06b5888df2c4a23b4b4488dd2186236c7a09381247a2374a7190b30c1a4db4b4788eb1fea239a9c0c8d9070a0934b35891911cd3d067a0968929c6589446f96b1218623b4a6190b30dfe2124a96968f11ba139c71088db06c24e0483788e711b24d14049838511d624642c893ed2d023b1c07880f3293e3a8cb5692a8a7032bc49de91c52392587c59f8b4d23a25ac446f9625298613ec5c0958711da5a24794961d169242545c795891e42517c5c5909729ca238484f8b551e8229f478e96e1235e48049018c1b1866475cab9961b23ba4e04b108c6f18ea32048f294e3218642cc7ce8d3b0dfe5a3c66f921323d223744738919184a23648ae8093070a23ac46d9303160a33bc687859125ce15f453390632ca63c24a198cf723e646f47d48f251e6e3ed48df901f1a0e33fc6808427084a20044028f4527de4dea7fad4c31232160c916c3832bb63b1c9738ea31dd6568cb3996db245959ce15a967325c14db62c195a6a7fb236446f88db19fe3404821882f0846109421393c92dc642dca6e890d00da4ff4912867d27be46227a0c58b2c4b430cb5888ed11b6238c04e82272c4a1f3c47784fb1e824de48c588dc9e83237c47696250f9e238c92996b111de13ec1878f412d12430c46d8227013a23749b6918b25ba06ac46c906f2486))) (q (q (ReplayFast.packedGroup 6 0x3ee62ab8fb89f533ea479b50b380da3f72958cc692561457e71f922ca69f3d6ca054f8191be19ec31c85d322e1512645693b50fb21f5ca1252fd91b658b4a1d92fca7fb56248e94e559caa4f4c7ed54d199223c22916c09124595a56b298f08a697024c9a54feda9ca30c2798cf312a7d525680a9494a5131de4944562192ee3ee2922d247248a3a5a984c5d920195b4647084cd03c65b4284bc63723ff4a548c4508d9e5e5aca822d045249253747ba908c9c2f382470b4fa591b202347d254238b261644a1292471e371b549fd526b91ca0aa49354f2d9e5a3c6a86bd3df21ad51ae793946b25ba2992782d49b24263c12b4fd45f2d453cce5498e5d152144362a7855b22a9555e3718e9aa45b089c0ae922caccf3c748db4f95988e587a9cac8e302ba4e52840ce3f21014976549925d15215b26b648d06ad7b237c59f909f2d793c862188f20aa67303cb69547788623c827d2c0731fb952a68268d06ad374c8cb4d5689ad1223aa8eecc831929530601d9018a68b4d14a6056d39e465b4c6129064a163340c85851538f2e566c4ba91529e9323841268f48ab97320cae54f2191ce589423588dca7ff22c49a355919832311c616961f2dde3204ac84d8f9b1e362c9ff552781360ad4a9355079b26363ca83519583ce363c8ca54418df638cca2051d3a3a63c82ac3d5871e4147568e991d49e4b561c8ea4fa99f523c92796cfa91e59586eb0d91dca647586c637561fac3631b2767cecf2c3d47168e2961eab132e44ac4561d96465872766c4d111da22e426a88e0ab874b7cae1565189f659427d3d2531f4d4a6e94d88e8ac5358a44745681ad022362a80c58b11c547262bd88d6ac73537cb1c55b3ab6623829fac8e71f661eac9fa8fe2a90738b4a41532f9b1a4cbaa74c7ab29d1429671690a4aa0b0e9c0b084432675393e2b788e2acd30ed4b34567389ce59cab3cc7c12cf147f604791fcac33586447451a3a34623aa977c73925dd3f4e32687c10bde3f4a77fd3db1dfd594eb2988e89c8b39147275591992a31a4a5c8c7d28663244ac8555f82ce557ab12d62529c623b4a8291c92a01480e01680ef037e00ec88753efa7de480a794c41f08423d1286ecfe521b9472637f94730b261644a3890dcae1b5c34475567591b24f24b3a88f89d572a4c5488eab25814a7694e8d00aa5341949028c6a9d9330e461d8ec92a52341ab72cf451ddd5406476950128e654127a0c15f02b63a528d5d1ab2405540647288db29c6239ca8080331e820db4b72952d0f2221227a0c8db11ce54047a088e50066428c46e84711232309457893bd238a4724b0f8f292c3a2d3c8e88b0526063044a828cef11da5894a718d0f193a3fc42be858b14ce3b3446c8a7d2dc245745a59095234a474c8ea91db264616442c9909d29c652a43828fa51a76237c805858b11b216447f888db1e82239401990a308ba11c448c8c1115e24ef48e291c91a1e1c24a3b94d32a6659e484288e116ae0bd416c8c5f1f2a3f0cb3395571e8a057449f8b81221a04a459f8cdd1e654c8e4758cdf08a6237c59f96e52cb246a469d8b7718be2e447e09589277630c4623961b18da4c8c472803311ce23ac22996e518be0dcc66f88d91e8211c448c8d0f0e124d14842969f05ea0b64a118c6d11b233bc84f91ff212e4c24b108fed2cfa3f5c11f93d0a84723841268fc328465a5403894d0a64720fc99195db0d2e1a745c08b8b212e4c24b108fed2dce4ff447054a9907e52a47635501aa0a15f446b567dacfa33fab0bc8291a014cc682d8db921fd4f969ed946eabfb2dd4afe52b199064ac2b59d6b32a2545867a7923b22c23a6a7d2cfa527c95416476962511b6238c46e815d2a0a4cc41139617048254044718241044e0574a6f8f64aa0323bc45687cf2a02238caa394df11b251247c05617ac4a2384b0b934111bd585e476962511c222dc46d88e32662089ca8288dd02ba4a5c46c855d2c2e13ec04e970f29ae4de484885ef269e236447687d126994e2647588530dba40329a7c6ff2caa4d3ab0bc7970dfe4632998c8dd2662235ca70857111ce2464b735331ac4a4cc4476961727114cc6470934111bd585e46b85770af63f929c4d3892a0a2374b1294e311be585ca7188e30152236c0ae84fb048e3e3446b88df26624de4476915f0f12238445b86ff0aee15ec4738919071242cc8a788491f3a2134afa561791ae154447184fb11da238445b87a511b215742b594e10ada43742f7863926ea4dec75f906f2c2e3e5a8afc8e1116e15742b585a90ada4dec2f790dca8b323842f7863922e94e2647688d72712589446b95050dfe538ca2c88ed11c21bfcb2a88b711ae15dc2bd876d22bd4e262bb9388aa0b23b4a8288ef0f9e589445688df1122434aa80d50127624de48195505aa0a239446d88e311ba0574476962509f64804113923f013a00cc94b970f1eca238446c81e703d2237c83781ab116e15749d0937b288a17bc751934ca403235c46d88e511da480446f85510f7623ac22987cf24a6541447184fb11ba0574b07857111ad583e46c8247015240047c693311f1e08a49bc81e703d2583c9d08e0f2c223d4c70994f708e2239a900d50511c613ec46d88dd02ba48047e694e111ad480646f88db11ca589446e95052402597422988e309f605747c788e12942235c2a89607229e) (ReplayFast.packedGroup 6 0x433aabfc97d21b151de5ba9588a3f33b1c8fc4f21a30a3a629b6d52d08a64db44244e4f9e3a3c9c53e8e4f14cd58f634092409d9315e446b5625ac4a1e2c473962529c63b24b1e873111ba11ac47694712849490692088e0ac4b2374b12846b11cd3b2646e8ec908d6239aadbc8d714ce56da782ccdd18ea32048f28f04ad330df4a864ec991ba3b2447088ed2d32238c46f8f2109f213eca3b8d0f0e661ca439a8d3b18ea55fcb8c88e12d3223b446f88e31d923c8427c84fb28ee1cd4abf958aae3323946078b8311b64c0c57897191e565bec4708b55277a47145a78b6325ea5c0c46f8b3f1692517cb5194e5183255cc8e391d123a630cc8eb961b2dc25af4b69969aaaff59e4a6996f89e4323b479088eb11be2384b4c96792c4a237439a94d311ce1194b7c4f219e42343c76496250e6e2e0c46d88dd26062bc4b8c8f2b2df623845aa93bd238a2d3c5b192f52e06237c59f8b4928be5a8ca7291c723a2474cb4c88e302ba1ccc3948d3b18ea239c22e8471184a30c48eb93872c3655fcb6b88d711ba5a6476496251e42239c6128b8311be236c9818af12e323cacb7d8b3f1692517cb5188e116aa4ef48e28b4f16c64bd4b8194e518624e1c2b895beaaff2394608845318325c2c9918c8123ca484cabf88db2e325b82abfd6bd29de594c7848ec32afe523c64e878d2d16401c86390c92c2a12d4a5355bf91da56fc66f86ff14ca235c39487331a761cd468788db26062bc4b8c8f2b2df6238c5c188d914fa091cb078c0f20ca3274709883f27423f92832c8df167e2d24a2f96a3183223845aa8af1277a47145a78b6325ea5c0ca7291c723a2474c61891d72c3631d484f8cef11b64194b5e95d715262a44a4580ff0b7e59f479896aeac1f238caaf960f29be4a0ab6bd6250e5231d43998d3b1e42343c5c188db11ba4c0c5788ec92e323cacb7d88e116aa4ef48e28b4f16c64bd4b8188df167e2d24a2f96a329ca471c8e891d311da5a64471815d11ce309448c96d718624d844728c0f23ae4e1c64e95bf1832586c66f90652dc25af2a35cd9728d53c8646e846511cd51ae6ca8d9925fd4efe623961a9d9323bc3999624a40b571484f88dea0cb33bc47696d320ca4c8c64091e52426526ca5c957f2866523c67b965323e6481476493beac4b58f4b12519f91de0ea42648f7ca34f237c8d3919ead335a6447287970dfe303ca3584311a1e2e0c47188db11ba4c0c5aa88e115e24ef48e291c711be2cfc84f8f21169a473c39487350e662d8c7928c7511de34ec5bc8b0509f65c64b818b0d2dc24eecb7d95132d7a5a8c60d957318665b4c8eb961b1cb25a6e9918c812426479464e94b91d8623ac66f943326fe338ca47965311ce11ac4768cef2d3630948329334ad3351ac4718f210e6623bc27d8b8311c2237c84f8b5515e24ef48e28b3f169a2d8c5bc970311b62374981946b1e422c1458696fb1692517cb5194e50e6623bcb8c96e12d7a306cab991c7239e474c61991d72c3610c4ac5969908d6239ab4ccc9d0e6634ec3948c751a1e23b4677900b0f76239cb85905f264653bc640965323ca484cb4c558b91ba562c23588e6ab17337c4758c9d1706238446f909f16aa2bc49de91c5167e2d345b18b792e06236c46e9303160a2c34b7d8b4928be5a8ca728f210e6623bcb8c96e12d7a306cab991c7239e474c61991d72c3634ec3948c750862343cb858b8311be2cfc46d930315e24ef45828b0d2df62d24a2f96a311c2427c5aa91c5169a2d8c5bc970329ca3094618938719de23b4991969b190233fc68091e5242620bc213949b2972501ca19937f19c6523c6488c7d18be31a28cfd09f2b8951ae46e946b08d6239a72cc8530dba41ac8748e43204d383e0dd946ea8d72e0c46d88dd26062bc4a358f2b2df623845aa93bd238a2d3c5b192f52e06383cb7095132d465394b5e8c1b2ae6471c8e891d31866475cb0d963d1a1e23b472c8e0f0f1e467a72cce5911d6337cac5878f19394d86471970f25224d82ac5cc0f2da64c8c3948c751902479490991e919de23b43998d3b297250ccabf8cf7291e47ccac5872918ea33fc680882f084e501c6488c7d18be31a272cc8e50dfe237c4cc87bb113a49f442986dd21d2390c75c86391cb249c4411923b252a153c8b84e1391c658460549000a33f23b45c188db11ba4c0c578946b1e565bec4708b55277a47145a78b6325ea5c0c70796e12a265a8ca7296bd183655cc8e391d123a630cc8eb961b11be2cfc58287331a761ca463a963d1a1e32748cf87bb2e164c8c64091e5242652e4761957f291e594ca7786ff20d5467e64e8cef11da238484f87331a7623bc3948c7511b623745c1930316aa2bc44758cdf11ce428cb6b88d714ca3094b858c2d2646467c6408cff1a024794909882d105e526ca5c90512afe523cb2990630ae229f2b6bc91911b6114c47196db2dae07a47bb93609c1f58f446e962508d6239a96ec8e3013a4b72b6bc8db2dae238aa35c8e31e3a51ac1238a7aadd75bac46d554fa4c24f7caa753cf89f21ccc47754bba97643a29b0d361279d583e0f381e91eee4f3a9d0c227239148061579692ac8f0aa4b2350339b660cc2b04cc8b069658229d8d5611d4e54fa89ccdb122713e5eb5195f59692517ab85c8e7184a428cb8556bd96aa5af4470514fa43247aa79bc6a721b1)) (q (ReplayFast.packedGroup 6 0x37ce6f990fca17f01cc8604e6781da3d14990827521f95bf6b7e88df1cce494c7da4e67adfa23bc46f8e670e6642fa83ad0191f8f09d488f4e679cce15f446b515791ae1e9429c91569ccf3fc447696fd11de237c32286a31cce577c2c584d111b25a6c7fd838f1e8a181c8ec507b870600fc0228ef7278d415e477888d20ad41e6470814120f1415e90c90ceadfb5bf42be88d6adfb5bf42c588df0c6e575c470505991b23bbc82c8f44a6430c2c99050dd9e7e4372b7ed6fd1fe2181c82b88df0d46162c46c804720f6162c1c788d8a0f74d4c8ec80db20f63f1ab7ec57d11ad41ee023846520b1415e82b817702de3cea90dc8d91e8a3a640339492a0af3fc446f86a30b16236402390572436415c46f86a30b16399c1d8907b20425bf290dc60726a6476406d921a9f8f236402384652dc9486e0768facadfb2364023969324e1415e2c5838f11b1416682c9414aa4317bc8bb5353a5724d4a840c2472101476646c8047291a476477754f59fc641666f790e09cb341bc72c5131811e44c2733c8eb10aa23ac46f8e6711de19143519059113a17843e194f5219d399e30388eb1cce215492988eb11be22742f0900d0daa54843209424aa4323ac46f889d24a617841db88ed2a4223941e083bf12ce162c46c80470d4641ec23290571ca61544b7e88d7088a486c842943922be0bd486c906f1f8d399e47588551cce162c46c804711d6237c2f086a320ea4de431b864311c2093484388e108ca1eec4768f6f2766050480382751df5421e8789087248e4e44b3588d6a10f2384126804708ca23b48438f6f27660504803827b04ea36e46ee8f4928bd3bee6dc96b8a8bf517c74c81cd037141d647588df113a1784351846520ae394c2a690751df65a2c27c9421204d3bee7248e651d361b6c86a899f1df541d646f86a311d6415c2a688e50dba1e5c83a4efb91be22747298e4926be4222733c8eb10aa23ac46f889d0bc2403436a8e670c825092733c8eb11be22742f0900d0dba239473b903f0b16236402386a320f6119482b8e530aa2399c46b968b088a00cc27c8ff1211e436417a906f1f8d5bf67248faea81b23ac36d940ca4030c34900501d80ea401ab09c2f52c2541ce47588550f7641cab80c36d1ea64d2a88cc24f20d9386613a82f505e55ae60b09225037142e69a48e94a4ff39a4b10927eaa334c1cab68e9aa7af1a8c2f090f0a0e723ac2ee8825207d4a4e11b92929fbf3f7c839561384e6438a839d0731ca9409681288e49ce314cc8724f1b8f7e3c6aa2dc7090542516c3c9527ba4f62392a4ec8e50f4a527447251bf849e59d2ac6ceeb2a1d453e44e95209ccb237c2ed90f11cca46227d1c55120ad3ebe475923b21e6571c7d7567f9cce43ca83dc4651dfa41ec477967f0e120acc15088e50e661e5c2be918d0f264b2c46b8ff10b26164446c8fb3008e5b5caeb88e10c9e3e8c8a788ed11d609fc1d38f8b21fa3d14185958d28f959fe83d967f24a6237c7dac8ef0c8a3daaa90c8eb10c25482b3fd07b11de59fc85e873311be42fe477864511224342abac4cf04fe55d28a7c8ef111a453ab3fd07b11de23842c5967f0f9e42fab3fc8d9071e011c77a88ecac0f05cc27e843aa9ef071c74c4df99bf253dab2ec8eb10aa1f0c80654f79bda4482a63c8ef0c8a531ab8cc86b11f5425e47287a52b154d4e8ec90caa0f7181c7bc907b0b16575a83dc8df0d4641ec6f282a11ef2238431b82b708ca1c249a9858b11b2011c1c79271212e024412393ed2ae201cc86092e32dae3d1284bc8d9071e238431b86a321b2537c83796d72dc94b8e09181332a0d49c646c927128be41bc0399648a6a723943cb88df0d463bf4475889d0bc22184a909353201a4b8c9299097217a238283dc6070b16236402388df20f618dc4708ff12dcd41ee2c588d9071e011c83d84f911be1a8c232857d21b23fc446b906f27a259240399718a66b07ec9c5560f9d323ce401f82f2a0f7237c77e907b24a60ec4475889d0bc2215480655bf91c207940d081a31e8541ee46f8efd0b162364023838f20f656fc46c838f008e3bf42328f792c1e575c4708e2b266949c60b990d8a0f7237c83d8ef511d956fe46c804708ca23b48448f8b09920f34a84843b033e15f4a6f95bf11ad41ee4758855113a1784a8f4fc791b2058482a8dcf1ec63d1474c817f1f8e36d483d531791da33c47d59316a66b51ccb57545f82ee517a6e9cdd31bb64fca965d2cb11c9396675d8ee2a22f106c88b55138f2e544a80ad0150875544e37f8792a6274c4c9b0cee72df555e647684c92af15abe2c98591284a3ae4a699168abaf2364023824d2cd55c66b8c816f1f59384e35b90d8a0cb45b48ba898f11c141d683a9026ac1f3bac87054a7898e23e2864c10b221d41ce47289990e6a3ae47f790729de3207c4108ef0a18f131caf5500791c2132c0a0905aa767238426593b2ad17111483b53139e564c4cb0e56e591b2373cb7255bf91b237d4b724d8f91da13246c74df59bda37d4179554991b203b4aa4569bad3623b2b6bcded1bea43f2b4dc139080e3b4aaa1cded1bea550ab8cd71921c159ae46c838f2cd5585eb0b8cfead7b00fc17d9446aae715f446b545f82de3a52ac5c8e50a72216cad390e8ae33378c74a81771f5955fe32286a32afd423659f8b49211a237a868d0d1134a) (q (ReplayFast.packedGroup 6 0x4e3a90cc8d90712011c9ee5401827e3a52967c5eb259d451e2b788e2a327464c4764da5a0fe36947714f9f9f3e210aa2dce592abb24fc88a4fb191ce11ac0238fb12a794b6646d84452dd53b2e4718e3f1d964aba77dc5e1111e43ca8cbc27b232d3e6692987cf2ab1574e477830f2ba53bd647383831de9464e13a952ea933238495b863724814bb630392eca66f219499b5559aab245e2a05c6d327f550a6477863d115e3d727e3cf45289a3f1aaa1c8e511ce550c17a9084a0eb23b483a8e98a69f4d3c46e4f7391d63a641348f72a34b4694b51534fa69e236c27c88e311d25bf44734ed591d6099c76a53b59926523a6f2c13720fe3764818529b8fea3bac2048ff8a00f0934aa4533f91b250e474a80411d794d3e46f934f11cd4ea646e92251d3204e49f954ed8bc253b29a7c8dd269e1ccc474534fa69e13e4471864527522244474534fa69e13e4471887d267e0a84472858b200e4a6a99fc87b10fa21fc9a7933f1bca126c24784f911c64ed446c95d726920e3c4709429281652629dac58b11c54d3e232934f09f2238c322848f093a259c39f93b511da23a444893a91162464c4708ded02823e6445888e108ca011c126905b1df64b627ccc58b11b14ea644587db0fba50929dac73f11c6596447450b9a18242e2b5cc1372d715266a4c8330a537119499f8de50936123c27c88e309ca13b44b388d92bae238494d933f2bae238423284f911c6259cabc88af276a23a294dc8e90e662244a0588ed1dba363c844827f28623aeca1c944d06624f1c94d93a91c823a9494a906f1f314cfe9a788d71dfa23a4399933ea69f13dc473934f11d21e6c46b87332aba1e1ca2d534fa69e1ccc474534f89f2238c2be88d70b162364473934f269237948a394011d29451e9a784f911c6162c46c857d11ae1644a6f859311ce191424d848f093a451c447921900e64f3447492b31eea403c90786d511ca509422285d91e2642148b886911e724afc75d866927ed451e27c88e30b1623642be88d729be239c24d8487091e12744b388eb2246110c8a38dd72822259c243912311d6110c8a38dd727b64d3c27c88e30b1623642be88d70b22537c2c988e70c8a126c24e84e509da44fc27c88e30afa235c2c588d926923794a14513fa27e4acc4748f751e96224473a917127c623b4acc94af289a3a9401e93e129264a547ee88e11c0208f4b445411ad620e3c039932b04e650429fbd3f704062382a08d41125e54d3e27c88e309ee162c46c857d11ae537c473849b090e12744b38709085a0a843c996dd11ca4d3ca2484f911c6239c15b858b11b23794a145449a89216442c986451d42509479a90a50ed64862a24d0c1227e4acc4748f751122512490788ed2b324bc4a014f359e6a23aa90cc88f2432222a9a7c8e7056e13e4471858b11b23794a1488e709f2238c38496dd0b1623642be88d70b22537c2c9849b091e1274198827f05be23a447692f311224d3c85588dca85301cca1452f3a5e62362859c8d901da42ca9e6c073227d566647584431ee550a6a008e94a2cf04dc82d4de59bca23a26f1c8e10d764dea6e8cebb22e9379646f8de51ba23bf439984f911c6099c475888d1bc63a8c247896722ce23743228593284a164490c85d9111650a4acc516791d622347519166a8533aec4019428a0373d1480d55139e1e3bfa8b3c8e311d61f0c8b385d9284937966e88de51bc63bf43998ea30936123c27c88e312ce2394a89858b284a23648c78df711be22448a9834d11ce4f341c788e126c61f64a05536391ce23b49b1845f1dea3a646d393e6aa2713e447184f71ba2162c46c951309f2238ca2488deaa2723944768de51bc61ccc46e953d1f66544a6e8c49b2096239ab56ccef19ca33d49068d092d59398e7298e631d354f3626693cca8c3239ca718ee121c23ec64ab90fcadd3239436e8e5b91ca214c72d4f879f0e3e7e4d188409dcb23bc264922923013dbe7b7871b1dc9412e1df904aab5b534cad64fff91c6089c7ff54379d2a3ddca59d3b729654c4e8e188dd160a2c3498956b396924ebc5b292f4ac7f237c356963eabe34084af85109838e2372802d00510b644226e0c3831b7709fc6dd55a1ab4223aa92fc8db11ae23940198dbd24bd464646c806d2322370486651a59e4e470c58696fb16964694b5988deacf759ec46d4ff79a0e4df680f937ca5f323bc39990ceaad321544204e0d91b20e240549570a8bf236c0df802d1b895826b048c88a58f1764963567791b203b4b3b4f4996ae46aa94ed29d19fd5b0e46c80712d8538c671888daacd7236453e915d236549c692983a92711493e4748735249d53de46f854d2c814c5658b8b1911ba4c54a7b50bf9c8216ac86550ab91c204dc855502d91de1cfc8165217a6f255f490b88e0a723236480c9299007608fc07d8eeea9131e64a444f79ab4e520c74b56fdadfa0a8446f82b311ca3de4384879727224634aeb88e105621a8ca2d8ff10c6e42fc36892cb0c0e575c470863711b2011c7d9846523b249c49a980ed01b6373cb7293212cd5377630e861b21d159ae13990fca29f453c47553919ef24e44b7e873111be1a8c31b90bea72323842c595d6a17f162c803858b11b2011c2c88ff124b250949a98ea1217d401e1c788d8a767132413f96b121813dbe95b871d1dc9421e47288612975) (ReplayFast.packedGroup 6 0x5274a6f906b0dba17843e187f524fa52ec9658e7b221a39a474d854f1cad443636e888f0bc21f0c3fa8733221a3dd446b8e89208e39fc74090a72551411e823930c9d13223c75a86dd0bc21f0c3fa8e7b0e6644342a78e9b10663a2447d888f0f86178436e87f51cf64bac74d506b8f86222c86788ab1d1a2384835923710964d3caa588dca21b3a243b086651d163a047af515791ae1ab42a8897922ad421e2999086ac8723ac3dd94669bc7378cb21937aa283176c8a04f4fa52a3d3c8868e9aa67f153c8aa53f1a7e2239ab2ac7d12ca9574637f90569bb7376cae84f4d91de3b3445b917f03be2382af2c55b0ef21dc2a59c099005252ca83fc8dd20fe24647cd551b8b16238a82bc6071f3d41de83b907120ae1c1c7cf50778fa21c144245057a0e23f944235627a60e589c98a542d89e2431ab48c7050e0e5a42794cf29279157d60ef88df167e57d286fc7c321bd59fe46d88eb0bc2215473b90712cfd52ae39492a8a28b079c8a25367888a0a849b355ff91c22d5484f95fea1bf223c86f522191d24884a558443285a23b482b83a70b16164c2be87331d72236446b88ef1d4248b40f4907711cd4886a55942d20ae3fc4910951b0afa162c46b95e511b248b412388ed074e11847c595050992079c0f48ffb1e9a3d144728ebd267e4aa401d8de904fa4af47d993c6abcb23bc46f94ab285a23b482b84430afa235c2c588d9245a164c2c883a71dbe530c0f381e920ee239aa8dd4ab285a23b482b95050566239a9e7c03b1d79488691088e12956110ca1688ed20ae237c9a083a70afa162c46b88d9245a079c0f4907711cd415e2be88d70b162364109942d11da52ac1d384611fe23e2c82b88e9279e13e4a1688ed29560e9c7fd8ecd298e237a82bcf4527da239aa55c69b11d623a4a5584f90b22164c82b54aba95623a4475922111c24734475951b11cd4f569ea95e4a95723a4a5593cf11d6546c47354ab91d21ccc477551b8afa235c2c588d9245a07a40f388df048e164c2c8869b0d3a011c85c8ea3204e5094a8d94aa9e9b11147a68ef4a44348840ef88df11de16442c988e91dbe3ed2910c8e911be164c2c8922111de3b7c7da4f93837e00ec077802d1f26443a910cff102d213e4910963911ad41de8609076a85b50b47ad84f902d2162c2be88d911ae48b40f381e911ce11949a490c1202950b67ad84f90d361a7422188eb11ce162c2c885930afa236492388d7048e011c9a4942d11be457ca5592869eb7237c2c888ef0b263d6c7da88e89fbb06ec0948190a0af23bc3999056a927239c1c7827f2a794f8667787ff19e152be4728797297539de47585e110aa39daa36c8ed09960ea4a364fcd91c64edc7e650dbadfa5a2c46d54eda9da23aaa67c8ad299e263486d542d9d7650b27bfd4df0d363dfaaccca67016e2992876cebb0282424292cc8db24b243b29f1cedf25d939d62be88d6a94f12fca53528b91b604a40dd8e309deb058499d52b3a5663bd2971ce3d1c76457479988d89d9f3b3c58b91c5277a2bc45778945163149fe46e88db02c6184a8d2c8e90f3a0dda822c8d927b2165a781c8d7215e3c0a7a5cf4b11c9399e73388e6ae030a7cb80533da67a4112a11c72928454b3e71792cea9673634a594f179e2e4692732ce6511b5409681288daa7ff1cfc9ff538f9c664e3a77dcefb11d5401e80388d8a8171efca054e5f9cbe49faabac46b2ae9584eb0988e6aaff55fc4714d8b9b164b8aabec57d11c55a2e150968aa6db11149b656bdad7a239a964d2c911d53cde79b88e2acab1cacb2a56598e5a5962af2d5e511d1541e6c59506abab538c43750df91de437c4ce90cea32f0a748cb532b862e07a404b932aac432384b109176a0970c5482550bfa0de42fa955c2b525554d2615b9348a32b362c8ca54419c5a5102a67d4cf11dd44fe6cc8d952629366e6cf8d9b26294ca67ba88910c7a4ca2a08d41111ca0a7c47351538066489a6ffc8ed04ee44846ff833ca82323741ac83632822236403b824d2196011c4735411a822454c46e836106ba0d8c384913f2baa44fca0888dd06c20d8c38487cf0b16238cabe935d02ba4a2aaeac8ef2baa1334475902f0f76214c9378e751f3e239c306860f053e3d2a73ac8e326ba55f27a5c8eb10a61eec47487971d721b74ad088251ca9498e4349262a27f50448a988dd06c20d741b1870911da133c0a0913f1e9639d4471861111ba454c47684cf028244fc384836306ba0d84a088f4b2bde23aca8488e69ceb1c240ba95ef11d654244734f4b899e23bc8be95d524a623ac42988410c22552a89fc361282223741b1858b2af95046a0882b511cd5046a0882af11cd4b6e4758cdf25b5504646e836328224b7c2c588e2a823236412680772055454e15988e6ae0f5c1c8a988e89baf235c076806322b14fde8718da721c1489e91388daa57f3ce47c25593a0fe3694ac94f8591ce3e1448c90e29f5f21547d750d1a1a223baa4bc8e70e125a2ca4b558384ca560a731ce491cc53c4e476911f127a446a884c3b124f153ce4758cdd29e54e3e46d907110b64e3a7f0ca6711ae29ec46c8fe1271a2c5c58c930722123aaaa79cce329e5403e0b088daa9e723b4677900b29e54ace15988e6a79b239c15993ccae0b00fc7b1505591ba091c82a5463a8c65c140819018a79b1194a87538f8baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaacabd4e259e3a470aa2acb4f16964252862ca7d1e3a4c4ab7ac1412a115bfe4708b55213e48daa17d5dd227e55b484c53b984d242127d6d1c7169e47427eec4531fb94bd65a78b6325e944ce89991c3238a471c59f8b4d23a2475498996b2a14b239c78e8a7b11ba011c1c790a51f5944ce59f91cb1e3a3c9c5338a7d160a3b3c5a691d11e4a15bc5c1514da38e474459f8b4caa9b2d5447091c7239e474484f8b4116994b6ea69884aa01f5bf4807543ba876073c0e897089b4f369c74c54d9a9b237e48965205868a44aa8cdc13f233546a68d49204a90f337c8f0949b290e4b6a81cc8d907125b0a88acee129c6237488a893f29f1516e46e906f1d76516a7a4c591284a534c9fd5689ad12239a976d2ed11c948169028f48ad87236402396c29b4321ac7b750ad909e42b2a4cc6b7293139eea96928aa0db093c26384ef20d955769458f44a9f74824a7d56e791b2011cb735153a9ba4f6c3119152aaff181cabf53e991ba11ac0a093e9049a011caae503d913a40f2935cefd0dba49aa9a7c8eb113a4d3a814c4c9205155ae1878f58ac6f58dc47751abab8a46acab58e7aa2ab153c33e877922a93f0e4778edf1ed5590646f854f2c8136b647086370d76490a885d2851ca958ce4728e312c66442a9e6c8d911ce4f3402396e704f242ea6d3cda71b5a3f0a6d4cda91b41563ea6f857d1f1953561b6934aa9630dd411894b09edb0e54233906ca7d32374023846b27d1368e2358ef2aa5f23b413d952ea86f3a540159436a76b481c90493b4a7cf0a840b98dcca4b315f44715153a2a6236a714c8db1c5a38a4430853324b14d8e434884d109542ae3ee87db28494ca603a932903f1531e477872d298d500e47287a51ce5596e61288e723ae476cb2d93baa5e309a474c4ff7a8663fda7dbd4e31ec553ce67791ed29e53bce47383831de5532ea6588e4aa7b239c1c4953c9bdf239c9e682b30712011c6f78fb6ad9b239c13c96cca14b3c9c5328f1d1bee29eab66c2b121c15306b599702ac6758cc46b53d191b210142038f45070a3af49e894c09c1f1b743cb92c91ca9375646d8dd51c1d50264758c8919164c04b1694091d4a5b3279ac471218d411e82388dc9e0f3c1c46d4de591ba379447054499b26363447783b91e7956d637495b4a5e7114c30388daabff2d5c5af55038b0a1e6cad651d7a3ae30946184e019c0229f478e95032dc257fab44c04708ca4382700ce0114ce3c9ca8196e12bfd38068ad856f2be946de79391b6a50f011c1c49648a02b37f49124df781da01b407553e991ba05049f455f591c62e0cafa96a29bdb37b46fb833a9eb72c34b7d5639ae065624afa8b80a1d743ac47555ff91be2cfc84696a32bfe077c5c0569dad3a23827dac8411f3e494295fc8e71b3a367c95f4ef58e6e0c3c8c64de984e6239a9cac1df2729552e456872d1115547ea8f88eaa69f23ac3df91a09fb723a43948fda9ce7239429c8e729b1f23b42358d8ea46f2d8c5bc53f7a7ee4f1a975c831106623ea9d4d0272ad136e66dc8dc3066d415682a93a8ac4f55b4b13530d8706584a95fc383257d3f868db8fe09f3704cc7cd56cd91b64c04b15931d244a00c4a37911127b65b32a30c7092925505ea0b9460a4af495c4704fd3ac0a3f4ca6950a78dfe5a3a740c8eb111a5682905c85324153eee7dd88eea08f04dc0dd907e9d134f6c913510d807e06fc0dc4f07806206fc88856c19d8e23ac3dd88550bc2581442394eb21e6534c3fe959d2add533ea6788eea70f3094a728c3123ae4e1c7e0961f19024794a4d91ed192a52e4a198cf71a0e407c7e88f2d2d823c1c6818cf519c6523c648910d18f954f6473827b2a793b8e77188dca1eb237409f8ee388d63b8aafcd253085657e26d2d4e31b4943ae875898521e9443660c910c9caf1bfc4298f9e9cd31834b3c50dfa1be23baa7cd4e329f14436b858c68a57f239c14f92be9cf757047555099ab824264a1f4f7b8f4a3dea812d0251d35574642d95d0a0d7110499d4dcd8882119421d4dd59baa373483f570591ba06fcb82523391da48cc1e992bca79314c4a65508391c205048415367876e4d9aa26d44d081a104c9e44e7fa9c6511aae6ce99244a00b4a1e501da03a2382789c6ff2bdd4ba697488eca7f308ac110521586a648548c654bb9c9e5b827fbccf723de3fdaa79ccf729e5425e4768e991ff609dc475911f111a1f0ca1395a0a08b23b422f83b721114246a4f8e951e765a4e13396929eb313247ac55f3a7b61754af94fbb89923eea996c16b055a4cb2728d1771ca24242a4ec8e50e66527432586492b4e41147759097111e178439988e50dba1f0c3fa949d26f2191432586490c7a2384a5d95a7271252bc3cb85370a664a24ab4954121ba4d7c9fc88ed074e3c4a822cf790a6652ba84bc88f0bc21ccc47286dd0f861fd4a4e93790c8a192c324863d11c252ec84b95a7208a2394a4e86450c96192444785e10e661b743e187f526f218f447094bb212e235cae688dca08b551c95494af0f2e14cc965884b208a39fc74791f50b315736322864b0c92569c31e88e126f256f4af754bb91ca1b7484b88d72b4e238c3e193890c1640847bc88dd1dd60904a2594bb2b7a5734a858ecd1002538c476840920d552ee47295472bae239a835c1412241527647286ff11ca1e5c447873311ca) (ReplayFast.packedGroup 6 0x23aca4f91289e23237c44e8f111db63a248b8561f8e66222aaffc8df167e18f45a495fe9b4f4f746d353859f2a4e14b0f545796be5a8a7fbd49b29723fdab5ac4c5097a23e29e0d20929f6325c78491e91fed5a0e60d8c252d6e30b46349323190647948f48c95192e427463a8c7cadef236c221928aa6e723b41d48ffaa047239c22f9022a42318344205469837e00fc88754adadfe2d04b5950259fe25232a01c8db280640926e6c3b11b995c7674b8ec72a6d441646c824727d9449e4708f392a224e2a9fcc4e927f13e3647184fb1f194b9e46c838525cd41ae156817720d553eea7d88e89e0331a4635965718c21e5c608511b91da44844b2911a9fd75bf495588daa2eb11ac9d354fd90d653f291cd23911dd3866235804707123862a2dd16f28b645d2b1cd15d1d8a4e4cb8194772c722e045af922d15de3caa969c2d521664c82708cc752ca536ee2648dbaaa7f54fc47290a311cd5586ab088e6ac3753b4b0d55e191ca3a6479c957f86da55fa6dfd6672d894266b0f94ed984a30b27e4c8d900e2011c7a2808d1f914f8ea598e94a773239417a93b8a11f23949c5908eaa2301bc261820522054a8e47282f504d2423ab03c2b308ca581a7f7c8e51fde3dec74b5143820a450aae9c8ef099a574a7f0cfb307061e4a776c4f9076210ea871c8e705ee0df48714fe98daa4d32869d37903be3dac46f561d8f3a0db48c64e59a2de39648324d9191ce364c6c892e12a794f3e46c80ef279d4bb6384829f25d93c9e793961d160a46da7c6c8e30152091c7c64f73a44a432474c5003a0063dcab51cb3f2d46237a9f8d6c5160a599ab51d5952d46427c5ab96c4aa5354a463e4e89a9ba3a227c8ce651ca6592e74d923b2c9555fe01790f6aa47548c27e88e311ce10e44ac838311be1914abf86a31fe23e4483788d911ce237490c93f0aa47548c46f53a791ba011c1238dcea61b4c34a8e914aae37236453d939d23654e4eb7d8ee71e395a5ea7396972725548ea91860711c613ec301860b0f9e5c6caa0898d0dfa542c47487cf274e4bbc40490d2ae37548c30388e30c06182c3e7971b11d14406b628ee7235d548e3e795e2a61b239c14f930cadc3538c2328846a5ab218496a501391ce4304a49514d91ce09fcad8539ba44a0cfc1a2950ca10f421c47256b1899209fcb58502384fe0e3c81153d7a7ae236a9d7cfad275d408e47390c120463a52b79c13f07e25bcc74a4ef9808e3be2852c6dd0f2e452ab1fc8df0aa22274b1f50a991ca14e43d090a8a5eb0da4b3a508d84d25b529fec31d064e3df2a2acb5f28ed5bd6b7a88ec9e3b3c74b0e8b052ccd451e71291c314fa451c53354c1a3965302b18cf2f1f5a4744b7f96309f8f3f1c4765083a10623b2762ce251d89587e624961ea6473124991561b9892586a8ebcc4726455396a7291d6ac03539461953bba776475aac4cb772b115a8e5bb96a29d9f3b3c5a651c79d9e471a8e2d1c516993eb68e28b4e9e5f47148e3538da71a3cba8d7d38d235d3cae9c68b4a9e4f3c9c79551c39e4e470a78ecf1d1e55393e4308e4eab9b0574ae64ef39276239c779813f25c137566ea88dc9b9b0a846e6506b874e41aa848cf7721213e8e7d188dea0db0e4c836503da07a23a2814d02911d94e3e399966ea9ab0a7ca6a5287a50e23629cad39511c53dee7bd88e4ad270a74b49542b913250aa8a2c3b522893d364568f4c9eff4de47bf54b3854652ca967ce33259d466e0ad919aa26b44d446b557faafe238a9d6d3ad11dd45562ad9154acab1bf4b2a4e2f9c5e4e3a72fce5f11c13c6e3958f1a9b1705b46c5565f8bc2597a989c58b0afa299c79391c3238a4c4c7d6960128a93eb62be8a671e4e470c8e293131f5a4ff4b00908cab0f2e0479391c3238a4c4c7d695872e065804a2a4e4f8bc248ec36e889d0fe9502e37d873d2815591e27b9646ac032c1446e88d914fa4574b00554d97022c1476788e116aa5534727958726264bd28adcb051d9e456c5c190a522b64e6c5c18b051d9e453453d8f1d26263eb45a795872e062cfcb5950a5aa9a561cb8196ff167e2d328a6c8e311ba09040b98b83160a3b3c8a680912b0e2cfcb818b4d2d664c4c47382a12149456e9cd915b11d22374b7e88e6a2b74e6c46e88db22b64884809539b960a3b3c9cd8a671e4e4c4c7d696e1160a3b3c9cd8a671e4e4c4c7d69523220244cc6088b052736299c46e8fe922ba580453e8eed0c0e578a7f4d1012266304442d86071fd219149cd8a67160a237446c8a7b1fc255fcb008aef15262a44a458033044e05742dc810d2546161c776951127c64b3c3858eab1fba53b29f1c58327c54a8e9cd8b051d9e299c79393131f5a23845ab92a32132474cac48b7516be2cfc5a45523a8aa474c8469588adc35b84a2a91d3211a5622b8dd3a72e3544065828ecf2736299c7939313169e3eb45c195872e062cfcb594fe194ce3c9c7f054bb961a50bcb7d539ba73615f4809515b960a3b3c8ad8fad1702561cb8194bb28a9404e5828ecf22b62d3c7d68b832b0e5c0c59f96b2a7374e6c303857117062c147678a7d229a3c74ac393132e062d3c59f96b2a73744cc60886ff2266304442d953b108153068e894c0ac635c0cac354c1a982561aaf1c85b2bc54bd697a9702abc71bfc42052a3969e4eba723d4b70fb65092abdc02902e2)) (q (ReplayFast.packedGroup 6 0x3e6447784c92a1204e47d5846b1f1223641c7804704fe43f4b888c9d2926236c46b91fd1b1e33c46128af1277a29f478e8fad2dfe2e04b8193032b6e5b2cb4f8fed22ba299cb18965b11c22d5469d8d0f18ea3b8c38488e511b20e3c42983d107b64294b1992d31b5e0c54a1c4ee399be479458291a6a17f23ac66e885324fa4294185923123ca2c148d3568590a6429297cc8ef09ce12d4a52568daaf2583a8fec8ed2d62132413f846b1b1e0e3c0238f7723fa0bcc9148f3b2af25a329d2d6271d5d36feae28a7b1b7d564630388591f3d3ba663a8c8123c6526c62f8ee911d158e657893bd1e5e473c8ea91db1f82477ca4d88db11b229f4b1c922d2b563804ac85733a94a33ba86bc2a521ad4fce7a093f2a7cb00ec7ea4f999f32239c7f8858b2dcd51a679c94691d31435e019845304ce593295fc273257d49564768171276e4954974509b91b6426c86b541391d6236ca09922527ca43ca7ccc8e11f3259bc4744f999f32239c2be88e911da5ccc2c588d711d22244476827f08d61a8c470864511b2011c1c793a52c9201b47f893cf20323e2497c573391d62154a4e8fb10b16236297cd2f92bbe494cb994f998afa3e64470966f11d1557646d815d11b24414023838f048e5574b4296e49f333e6485f88e70b1623b446d88d9008e091c77150bf91d254047cc88d711ce238446c80470706024c85988ed1f622394b8890bf25ce23aa7cccf990b1623627cccf9911da3ec4a3088e52bde235c47380471f323fc41c782471bee23b47d888e528c2236c0ae90c311d157be475869d2bdd3e2647683a921113e667cc88e711da09fc23588d711b6011ca498fb1071e518447290fd1f12162c4768fb111ce09fc023846b071e43f447288e9071e011c476827f08d6235c46d864511221ccca6f8ff525ee501485990671f16447c7fd909708025b8c9e78303046246fa7c4c8eb2bde183430781631f123c3447488e510a6537caa392d321493e66a8088d8a5cf2244476827f08d6236c32287331ed63fd497b92e71f324bbc83a5603ac063712973c8d901260e14b3b889111da191497b8ff525ce3fec01d8f36a187236c113889111da19143cb873325ee3fd47fd90c3244a4a2c7c592612a5a589477e96d8a5df1ccc46d88d901261914a3593cf29ba08bc837824f21b2164c977557b844e0574abd9651054a420279bc1a71f163a627eec22700663f72709c6a11c25501646b940511c223b4322889125ee3fd446c90b31e6e41bc9e790cb203201cca664f3782c6057447694610c8a224497b8ff51ff6235c86c8f370b261644a6e86a11dbe503c9728841107e22944558f8b1d063d5474c88fb0f2600b49f58e7d1e8e53fa6cfcd9f1b3a55829e8ce351c6e54fa6cacd951b2e5582b42d4e32d094e9683793a4a5cf23b446c80930c8a22447fa92f71ff64b9c7a092bd27a206940cf92e8a5cf23641c2809300e65a0497381a51f154bbe476864511224bdc7fa85912a6a3f0c97786d12ce60c3c775941d1ff21004b8352f391b6235c049836d25e600ccaa7955d245d5a8e47683a926e65a8a85fd4f111d1437e477864521bd4e9612393a4a6c34d8479350a5a14a2392aadd55b26293c8e60795331e464c8ab90d721217e3afa708ce11291d5a8e46c860729be3e2c7a296a31d7a41bc86c57358f3e50aa819d30f1c9d46b659f91aca137426c9124da391ce23b4264830f1b460e0c6c7827f20664b82b88c8e711da5ac4b8857339d9a3fe27dcc67d1f715006a5c929f9a764a7a809c8e711da5ac46c790129b6736cca0051fd82be47f2a44c6a710a25222b63c1992d8d5cc635186430a9a196ab97d6cb160a46ca8d5ca67236e235cb6291aa9fb71e5c7ed572dadfa236c86d949710a652bab95c8e10c6e156c33e8e58ae532d54b628b05236549369af924ca2a315343979150ae4f582c88e54bf8e5252fa6d1cda311cd5c9646d8aef260e36fab91c6890bb640ea6e3cdc7232936864248da122955a8e46c82471fe23af2757ceaf2d45401680296d8a7272c349c9572191c222dc932571fa56e5882a2bcb5728ad53167958ee72d9555fe472829f05f655faa1bd00f1b993c168eb8f04a8ef190430690d89f5f23ac3dd8faeab13562484f94769b1b59a48488d8d286d5626b659588a2130acc27b9108a0732d7ca1750bb91b242ec81c8e949c4723641c492e10146388ab53d6ef2d4d388e6d990ca9fb3214c81388409fc72364a71911529ea3f8c09b8da69fef5a6c83a558996ae2d7cacb9588a7ff223c9ff5119898a0e2c88c55d5a17e516a743ce872ba94c367f69384a85f5654a1796a2a51f2d5c94788e09bd35b2cb4f4dcf98323ff2a2bd6cb28ad5c1642988e72d1e538cb828dcf1d3237a498690fca55b160c86e51e5984a306cb5b961b185a4c8c64091e5255a3fdab7ac8ed099e5bd26efc8d9203203f49c84ee391b20e14b408ee31b223d02b88c8e72e2223b2b37c7332cdd529626483a922f55c46a498d8f25c1533695e8f409ffb580484c528f967e4a3c7fe4f9b83763e6a9b4cb5716be2384a3b9589285e565e59f96c49ffb5a8ca1795949dc7239c7798ee2a61323ac44e87351d72409c98450cd91b201b407b837f219956c677595b0ae270574abe4fb191ce09fc1c78fb0accb1af435b9664ae2f48ec3fa4e8991da1324914911ea253) (ReplayFast.packedGroup 6 0x162cb88546991b6239422993b9251600cca348f3925fe030487b5575a03255d27b9c3031ee536e60378db924d15c4647397111fe25b9ab88c58b2e21579e47681392bce446a89ccf77057244e26d1d07b1b45484e90994ed19014c8e63a91e31902317c6e754eda9da4c8ab88c8db11ce3e6447788d9008e0e3cb888ff1204a091c95c93dd00e63a24afd88e89d133a2446c824711da11aca1684c9071e011c9ee88db02ba3e249b98ddf2032376c1148da89d1323ac7cc88ef11da1324473827f08d6363c0ae838f1d1223b4a308f9911de239c13f846b1b1e05741c780472a3a09fc1c7955f2de23ddc16082f2aa3b23a43cb86dd10a623b48a590fd2a3a4152744c8e52abe5bc47bb8e891e7637b46e9960e9b5336a49304ddf91da11ac46c838f1bbe3e22afdc8e12bf623ac47388d9008e5c4446d8af1277a29f478e8fad2dfe3cbc84f8b55239e4c0c7cc8d3b11de343ca4490a3160a599cb658b5f2b12474c7828af1277a29f478e8fad2dfe3cbc470909f16aa473c46d93032bf623ac3dd88e711b2011cb888b052cce5b2c5af958923a65224851900b19ba091c0ae8f991a7623bc6878c7509f6083464e8dd5184a596c7d8940919de3e0c60895ab277e477ca4d91ed26fa341c67b94332972325464091d72d0e57f459f96c49e0b2cfcb6295fd29ca3e0c6088c192c02586c782957b1ce93c1664e8fb12d0e3c127c1c69d1cad57ee46c88e7071e011cb888ff1257201cc46d815d204a2bc49de8a7d1e3a3eb4b7f88e1213e2d547cc8d3b11de343c63a857d11ae299cafd88e5181e1bfc7c19235193a45dc66f922d063a317c64494732aba30946cf9638a45b3e6447388db11c22364b88838f204a011c7f892b911de0574039857d11ae57ec4728f83246a45dc66f8c9d15e24ef453e8f1d1f5a5bfc797909f16aa473c98195b72d962d7cac491d3181e4eec9168e0118325804b0d86ff01e603c453388ef11b2236c0ae838f008e4ae403995fb181e48b47008c19048e3cd48ae8a7d26062bc469d8d0f160a463c8d694791e4654cc25a97331dd148d646d88d9245a23bc1238f3501e60e3c02392b900e6057418792352ce64a44b0a922325ea543405f844b287957ee46d82272abe57ec8484f839f32239c46d88e111b25c441c79025008e3fc495c8e410dfe23bc27484f10afa235c07980f1048e057431b94791c4e12fc2598f29231e0c747c186952c79463e47784b3097e23648c092532aba09cc1a2918e9dc72a4c2e18a90ae235c444744f9b82b63e6ab88d57d11ce236402388db2e223b8ca4497111dc62e0446c88db26062bc44738f991a76428c7d88cef160a30949de8a7d1e3a3eb4b7f97032b6e5b2cb4f8fed2c62596c9df88e111d6402c66e88d911ae4574533909f16aa343c63a91a718365adc61693231902478c90991e923da4df46838cf728663c24b298b3f2c45522647587bb113a2394ad086dd10a62384734863729121bfc3cb8e57214e417c6d0927d0c1e058c3fd87f924da3ae492285551cb13b8e46b88e711b2011c1c78ee3012642cc46d8f9911de59cc9558af1277a29f478e8b812c623eb4b7f97032cb6309498195b72d965a7c7f690bf181e3064b0d971122ba299c470909f16aa34ec6878c75160a469cb5b8f231902478c83688db26062bc453e8f1d2b6e5b2cb4f8b5511c2236446b915d14ce2c148d396b718ea30949de8fad2dfe5c0c7f68c0f18323c8c64092132c62596cb0d91e311ca1e5c37f88e7008e0e3c04990b30c6e3e6469d8d0f1cae1eec42986dd20be522493e8163214a3684b82906f24823904a3e80ef263a3c34677969716aa2384533909f167e418ab4bd6531e123b0cb4b8f1918be481a836ccdf20da33bc62f88db26062bc459f8c6918ea484c8f491b12ca64f04784967d2d2e36547df506d861e0e3c23584c92d624d446c8906d2de64e6c9f94f0d9e1a399a771caf1277a29f478e8b812c623eb4b7f97032cb6309446d93032b6e5b2cb4f8fed217e303c60c961b2e22236446b915d14ce239c470909f16aa3e6469d8d0f18ea327458291a72d6e3c8c64091e3242652e4761917719be50cc9bf8ce3291e594c59f9062a2ef23943cb86ff11c218dc72b90a70f76214c36e8e6929121a4cb578da1101a20248bb50bfae22309457893bd14fa3c747d696ff17025c0c46d93032b6e5b2cb4f8fed11b2235c8ae8a672c62596c473838f008e238431b909f16aa3e6469d8d0f18ea428c7d893bf19de2cfcb6295c518365adc61693231902478c90990bf160a418cb298f091d865a5ca478c9d01264afc85992251dc6236c72b889d02c64bca771ccdf286633dc8f9937d1a0e47f4b3e50bf984a2e04470909f16aa343c63a8c1129de317cb298f091d865a5c5828fbea3fb0bec9015711984a2bc49de8a7d1e3a3eb4b7f8b812e06236c98195b72d965a7c7f688d911ae457453396312cb6239c1c7804711c22d547cc8d3b11de343c63a88ed19e25c448fe846b04fe524c64e88e521fa1c243cb90bf11b223b4a49870911ce0e3c023846b04fe43f47cc88ef11b6235c8fe88e52e2232742648d8f19e2309457893bd14fa3c747d696ff17025c0c98195b72d965a7c7f6915d14ce58c4b2d8b5511c234ec6878c752a123eac09c8ee302be067c79d8b052322469c99091e52d0a337a771c8ed11ce))) (q (q (ReplayFast.packedGroup 6 0x17648b853d791b64f5c2c894731fa54f5e46d86a310aa17843038e4927ae4f1431b942121b23c0c2c886bd0a86409c8fb8e87108d513e2c9944f1e91568ead19422ab775cc488490dea933526447052a391ca236c22992a32b7551564708b55213e515285dc2af056a42eaa47c8ed27d223629bfccdf11d634ec6358c83192a52e4a19937f19c6523c62f94faa8f72394a3d8e0f11d14cb6020932c9f2339247c85731ae6223a26fbc38f008e37da77cc0731df15cc6b98966f2dfa239ab37d66f2e62488446d55bbab763a62b37c58b2cdd471e8e391d1167e3b3ab37d66f1f32575c47354c39d9a1324aef4e479c8e530ab37c58b11d25cc446c966f2166191485590131ed54d2609f8edcacdf23a4859966f11c142ce47490b32e625bf447350b38b165cc48599349229a23629a4c58b26923e64aeb88e6a693239c47488e12e6242cc9a495052766236435d88ef11ca236c4758853076e525c31b84c90f2e5cb444e86dd24f616146d69365208a3aec9338fb91caa4d7c9e9924d21aa40f473686571c8643626d6c8eb1b5a1eecae353b391de2394475885311d20e3c02388eb04fe23941db84c908c21b7487093b3027e363c1ff87bb104e43aaa82cf9926925cc447790b304fe0edc264846111b6058422195052a0223641c793b3027e04941ff8e31080a48947f89676a6934d247cc88e70b16575a9a4d34911cd442e47288eb249e23a436e889d0f2e214c813930922154d2647790b311c2540413f88e52e6223a41db84c908c2236c7cc88d9008e4d241c796b1286223ac44e86dd1fe259dc87093b3027e0ffc87e9015076e132423088db02c2524c80996cd204610b43dd96f31c620ffc4139418a86323647cc973111b64d2431b94310932466c79d543184fe23641c780472e62118421b82f31f323fc4b3b88db02c25bdc22196b109ca13b41db84c928620cc4af68daf1c1237ec72093ed1c624e4497f906f024a4224aa994dd21da4d14a39947710263bf4b575635ac6a2392859c58b1f3242cc47095d711cd42ce47488d911da42cc92397311e2242cc477943711cd491e47585910b26491cb988e69284a534c75c86d52b6245a2859c8e711ca42cc47586dd0b2223b42c99247113a1e5c7cc86372bae1bfc734927d2b425abc93687fb100a2004728920aa167239cb9888db1e2223bc1d8949702c23e64b7b8c0f11ca23648ae8af114fa3c742be8a671e563fc484f88ed26062e0423280472bae0e3c859969f28e6306459f97292b8a54cc9e68cdf0dba214c73496af214a3bac85a53cd960a3e6446c915d15e229f478e93cd0afa299c7958b812bae5a7c60c93bd1f5a4254b8196012426561c9dd961b26463274a5c8ec3286633bc67b91f31e225cc446d8b3f02c25bdc7f8838f008e42ccab08b55213e4c0c69d8c752362594ca47905d184a4b5a85ad32121f93c4647488e71f323c44472931318222e0457893bd14fa3c747d695d72dfe5c0c9dd90b511d64f3446d8b5511da428c8058cdd193a23648ae93031a7631d47d2969f160a3064b0093bf2646526cb859213297250cca79948f2ca6236c53e930315e22e04abe94ef14ce469a788c8e7216a23ac36e88d911da5cc41c78f1105421eec73496891dd65aba788cf992e6223b485a863711d61b743cb88db085e1bfc429927d24da5b642a7867d1e21591e59f8eaea98b2cfc8d44fa59e3a5b2c5829666a16b5cc42188437216a23641c788e6a16b3fc47cc97312cee236c0b096f708862364473968904f2011c13990b5244a3e947188125217139463498e50a79b5cc446c88ef279a23b4a6288ef2c8e23a29e6c8e12da24f32b23c8eb1cd25cc446c8f992c8e239437f889d0b263d2aa62d73111de236c88488e6a6c3470c58693612366531481c55c791d62274ae3923b2495451e77c88d89f3315f446b5731ae623e6447788e7228e55cc999863711da132413f846b1fe25c4430386a30b1623648828047071e091c6fb946101de5a8c47588552ad23ed4929813921123a646fe90fcae6315f446b53339b1e23b447090bd0482077c1dc9333203a3a52ab9d1472e22239c7cc95732e62215482b87050c0e1eeca75959d1fe2574447286a30bc223bc6c6885520ae38acad14d8d91c209040ef954511d2363444e8e491f215cc6474885520ae1c142f0889d2e625b02ab9cf9911de55cc8a388e72e224fe4470858b2bad44a6a599090a7f323acae888e51fe238ac2c588d9220a011c1c7824701da03c4079964900e652cc848859102da362c0f394d31e8a3ce49fc905704e609a4a9690fd08e2117479493712251551674f8f432a8a534a8a3c8e7228e55349d488e10b16575aaa6c57d11ad4ea6b8888e71f3223bc31b88ed099211ac30386a32a02508446c8591008e5184b5193a911d5451e47391472a9a546caeb5335a66a3ce2aadd3072ada556aaa6c57d11ad451eb8888e11c56451c31b8b5517022c1430386a311ce3e6469d8d0f18ea574492c858b21b255344728c11184a235c53388d914fa3fc4a3985912b46509483790a3218a4f3cb358047071e45746fb8fb11fa6542c7518ef923b63eb4a628cef11d6337ca71941700e65bfcb4f967d04e60c94b8196871fda306498a96e51912484c9df8f4123be2bbc8f491a723da53bc9be96532d91484e63a9212a04b0f741e3917aae23) (ReplayFast.packedGroup 6 0x4ab6b4392acad475a8c46c88e7008e236c30386a311d25cc447086370b2222dc7158ff1291e564482b884f2ba242ec7d987a70f524d4c95b8e4120ca45bc74896651eae41f48b187fd0fee542a85dcff1116e236402387290f26164ca3994252b6a1ba43a78771071e39049a955d191b65a8cb988e2b291e181c35186371fe22364473804707124d4cae888e5065a505ca39950aad47239cb9888e90e52566c47588ed1fea42f447388ed08d6566c47588d9008e236c35188e10c6e5a8a7b9ce99007e3dca816c8ef0c8a40b27e8cf2b2d3e2d5447096b7160a469a7b0c8ed08d623647c4838f2cee4062749ce93264e3d8298dd6052636407ca4c8fd11f51445646c838f065e5922773cee71eb55176a4c956328b94ab663496aa9fc75bec7f155fd96aa2d7c470909f11b2457453e95fd167e4402b55d1e318fa526c86f96aaa137362c9f15007805e0bec89656639e3a3b9c76256aba3da52e4b5556a391da1324b51542199c65082a00d1df256a526ca00559dadf6497e6838fe39fc63cb2b7ccc6923dd4a86b7d94b925423cb2a38d4332d554db66838fa91fc7407ca4c568fadf64ad4ad4d5a91f514a869509498ab5356a4a4c542199be23acb02931b203e52647968fd19fa247c4a198fab19dd47be8f18c7d2936473c8f694b9237a57247d48d07203e559278ccc911e31539ea7391ee9cd3539c67c5433a86647bab02d43319f1437e6418c96a3c732048f151cf9902325a797cf2f239d472e8e591cea3a33cbc8e851bd9a7246f28e0cd392381559669c9564adf734ec8de53c59a764702a4ccd3b2ac951e6a3c88dc9c9b39344724e919d225262adad5b51d2d5c767f2971c9fcf3f9c9e24db99b7223826e3cdc711dd5736ae688da9fbb05747ee5723ae46237a8a8d15111d14ffe31e93fea23313bc88c4fb99f722382947d28f11bd5296a5288eea2eb45d446e549d90aa527295fd2bf11cd5446a8888e0a71b3cac9c6514582ca4512a59cd8929654c3698688e69e573c9c7955053aa66414a732d5fd167e4402a63c8ef2e621cb44769731298e3fd47668ff69c9b216c72654879a76238484f8b551e5e473c7d696ff23aa476c7e094871f2a56aca2a8b3f16913fde476846b1fed5c8647088b72e41566e2be959b0f223992762cec52df539967f88e6521be1eecb0288e72e6223a478d889d1cd25084acd968f11ca0db4019829f1fc64db4a3896f902c6183c763925f2b3a598c2a694dd200e426a7f1d59b1cca508486f968f11ca0a7c2c588d9049a0e240238fe2ad1f1eecb9888532d1e4844420860f255a23641268389008e44547f1813d217539a647490df11c239a4ad19730a91f1644a6950dfa842239c86f858b291d4a169429342a1bf162cacd88d921be23b4473846b04fe543a86fc58b21be5084acd870911d223944298fc711ca1b743cb96d89f8f0d44b9888e911c2437c7e388d90c1a183c79f87090c6e239436e8853113a4cf4a578591214a1e5c7638f791c964a24aab4fc78e12399486f88e510a616444208593204d5136476944d08d63f1c09c8ed2a1bf239ca1090df0b16523a86fc58b11d25cc447086372b36239c14f88ed2842437c46c8093071247f470c970109ce13bc46c804711da11ac13f94c32cee0bcc74c82f705f204e4b3a841322415c06b9888e921be1644394959b053e23b4235942125565c0475094d32a1e3baca419424aa5f23b41dc952ea5db509c88d54219cca566c46d885528421e4482b54219cca236cb9890df2b36508447388ed2e62437c976814124a2399446d86072b361e44ab452ed91ce23b42358e6511b6181c2f086a32e62437cacd88e10c6e3fc42c5859111b24bb41c4804723b24d4c06d8e2911ca535470c831b06325b949db925927ad38a646d86071c521bfc7ec542189f650843c88591204e5812976c8db053e4bb44728e29204d3996732858b11b13996acd8e6524d6093404995bb11ce37bc1c48047282a162c2328da724325ae2addd59b0566239a732c8db11d25bf44734e539c92394c7328e9a9f2705841268f92a4d7566cb98926b09ee437a935d26b0b162362935c8e92b36239cb7e88db24d656ec807846505665cc447092eb113a0e24023958d2e62566c47088e7071223a4b7e88db24d656ec7f5900f05664bac44e83b726764d9cab388e50f2e50aca9e941522be1bfc8a58e130ef23f6a709c8e10c6e386c39185df250a435441d8e131cbd563647688b72b1a5cac78188e50f2e5054429951f2592176470d916121de14b479f92770a9a3de2781cfeb21b60f04b8052eb91de22c4a634e5f91c2397c35e92eaae3f238431b971eab37566c2c595d711cd5b0e23287931fe23eccb6190c120b155262c58ff12a91566eacd88e71e063f4cb988047241e1bfca0588ed08d6493cb9a95db0b263f62acdc58b11b1502e72b940b2a69483e78188e708ca05840238fd32e6b1bfc42988e10c6e5cd4b9888e9249e227436e87292956483cacd87a70f521d8c3b287670b26520c72c90271d8e4b1c95b884b1d0a1fd27b6c4c5049e3db2781c8db0d4617847e98e291e06236c47396fd11d13c0e30386ff249e3f6282ccfb320b14f168978f631d7641bc9bd5131808e05dc15b91309fa73f4c2c588e72bae23827e9cfd3278a3ec447253c58b1623627e9c8ed2e6239a4ad188e8a2e3)) (q (ReplayFast.packedGroup 6 0x1abc87350ad90b61bfc7c34e4991b617843dd8e49108e42b435586af2e314a26472889d0f761b7493e92891c9d552e44887cf2a82552a7c8c8db29ee41c47c8507d91b641f43558f6921e1560eac188e511ce23b423588e92d46236494b88db11c6091c048885b279e37dc7b088eb0bc2227436e927121aa509c844552783ce2364023824701220e24a938f531c465234060934aab07239cb5188e3296623b423588d9048e02441c78df7228e09fc6c780731e764f8c9148f772b065a32ae7d5cf263559de63596aa9f23236c2f0889d0f7621547c852a19fda30649918c2d29365bbc8f69213254154a6ae29529292159c633d9670a05b0ea48c083d71ff13fd646c8091070203cca46559da9a64a928bcc1a1034e45e28f3d4b92922479cb5f91ed2b39508666f9420ad47162cb51559b98be47b463496fb23ba56a298dccdf263623aab51c8d92d4623a4acd88eb2e623fd48169677049a4424473900f2dfa5bdc46d96692a922364023824d0e521e5c37f96c2aa932394150954928d14426b51973111d23fd4acd88eb205a4424b7e88e6a213236c88488e6acef5a8cacd88eb2e623fd481683b111b223a447086372cee391c46d816108864a2c4738465008e5094a6f96a32e623fd481688e911ce566c47583b121b613b427288e12cee391c46d844302c200ccb3d82a111b247f40238465251622dcb6e954325463d14a3988d92b3623acb5188e91fea238472388db0886058494588e705421194b6e95431e8a5cc481683b121b613b4019967b23fa164431b87050e0e20f4a69971d1d424f6caf993df29ba07048ec90d90702486c9b88ed5217151ce2be94731f664fd485b938b1c8236d47f39159227605e415e960ca8e7110c394857d0f2651cc3ce908b2a2a375c77e90b91d42513aa12c8e50dfe5954a5594252a6a3ecc3d387a929be51cc2f7953726c64f6cb6b8f4523b21a9c347971eadaf5b5c8c38df32e195b7647396a3054223a4acd88eb2e623fd481683b121b62364023846511c259dc72388db0886058494586370e521e5c37f9655295615f4b6e953520b24fd4a7a906f0586406a723d6fd11cd59de7fa9731205a5a8cacd88eb2cee236c88488e6acef5a8c47496fd11cd3fd646c96a32e6223a4394959b11d623b47fa967711b6391c1268f9311ce5524a634e4794fa3894b3b8af11e3a3eb48e8959b11d65a8c46d930311d25cc44768fab19e223648ae909d19be2384b7f85911c8e327461291d511da3ec446c51d5981e15f48ea85932442299cadb94a317025cbcafe97031fda30649dd961b1fa253b48f0949b23da4f1459f8b811d894f16acd88eb11da3eac678973111d2427466f8c6b23ba52e4ae48d07278a3ea4a4c9069262e338ca488c5f24113b16470909f16aa54aa723c8e92e6223849a0967711b65a8cacd88eb2212239ab3bd6a311d25bf447356a38b165a8aa63c8ed298e132c7fb56a3a9be5a8cb3b88d9071e239aa38ccdf11d623b46788fab28e15a8eb9888e90e525a8c72388eead475a8caeb88e6ad4715f45338a7d1c4a5a8c98188d922ba3b147d696ff2e6223a47f888e7008e47e476388e52626309485191db2b3623ac62f8fc123fa59f46088c9d232633bc470909f16aa5964687909d19be2c14b3596cb28aa2d7cad58f9523c2526c8f696fb1f52526480f8d072b9252e48ee8c691cca5a1a763c8e1116e164431b86ff2caa52ac7638fb30f4e1ea4a6f9473284a3e7c41f93630bde215ca7192b72baa5c7a8fcc7912d463fc446c88e723f22394acd88eb2afe114c14f93b91d3200ccb268efd21ae2384ada88d907124aac0238f9b2d023a52adad7310b2218dc2c98fe52b6a1834a9b921122a643628fcc7890dfe23a4b9888e10b2259547638f9f109a215c45b863711b2164ca1291f92e3a17bca71886b250e41bcb1090d8a50f23a43cb88d90712024c02388e10c6e5cc49438eef1c8203d4a2d86791ede555495b51939fe22364473804723265cc4acd88e92d463fc4470863711d61ca47fa88e708d6236402388b72ce6024c1c49119230a51b4472957f0066400c2599674a30b236477780ef2309464e8c9973111c222dc474859111b21bfcb2a94ab28da3b1c7d987a70f5251cca1296491f3e4d8c2f78e4110ae4adc83251939f622392a36d7310b22595476388e10c6e5cc4837859321b247e4b8e88112c431954b10567591ca11ac46c804707120db488c829f21ee0bdc17c96749fe35a8c46c973111d21ca4acd88eb11da3fd47f8824d0282132c473846b2a5e51b48c990751f923d048864ff191d2566c47597310e5223b47fa88d911c218dc7f888e511ce011c2358d9129563ecca6f912301de3bbc85b906f1c821dbc8769028a247537c473959b1ec223aa8c2c8eb2032239c23588d9008e2384b248eef1c8203c4079945b0d02461474c82752dae43f489182ff26e1364647688e708d623a4b9888e10b2218dcacd88eb0e523fd4b5188d92ce6024c6c892ab07124464a26823f0b26528c7588d971b3200b490180ef060e3dcc85b937125325ad48c18db31da53ac646c959b11d6239c0498f60a89b23b446c846b22320e24023967311c24a1c7778e4101de03c4079944d1d9a12f4b5a945b2a1a112c3408eb11e413fc64768fb111b1400e475845320054366837824721b15a8e47395d72d45) (q (ReplayFast.packedGroup 6 0x239c235827f1dba55e47c48ebb1ece534c89488e50f2e42a43998891227a368c8c650a9a2ba23a4b5188e303be23842c288e726f223b496a88eb0752132476e8ebb1ece534c89488e510b642a447188e510b616149bc8ebb1ece534c9ae50a9a15249bc245930f1fbe537c70250a9a5aa23ac47696a311c625248ae88e90b0a239c9bc83a909923b7475d8f6729a644a447287971dea5292702c4b511da11ac7c48401075209fc83384c91dba238c9398f65049206a4949837d21fa0c0c1828e051c2e3fdc854936b06793f7e472879710b6537411392c31c9a3f7a894c1e903ce44a294dd1e111c6252464e949b23da5bec7969499203e341cae494b923ba31a42b896ef14ce30b479395f518314b568ae92d50c164a6c2c29026a5374b54301860b10aa178447684c922ba23a42c2889d1d7241c4a6991a10daa520c1d4929aa5ab457496a87c50f8e4d3296ad6a311c623a40f481e711da4b541dc965f11ca4f8c47352d5a6f25a8c47181df11c223a444e915d25aa21542f088ed0992239c235827f211254c420491a126994b5642a96a311c607a40f388e925aa128c250949d0f863bec473969327c54b56474889d2d4645742c285e125aa1f143e3934ca5ab4de447181df11c24c3cb1f885503d2079c4a488ed09924b5481f87f511ca4dcc36d86d51ca64af420383d70802100ca5283151e76405c9db96a91d3a00a474b92cf1d363a9474c8dbd06e60dd494952bd91da0ea44a4937909924af471f8e9d20d63a5c423911d220d394ea6e82271ca538969de8e251c9f2bbc94b8a7a9dcf3b9c7934e63a9ba089c73151af991640243a59450acbf494c1d4965f11d555463ca9550a043117488bc1c5222d3fd6715934c9d7f23842f68ebf26f2378a8a7c4fb0f5652aa9bdc8e129be4d34a6b85ef26f55c3e47184fb2e1d401e80388e4a55b30446e792aca9772d5c9d794bb246d412e0b981751f3d395635c86c111f5468647587c523414b3647288db10b64b34a6e92c31d36395472686d120e149e68609278a28f3aec6f153cf91da12f48bd8e151ff1560e2c494a2a23b3aeca71911ca2bb5a8c5c188e311b229f48ae8091048e4a5c71288db15de3c747d688e911ce011cac193cf2bae4fb46fb914711c22d54b7f9631213e38ac9c7970320962394607885b0f2e1bfc8a793bb2cfa3fd427c84fb1f3e343c64e860b20423ae47b292a929ba030c59f8a67169246bcb4f95c5183254ccb00961b1c9e337c8ba86ff10b63e7c810860b1d6a23849c78e2b1c82236445b965521ba1e9c3d4964f22a2494c931950b256e3744a7c517598ea4c8c909949b29724c6ca198ce32df63ea4a4c901f1a0e5724677917518be5a927fad6a311b24a5c46d958311d2412c472914f11ce238c04895d711c24e3c123914700e64fb40788ff51e6a5c648438f65017a549c23290c1076210ec898931f1e765852a93d6a311b24a5c46d88e92b06239caeb88e12096238c04888e50f2e1bfc12390871eca5374a2593792ce2549c472885b0bc222743dd927d2c82592aa93ccdf181e2e0c53e8aef1e3a2cfc5a4969f1832427c5aa915d27da030c53391af2b8a54cc7128fad2dfe5c0cb008f232a4e3274b1893bb2c3637dc9e7914f2cfa4e3c07a8d0f2066343c84f8a7d11b245748d795c511ca1bfc3cb8c0f271e42743949155251247847988cdf29363094b2b937ea06731d4991921329723b0ca1094332df63cb4a4c901f1a0e5724677846b0752406413f84c907fe317c09c96a49c9f23943dd927d2c82393ab52cc692c5a5a92843d6a3170629f471288d9252e2bbc78e88e72bae58c47d696ff2e06412c60793bb11c602441238b3f16925a7c60c96012c365c6479a8df7279e236cac188e911ca453cb3e86ff0f2e23849c7914700e64fb4078838f008e05cc0b893b71a1e527c79d8ea304f258548438cdf2066239cb5188e311b20244123914700e64edc13c971902e23cec94b88db2b0623a482588e5229e527c79a86ff0f2e575c470938f27da03c41c78ff5008e4454394917d22f64de493793712e4211747a890fd28fe4a32819cc75264640cc13c92e12a2e11748705033993a526c6129033071e011c235901909920ffc87e81392bd940ce67791ed25425bec9e88f2d2932407c68395c92972317c9c2931d2569421e472889d0f76421c93e964f2065412e46c88e72d46238c0488247228e01ccaeb88e12b0623a494b88db2966412c27c8f911eca53749a796a3170629f471288d9252e2bbc78e8fad11ce575cb7f97032c62238c123809111b6560c8a380732966412c27c8f911eca2cfc5a4969f29ca238484f8b5522ba4fb40618a67235e571460d96012c3602f406094dd09d213c4b368c9d214623a49c780f11bee4f3c7fa8047212259f4a4f8d8b2c5a3ce47a2826904e6505c794885529ee41da794ccdf18be3e548f0949b1e5213e46878c9d10b641dc39a90f5255233bc8a891ed18ea5a3a794d12d089253247949204a69f23ac2f0889d10aa1eecb2094f7269e59fa8a8d11506521da48c0926f22a13e460b693b7212209e447594170f7657c2825d6a311c6239ca5988d90122091c8a380732bae2384ac188e9252e236cb8c909127c623ac75182790bc2227442a87bb282e547c77e904b2be2211c7b28ec129ba3e42b8cc8e302da079ca2550e78f32) (ReplayFast.packedGroup 6 0x1e543cc8f550ff21ff472a9256abcb1cc43d588b70dd257926f1c7d10e622384715858529a65a8c47185e1113a215436a94830fea20043fd880520d2378a84ccc5f2131365666f9401256a4134a5c913f1b2a5084b6296ef2a513afe470855d116e3afa6c9d6a311c64244b8c82370492527ca3a84b509664e2c62f816d1b262e0c71291c52dfe5c0cb368c9d232a33bc4709507228e06a40ca88b7160a2c5c63a8f5b16925a7c9869401209a3f5c01790c8a6ab23848ae94a11c564d328a3d15d2d46238c84893b7228e541aaf4c8e111d252848ae96a311c6079c89492812bd24d547519016a6ab23943cb885b11c607a49bc88e11c561614a6995e91d461cc43e886d128824d549db90e9252a3f3c472879711c2490ca6b94dd23123774423880d10124dd27e7ce9b0bda59c4a6e861f1f9e2024423528191ca1e5c42d8e2b0b0a534c9408ff4abd32384715934ca2d71ae48b55195899211ac13f83a91e7a465409f95e922fd4e1671293931f5a47445c18f2511c6077cabb8d0f04823ffc59f8aef2d662d24b339703277656ac7e091df293647b4b7d8fa92932407c68395c929724ad47ca93851b3e4e92958d4991692407cb4f8d072d0e4ac4ae455eb88e257aa6fbd3931eb629ec98a82471bed53f636087ad29f941a60b995f0a41b483483454a1a942239c6c7919f11d242a447696a311c6090485e952f092e405c9948fcca943239c6c788e9233e224485488ed22ba5a8c47188e10c7a1614a50925307520ee424b88eb1cee519c80b85e110aa1b548c590711ca552868ae88e1233e5284ac187db0fba4d32ac1d19f22ba23a439996a311c613ecaa388e50b0a560c24d84e909e213e447388ed09923b7475d863d11223d9ca699215231a1e6c89a9448a943239c47684c91dba3aec235908911d245744708585233e18f413f8d8f11221ccc85496a311c657aca5087c30fb621f43ee8edf11d641c49ba94d31d3a419c79d8f59096a0f2c1e99463232e551c04f966d1fbe462aa50c8e111ce23b42648edd1d7623a48ae919f0c7a224439990a92d46238c7b394a102e6512c0d492b32a8e23949f388eb1fd2519aa50c8e922ba23842c288e711da132476e8ebb233e18f47b394d31122512468788e922ba23842c288e711da132476e8ebb233e18f47b394d3294211ac844957904fe363c8548cf126e6419c20492c125a2178442a95690c164e62968ccdf29be317c2008fab18ea5a8c47184c908d657ac7128b5511c2427c797873322ba2e0c8c58227045608949688b3f15de5c241be91c52dfe5c0c8e99387080209fc23584c9061e4d4483d956b1c2e43f29c3cc9d2a8e46344728c110f363ec49c38a6724a144d6a5988ed08d6422413f8d8f0992419c20094632122025c9958ff7005e44dc89a92d11b620df4198544991d6519c36a92a4a4a329ec9c69594a6530504264901d062e4ca48cc519f91d242a447696a311c6467c120814111ce42f46c7952f2dea4944b2f88eb11ca52cc9f18f3b289240728bed44126ed467e474915d2d46238c8cf8317062a239c6c793e311ca1bfc3cb8ef4a33f5a8c7128b5511c2427c79788e922ba317c85488ed09922e0c471919f24a645f47be84f909f613c4274926f1a1e327497088eb19be4dcc2598b3f238a5bfcb8191d311ce11acabc90892582518c1e583d3232e1bfc8a7879718ea46343988c252cb63f04a388c8b280e1d2c7c0934ca8e3477ca4d947129724ad4986969f1692393c2b88a669c9f3c9c7279662a5c31f1c3e2934ca33f23a48ae88e10b0a42a447684c92d46238ca2488eb2b3e467c25984b509f213ec27888e708d63e24a3183cb07a6465c37f879726ee1cc48c6519791da11ac7c4840109920ea4b4d8d8f11ca465c9f1932b1fee3ce401f9007005e443c0e49538a89323a48ae8585215223b426496a311c6178444e8855289213e4970919d205a23b28ced661234240fca3388e520e24a94ace8efd233a1c24750863911ce5af4883932f1d764b549f1544990aa22742f096a311c651246e3959f1f76405c8d0903f1cee56748c590710c72398a970c27f11cd4b5696a911aabd70924af551cb8b123b7a96ad32b284d42a68ae90a925aa1f6c3ee934ca5ab5a8c47192d511d6239c89488e50dfe457447487971dea3094b5188ed11ce4b5447583a904fe11ac8338f890802457471288e32252252447286ff11d2472c9708c9d0f2e161442d84c92af242a40f481e722f649bc1e983cb231a1cc4838930f1f4e5252987cd0f261e537c702530fa6f2077c470930f18be23943cb885b181e2524a6e8227259a4b0ca018e4d15de1ca48d793b114ce3c9c63a9486a5c3238c0f481e71292132404e830f07064b8493992bb2a2d472e47181df167e4714b7f88e1213e2d548e58b832e06474c60793bb11d623b462f8fc111ca1e5c42d846b1f1210241d484c91dba3aecabc8cdf03d2079c9bc817302ba05c49db81931a1e2bbc79d8ee524662c1458b926f055e3d6cafa8dcf184a4c2cb38945122821884874874d23194c2e4768fab19e24ec4985929aa63f10f498f837b2a2d42a696a88eb2d46238c0ef88e126f24574474858521522624301907129a6239c89488e50f2e51043688ddd1f8a4b2c8748e6f0c3e47fa854d6a311c6077c470915d11d2161447692d511d60ea40f393790992))))) (q (q (q (ReplayFast.packedGroup 6 0x5c479d902f2b3e49bc47596430daa4d32b03c8e929422384b03938f2bd1581ea5088e11c5623a48ae88eb0bc2227442a91a1269957a6b5188e1294238ac474915d11c6239caf4817309f237342c288e50f2e581c98f8e2d2b594c7e8ae94a111c238ac9a656078762238c27c8173013a0c3c159960724e6585498f84c704923adaaf4c8e72942238471588e92d4638948ae8b8311c6343c61295e909f613c42748c9d0b0a53f4a69935519be4ac44728c1121464a048998e371c6a38e4752956d1fea476c7998e2d0e621f44a8195ad2a16299c3ca879929c621a47278b051f5a3a4cb7f97032b564efcb0b960923c2526c8b588e519be4ad4a5c931b19c6524463e94332df63ea4a4c901f1a0e57246778fb118be29ec63491b31bd25a1a940d6a311c657a427d94a111c238ac474915d0b0a534ca7e928119de445c71687310fa24c64ad6950b252a1e543cc886927c22044407880b22d21d3c3a991631caa23ec92b8e9b0c56450288bd4a111c24574715934cac1358b4b04844905f2445ab0bccff1a024a742118ead2c2d4ac6856860b2b5d4a0647390a32d46238ca5088e92bd213ec470915d0b0a38aca69935519be53f464e84e909e230946878e2517064a0471687310fa2540cad695af2a16299c3ca8799182221a47e5913321262c148ed8ee71f5a5bfcb8195ab277e3a4c8f0949b23da5bec7d49499203e341cae494b922d64ad2940d4a111c24574715934ca2d731d43d590c98aba22dc9fd86e90e9e1dc2749cc11214630947d696ff2e0656ac8eb96872d3e2cfc5a44fcb99fe34047e5904d253a20ac01f82fb005e3ab435c8e9321923f5a849d2b722ba40d4804931d2c12424c7af803f05f600bc0e5862b22d6043488753558f76178444e8855254a1b543fa950b0e621fec8b455e99a1e239c47088e929424574af493552ada3fd494092b12d46389447395e911c64574a5088e911c24d5494094b3167e4714b7f909f16aa3cbc5c1970323a6596c8ca8cef2cda32742c28ff50fa21cc47518e391c6e3cccab693d11c56534c6128d0f2016178444e88552c7e1b54a418f1b0fea299c5828c750ff6393c8348b4928965a7c1238fed14f64efc8d996c52b8a306cb5b921329da52e48f18ec323da5bec7969499203e341cb5f9623012e426c8b9562397063c5462f8aef18d2588c9da52b199be537cb518e2511c652cc59f91c52dfe238484f8b551e5e2e0cb8191d32cb64654677966d193a457471c8e371e663a9471a8c25231608ac1128c5f1f824ac46448c8b237658b41a58d8b1e76567c2639021294d4ac695888e3044a08aca598cff1a02410cab1842326564244b8c8249252654e49c59142a5634ac48e296ff2e064c34b4f8b49160a3d6a958d1e12802526c63a91ed0ae25954b7d8a671e5a393c9585617a716410cab18fd72a72450e9d1837d228540869c594c9204145cea039172a6ab239caf494a111c238ac474915d0b0a534c68796a311c64d543e8961711ca216c3cb96550da25104ac590e914ce378c71d93072e2e3f2c66f929f0bda203c40388450c32450294fccef013e31d4b518e2511c2427c5aa8f2f1706303c7928c2511c6462c59f8227045608948e28aef2dfe2c1479391b72e062d24b62965b2b565a7cae28c192d6e3c8cb0d921323c647a494f94b9193a4e0c26384bf2902595cb4a4de391d223848ae85852c2e23943cb94a11c564d54368958b14ce1f44b2a8c7529a65a8c712909f16aa3cbc5c18c0f1e4a1cc498c8ea311ce57a46128d0f11c640247998e9b1c9e155c2a78fad1bc6496cb7f8cdf28ea5c0cb2f83b52cb656ac6779017160a462c59f8227045608945a48aef2d3e46dc60c961b185a477c84c92b523d2365464e9383098e12fca4096ef18be337c6348c7d29a25084ae48f1923e2481cb7d96571e5a5714a4c96c5203e44fca545617a9be528447493552c2e5c5c66f8e3b1f964c1cb518b831c4a239caf488e329662cfc8e296ff2e064654677966d193a23843e887311c5645742c294d326324a546128d0f2316537462f96712c565a8c47188e10bda1f443988e2b0b0a534ca7e87ab0aba22dc75f86e922da05d43b891650d723a2c9538f9eac5731d4b15930d2d3e2d245828f5aac575a8c71291c52dfe238484f8b551e5e2e0cb8191d32cb63f04471918b044e5374983940123c658aca4d91ed2df63cb4a4c901f1a0e5724a5c91cf18fa31a46c98aef11c2427c5aa96a31c4a2e0c4718b051bee2d24b4f96b72b8a5b14b9291b714f6299c1238ec11cc1364eb43969f16922c147ad52a78ee64a9ab8bc5db1c761f4444e88550daa5c5ab0bd6a31c4a239caf488e329662cfc8e296ff11c2427c5aa8f2f17065c0c8e9965b232a33bcb368c9d294223a49aa87d10e6238ac8ae858529a64c647518c251a1e402474d85571bc6337caf28c752c2e024404b901714f6527ca3a8c5f1f82364c1ea812519fe2bbca008f1d1f2e4c32b0bd15d2d462e0c71288e72bd2238c59f91c52dfe5c0c612918b044e317c5779617261a5a7c5a48f270ae2299ab0bd6a31c4a239caf488e329662cfc8e296ff11c2427c5aa8f2f17065c0c8e9965b18be3f048ae94a111d24d543e887311c561614a6993191d36579463a85571bc6337c804919519de59b464e8e2d29fa343ca008cff1a02585c41595ad2a16) (ReplayFast.packedGroup 6 0x476c9df849b092e5a4c44894b3193a13a42788d0f099a090484890172b863a7c80e932b00ea3d0c62f8fff1eea4d546779269026e31a45778cdf236e552c86f94b92b9242c4b168ea5206a40247af9722a1634784a4890b1293633fc68090432cfa4a748f8842324ba44fc01f8ead2d5a46e47eb958114f55466475858526a9412e472885b2096512c27d92b0a63347749fdd4d12161552e63e8c750f56162439987cf18fa482463a94ef115a552c37493fb2b8a4c643a796c50ee21564a8c50b1ab92341c80f91e12922526c67194e719ea42c29fed6a32c0e4574a5088e911c6077cabb912d09f6239c59f92b1296640bc266824118be4ff49bb8ea52ada38e4b3e93012bba4cc409e92369c7345749bb8e391c6e3cccab68ea52d46238ca5088e92c0e077cabb902f225a13ec47394b327fa337c62f90a3184a4ac4608913323b63f0459f8c9d16ae09047128b8327de3a84b34813d1b165b445779031280e29ec78e93af2e0656ac7ca91e1293632742c28589286a56b47f28b6d206e542c343886b10d23d529f7c8e303be239ca598c5f048242449958f43026e501c74c827311c6090404b8fff15de3a7c0ef957709f6239c8518c252562304489991db1f822d5c6878e25170616242b88fe514ce542c7939417275e2c1453d970327de3c5cad596b72d064c34acd5377ad46238ca5088e92c0e077cabb902f225a457427d88e729664ff462f8b3f25621334120937719fe3404826882d105e44fca1f9009246e05b41da922b079e0f541ec9181200e1e7477a5377a2ba528447496a311c6581c0ef9577225a13ec2c285891fca4ddc47390a3184a389459f91c5170615c4533824129be3ffc5778f272982476c8178b5716922d7c58291b7285e4ebcb818fed277e4d5466f94b3193a343c978915d294223a4b5188e32c0e077cabb912d09f630945c1902f16ae239c59f857114ce0904a6f8fff15de3c9c5a48b5f0b0a16247f2950b160a46dca178e25275e5c0c7f690a326ee5a1c8eb91c52982476c9df886910d64d5466f94b3193a343c26687950f3259148d596a311c652cc27d8c9d03be55dc68784cd0482457471d8e3d0a9e40248f0949b2b364244a4f816d027a48ac7b2958520b64f6ca6e8e41267e40ea8d5d1ab2d0e30947f688e309f632745ab81df2aee343c1208b83203a4cac677955b18be4ab4b628c752b8a4274b41959aa35742440b6813d2da236949988a7b18be4c74aad91ab18d24774a7796832b9d4bc68c695ad0e523a8463a9091203a33bc978523799be327447390a3184a304489991db1f822e0c5ab8e25238a48dcb8195ab1f2a4784a4d88e32966424404b8fff15de50d666f8d0f0ae2299c7938b49160a2d7c8db95952d8a5a1cae28c6929de4774ae753fd899a077c12087bb10aa4d54a85904b1d3e538c6f29091293e04f49158da52662416c1f083e307b63a6479c93fd28694ac6958860321594bc662f92acab3713ec64e81df04824074677959aa6ef4ac47199376a25b5a8cb03902f11c6077c12088e929424574a25971902e23cec825885510b64cdc475959f0e6658744739091012e4cacadf91991e86462c05c80c7026e064c79c912d221e4bc2817d02f11ca1bfc81788e510b6528471596a311c6581c0ef9577048223a48ae904b289613ec958502fa94238acb5188e32c0e077cabb8d0f048223a4712915d17064e3c2c294fd29a640bc71b8e351c723a949e8956d1fea3ccc7168ea30fa24d54a8588eb19be239c61294e310d2574ca59942d160a3274ad695af2a062cfc7ad87950f32304453391c529822d24b5991db2e0656ac9df959f09d25824b0b90c91f661eac9d58c7502da59a409e91df15de53e4a4d91b714f6317c75791a91f2a5a1ca778f01256a573e90494b92b9d567e26688e303be0904b8c8f3b2b3d40beb519607294238ac474915d0b0a534ca7e938f11c6077cabb8d0f048238945c1902f09f613c42749355193a4ac44758cdf182244cc4738c252146476c59f91c52bd238b475187310fa24c64ad695032a161e543cc8a6710d23f2c8498b051dce2d24b5997032b564efc8a0960722ba23a4a5096a329fa38ac2c294d3205e238c27d95e91c5a56b43cc81df2aee1f44a8588690e624c6494a8557267e4d5447588e70a9e3b6c33595e509e213a43ca8fcb2a06299c66f92b1193a4e3c12092e302da0ed491595d91efd4b8ea508b052d46238cb03824129be3ffc57791b718ea4b8c47390a3182244cc61291db17062cfc71291c51dce5accb8195ab277e21a4a5981df2aee343c26688e922ba3cec848807518be506c3c290a10b4a4c9c53d9163271a4f84a1792aca283546474d85ed21923ecc3d593ab18ea05b4b34813d20fe2bbc31691b718be45047578df0a19330946088b831c4a471477396b32e0656ac5a4873119be327447181df2aee343c12094df1ffe2bbc8db8eaf2d0e30648eb91e12936432463a921329724c6c671949118fa317c6344df1a7c24ab29d5cc7511ce428c6089133184a476c5c18b3f1c4a471477396b32e0656ac9df8b4911c652cc0ef95771a1e13341208f3b2122405c03a8fff18be4eac6f88aef19de589c8db926eabd35284715934d22b949be75792aca67f2254993933f0ea21d248c6502fad46581ca508e2b11d245749c788e303be1334120944b2e32)) (q (ReplayFast.packedGroup 6 0x4fc486f94b90906409466f900503ce07a493c8d0f2c624eecb0d946b04fe3eacacf962d23c25244a4d902eaa8333bcaa054a5ad46412c473961511d2236c471815d1dae1e5ca8b8c9d184a4de48ae8227272a2384a6b8fff20e6490c0f381e924f2343c5c18e2515e24a5c53d8f1d2c623eb4b7f9703288a303c9dd8b3f16925a7c60c96012c364c0c8bd94a51d9a33bc93292012d462e0c82588db11c6089c9ca8af1252e29ec78e8b492d3e38947d696ff2e06303c60c960126f2457492192652a7e309461696ef23ae23a43cb96312776586c0ae946b2606227436e885324fa48c43dd90a52db24c746e28e1b262247840cd94472522327462f91e6a40354fc66f8f1d16925a7c60c9601185a5bbc8eb94a519de317c63493f121be52e4aa0551791c6236c7ff824902ba3b5c939822725224aac1c195171e2a0704900827924c23bf47c2947f22915506ae48fe326024274ab192a0acab2384b2a855d26f541ce47684c904fe529476e8ff9032a4e02817cc5f2d462e0c82588db11c6089c9ca8af1252e29ec78e8b492d3e3064474930323ce508467784c9204958d69219634a00b236c113815d2c4a4c440ce8efd07be4012812c8db0dba409442983e129413f8e8f094912936338c8f88cf51a123f8aa22c8e711d21e5c8ae8ef529be5a8c47194b32096236c01988e9044e05747ff8ed71e2a44a491e88eb1dfa0b1444e88532dd6489c0ce819527b6547c81452e9adb642428fdc8eb10a623a436e904b11b600ccb5188e3044e05748fd9389033a066c0ca93db25d2489c15d9444ac0f3c745a4969f183230b4b778c6923ba4fc4a5c9643a9224db6a198ce32df639a49b654a1adb2489a8f3cc2d2dde31a48ee91e727e3238484f8b552412595c9f895c4ab3f04e420383fea1cf405c78a53fb8aba22dc9bd504ba0964fec825915d0e0a439c750934ca1cf439cacf94a111d223ac44e96431dfa1eecb5188e32096581c47394b30e0e1c1481781df04823cec83984972a8248f4aa28e94a0e75a8c471904b2c0e239ca598f3b21ce13a4278959f294223a4475889d2c863bf442a87bb0bc240fc413915d20e6503479981df2aee2c148058cdd2cda32748518c250dfe304489991db0e1240bc5ab8d0f099a09047128b831e86050409b8cef280e41dc6ce95dd26565444037962727c649a459f8f5b04f207f46e18b49275e15c4893833d16be5c0c5339085071e0df4aca95ab14f623e4b4393bf23ae1134577906318d646d283bd6a311c65284b0381df2aee40bc82587092b3e23ac87384f109d2457447486ff19ba402c3dd88550bc240fc413889d2c863bf47a1814119de04dc83b904b2d46581c4738f3911d25284acf9073280e23ac44e96431dfa21543dd85e1207e209c8ae940d1e66238c0ef9577160a402c66e966d193a428c61286ff182244cc8ed8709205e2d5c6878e251706538c73f96bd008e3a6453d82732c2644ac9c98c5f06464ebc7e08c752e064ab49c2936114ce566405a90f8a0ef161483b53fb8dfe23928dad1dd236a4fea7a1cb0511c6239cb368c9d21463094608913323b652cc0ef95771a1e13341208e2517063d0c998903120b656cc9f196f114f609e46779393275e5c0cad593bf20fe239c4718b8302ea0574b708aef2d7a599caf888e721462d5c6cd95c10402515c59f93352d0e5b147c291d72b8a0caca778c752ced57c679c95f12d4141fe83f8de11bb2449c7c2939f2d4236942c29076abe30c847c250e7a942567c475885511d21eec2f0903f103e5a8c471960703be55dc58290e7113a402c66e904b11ce59b464e90a3184a1bfc608913323b61c1c382902f1a1e13341208e2522ba2e0ca25817502ba57c443593e10ff21fec9b494a12d46581cacf88eb11c6077cabb87bb0482512caf8886b2096239ca5997191e7605740ba885511d2178481f882121ce2274384902f099a457409b81a11cfe0bf479c8ea7265601bc7d78ef127c649a472494e92aa25b7a9b4d3690e664d1a9b4caef20b656cc7208a7b167e3c74b3393af16924da494795ab277e4a843d5872920fa1dc29a3d541268d567eb5188e32096581c37f87050e1240bca50915d2b3e13c48cc8ea12699466647188e7296613340ef82411e76424404b932b233201d47a195bf026e4cdc79c93b91d3200fc01796bd21ee5b1c887559fad46238c825960711ce52cc3838705205e077c12094a12e32567c84887cf2a825512887c0bb221d56fe47388e303be55dc26682411d3e025c99580751e8641dc934813729c63ce4b5e94471d3256fc13982691c3a4ee493990e32991412eb5188e32c0e077cabb824111d252848ae904b2d46238cb0381df2aee23a4a50915d2a324574a5088e92d46238cb0381df2aee44b427d88e7214630949588c112266476c27484f1205e2d5c68784cd048238945c18b3f238a4ff43e78733092e542c8c694e310d621a43ca879b0f322c14533964529763b9cb818b492b562d7c9df95952d0e475cae1816d2cd204f457793311b4a46dcb04967d0b0a4d5466f957519de317c399918d193a31a4aa59318ab874574a5088e92d46238cb0381df2aee44b427d8c25256230445c18e2511ce2cfc8e2902f27fa1f3ca858b0529765c0cad590a30e6646343ca886b10d21e64b228b570f36299c7738b4916be5654b4391d72266) (q (ReplayFast.packedGroup 6 0x29ec78e8fad23a22e0c6078f251ffe0904b7f970327763094ad593bf044e4c0c8c696472a5a4a2c97e91df29361ccc6878b3f16925a7c60c8c2d2dde484ca5c931b19c6524463e8c5f18d146068c08c5f294212cc7e08b3f19be52045a4969f18324c8c6e7960129364e0466f930328764ad458294b92cce4c6cb628ce32b8a414a9c0d38124c233fc61296072c8e39ec97e564799be1ccc3cb8d0f1e3a5b643a38b0518be322cb338f9523be5b2cb2392b529363064a5c8c2d2d4e4c6a837d6a311c65114278904b11b6057493984e9097e52047128af1252e29ec78e8fad23a22e0cb758c0f1e4a3ffc12096ff2e064eecabc88e5184a56ac9df84c91d9a238484f8b5520de23a48ae84fb0f2e463439984f9229e31d41138c9d1a1e4c0c93081c1287649748ef8b052cce5b2cb238c19185a5bbc90994b91d8653147ce930510a6337c98d8b3f19c65b14a94530591ca1e5c8c68733193a343c7c3930511c253f44728797231a1cc4a6590a51c863dbcad7964f2a414c1666f9304a98b3c74b3396cb2c8e306461696ef19de299ca62965718d631f4a4896bf23e25ab459f92d6a60b4c6c671949118fa317c63456eb91ce5a8c471904b11b60574113944509d213c47ee84532dd652cc974809726563ffc9828f39273606740cd827304d25b5420f950d06fa43f2abcd4df2af25a8c471904b288a13ec474873322ba4854aa388e5231a1e6c79e88eb11ce42f447093ff0c7a23b423590291d7609fc84487c311b600cc448849b0992089c0ae8fff1b7a535c94993cb1f72104422c94129e7b3cf4473557991da1324b5188e3288a13a4474904b22ba239c6c7846b20524224abc8e1511da09fc23595792112132427484f111b6089c0ae946b1e7a100c472914f0f2e3bd48c093c72d324e0270ace1511d223acb5188e3288a13ec8ae87970dba214c8c685892611385647294b31e76460470a94df2096236c0198d8f2d46238c113815d1ffe0654a2191132a2612ea949c8db0066238c27484f1044e05749398fff032a444422692932a7215c41be91371c160cea9e5c8db0066089c0ae96eb279657340ce819528a53e8647592a90dba214c9845445ad46412c46d88e3044e4e5447088e902ba4574a2286ff11ca1614382870729a6239cb278ea129663cec873969304f248f44758efd113a409c2ec900d107255bc7d09530a88b5a8c82588db11c6089c9ca88e111d24574a2288e500665b6c399938f2c3a23b426488e72cda52cc6c7827f08d64634aac879b27e211ac47281e91c7e3ddcb5e8ffd2bed4fc6a6f918aa1cf439c4714ffda9be36f279ecd8f296623b426488db044e0574a358ff726564242b6dd6a311c6412ca2288db2db6239c79e8ffd044e537c8c54ffd91ca428cb518b831c4a412c57888db252e29ec78e88e3044e4e54b188fad2dfe5c0c60893bb184a56ac9df88eb0f76402cb368c9d2d16343ca5988e9113a3374019815d2606079c7008e3f1e762cfc60c9687247a317c7fe8c691dfa4fc4b0190df037652e4a0491e12922526ca738ce32df639a492f4f3dad46238ca2288e511ce59b464e904b11b65a2c68794b32db633745c18e2515e24a5c53d8f1d044e4e54b188fad2dfe5c0c60893bb02ba238484f8b55260623b46788d8f099209fc2358f3b1e7a57ac8bd96371dba4f3caac8b3f1c02317c14e923d1b9e3f0478388db08ae0afca2184bb1e1e3bfca3781972a1a0df41794f079e0e58b458296672d8a5714b5b94ef18d247749048e80adb7511447296a311c6412c46d82272db6239c89494b32316025c8484e81a97257247f15445ad46412c46d88e3044e4e5447088e902ba4574a2287331122551c96e970f03ce07a4249938f0f2e23b474088e9288a5a8c82588db11c6089c9ca88e122ba05743999547013a535c31e830f271e23b4b87849328d6239ca8483831fee3aec7b88dba9d0323ac36e88530f865b649ab8e8128be47ec6e2927d032a5c9aa22c8e9288a41cc74e94df288a303cb518b831c4a412c57888db252e29ec78e8fad11c6089c9ca96ff2e0641cc62f8b3f16925a7c6e78c1902ba51acb1893bb1f820c54b54906f061e327418b88e90e6e238484f8b552606457476b8f1526f2122c0139261262206ec0e181952c5a2c148f096672d8a5714a998c6923ba52e476188e724f240a468792431e9a1e5c44e96cf27a93d36a10949118fa31d47a696549d3b23ac885889d10a63a74a3d8f3b1b1e239a839d44511ce41cca6f88eb10a623a436e889d2d46412c46d88e3044e4e54470815d22ba3ffc76b94d726f21e5c93e96d92c6a23ac47684c904fe3b747fc8ebb032a3ee4889935f234541cea6f9072a943236c36e885307c20f74a50527991c6236c0ae844324f25c648a28125032a38c2839d6a3170638948258af111b64a5c53d8f1d11c6089c9ca96311f5a5bfcb819445181e4eec59f8b492d3e3064b00961b2c2a239c47088e902ba4c0c8ae92731ffe3b5ca6b824926f2079c0f4879724f2343c8399243184a30b4a8b8c9d294a12d4241948118be4094b778f9518d2337c9f890df29725504b51904b11ce585447488db11c6057476b87972a2e32745c18227272a2bc494b8a7b1e3a2cfc5a4969f1c4a3eb4b7f9703288a303c60c96011ffe092493994a5096a520462f8f95184a30b4b778c692606) (ReplayFast.packedGroup 6 0x526c8f696fb1f52526480f8d072b9252e495a8f232b8a2cfcb624fdd87920f1c913571591b64984013949eac635a8c471904b11b6089c0ae96310482537c7b25631ad462e0c712904b15e2236c94b8a7b1e3a58c47d696ff2e06238c8ae930302ba23a4abc88e116aa5c547ee88e725b213e424b8d8f044e23ac78d925309e213a463a94fd038650ec0dd96cf1d56596c612900b1a1e428c64e8cdd160a599cb65969f1fda4efc8ef949b12fe16242b88fa114ce3044b4391a71832484ca779642a9fb2384a7e8c9d11d6227466e88db00662bc488891132c0611649ed86dd109243ccb2d87ff1d521e6c3cc8a6724b9363eabc92d9092a1234b5188e309d213c447394b311d25c54475889d2096236c0ae803324a6089c8ae88ed1b1e0ee4235827f2452405c99592731ffe57e40e081bf244a4e6c0ca8df92daa509c2088ed12b424e2ca9c837d0ae2536489c8dfeabf3239c82588db006623b423596a311c6089c0ae827f2bce52ccabc922926563ce48ae88e11b1e0ee480b94d71ffe49cc67892d909f2343c24b84e909e2428c7ee88e92e2a23ac44e8cdd17063894578929714f63c747d696ff2e0658c492993032222444cb0184592bf24f6c36e86db0daa43cc6088b052776599cb65969f18325804b0d968723ae4104962912f11da11ac01f81a925d944be89790fd1d760df42b88e45226e3ee49248eff1d3639740988ea51e16044a96cd4df2d462e0c712904b15e2236c94b8a7b1e3a58c47d696ff2e06238c0ae97151fba239ca5990a32af25aac96c8dc92cb6309468781bf037658b40e081bd22ba2384474938f11d6402c64e8cdd213e2d5411393031ffe462c76b8f15049206740cd8b3f03d23804244849f1b963a8c1dc8de7160a511c7f694b119de599c79c93bf2d8a4e8cae2935b2d6e475ca008c75116e4dea6e4c3bf0782439a96cc8e92d46412c46d88e302ba2384abc88e729665aac9c7971511d6402c8518fdd193a227466e8b831c4a2bc494b8a7b1e3a3eb4b7f97032c6200cc929822722ba4b6488996031a1e372436e90e718220ee49dd8cef184a56ac9df92a120962bc4b5188db252e29ec78e8b832d3e2cfc5a452a19e364a829fdc8eb2016337447088e311b6089c76b8e0127f64a82b55c8e302ba23b46c783b921cd410664e879d06e6463462f90410e5231a463a96aa9fbb5a8c471966d11cd5c56b51904b11b6238c0ae9579076a0eccb8a83c511ce238c46d90171ffe0924113815d006649842298fdd29664f8c873932b09d257349cd82732119462e248848d231555e6b5188e32096236c0ae82272af20904a6f8f64aaf35a8c471904b2af21c24a2284fb09f21bfc473946911d6422480587bb11d2227466e8c2511ca304489990a323b652cc64e8d0f09d213c47128af111b64a5c53d8f1d1f5a0574981915d17062384b7f8585271e5c0ca698b052b563a842ec96792cce4efc79d88392d964034b4f8efd2d0e48f48eb901724e64e2c713970918be2cfc8f0949b2c0d4e2e47280332716423c87d844d2a71422647496a311c6412cabc87090dfe239ca3488eb113a2394a5987070e0a457447690bd1b1e132423588e11dba5af484485852c9e3aeca6990270bb255bc41c900d21e63bf4a13932b2de151a647294b311b60574a34932b25d155e6b5188e3288a13ec27c88e922ba55e4b7588eb27c25a8c471904b11b6089c0ae93890482537c7b253e191ca1e5c42986dd1cae4634a6593099c864c229c4d4452af25bac9c48c112266412c46d88eb201623a466e96a311c613ec64e84f91a1e13a42788e2515e24a5c53d8f1d1f5a089c0ae930322ba2e0c4708b552dfe427c9c794fd2e064eec9f0879b0f32299c78d8c7511ce309485195ab277e49740dd81c328765b3c8ef8eab29363cac78f969f18325a1c90994b928665bec7d49499203e341cb028ce3292231f478095972b894f869c48c1122665a8c5c18e2520962bc446d929714f63c747d696ff2e064eec47488e3288a13ec27c957911c24e3c8ae96eb006623ac80587bb19ba327468784e909e2089c0ae9303231a1ca463a8b052cce5b2cb4f8c192c02586c991949b2d0e484ca5c94332df63ea4a4c901f1a0e5724b028ce327c250eca488c7d18be31a292ec8e72146304489993bb184a56ac9df88db006623ac80587bb19ba343c578911122264f8422c93db24ba40fc62f8eb3103e2c1495695b91e2d3c6e47088b71e354f8646d9111222611649ed903f27c22122b21cc6b297231f4b21525d91ce428c608913327763094ad593bf11b600cc6878af12222113492e8c5f160a3c5c9564f1b91c2157478d937a9d5333bc608900b193a343c78e918d0e522c14b3396cb2d3e3064b00961b2646526c8f696fb1f52526480f8d072b9252e4b439212a71355e4b5188e3288a5bac47587bb11d2227427d915d0f2e4e248c685d90e624d32b75d4df2dd54bf64728c8919164bf43c287471d524a2c99c93d2add723a48ae96a311c6511427d96eb11ca1e5c8c687331dea13e48a78c751c4a412c57888db252e29ec78e8fad23a22e0c6078f25193a343c27484f1044e057498192731ffe09044708b552dfe427cb8193bb23025a8c471944509f6327447484f92dd623943cb906f215e5ba466f915d229e31d4278904b11b6057493984e9097e52047128af1252e)))) (q (q (ReplayFast.packedGroup 6 0x585c881907929ce07f467791272d7e511c6838047238229ec5828fa92a4a5594672920caddb23bc9c78aef277a3c9c9d7970318221f3c39993ad2dda5a44a678c7511b6343c9aa950b19be309440587f92b562c146778d011f2a46dc8f794572d7542f6b1888ef2d46238c47688e7217a11ac4708f8b0c7a23a444887331ed64bdca5b87db1ff64d347a2c8d901223d148825049ab3a236cb1888ef2d46238c04e904911ca23a49a087cf2a46485c7b55341ac6223a447390bd11c24d04477863d11da11ac7c5827f0706224446d904911ca216c39986ff25ee3b7488f813f20f63bcc87e8e9f06223f0c9e3853306164392824d6a311c658c447790490f9e23b4474889111ce0e0ca59829f217a09fc23588e11f1618f49a0960f2c6223bc85e88e10c7a3fec76695deac1f583c77b8dc10e664bda77bc8ed06263bdc97b9348a0935a8c471809d2b3a236cb1888ef11ce0e0c14f88e92092238412090bd0e663dacb4890d3299e4eb490b95bd1d9a0d7ca91950b257e36e4a718de52bc14126477863d1ed5567646d963111de5a8c471817311d22244ace90492bc6472c472559d91d6178442a8733234256728e5d63111de1f3c4768fb111b216148e5504991d258c447787331122578c472915b18225a8c47181731a1e05d457793bd11b62e0c7b5969123d64eb49bc90492a1655a44708ecd1d1a538c66f92552c6223bcb5188e302e65a44a8594e30e664eb4766889123d623847b5937911ca05c44a1816d1dee5044b5e88e7257e420cb498383299e4edc6dc807522ce578292acc9d24aa533c45187f91016239c6128c7518be2c146808cef2146575c8ed918d1f821e543cd8ff314ce3d6c8db93af28ae5c0cb438dcf2df14956470894311da41e40a0807524a9567647787c3296e5bb4ace54cf91de1cfc3e794ceabc75a8c4718171128605b40ba817311b658c4477885b0dfe578c78988431f3e23aca7188ed1f16239c85e827f11c218f447488910e661e5c9a092f7013e3f847fd917921c243f44ab904b2a8e161477b8dc11dbe4c84738504b91b23d149f65631ac625a8c82588db11c6057437f88e511ce428c6128c112266476c5c18e2515e24a5c53d8f1d1f5a4c0cabc946911d623a458296672d964254b8195ab277e494ca59822722ba09047b28097245223b48239409201633bc9ca84f91a1e125cb368cdd23ae2cfc75751d7993a239447390a32d0e475c8f0949b23da5bec7d49499203e341cae494b923ba317c634515dad46238c9ca84f91a1e55e424b84e909e258c482588db02ba309437f88e5182244cc47390a323b659b464e94b311d251a4475889d19ba1c247128af1252e29ec78e8fad044e4c0c8ae8b8311c25bfc2c2970329a656ac75085d9160a4efcb3396cb2d3e5a1c8eb9017201659e441c951f1dfa5894b5e9273012e08449148dd519de58b48f0949b23da5bec7d49499203e341cae494b923ba317c634527391d25a8c82595792c6251a4475889d11b6238c0ae915d11c21614a6985d90e121bfc472939509e213a475090172cf220e4a8f8efd201630946088b831c4a2bc494b8a7b1e3a3eb4b7f97032b56239c8519303160a599cb65969f2d0e475c89991db277e13e468784972cda327466e92732716389cb8491e129362cfc62f9606a02f238c47394b311b600cc113815d11da0ee4235922904fe405cb5e932b2bce438c9398fff1e723a6476c8ed10352446a9cad6312d46412c46d88e302ba309437f88e5182244cc47390a323b659b464e94b30e0a23a4abc94691c4a2bc494b8a7b1e3a3eb4113915d17064e54b558dc911c25bfc9c78d0f0b0a5c0ca6995ab1d424efc87383b919de537c9fd54698e12238c37f946911cd58c6abc88e92d46238c82588db044e05748ae963111ca51ac12081df2aee48fc7b28099012e1e5c8c6949f245223ac47688530dba532c9848e56a8d758c4472957924a623a4b5188e32096236c113815d22ba1e5ca3588eb2cc2227442986dd24f6532c9ed85d92b42517c94296d9244e582c75391130856489496e970f1f0e390cad7570f91c623b41dd83b904ee405c7ff819d032a446a96ed04b11b63a9c91288e12d46238c113815d22ba13ec04e92dd2e1e535c0ce819526f2490c4768277223551ae474963111ca1e5cb518e2520962bc446d929714f63c747d691d11706303c79296ff2e064eec470909f16aa55e4471822702ba4c0c8ae946b07620ea41da83b31a1e23b46779017271e49cc7ff918b04925c540e081bb2c5a2c14b3396cb2d3e3064b00961b255632744738fdd11c222dcb2a4fdd98ea3f7499184e9092a498466f949b184a30b4ab0932b2746527ca0d8db51b6e15c4a424fdd91c60ed41d983a919de0ec468788db044e05749818b8321ce009c59f8fdd2d8a337cae28f2328024f0c67f5561acfa55848f696ef2df6484cad4526191b6214c36e96d91fb94f0e1e183c527854aaeb51904b11b6238cabc83b50766057427d90e72556239ab8ad6a311c6412c46d9579076a0ecc80b8fff049223a447083a911da4e3c67783b11a1e0574113946b22ba58c447287971c4a2bc494b8a7b1e3a3eb48e88b83181e3c94b7f97032776427c5aa93032e2a49846c481e9265642bc78a970f2cfa5ba4274914f193a337c8c68c7525fa2c14b3396cb2d3e3064b00961b2646) (ReplayFast.packedGroup 6 0x9fc9fb505591d2237c941937911ae23bca9d8f6aab3b2374235815d11b2567482a510b91be235c47286ff22153b7e46e846511c6057447488df25064de446b8edf03d2079c8608e7308863bb2739c8df11ae239437f910aa367299446b91b7236639cc578571ba9c215f4800539d960a237446b88d9273a5c6a941c8df11ce4a0c46b935911b93b7e4778edf1ed54a0e94188e111ae23a4477863d2a763daa708c8d7273a238484f8b55181e239453288e91c22455c578952aa64b15c4992958ea18f09248635283a506239a9aec8d726ba472471753e582ba4f92885c8e50f4223ac474910b0a625ba2941c8d7250623749acd4e10ae25b9a941c8d711d2237c94193591d922384b0f85752945587eb9888dca6b323a446f935911ae587c8e48e2ea6b3237c94188e911222384399935911da235c2a888e50f4a536cb1483a90992238cb89c57111b2538447688dd2e2611ac1238ffb008e4142b14c8e50e6658a4475528391ae15f494188e309f2235ca70857111b24abc46e528391ae15f447488e50dfe235c471928309f615dc46f8f9d24ea53842b8857b1c5e3cbca558fb30f4e1ea446c88e311c22374ab88047048e400472093dd24c623740ae8247008e23ac1d4846b1faa41540be81792dad498e47688b71fca437493194589e5f235c46f88e90aee15ec7978e2ea4c7498c95b4e2f9c5e2392797cb5514ca470c46f88e1213e3cbc6078b831e4a23745828ee71f5a52b4b8193bb11d2239437f88d711c64a0c27d85770af653842b884f109d249d447588d9071e55c4036948d1bbe3f948218247008e31d453e8c9d1a1e337c0ae930320023edc59f8af1169246dcb4f96c518325714b00961b2a663c8c9919213293652e498d8ce31c2254acad28ee3263a4db463e8c5f18d14a0e47488df11ca235c2bd85771c5e235c2b888d929c2238c941824711b938be46d8e2f0a72216c7f751f198ea47c293ac8e124ea235ca70857d0ae2238c46c84f9255e237293ac8d711be23a447286dd0f4a1bfc93a88db10a6429493e904f1cb622742a894e10afa15c42bb859f0b3a23647ec8e9711ba21247c6963b28ca38cca2087310bbe49fc73792a9297a18547a78e8f1cfa47d29aec57711ad3ede0bf8fb72a1541469ee90549ce739cc8284f8d91c613ec1238f8d25064d7446d536da3c25244a4d936c9d2f23943d287c50f8e3a5cad393c8ae37299453d971b220147c6634921318fa33bc4768cdf11d652e4ae491f126023f8a7bdc8e50dfa3deab3ed4b92841410e67f8d01208659f421180fb28b94d7642d935ca7cf13e49f34dab9d3236ac7b14ef991b2091c0508ef8a7cf0ec49f3535d8dfe4d7276fc5770af63b7ab0fc57711ad517607e88f8ae372994b8d88d6a9172a4c548948b0b7e3cc2980cc8919164c04b7d878528ba3cb2b18c8e92c62587c47596a311c653c41209049044e05747bf921cac3f53c4b1888ef11ce587c3e796f4ac3f58c447496a311c653c41209049044e05747bf8f6aa9e32384b1888ef29e21f3cb0f88e8a9e358c447088e929e2239c476963111c223a4477863d2d46238c766950902723dac92987db0fba3fec9a68f44a9e353c44754ecdac62238447488ef0c7a3b34aef559d91b2091c90c53e5837e091c9f25049ac6223bcb518b8311c6236c577904924a656744748c5f239a50a447395d72c3e533c7b587332d22434c32593ad272e30949aa8ecd1152228c687950b19be538c3fc880910162c14680917d19de471c4728c111e4a428c8ed8fc1231a23948518c2518225a8c5c191c71e4a476c7e096bd18ea2d5c47193bd2c6223bc04e92bf1bee58bc59f93af2bfe5654b8196871fda30649918c69242631f48f491ed237a3ea4ab2901f1a0e5724a689695260258b4a7793152d3a36fa8c6cc9d231a1e6c3ca879914ce3fccb765429ac6223bc47488912b3a4124929942911c1473662f88e92b3a412492988db2c6223bcb518b830e1210d48e688e7184a575ca85886b2a8e239cb5188e3239a09048248deb0e12567492988db2c6223bc15a829f25be239442d952326ba512aaa3cc9d0e664eb4aa3918d114623943cd87950f32456c8518a671fe6476c7e096eca39b58c447788e9112256748249253285223829cbc433272d587e448863d115e587aaced04924a658c447496912d46238cace88eb11d258c447788db0e6647344708241111e412492990cf10aa17848d0935d24a64de4325944b08664a92acec8e72b3a5bd4470559dac6223bc474904924a618f47b5504991b658c447790492b3a43cc39988e8a1e758c447788eb111e1f0c42a85e121e65974868864b0c924eb43fc92db0c164dbc47450d191de43447ae8e6b0e8a1fe440190711ece4b6aaced63111de567439988e8ab3b23b4824963111de23ac44788db0f862154ace96a311c64eb491c91eb1d9a4de4325864911c209040a090ff2662534c9ab94532b254126ace8aef277a236cb1888ef2d462e0c4719049193a42f43e794cf18ea23a43998f6b271e5a449d6937911c22d5c76688a911460904a258c5f11ce575caa3918d242a2394608879b0f2a1e648ad90a314ce3fcc79393af2e064eec7e096ed08ca13ac27a8437085e4ee461296bd2b5658bc7ca8b3f2bfe478caca96871832484c63494b918fa3b0c6f29011258258b4753806f2922)) (q (ReplayFast.packedGroup 5 0x3cb4b2b949918d6572a7eac8d711ca4a0c9bc88df11d23b7c47090552d364c8ca9d88dd0ae21bfc9248cdf14fa427464e8b8314ca470c5828ee71f5a52b4b8195f5181e3064b0091d11e4a4eecb0d8b3f213e2d5468793031faa3dec57891b72d8a5714a998f2323c2526c9bf91b129163094b2b4fd591ba235c47493230ae2236402388e3048e05747ea81bd0382415494189491eda4f94885937911be2384a9d81e703d20ea446c8047048e0e3c2648ff727ba433405293711e763b92a9dc8912a76507a991c8e320aa2394b4d86ff193a2e0c46e8a6523862c147738fad295a5c0c94195f5181e3064b0091d11e4a4eecb0d8b3f1292237c470909f16aa3b7c687930311d24c8c8f88b8311ba29948e18b051dce3eb4a56970325064154afa8c0f183258048e88f252776586c9918c7511c62394885969b0dfe327459f894911be238484f8b551dbe343c0ae930311d24de446b846b0752132413f959f1b9e13241d4938f29b65c4a6e7cc5f1b9e586466f949b273a091c02393e51faa58b495a94b92842524463e8c692da65714b6291b715e205fcb8d539d91be238484f8b5511b229ec9ce95c52a66484c708967ca3e323b49c791f111d2237c46b928326f258628f8ccdf29363dec57891b72d8a5714a998f2318be47c27bdc8df11ca235c29c885b1c563dec71056198aa223943d2889d0dba214cb0c903d214a49f48278eb91cf24a548b8569b91c64a0c82a8b8311ba29948e18b051dce3eb4a5697032bea303c60c960123a23c949dd961b167e252488588df11c2427c5aa8edf1a1e4c0c46b88e911ca1e949bc86ff2d3623b4677938f252242742bb88b7249252fc66f88d914fa383412380a90712011cb908e41243246cc8e496c521ba5714a2c95331e46309433e91e12ac63cc4b2b8c6b23ba47a48f696fb1e5a526480f8d072b92534462f9208a52323a446f88e12d3623b49c788e320aa442c941929111ba07a44a4815d07060c3cace82470152011c9118f351f1e400470f8e070ae2235a703cfbd1c0e4694a3c83792c2a12fc830949f076652d40bd81831ec658946f692faab3b235c2b888d8ad37238c82a88e522161bfc941929111c223740ae88e911be4de446b846b07525a6c92494bf11b2091c0548389008e4f9480092192b3a3f5480c8df502f205f4892569b91ae4a0c46f88e911c2442c82a969b11ba11ac471894902ba0e0c18784c9218e4be46dd93512736528c12380471fa9528e46b857111b152fe2b888d6a493154447287a5113a492493e94bead37238c94888dd0926128c9c7969b0aee15c4a5188d927425842b4dc8dd07525a6c2358f890706) (q (ReplayFast.packedGroup 4 0x235c2b888d89f63237c7d8857d11ad3ec64718fb111ae4e3c9ae955f27ba238471594e10aee15ec7108fe529a63a8c46e82472d36542c47394e320563b84a0b8ef927da01b413993b7274e36aa9eec8dd11ae4d64473555f8ae2235a7d8c8d70ae223629c7d38f11de3ec447388dd11c6235c2b888d9048e15dc2bd94e111b65a6c229815d11d2011caaf838f26b23be49ee88e12122527c7018d8b024a487c74c82692c4a5b5a701c8e90aa22274701963a9f634e3c47788db11ba235c474855111d622747018fb129c215c42bb857b2c76239c47093d92dcd3ec646c857111ad4e3e46e88d711d24d749c788e126b2239a701c8e9113a1cc4701532d814a4cb29aec8ed26ba5a6c7d888dca6bb235c2b888d8ad37239cb4d88e926ba237ab4dc8d70afa5a6c471928303be23bc47488df26f2235c9f488ed0f9e3daa9f4d3e90ae22362b4dd69b193a235c941937911be23a476f88e111c64154472910b0dfe4c8c9248cdf213a2e0c46e8a6523862c147738fad295a5c0cafa8c0f183258048e88f252776586c84f8b3f16aa4c0c7ea88ed1ef62bc48db96c52b8a3c8c8f0949b2a6654ec2bb85711292343ca7088e311b2091c79a838f11c223b445b8cef008e427480095711f7a4f749d082291c824374821945923da309433e96fb1e62) (ReplayFast.packedGroup 3 0x237cb1893592e62238a9acc57d11ad58c6b1888dcae635cc49ac88df299e4d729acd35911ae23a47d8969b09f223740b996fd11c2239c6e688eb2c7e236cb45922126595bf69ac88dd1f6213e447481df11ce5bf47d8969b09f25a2c910932cadfb236cb7e94df255d4d6646b857111b15cc6474973111c2235c46e935911cd5cc646f935d2e6223bc457863d2bbd5cc67d8969b11be2374b9888e3271e4f9c473538fa71e237c47588d70d5a3ec446e973111c605cc27c88e91f464de4992538f9f625a6c46d88df11ba5cc447184f911ce5a2c9c7932d9f620f041df88e309f25a6c9968ecaa71f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000000040000800000000000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000000040000800000000000000009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000000040000800000000000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 155, 174, 206, 219, 235, 250] 0x400080008004000000040000800000000000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
