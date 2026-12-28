import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3646b897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f478881)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11b806)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xd65a5348)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc758730c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1a631461883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0xe25bd24e)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10e1e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xc05792f0)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xdcdb2362)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcf597242)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1d239c728e3)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1762d459833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xe75c7250)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44888d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x87)) (.fork (leaf 0x1722dc4b837) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xbc5712e0)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d45689d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12581a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a626c49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba1540e815)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcb58f240)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be35c678c7)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0xe45c1380)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x10e1d9)) (.fork (leaf 0x14224447889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45b8a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc3d802fe)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d893) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045f8b9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xdfdb824c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x105603262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xd2d9e33a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb355f2bc)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec59893) (leaf 0x14785e))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xea5cd252)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb956b236)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x116a2b)) (.fork (leaf 0x110197) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e821) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x120890)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x114621440))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1f63cc5d8b3)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b448831) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf37c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x11218f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7506a)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11e88c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10f1e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101bf) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12689c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1f62ec5983b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xd159b244)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762dc59893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x129822)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11d80a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xdbdb035e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63d479873)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ba2844e895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1b235c6a8d3)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16e2d459833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xe65c5250)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10d1ef)) (.fork (leaf 0x14227c48821) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11f88e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2023045c8a1) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe0dba24c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1171a5) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xd4da2246)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17e2844f897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb5563234)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12a8a4)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8569236)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227448821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc8589310)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456831) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe37a)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x10d18f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc157b2f4)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xdd5b3364)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62ec598ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x122894)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc738e3)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14685c))) (.fork (.fork (leaf 0x13224444809) (leaf 0xe7dc8250)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x125643484))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xbd5732e4)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d45683d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a452889) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xdb5af24a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x102159) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15629c51883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10616d) (leaf 0x121812)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3a473867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc4d82302)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2023045f8a1) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe05b924c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x123896)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb4561234)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19623445883) (leaf 0xeb5cf252)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x85)) (.fork (leaf 0x17e2e45b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xba56d236)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x114197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x10e1a1) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xca58d240)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x11419b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1da394668c5)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xe3dc037e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 7 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x11518f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x101153) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc357f23c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1181e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1161bf) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xdf5b724c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10e195) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1762ac4d83b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19226444809) (leaf 0xe95cb252)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xbf57723a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xdc5b1360)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xce595242)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1be36c6b8d3)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 4 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16228448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xc6d8623e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x146685286))) (.fork (.fork (leaf 0x10c177) (leaf 0x12781e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda19426845)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xd5da4246)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb6565234)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc78881)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x148860))) (.fork (.fork (leaf 0x15626c45883) (leaf 0xed5d3254)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e478881)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb7d68236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141852))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e891) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822c456891) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0xe2dbe24e)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6b056)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xc0d7a2f2)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x108175) (leaf 0xdd5b324a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1422741081d)) (.fork (leaf 0x1762cc5589b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc728e3)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xe75c738c)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4e01c)) (.fork (leaf 0x17e2dc53897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbcd722e2)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644b889) (leaf 0x133836))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722a452889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12589a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xcbd9031e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de39c678c7)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x102a03) (leaf 0x128820)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224447889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc4581300)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xdfdb836e)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b452825) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x123816)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11a804)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x13623445883) (leaf 0xeadce252)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb9d6c236)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846e8d9)) (.fork (leaf 0x111197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625c49883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748b1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xc9d8c240)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x10f19b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ba354668c5)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456831) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc024e)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11318f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x79072)) (.fork (leaf 0x1722dc5a899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xc2d7e23c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1111e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x1121bf) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x143856))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xdedb624c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1121dd)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x15226444809) (leaf 0x1298a2)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 30 1 2 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11d88a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822fc5d89f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xdc5b124a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744a81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xe65c5388)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a224446889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4c839) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1101ef)) (.fork (leaf 0x1822844e899) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xc658523e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x202304588a1) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe0dba372)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xd55a3246)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e2844f88f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19623c45883) (leaf 0xecdd2254)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb8d6a236)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10d197) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1101a7) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e821) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x120810)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x17e2ec5b8b3)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0xe35bf24e)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x11018f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x73066)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11e80c)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10d1e3)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x17a2d44e895)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12681c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd0d9a244)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762dc598a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x15224444809) (leaf 0xe7dc838e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5602c)) (.fork (leaf 0x16e29c4b837) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xbdd742e6)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xdbdb024a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x121892)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1a233c668cb)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe5dc4250)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc54839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11f80e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2023045c8b1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xe05b9370)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xd45a1246)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb4d62234)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ea2d452895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12a824)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2744888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbbd702de)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x202384688a1)) (.fork (leaf 0x115197) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45a8ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f62f45d89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c71867)) (.fork (leaf 0x1422744d895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ea3946a8c5)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0xe45c124e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x12223c46889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc5a839) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xc357f2fc)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x118a2f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144681286))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xdf5b736c)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x111195) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xd259d338)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb2d5e2ba)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xe9dcc252)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xbfd782ee)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10115f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xdcdb224a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xced96242)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x10f1fb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xe6dc638a)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1161ef)) (.fork (leaf 0x1422744c821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xc758723e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x18e31461883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12789e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xd5da4346)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb6d66234)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xeddd4254)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0a1c9c86d10ee28da1c0c3b3137e28721bcc81506f10dfe429884d146d0df6140826b06f70894113820486db0db43f983799032083a1bbc4ef142507ae0f5820486eb0ebc1d8861e86e70314063820a86e326941c5436f8f4a1ea4104436d94421fbc0d487f286d70e6c2fd436985b60d8610e821904090b6e0f682da8443088c110820486b33ac476042bb8576342a1abc2bb1a110d5615d8d0686a70aec682433f8576340a124c24918410cee1248c1e866f092460e43318492306a197c249183104160828c12865b0414608432b820a303a194c10518190c8e0828c0a84ab09545fa432184aa2fca18fc25517e10c7612a8bee863709545f6431980162f92188c2a117190c361508b8a86070a845c442fb85422e1a17cc26316d50a461488b5a85ef0a445ac429b85362d32152c29b1695096659e82a504b22cba17ac2a516550bc6508848485df283423542e39422108a16dc27b04d50b5e51286db1202230a164c6db12021c32163c0bb14290aee67f80011a010ae65fb857317f1008e50a80b7004602f2151c05900a50a7650b85b7153e16d2141cb6316ca09962338a1a84bf1204511425597d208ac5f54105980e3024081ca190206041450e8583144d094e5fb8a6917f109366118125824a2862124cc150462305a04cc4b90132287a059cbd517a62e9c5318ba8815b2ef40568bbe8017002c5e78bbd177e02d4005829f05422f3c0598b7d171a2e7c00582a104c62f3c0598bd1176a2edc5d38ba917362e2c15c8b7a816b2e445308b9281672efc5de8b7314ae2dd2005c2bb01660a845c7829f17020a745b8829116c202d4126825304aa097c124800b1d7e3af4578400b80162bfa124c2491619097e1328b1684ab097c592425384aa2cd2126c24d168902d61418b5281670a8414f826305220a6c5d18ba517222e4c5c68b7d16fe2dcc5ba8b6d16b62d3405a825904a62cb45978b29163a02cc58d40b5967a2cdc59c80b505450aee150829f04c62ee45dd8ba717520a9c5cf8b8d16fe0ae65b58b6314a62d92153cba9174e2e4452e8b92854b0a9458c821516350a961298b1c8547140450a42a1970608b45c2429f84c60a745b74263853e0a84131825904a62cfc5a08b39165a2cbc5948b1d01622c6a150c29b169d0a7e1488b5c853b0a7414d828316a10a761488b5e85372d1c0018b4885232d5410b8b56850709341318b42849b09541268b3284ab097c12a8b2284bf099412f8b1484cb09941418ebd1d762bba141c00b15f909961248b0a84c7093412c8b30849b09541268b2084ab097c12a8b1284bf097c1318ebb1d722bb2131c00b15f5097e1248b0884b309341298b1e849b09541268b1084ab095412c8eb91d6e2baa12cc00b15f109561248b0684a70934587825304aa3ad47598ae684ab002c57a425384922c0a126c24d04a63adc75a8ae884a7002c57b424d960a09265078b008017282c579400980122a74005424580122a6c005423980122a64005423780122a5c005423380122a3c0054007801229e40054005800a291c0034231800a2914003422d800a290c0034003800a29040034001800228fc001422b800228f40014217800228ec0014215800228e4001420f94222834519420b941e282c5184209941a284451742059416283c51642018016280c00441ff801627fc00441ef93ee002a0f4c9f50015079e4f9800a83c727c400541e193d6002a0efc9e9001507764f3800a83b7279400541d9938e002a0ebc9c3001507564a5800a83a7251c00541cd928a002a0e2c88f0015070e445800a83831c2c00341b38e12001a0d6c707000d06ae382800683531c0c00341a78e02001a0d2c6ff000d068e37e800683431be4003419f8d92000a0cec6c50005065e35d800a83171adc00541878d6a002a0c0c6b3001505fe358800a82f7166c003416f8b32001a0b6c597000d058e2ca800682c3164c003415f8b22001a0a6c58f000d052e2c680068293156c001413f8ab2000a09cc557000504b62a8800282571284003411b893e001a08bc49d000d044e24d8006821b1264003410b892e001a084c495000d041e249800681ff124400340fd889a000a07cc449000503de222800281eb110400340f3887e001a077c43d000d03b621d800681d710e400340e9886e001a073c435000d0396219800681b710c400340d9885e001a06ac3f90005034e1fb8002819f0fd400140b387e6000a058c3f10005029600383ef0009028e00383ed0009027600383eb0009026e00383e90009025e00383e70009022600383e50009020e00183e3000101fe00183e1000101f600183df000101ee00183dd000101e600183db000101de00183d9000101d61ea800880e70dac004407185460022037c1dd000901b60ed800480d7075c0024061835a000202dc1a90001015e0d3800080a3068c000404f83420002026c10b0009012e08480048093041c002404781ce0002022c071000901060378004807f013c000403d8096000201dc047000100e60228000806f00fc0024035807a0012019c03b000900ae01c8004804b00dc0024023806a0012010c0330009007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d65c880911725021e2c18303177e2ef405a8303177a163c2c1808705362ebc5ca82fb0a9e093417b82a50abe0bd45938a4b1651163e1818bbd0b06284c5d48bad010e0a6a05acba7175a02d414d40879722021c5c941f99b82127c6e141f583ea07e41024095812a024c102458d94261a1c23283a68b170a1c428826c8b13048450c458790fa1c443c342b38566081205ec0bd1429157e2af8b3a86070c0c5e3439987323a122c2c3991d05160e1818bc8849b09345b3454f8a9e2dda2bdca210dbe218c3f745799436118c2bbca1b0c5617fa2b0ca21050e1b7c3fb42139ade084c6b84533995218bc65544f3943618a42b58602899f370440d8dc288430014105440199ca0634671439b996e32e46548cab193a29dc64a435f9ade1e4c6b843198c322872182c26914b609ca17cc6850ce90a9e49a835f144d0a860808308806300c42108a14853f118c4318283877214cc1074263902e204c51b419b8f5606461cd8a2a831b06340c8819b143106463518a14831b287c0c68191143a1a9450a425582b2055c102425388fe145a124c24b1036288210ac305144d041610a8400815b286c3018abd0bfd02ae2b485fa813f28742bf86290c39002e1298561049204141488c0504aa0be4141800b04c60a7c1508be517a62f9c5c882a701562e4c5c88bd517a62d8c5b2809f099e284a055cb6b16fe02b45c98b9117aa2f4c5b98b75015613cc50a40ad971a2dec5c58ba1176a02b45e5428385062e6c18c80b317610be618c80b305f22ed45e6800b17cd158608f8c2c84a7310461f8561185e094c618456185223004196833b0643047c6154291864215841818bcd05220be45db456197c60c0c5e38bbd177e2f845ea8a6517a50c0e1488bb317620a9c14dc259172d0a4612c82831739096618185610aee0a4414d855f04b115de1268b688ac3153c5bc455f8abe285459b84211671157e59b80311671156e678800719e5156669580051a59155e69c87151a7511062208a151be20a646f944419be211046f945558aaa289472b89291ca9155672a834d1cad0e665158e81073239fa188cea1048a3a8a186cea900123aaa17cc28317420c442a7829f16f90a0e1868283049a0be2141c54f16f509365b18a1b16ca0a0c0f88a12823f047c1268a1f0b46308a08fca171846047c51445539446347437b8d1e82cf059c50e45518ae217ea2a7cb7300d22dd22a4cbd317aa151e2a2853f041d150e6b48d7b1afa35bc6b88d63150e356a2a0c41310b20fea29dc22d041514de20685b88a6b28940d281a1117914ce36c87568a570e641c645298c5618a41dc45118f2a144228ac601143514463cc820e82bf286c07a820f02be05b42fe450d944a230c56788c48a17140c31f83ee8a131fb451045058bf2286a281c6410c8a0ee21ccc39909fa28921c4c389145513fe2d98a16824b04942d18a1e89fb268c50d44f9942a146c08384ef8a4e083a276c6f5101d13ae2768a12862b021450a403180622862189c313062a082a26cc2c50586081226ac4411429041e50a851b020e145a269c7ef1441134645f8a2487cb288c40783e5100913362a08543146d12e648188ff11fa2404107853b0a7a28da25ace39120a38ea1a6c34d14510c2e1858a6b060912c6437887b146d05de6548177195512ae2e385c3146d129e2f485e709471c5c10444a18d1619d224fc82b104a083a24ec639146d126e4048a2289330ee43a8449798ba31ca24ac87d1095124e239861e89232a94290448f901e2ab440440bf817e2852245c7f7144110fe155843e87d7203c557880c87cf284c1f383eb09c912264798ad311ed10d621a8a16890b159c2ae44839cd208dc73543e582160f92240c2af071911be71c8e3b1222244c10740c1942a064c060446b81822852234c20f0db21fda233ca2310f20f0a05dca1514aa02ea12fc26d151209a2034c06904be285222bcd911b4d11466fe82331bfd11167458444889f28540c780ba889b0adc1c1444b95160e2a224c6231439111e1578384847308e474a444584723a4a120c2411441110e47f88fd146d11064428a22887f0e5c1c6443991ea289a0ddc1bb087110f6314862288771dcc3b2875088731b8c5124437942e16cc0af85b087cf045c1f3443582da05842d743e787ce083a219c56d041d10c6433885904d50f9e1f381ad0e9910be373880c848308fc53f824087cf045c1f34423841e0ee438786d10ea50ffe71c83171c750ff63ae87690ea10fee3a78ad70e990fe64138a3684733a3c11c8e9087eb0fd450a43f78f1e248c3a843f58a2e2ac428c43f38962139a1f4c85907d10fc608d8161041d0fbe3c6878f146d0fb6095820e87d704ac1dc820f03521d32174c2e914fe0baa1f4c86110ce288410d826a87cf06a410743e58382083a0b8cca902e232aa1f1c78115ae1dfa1f0ca130d160f621b6c36d14410f7e0cf820880d301a450e848314450f7638783db8da61d3a1ecca1310b212dc27343d5841e0ee4373878683e3017c2348a2083d707c40f541a3900a068c40543d382020c021e5c58104110f1e2de85c306f10f0e4068ad510150f060aa8a1c877f1af431f83bd8c7a0ee21ddc78315a61e1a1dcc7910f16083a1dac21b14550ec620887910ea50ea6511880d10162b541c08a2705560e3a1d3c4eb14250e7615b839b875e) (ReplayFast.packedGroup 6 0x1ac6510885109a51a4e70c8e2a86a738346f483528c4737146eb46199b3636da30bcd9b1b6118566ba8d8885ef0bdc6af460b9a96357a2abcd4b1ac9100620085568c1332bc6614607995e3322301c555193118066418c988b9f320c64f432f865e31ca08fc11f189d156e61a8c4e8ab3047c6244553986a312219fc3290c32371a194c3290c2e36ca194c3290c2a3672194c3290c16362a194c3290ab635da194c2f70ab2358217bc55305ee0ca419f8d148aa7154c6a642f78aea0bdc3048cda8aeb15843038cc48ac315843018cb08ac315543008c9a8aab15542ba8c848aab0cbc2b08c74865f0c8c1978c5e8647047c1918c4a8547085c00882210545047e18d811f186d0be60918a1f022a04a417c8a16848b1a4c122885f125a267c4f6442d911210b2215c93d085515364e088aa8907278449d442793c2109a236c9dd0b9d0d9e4ee854c86b3277423641c786ce071a12cc2590c450a9612c8bc3054a15545ed431b84b20c6c1ac8bc48733120c1cc461f8906187a30dc61b0c3d1abe71b8e468d5738d472346a99c6e3912353ce351c891a967098e248d47384c711468d9bc20d5a341cdbf1ba519f66de8dd28cf736fc6e846799b7a374233bcd911b5119d66c98da68ce735ac6bf466f9ada35fa334cd6b1b01198e6b68d808cc30cdc6ab42bb999e0aea328ccd1057519266538cba8c8b329465d4641994e32f231fcc7b191d002e0058c6a8c73002c634462397860c6a12cc62304b22e62311cb95175d0c3674c830c86773a5c186432d9d323a72190ce971d39021e0438c5285eb021c628400b810e002c62a429185ea30e2043c62306420cec19680870522300a311c2f51879188617a8c3a861b3a6c18642399d1a08e21ccce7d0731187e73d83988b0b39e42c2461d9cee1612241ce530905186e72884828abf393c2af454f9c9a157a228ce4b0a9d0d5e6f7835686ab37b41aa44419bd611442208df688a3114470146199b5e185e6cc86159b0e182e6b9855b9aba15662a98d48866f346c19b43319a320cc2195cd170655155e68983288aa70cfc2ab85591a22154c69045598ab234ba2abc5571a790aee67082ba863b337c18e42fb99ba0bea200ccd905ed0cfe304833f0ab6335c2008ce68ab7156c67a46099982181e6568603992e1806640857598e2158662d832f988e0c8e08f8c3286372f64152411f8aaa047c197832317f62f5c18d411f823e30922aacbc106b32e545d5424d96520932188cb2704990c361ac830d06223a9a186c30d1d5d0d661ac855506223a922aac30d1d59120e2418e670aaa3972241c4831ce1157e2af8e650aaa396a2afc4831cdd153e2a78e630aaa39622a7c4831cd90d5e1ab84411bf50d5e2288e0686ab0d542208df886ab1144702435386a611046fa435388a2380219bc33706a6154c69443538ab234da19bc5571a890cc619883370aa6349a19bc5591a690cc62ab8d4286570cac19885531a490cc62ac8d328657155c6a0432986520cac2a98d228657156469843298aae34fa15dc2bb0652100467743298ab633f218ec357063a1004676431d8ab633ea17dc35505f6100467542fb8ab633e217bc35305ee100467442f78ab633da17ac2f5066e021c5ff832a85eb047c61442a5854a0cc4194831d17f90a9608f8c26849b0bec2a7824d05ee0a9417a855e857b15d450d42b5857a289c15a88991449135672f82a71cc10efe4418a22800f001c1df43b3875e0ecc2768a26899b000438d86ef0d9d0a6613f85608103020414c84d4810320cc1374053842e02040338052890328ac1cb8480890b08ac24244b991fa23fc26684b88bff21d44418881062a09c21e0c18d0d4d0e0e51589bd13760f041c142c9800a0b221cec39d145513a650984e915520dda1c5ca1b0c062aac300438794560e2c5468386817702ec05f41a38346288a174c2e9144917f61c58a2a8bf70e0c515438d871a28aa180c301144d17e63108a1c8bef187450e45f38bfe286a2f8c5fd143517be3018a1a8bdb187c50e45eb8c3628722dcc5b9142d08ee11d8a208bcb000436745e3918228922efc8f1144d175e47c8a268b97001438645c791de289a053c0a71425139e2738a1289cb139450945c589d2284a2e1c679143d16f633a8a1e894b08b425245bb8fea28822dbc80d144516d64038a228b67203c51145b18fe22882178c06905e106be00081ae8b5f1fcc510423384662242172c2e5144908f611e8a20847f08fc5104243848628822d6c21700a502a60548a1285db0bb451242e785ce2892175c2eb14490c261848a26860f0c1c5134137826e2862021c00300851576115855c82d305a450e416b82d628721a0c341145116ae4618a248b53231451245a38b6a285a2cec5af142d166e2db8a168b3316c450b4597918e28922cac24513d9164e4058a228b232014511458f8cf6287a2c1c5fb1435148645e8a24817302e450a40b7816e28521c2c3851455147628e8a1487870f0c5114453842e114a28fc5211429145e28b8a148a37147c50a45198a32285220bc67d143d0f5e28d8a14863f19dc50f43038ce6287a004c00907ad0a6e512892709fa1342013c027082e285a043c31f010e2f745ef8bd517a602cc181808717ba02cc5e98bd517be14b450a8bbf17862eb414d8b9101322e4a181ca13019a2ef45e18bad0536))) (q (ReplayFast.packedGroup 6 0xe6230fc3110c3d157e188855e8a9f0c442a746a5882a1a92437c4150d4521b63e0835486af1f046f1835690d710547074869882a3842370c4af096608220ddc6e10376288242dca2504160c4c0db82e682d704040b54647873631f464346438c8e190c10748559436174431580ac90a7289c10786bf0dd210e2053c0a91492029a3eac6ef0fa916be2d88acb0b5d213e50b85b9157613fa09bca71026d21360938a288fff21543ff41f183e2286a41fc477093520d6510827f048114b65ea852d17a502d65c88b93016a12b450948319c82390c25a8e291c5920be50b8407104f1a442cc48259c72201c71d4823849a0ae4622832e8fb321d442544198fb2288a201c4190806041240ec1151451084e1098d631a8e353a40dc3111c661fbc357861f0a9e202e11c861d088a202a407c5eb15860c62404c3bf010209cc04586b48fcb1c3c38982088bb3176450d4327920a0c9c51347c38d0a286a31cc3bf10ea097a005c2b90c721f0c62184d51012002a3e1c2f5001513563ef8c2e882b28a470482b51c150ae65fb841517ee2fe426a82b9143513560788a16882b289415e8bf886231354514424d849a1f94509841506211efe3df87c314411f066f38de50f8220364338a1290173a7c18648098522021a394c729144106860d481a10b6d201e48e891b041d18d631a8a24900b2f540668bd28367289436d875703661482401c27f04e91ede3db8a208e6f1cdc50e4801937e0e3239ec51d01b6145a1f6c1a507d911ce50e84730e791ffe23284d285df1fec55382ee89f32854107841d09f10bbe50d862905dd1fee50d86290ade14523fbc9290feb0d3451247f3836a073a0d3c751034e1d3a0b0c58302c217ca0e7c1cf035d0fd650a847f07e914c637782088a5f14c42978a368ed70ee43b5820e8f670ee43d947d18772083c36d87568c6318c43ab46258f221f42031c47f0c49015603180548ef30d0c51a41098212046c28c410b8b221de42d9810b041d1fc671986af0e961fbe7208e4307fe389c71640ff821a03fc28c47ed9c5a38f23f5cc57028e316231bcca90c6e32aa3f4cc450aa517c650d862b08c60a92249cd9f1b6a3722152ca1b0be22ae42f94259943a0ee429484928167096405982a48fcb0c44013824c8fc7315c2e08c588fc338e448e8e3a8fbf315c09e8c588fbb288c1bc848f07861bac23a820e891f123c5114215944e085454083088fb7285c2b585c10b351f6640c84750b2518ee63f8c868bdb32a431d8caa829717b40a583188d1f286c2b5868f0a29045e245811709a51f5636985e48f071e0c56887848fa3104449787428f9f159410447cd9b2e367a3e4c029026d1f165138e2907fe1a9c7188e410e951f0e68681bb1a1d1dc63b88a228f8337941458de68f7f34343708d0e8f7b16cc08585908f771b7c46447a18c4e1e823dbc6d90eae06b424547b3841e0a0c36c863195461d5206fca1d0c5218c206ecbd517a6037406f820a82c7058c28a47a78f4e28523d8c20f06f21b9c40847af824a285a3d3c18f016d1e863168a368f3f36e46e6405580aa16b23cecdcd1bb91e6614a8a148f2b048c50f477d86b60d020e8c1d1035d1dee07480d90a311de651186e70b6606b43c447718ee20de42c947778772083c37387888ee3288c55784770e651dbe13f826a8ed71b6c3a940eb8b3203ac2cd47659c3e1d8e7188e408eb70a5418242498492082a3a5c61b0a9e08e430e8321088a0cea079c0e701e614623a4c62b041d1d161378a8304d50ac61588a288e871d4456587528e83117422943ed838216da0d1ca23142a11fc2c981a307da147239ec62b0bd91ce623187f88e6f18ac23b85ec8e67288c1bc820f0dce16ca382ca13081e1d4438280f3154e13aa397c4110ea203d427f472d82f605342fc472b8dbe03b63a780ed0ead11a6510836d06f2118c234472986f2083c36c85ba8e4f285429284750a391c9651086df1342134a391c12314511c7e20989270e9d1c6e23d84528e1b284c43084131426119434884e68e17048c514470988ba17c2383c20f0366069c290439f934a0e7c51046b19442118c358470581e603b42e241138b06044c28a46cd944a1afc36646c38d862872046c08b011a0812381c6850de619fa380c2a706c61dfa37fc0ef0b391bf60aa81530d6918d62b7891d0a4118c62bf85f881c70ee431a863081c3038c0708a348df7268450d430386062b042e146f98812041234dca1309721afc20684e888871a6c350844287af041c1eb80f30d7d12262448a268de716842cf82088dcb102c08246e3944a268436f85e2890b167c24246b194421b7c35846d19426118429283a6887b28742bf843c8d9f083c1dc86e90f111b3651285970b521b6c2b7820e835716a40d584d085df15bc2f8405f9442017c17746cb912a225c10446c98daa1792363c123022a285c3428125082d1b161a482b08d8711cc31586c188922afc2f642b3912a0aca35fc9011206083a250c123022a285c09284a0899b1b54266405f80be09961328a1285671b5c26642b194e20d020cac2b1056506160c28195146910fe21f8a2a8d7b17ec35dc15502a6081235cc1b5035d0b0616082bf040913f61cb838e86170c2c513439f89fa0e7c51246b78976114a145c28b10c6288235ac1fb03fa0812318c3ef0c620ee2359c6ed0bc9) (q (ReplayFast.packedGroup 6 0x32cc66344418306110415c87bf049a0cfc6ed42fb83060bea200c18308010c760c1831c8ca3060c32842bb83060aea17bc18305ed2506512839705560bb249fc4ab0b391c667138a270fe638c418886af1c3621f470b84b51c81129e38c84a6927b104c50b47659426218420984e68ceb353c6b485430cc6363c33a8da30cf236e44628dcd0d4e23343b2887c8c7732dc1cd85330c7524ee50d8529071524d61dc828308221d0a15ac2b51451190e3218a1a925f288c4dd847d10f524a662b85c918b1248651186e7102a0faa3cdcd6f0f3635c248fccb518fa1802445ce151c35177e3fb83490a410c9e193888a81a303ac068859a8b8f289c2e38ae10bbd16be71c8e3b122616ba3beca2914de1df248ec5b91546166a48cc2e501e303c450d47338136028c394441988321cca486c005041d222e192888a8da3288c1bc864908ee0f0a026c04d05d90d96513836507a513ae50984eb153e1b420c1ccd50306334a043c087188a31322d7ce390b5e38ea484c4b30df1241e1e4890584361dba47dca250ae21b7c47cc52111ef2b8426848f581de083a479c47f0e79178613a828504f228d20e5c1cb035d11362e885e1143a28ac1d7821b079211321e9ca27075e0f4a3bec2b70ef9178e51285e3159a16a2463c115143122e62f08a1a88b712ec25f820888a7116c2294887946e18b44cd85f290f7288c2c88ad90b6921be1df887504e521b6422871504d521ae34e84a90a39207e6e48dcb099e36b430b43f9903e0fe237bc6f714451c7e37a8a228c93288c1bc820f0dd616ca320c6d50e3d13ae50984610a4a13aa2e2c6490c8232a46558ca1192a29dc649410d8b8a04342734443811e130c2de43d7942a110c1eb4869918e2892352c87b0d490d5e1ab86a486570d5c43742fb85f60caa17ac2f518c9021e0438c668d4b21a435247f390d2388219bc4411b8a376a198c3310f7e0cdc6ac47078662355234bc3311aa51106220886a8d2b377c43644ad812212b450a43b7944626fc1db8a1c83071a5450d86970306284a34aca170d2a286a261c0910986285207aca1b144a285c2b8892b0226166c28a80f502da1c1a160c01305811f5603e88b88f8b07cc10c87f286a30d443e247ad8e1e1f52177c2ef14351b1608a8a288d6f177422e86b6899b225426642a3945207b436242a1944e0ebc150400d801a0a8a1d0c39f074112f63dc84bc8b5f0cd4443455b8b5e288209bc13714310c0e1818a1e88e3176c2b2859f0ab911562ee847108aa1ada159c7ad056506fe0dd8a0b037d06f60dd8a0b03790d36310855a80cb285403280bc861f28941a6830e8ef317543bc480f901e2872478c881142923be51584d90709239e207875491b313640d748cf8aca160a1f5c3eb144523366ee886c85830b040e7430f861e0bb2465c5690ab916564cf8594918f0b9c17680f1069a166245bca1b116e160a3bcc45d0ef1026614a82748123024404c8a12817f285405e8a4d017d231643d886e803f007c51184cf1441230e6e4844f90d63764220416f942a00bc22740dd94260e9c54f84ea81a305bc107401f9b8209446e1401d803e00745ea8bd301ba0344509852d14290c7e18f8ac70b791e766dc879d10d923061ff846f144d22fe6b78a871ae1188e311835289471c6425148bd819a14fc509439f873e286a053c0a7142522e61b78740916f2b0c28248b5943a324c29988b1993a32ca413ca170826209a3e0ca1317521f02456c54f0ecb21a43b247ff9c82153a184c7ff144105de0bb8171146901b6180806d0611068e50e873d0296068a455c7b50f7208223bcc7b908fa114a31bc3470ef10e6e65c839b192632722f6c6370bda083a454ca1310b2104c2e245739952190c65540f181e215cc50b4887862e0ccc513820b1222221a453c8691c3d1a2634489250b292296513835d06012286513835d06110c961928905144d227e26384c50411227651081b7111d02e605b8a590171226e034859091331a142c1489390ea1642448c6d70411223e510824314a208f2446c69d063122264448a2484cb1a1c23284e683e307c4132488b900e000c10548898bc62aec2cb48878006083a2f2c6f10bc9221638b86c89063044c40344ed90ea13b21f0c6eb09350af6509841307c103c607882bd14491c6e1e482da8bb30d7c6bc41ad8eae03b40d6820e897b12f438d41518bb2054450e44ef8a4a13ba3f8c0c9019628d23e2ca17069228942b8892b0b31111e5158397088d1f06059831b100a2ef23a5c3610edd1a8e25f85a1083e1b9214dca250daa0a6a346c85d10ca28da20ac1bb0fca1792188c41506221fc220aca25062238cc35788310e950d5618887c1082a35a433184570cf21a3435187c51c3e38441aa8ddd1b9a36e46d185431b1d220e18887c490fb0c443a5487b8f821a321a9c4150f820d4a228c31108a111063e084408c430ae431044018f7e1002195c7bf0655158615c824d0ac23322198c7bf066119863df866085eb0ae417a429185720a4208fc24d0572047a043c2b9010d0bde12682b90f7e0bda301c2b9049a180a194c24d0f7e0ae41944559849a0ae42ac4575857209342ba4873849a0ae42b08cc2865f0ae4126832e86470ae4126832286370ae4126831a81670ae412680b28aab0ae41268555193d18fe005863e8c370c4430d43998622) (ReplayFast.packedGroup 6 0x25d2435c851077e218c430826f1426021447845278a4e284a359c7a50d6518be25b862e8fab25345154733814a1cca20ac86b14290b0603b87d4801f003c160408380fe020c20a415b82a2056a451c2b51145232e4e38a1e8f8b225c46547258e4a28821bbc37714250ab615687c48d471c4c35149e5824228622f3c5e7112e160424248738052010a2c2c67b118a1612200c8730801252e6dc894a8b0b367c6dd8dcd0c3216124f1c21b12911f6642887d89383332c663831d138127862c08614911b086c13f87448a8f284c27287330a8d220e4418e3a8c2b287423f888c8c17182c30a8da092cf019c05b474188fa1d0227cca150d3a13e215cce75057107960f2828112ce2a344ad40b980d202e24d6c9ad1c71242e4858e3a93bb32fc4da467f8ba219fa087c10f06f52766659860685db0bb445c42b99b76373446683570572113c6e486eb9b5636d22b0c3790d7e1bac10742fb8ac20bea132c2651425275e1cb822112f5174e50e85810ba617da4dccdcd13710f864dd874906f20f824e9c6791b7223146e689cf919a389c5138a251c2a12d44d747638d4e1d8a233c09d08cd21ce63e88728dd71bac36e85ca939b238c46f880e938f12a434e89c6930706342c74609914e260a176c6091965035e5ea80d717a50b9e51282ed14ce0b9a4c4c39f072e134a4c0c6d90f161d52443c6c301be083a429c887143518262998c948a77182420043339c7238ec2378335066614ea0b9c173131102e60c980b88137029404d80a310a5124e249844e85c700c4171460988a21822465c5d3119519d66b78d710f3619d2074c0e909cd17662ec89809397358c4e149c999960c724e3c5d10d0e170a4e2cc6112f9270e6bc898093831a5c17d821e92db21844b649ad935a38ea2c2c8cd1b9216124dfc6831b9a23144dcc8cd135d125e24b8c888b0b113c15c4451892e1802222c4510b0a11124dbc0050a9126ce4538e75136526d666382fa936738c4720854f029126c61ab82b88aeb15d420049af8d4e229c3b1c76310f926b61998335041525b61dc896c9357103c3a848cb8b02232a4d4c45b0412107c08245038ad61a1421b859b081605b4296838a877b140c1de499f8ad60e2a4cdc99f133628da4d3c2090d6f11ec35b49a58c1618524d1c6d30bc9265e205859888cf0224511837908ea119a4cac8190ab5264e36e88c8932302e450a498f86e602ea41fca2b043625322a8ca1b134215420bacca902ea32aa28eca15110211fc28e4527881a149c27444199446220420c45e99446206441f44538bd2114a4c6ca1b1342262e2b888b692e305440a785bc874f2afc4b840e981d20e9a055c465134202aa229c47d08a525d625484b712e91ace36b86b28e4b1194392498982ea082a4b8c09b014625c24b1ca250dba258a4c3c879109525c651386bf0bae1224374857f041d25b63a1840f0505222e116820e85ef0bdc30a48839216243c51b47bf8c5618a439447198f0a2a943c444418882288a33ac797041d110637a84408c3b28ac1c883a507191106511888106a711fc4dd887a867f1874222431187220e5451a421f843e25c433a42b992e21c62126c9710fe60c44441888a816b087c4b680b50881060e10f80b512da060c1a987bf049a0ae419f8dd6930b25c4188481b92e2206a1aac21f12e20d52411c96d016a208a4c1c971110521f64b8887c8c2b087c30a4561816a25b42b04677843e19da22bc21f08ad047e05a811e85ef02d44b682f68c0702d44b686028653087c4b680b503060ca22acc0b50ab115d605a896d0ae921ce05a896d10e50cbe05a896d065d0c8e05a8322816702d4059449792da125a2aac96d016a155231fc96d0c7d002e4b6800b18f6324211cc971047111164b884449303087c6c6497f92da31e24bec96d18ed202e10f8d8e8e4b2184392449189221472285c0ad10150ef628583bd07dd25ee515838d14ea0e124bcc9bd10f50f6627383d9098609a24bbc4a909de13c24baca15052a09a21b6c16106d909ce1358a5f04e51d263148748901717cc1c5839f123113e650a84a911021c9c27c414992e2187c405412d825a052426846078c0e0bea4b9c2df05c208ea45fc8bf1ab525c65118971144e3a1c4de8e8892e33a1c1db8e88843f360c10f8d8314461eac6c2421f9442087c6c248ed99460e6a10ac103076e23b410a479983021b1c50c4377874e2a841bb462f898612a43cc825e82c705ec0b141758c5e05d450e43f18b060fc42f9496f94421b644a7496d98da05446374647943a3254650864692d728ac1cb821b0709023e047828104d525a651583c90436111a4a3ca2b128e17ea4b3c28112b1252e6e6894a92cb229c718454b819a152a4b1ca251202165a4b0c6090801257e5128901111125766548173195509c61388a8504dd256e14a808504d9256614a808504e1255e05a8a15177e201419149559446126c56e85b492a728a415783c90545247e11482688f8321644338272863702d418d87c0816b2e445c980b50122285245ccc89193a247a0a8c1511172287a4a8c6971acd253e510886108ca14224a6c397055e111c53a838c92972334456494984fe0214137494795260e22296c5db0bba082218dc31b016614b45df472194422144245471d8e3a1c8427349458242049c1bd4119823a04641bd494385f6)))) (q (q (ReplayFast.packedGroup 6 0x1a7423f88010316068c3d2845a837f251439e41bd88d20de42dd419d94361744502838b014a1ccc2fa8468827314b40ad813912f60e341c086148317174434e86c682b70dbc4d3408f80260d8c17083408027288c50d868503760d8c5128a55134215c429084d115c2049408a8a5101d60de400987a302ba05442e88235143a16c40c582a08027288c0dd8a2506c6295450d8571134214842688ae1144e0494342811514a203ac1bc801301561194417855106de11342d84013837628941b18a55143615c44d0852109a22b8409286850026284c093819d03ca285400a804f00a20df41b2808f0986056c50e419d94a604843df418b88c6201a0aeca230f46166c0ea80eb14362684089851501a2201c0ec818b034a0a8450e83eb10ee0e4c1bf89d10b29056e2e8869d082d004e51281bb06c6295450d8571134214842688ae1144e04940098a2503760d8c52a8a1b0ae2268429084d115c20494511868502b6288c3d18851144a06ec1b18a55143615c44d0852109a22b8451386f7009e05744288a1b144628944d087a30e720d8c52a85710a4213445708a2702a2058c28a81d914a61df40aa80eb0b36034450e837903aa062c0d983eb107609141c9415d8efa294407584690469056e1b2815b143a00bc50a887909821a7428b415b90a2286c5118a2513421e8c39c8a550ae214842688ae1144e04943428365042228741df85d10ff61df407580d106f206941f5401380261df44134013942606ec0df8a2503760d8c52a8a1b0ae2268429084d115c2289c0928a230d0a004c00a8225009e1cf41828365142a0efc50e898d08fe118c4258a1b144a1a1450e8a2308fe0d8c52a81251436289450e898d08c606ec2b889a10a4213445708a270e461df40ad80d101d606740ae80050fa606f20dfc98f143628944d0836314aa06ec2b884d10a422b84513823514a606fc4a2808b038e1d142fd838507460a141d283a08a2f11fc28b498f9a8e28941b18a55143615c44d0852109a22b8451381251c52385451184cf1b561a1463e81510226263a4e0c1510e4619a24c7cdd50c7e2ea418d8621010e322c2e28a130ae20d8c52a8e751c921c8c529877d197e00fc0aa8c2f01d60cb44468a1d1926094c4128d951942321c31d88b5138122c6391858e909717ec3be83b701a2069443d41bd838e06f2242c12714010bae2ae848501e20baa3adc5bf04c51d3601781bb06c60a54529804f04222a8c1b183fb0fee0d0234dca1d0326059a274c253097313544e2440d8d32163a07dc0fb114103be20684e901de213a06ec69b0972118406e47438502281a255c4ab09fd17ae2f585f7158e2872108c2110e221e4c3ab430394461e8c50a80850b6621ec40c8069016e02fc0c6819306e628741188303108a06b239ec1f70eb5164e21b84070d950fb6512856d120616aa0cec3ed041e15b406840f3944611fc4dd85910d3a052c4f086d1082203cc39e8743033a116a0d1c5931446068c0a584c306f21d1420880f3050e1d32253c47b0b210c0e18184a71095145e018802f0a2d08d611a822f0709059e50e83af0202059a0b5ca1d075e05aa3f4cc87116226d2129c34d0fd225d211bc23704c501be34e825280d728544c7806b00de084252ac92b0681294e4268a009217242c71c4967942a049c0908205012a259a528ca25013a02942b680d10a41280609082048f37286c509826501560dba3cbcc7d190e280450d4065942a031403246698b7a2ad42c745ed9ab619cc3348d6f1ae21e6c6b387970d2e17b4527ccb30639232e1e88a288087031c02145d781660c6c5df88cb175110e62eb8abf0871278650e89bb13c127d634b89f4949b025c2b783a694970efc43d4265942612cc13246c18d822872524c6990bf10a9e1538a2892af284c5d48956929f2b644a74a479af619da4f4cdb513d1291650d86030a662582521c6df0e9d1d7e388875f0ead29066ad835f134928fe55b858e947b0a0413947bf81160df2328c279051e09ba186cc87116907ce3df8650839f07cc0e7423984720c3224dc59315a2126a0b0c161143528ee1cf897a9473049c1be4a33934226562318994822f045c0d6848a892b130424a4a319b921a5204cc085013128be3838d66945b372c34a4a1182aa014a0b0c4650d0e0582507c617066d1ce640c8738941b085c26c4a0b82da083a224caaf0891282636588850411281e04a8098939f23144e749d388ae25f44e94a058ba21d241c54a038cca0e2a500c5cf05d927fe0aa839c93fb1b5c2f243a78ba21d24302433b82da0de2190c3210675026e51383a7013527a66e68dc9119a27a2204c8b5136909965098861081209924fdca95070927e64a1821e8157286c2ed8687015527de059855293eb359c4f9cd7b12f927c66d5861693df086c13d827293db0dec0c840e197aa03845e949eb8d2a0d5a4f4c44f04991a4e70a869293cf351c2ab45c7944e26ec37a85c693af36ec6e645578aae0d7c4e149c7898a1f62390c8510e4216ee55585ba88a712bc229480b9c720c9c71d41cf844a073a328c20f06f21292198c65106610aee15d83308cc31944330432d8576198211cc23906590c8611c83208cef202c33b497f901636924bec80b1b450bd617a897e810f021c4bf431d999a0c724bacc6312f921a61738868929b275c51548f18986) (q (ReplayFast.packedGroup 6 0x26ec2f440f383ee03cc50a88cb052a09a4261873d0e1a286a149c7f70681087e509811501dd06ce51286fb086503ce07982af144a0adc5138a1b025b26841d040f381e6254c0968a130952288c0fb88cb022a0d8c0928013144a29544a28a1b015615c4417818b02b6287436b800f0366289a096c0f312a6286c34281f7119604540968363024a004c5128a550ae22684075821f143628944d08a231196281429a881507d60efc4a28304843f28744a2800f095504e62cc8a1b144a268428684d103561b5c06884750226118c32b86670a5a1414058811b0a3d03ce14c81f7119604e408a8c2f0522021c0058a23099e36ac1b181c71a8e04b40928e751baa004c50d8c7d191617147248723068232fc4a28343068e0cb41d1873d060a094c5de8293190e328c1cd80f3107e003c4bd8d951c4e0e4416f80e11c2e165464e85cf192a208c10f818a81e7351c6178291010e31f464589450746094c6438ca30736272434b81f7060a0efc39e800b0b8a0cb450d86851446133c6d58dd5143a22d42e8818b136a085407984c31a9e22343a28d95050e0d5470b86df0ae203ac0de4299942612a43868a1a843f12a45d44215943615ac2cd816d071506962b58a04827304e451286df14460d8c0fb88cb038e04b4092801314361a144d085710366289c0e786c514a603ac528894501160de414c87448273284c254870d143504b650d85b1025a254c465822903ee0c1451187a5099e36ac1d18621010e04b408a8c2f04a6323463e8c8719460e6c00585c506c639d46ea80131a8e19840d28e490e460d041a382150746188404381f7022a30bc1298c8d18fa321c651839b197e272434b83470686002c2e28661060a0a4c39e8bbd099e286c73a8dd500261a7423f818b098612a425f888d175204e46ca839105be0b440708e171c72208c3cb89b51a9e087c1aa8e270aba273210aca1d192a25ec41f855d193a0b7c6ca8e271c2e16520d2c8cb04520e8c310808703ee04b408a8c2f04a6323463e8c8719460e6c00585c51a8e19841b181c7060a0efc51187a5099e36ac0928e751baa004c0d28e170b76288c3d28a1b0a36288c1b188cb03ee049409681150f4a08a418283bf038e069470b8a1b1cea0ffc0c5845b042a145c23842159446286c2e888cb074618840438c2f04a6323463e8c8719460e6c00585c51a8e19842678dab0d0a3754261867108b6223465f84710aca36544e4838b0d2e183c45a89b50429146e513851b08b6062a2ddca1d192a25ec41f8c9d072a36542ae8e270b2916c650984a90e19003e00789ff09091656149828d03ee0d8c7248723068232fc1a182d1139205dc71c869713f115760fb800f13fe121228dc58108e1145e2c08e28842b392410f41a59446286c34286df045e26842b885db08e2044c46480eb0d7e201c0688a27042a0a840d28a1d08fe21ea219ca250d7e16a44b18432825b0d8c0fb88cb144a29540928a230f4a1ea450d8571025a045428b8a251436232c0fb89a10452004c140826b0116294c0e784aa8a2f284c0558516825b289450d857113421a1451187a506c6232c52a8229024a004c36f879b11f614841828a27077e003c3628485045e209c4ff812d131e2874089847f1095145e417820889570e8451343a381660c6c5de873d174d0e86512892711f50e4e28d8ab50a310dfe430841307f50cee345833a86cb289c08088a086771b842de42e18282082a16ec7e312521922142c81306f210442554235886e25da117c6850ae2265c0ad4013802628aa108c983016d004e0fb801283cb23dc2ef41d9824628fc36341bf92f6023c50e41b3944a29544d0857111f1004e00982af144a286c2b882b50376268449384d080270f24009419d898a1de2035c38b0b3603ac19d404f943628944d0892711f615c42908a230f46214439c868514a203ac2cc80d106f2102c0d9815d0e2e14b2009c3630026013c53e834080a3289c71483ff0fd9013e092804f1436068c511804f06c6071c42887a3143606ec035856b0aca06fc028822f14a61c8410b8819033906fe50d806b0aca15ac0098363009e0d0416e897b143a0d8c0e3885114461e8c0dd8801011e285414a80850e9a1d7c40182170bd2067439041a39426119415e419d894606b2047c4c1031501ae08a8363038e286c34280eb128a004c1b1834105ba013c4288a230f46286c342806b0982062c50e897a80d728540178a15143606ec14a8085100606f40ce823100d62872027c01312a6004c0928115143606ec1b181c7009e209c2b28341128a0b74478870d037e0c141df81a312f5013e509808f1c2e31f40098115185e2ea418d8253190e375450d81bb06c6076450980131446286c1b1800100a21cf450a804f06820b7409c84bf031628744bd404f9426014439e8a15002600045118a1b06c60d0416982dd009e1594351815a809f014439e8a15009e000408a8a2314361a141b18599081614b40ad855d02060c1c4f0897a83b306fc50a8e490682294c391894505ba022c65f8305111a1d141df828703b215940d1897a83b3351c63e8c2f0522021c6458ca30736272434b863f0b8a198450d868501d61664205897b1b2a351c51184cf1b56286c50e88b50ba220040ce89b50c2a0dbc6a785811cea0d520eac5db119d071e3fb8340834728545118a1d0ba2) (ReplayFast.packedGroup 6 0xadc5144287850e2032142c6ef0d9109ee15b88a484f3315c62c8a190fd60b8211ac0690a1e02da117c14709fd087e51186f512f108461578a2a83e71bd4440877e839307dc31741b39c5238747168e430c3e0c8419f855f00a21a4c71f41af8b4e16943a7412d825a28920c5c4c1036505be4938a42801f07dc0078a2a82bb284c430841309c9013e38887d8801f286c0078a130e1a0f244a288f08083219c139401387921cf2007c945001e013c020815d024a004c0b78a1b0ba2287451187a3142a064c2ed85dd094600bc428811502a20abc1b183c9052a062c4b48967038e28ec000872f086611a20b7c8510982286c2ed85dd0946288c3d1898680271a1450d400f822a30bc148808700160f244a283a304a632342e283050e7a285451184cf1b5637540918cbf024a04840ae815100820abc0098363038e286c2e885db1cea25a41c28a1d192a191c6ca8395001e272463e8e270662321c64e816f011a00041178e1712a6351c2ca416f82ba286c2e88c95022a30bc1e489450746094c02082af02a2048c39e8a15024a0e1463e8c87193a0a440438c8d0c8e002c2e28cbf13920cc40098a1d001e389c513839512d2365473a85db02de0d8c0e383051446133c6d58dd50242049c1be87451a8e0a1c0e486df045e15c43d28895035d072670b859482df1a1450d415d809e05740b78a130d1612dc09287230b7906fe37b83d2809b0134172416f837e285402783c900820494042829514361a140b780cd055e0454017815d06c607644a282f9031606344018843108e20e44c881c700d21cbc10a81c9144507463d38210839311a40de8a3b15561b640f98a1c837f0574260804f05f2286a0b7ca15005e05bc4c182c682bb0f24092804f02ba1a1450d41af9342232439c848b102a03420aec12302ba19a450a416b896e12820b3c381144505764a2815d0e7a284a0aec94511e21282020ca2b024a289450d89a100820adc1d08a26808307240df815d035e28541e48a1b0ba228740c98151144a26842b883630dbe0e842908a270542288c226816b02ce066c5198041064d05765128a1b134215c434283630226074440e80eb042a083c36e852115c2286c4d0811301a207040ae41d194361a14512855108ca284c0d78a150792251439e41bf944a0d8c0df83c914a907265128363079229520dfca25143626842b886df09a106ce34e867e835f286c51583c9144a2684342804f0742289c09289c1035e28744a2839c835f1a742e888b0802b004400a8a5283170a044a2809880130664004417b82f611243964185811a09aa09cc45d0aa1045e3f18929041d03ce34285710b35038637980ea81bb118c1d340c38d32098a05ccc451899013e5158945009e0abc51282b7144e03cc4208837107a211455b89d513a2030c02782af144a249c02782c5058602341578a25056e289c15a80f3108220dc42281f7119602e414a874310061b7c1f686fb022d02e607988451082013c15a82b7144e0abc5128a2313fa02e40938a0d0de502e602782af022a0ad405c40c394261a2c06e8927055e289415a850d0ada0abc5128115056e289c16182b5144627f40618a130d16149c27581b28187285401782950dea030c50e819312cd030e5118a130d16114c4dd82990de603bc32440b9942a289450d86850ae204e2027c0f303ee232c55b8845107a20dc42083630526013c0928a130d16045405c8953144a030c5298217128a04840c28a0704f603820c2ca23042e232c1b18125156e284c3458a25043e04541498013142a0d54275800f144e0e0c0d985930fb9038650d80ab0ae2268441788910611030e092811514261a2c05c8953144a000450d84650ae220bc29685508173284c3b284131152118421b84ff034e23d2027c0f303ee232c4e889d5156e211441e883710820d8c14987230682038405c8a53128a0264140827904fe021414a802f022a030c51181250dbe286c02786850ae21c8416f806b02a20e12061ca250686286c0d788cb06820d0c03a8ab7037e062c1c88a1d030a284403380c2835f06bc50d8685144602144a28115024a174410a81d902e206341f58991058e1bd4034803d0192289c1d485fb07560c420d7ca1d0326259a061c0a1018502e60fb894501320a0414a802f022a04940098001039e07445138a230172004c51181f7035e07240e88363024a1b7c11a82df06a60e341c08302846b1b7c02740b9944a0d4c50d84330d0a05c41f583c3017228720b8c817050903860798723197e07dc4658363022a30bc148808700162ef40598253191a17141cd8a2512a6351c1968341068e0d0c70b8a15128a048414981251c9239d44208837107a211455b8013144636ac267835314a6286c63e81bf03160e7c1c882d1072e287464a86470f6e38e46ca800f02aa272471385fb0d2e0eb407082351752208c45c8601136a353c2a18d6912fa198c6dc84570d06373419586a710fa390471888a70d2a37246da8d9f0aae25840b88177051a02342f042358d0a1194209823486a7288c0fb8001039e0744513846706a628744bd883f073e1edc50d86850866083c20180eb0aca056a219c50314350e6e1b180f3119607dc4a2835512f6004c1a082df12f60e7c0078a270742286a1a9c35314450d5650a8a1d011e286a079c0f3044a089c52942999446))) (q (ReplayFast.packedGroup 6 0xfba295c9030a552656509845f0579263e11184d880f7285c03d8077124e102c397444b876e112a321c0a50c85262e1148384914b0adc4524149914e052205cc0b91389261e1d489c8887310e4513495d943626743fd45e1943626842f044ab942a2574255899093071aec0c840c3943a112434f80c28e1306f450d45e19436177438442498bc20922441c8831b81224e51186f5112519be13f81848cc7198c33788bf1acd19a64408a228aa731f41d445238636154a24ec47f1102148a0ffc68708ca268433440e38f1e1e340ff849d01c525e60b387fa92c707ec0fe88fa92bb00bc14a899092b31c543644937877226ac3e8492b843610fa480ca250db624040ef47e9943a32540a78c7d197e1fa247dc25513ba1aec18647ed989a27122cbc9c9063a1fb465f41df8b2e28920ebc1df0386075c51b48f9854e1eba47bc69f0f4123d602c85ac91cf23e451248d9994232da46bcd5b06be272a3fcc9290ff1222e6a38697111513c623284f091a30edc44348cf89de22c2445ce151ab60d7c6b38673111510e635f84388ebf10743af48b9873e0e12095c12b0b690fe61fc85b491631a1c1bb425384a6285a073c0e70f111de634387788297287434e847f029522a650b84130b39129e3dc84a680c71a7403148a594560ebc22545c193da28aa09ec13d0b82285a44dc6db041d165e2cb8abd0b55224626c8a2a911735ec4e948838a0a370a210c95d084215ca1edc86107b521f6369852c86ef117c1bb4877942e1bcc42ac9270ae2209a3cbc01d0fc626dc13c4143828628d2303c45909cd0bb650b859f0b25094e2098598800b208c63e86010636094c3cb8a1b0c0e0bb40ba8573000a09e20eac1d514351d6e1e3875a9097249c290483b94361a1409c482f8326040409b46bd876e1af451547af8ac61eba0b5c12302d6287a414c5710e5d052671886a902912086560859c839b1dfc0e68786903b049c50c4811942a22040374691824628a227ec21b09f9143e509870d0d221194558815c82df102c0b741e58a1e0792407c07709461682406c477103220423fcc7e3111609e23fac2970fe110e621c8a268fdb053c186ca1b18fa0c323f5c15103211f7651186e710f5126e24d8a22800707e400182488fb3288c1bc86e70f460c4a3e1c73707711efe1db844a879f0f3c515821b0f6f28ac12a84468f4f28ac12a87348f372b343aa47799436117c42a475f8f220eea3a6c2c506f51d1615a82b08e87086c1e4850c8e8338546dd86830a2e273a28dcd9f1b761a0c46286a70a3621f239dc44f0dcb27c46e545a18b421b9239aca2b13f60e22399c1eb0aa11cbe50b86f30b311cb60078a168e43086c04c455f8abe1d5a38fca2b07921f520fac15302aa07d21dbc3b7144e26f451146f98e261be2230c4a908c2218429286fb88261a2c27846d791ae23441f146c987720eea17ac2f518ae021c1488c31185e29cc62c454b942a152c50944c994560f344ed4091942a0244264417182e2285a175c59f05d50f861f08a22886710cc50b40ef81de285a0dec1bd14410bee3d489c685db0bb417d432f852a0efc38f83e285db0cbc176439b873628a210ac215142d1ade3978a1686770cec50f469394a2285a33fca53145119a60528a4c862b281450d41098e221c540848268860721d418a41ff83fe0c0a13dc27b144d0a1644a82848caf2254276417b829a05ea00ac0151451013e3d1804e80df01bc50a4649822a28a2319c7a90e8118be4ff8a2a8c1f265451045fb946628822fcc7a5134514d61538936889728ac22585fa8447088c29a4449943a11242fc4235831a08d21c9c39314290c7e18f8a1e857f19a450f41cf857e073a180c7a90d6d02061438080849309246e0428d879207b44f74109879228a200bc01b002e09e2083ca27051a0a82030c1070212193c33385f280af015c03083008c13289470b86088beb1c8451044b187de12c41dd4563945229bc1a0452b8ac6178a0b3c1670a55179650d852d0a1a160a2f0c23103f1177e35a89068aaf07dc2ab45c98b9213fa18ac3bf11020c5413845bb8e760ee439a810c8b6306ec11d42499b86007c12441c1838216d22d3c115142d169635a8430845f08bc50d4595873e14522c9ca170aca209a0e5ca2104fe016411d41b18362072a2afcaa10ea508be22f8576827704ec117455d944626ec23b887a8aaf09fc4ac4555824228a22a8ca2906920abc158420591b2081229ac0591421149e46583408a3f28743d085d10d81146e7208e31114e233428bc6eb1b9d04e609c8a1a8a1f24ac3fa450d873e25ea282c821105228da281c1670bf513b636a85e48627288c43a83ea81f7289c105831301f513ae44d846a89d3372c22744bf83e21f0c2c1404b89da288a024c049009604da255c0310efd114e3de83b88633063418c4403943a1a7440741638226058c10743c38e2224d21d6c6211432311462684e88753321c3238ca30c750e8e50d869113150e861348305095a284a1cdc00f022a285a1cac46510c21fe2137c3bf10f209ba176c31b0c4231344e28c890aaa0bb450d41499c82153c0a4409984fe02621c8ca19142e045451443838fca1aca1c0c45d0fc90d563c888e686a7285c08a8a18864f220c71c4309942a2efc4028558860718cc07142e19a8e29020a4c61f02920cfc4658320851b) (q (ReplayFast.packedGroup 6 0xf2408a84850242251450b821701a605bc36548698e162862419c833143e28a40918a188817102c1d645a3924e15c420880e50b4520ce50d8a29112a20cc46f882e90671b2c41988c7142d20ce493840b118e0eb2417ca230f72224a414ca2906ba2862411c47d1125208620988590ea1207e64e8a4e87070e0c10440b3816625d462289f690331c945104131869a125c0988c2e8e4b1b7c4d0894f0e491dfe31f877e8f131f6404385c508421e2208fc753023d203e6be897c901335f44bf46779afa19da383cd7b12fd198e38386628ffb1c1c6b446978d2e198a3fcc6971ad10c7665a831c8fc332d44da42f585ea322a3efc2f51919002e17a800a810f021c64647d9810e002a2e7c8230b9d18064118600869b208c644431b86360d32310c31b0c4102ce059834c854f1fdc15383408dd3249c37440d39066034a0f2c1e51449018607f806083b304a40ec43e18c520f823e4c98314551cce3998a2881df03bc50942fb8e220bea119c85d046506661a481988f8f0454514452b912e14aa3d6c82f14311e764588a128d1326743444633814a1f6203cc079101d12462488a1485d711dc17544a7944621e425342858e1e0a120bdc17b143917562ea86328c87025c32146e98ae21afc36f89a11191195e38b863b8f6a195a2ebc1ed079228e21d6ca170d0a20a215dccbf188a0bd450e8c930dd2175c15d83ad0c751e6e14887ec8eff17143bf478993920aea3bfc987057518ee31d89c88ea702cc3104421943a324c29988d882eb05d400b8929084118ee6468ca10c751cb650a8bbf100a047a374cc93143a002c32285c50a6631fc64545a38b46285a2d3c00f0b4d06be31881af127517666ad8d630bb1182670b867b118a1e74304442f885e288a372c069076e126a119c78d0a7a08ca367c91d142d1b0e0fb895a85cf0b9c49e886887df0fbc51b89310f111ace08a8a188217045439640e781ce042a320c485143113ae16383bf09d518de50d8a170d0a15ac1c5816d0b710df60f6837c8c2b151405f45ab87721e6c49b41998fee0d2c49e83fa831306240cc86368a7f151429f87b28acf186440f45438fc624a43d944a580520302223c1231431051e50c81471432064c3e443df914a28aa192c58f156e105a18ccdab1446385c6d08db51b9e0cac3048695061e133c6e4430f9b2e1864372430d81f20f7a0cfc8950d66067c3d640e781ce1dfa175c4630c562064252427d9426104c0864277943a174434e86c284e338e471d891b064a1fe450b81318fbe286201bc133026202da015c02b006e02ea12bc11514310786343846512ed070e7148db90d06373c46288cd049a229c22787631b921f840fc41a990c20d52069c28710c220245094083943206a438a81f70772078404185ab042e1c540fb81ed077223944d188d514320eec4748ad301a6106c08a8a1704ae070c10b87c70f5a08242388a1a8387288c2d981c306dd095e31886d3041211c450d41e18f121bd451141a98246287a069c20f0db2172c1bc8a228107288404180d3089a286a069ca190246287a041ca1903c216ac00881fd14420d84542862f1432048c38a81f7077223940d488e9061a07dc38a85670b56288400881fd06c2034c0d48ad311d20ee447289a311aa0eec0188a851446020c1798480810718545df80b3075a024c50c8115142e392419c801103fa28841b08d97042e0aa40f681f707720d7c6ad8d4703f62a1438a8a2b088e10fc30e8397007600f41d58a1b05d60824138826104ae375411f823b0376020c13b89270762257a13bc447188a0bd40058c8d0b8a385c17482771b86000c3fe8319009109de73a8a2b0d76095465f8a1b18fa0cb464383a90ce622d44e48457136a1a5c6a785431ac625f44e1867b1b3e23146dd8dcd119a229c4c28e1b089e1bac6e44271822a285c342812503da2a1438a80b7031a06240ec827112920a1c13b827d142618c451a84130c8206ec1878750861b285430a8a2283c3048c50f41c388e2286a0d4c3b90f121bd451140d38b56159c38a81f714320ee41dd841b041e1b3c4108d9703da07dc1af8d5b1a8e32fc50e87150776107c5df80b3075a324c62282f5191a328431d89c90d2e359c6bd897d00161714196867308ae392449889330dd202c420d80d311aa286450e801103fa28841b08d9703da07dc1af8d5b1a8e1c5450d830d05f21b1c4da86991a9e358c4e18d9f1b761a0c28b81c3150a06a436d8e1706560784420831283c306a46e18dd5119a229c6d58db51b92113c70d89851ce9070e3a987550b96078414381c3093e075c47b86e30481208608a8a168dc707c415245ab943207ec2424567943207ec24289a70e2a07dc1dc89a311aa159c2d586e3143516ae38a81f703da0ee446a89a30ace178c5128a19150a222445d85ab124e236c50b45a39042168a472c8e511d61e224d3c227145522ee1cf81bb1176072c11d8a13050e24da4afc20f093e172a444c39f00761cd22b3ca25134e1c540fb8a190772268c46a83bb03f6222420d8485042e159c50b8115143122261078a25134e0ee450c871503ee268c51286db12be045450b4567944a159c44449ab9baa113a444c8890daa08224d3cabd1435127e24f8a229347238446e878891b7045451448d591b623543c44997943a019c34dc6fd0d35038e50e80e31492) (ReplayFast.packedGroup 6 0xb9c174803d036e012405b846b077e06e2049c21b14521a1c1298a25055e1f5450e869d142a127c1af8c450016144c3a98c4d06d61f7c2e289531a8e108433089690b2e1a5c01c8d5b12a2291c34f869909020edc1cb8e171cea392450b84131b56288c407843703f2039c0fd81fd12c60f3c6a7831f1ac6270c4048093144621d4410884108a5024e6ea86090402024c24242018826288c37a823d10ca2174040820d07de389c100808308ee0fe217fc1fb142a18244f28dd50d6a0254130803d016d06e61b981b9010509f6420826704c208d4449413d98fa385c5128a17012e02742b587e30c6e23042dc84511b2e04f44b08d9f026e0b8418c814905fe389a11eca230dea1d443a78761077206ec23b855d0ffa08f2106c85910c221946ea853d0a35039e10d84130d0e157c1f483fd0826288c34383e90c7210ec3a7827d01ce1ddc0dd876f0f4611dc106823c8abf104c52f80850f8209f224fca1708261a1c38a8711056209cc3fb886704fe0bb430344538eba114a106c49f12a900e651587750ece285c3438a29001e212c00a8a2104360d8c0fb8413055e254c1cb8127038e1d442af886707d21f040dd820d047600e4102484b944a178412945bf83be0e7c2d845bd811a22320bec4c302fa16f2205cc7d07510eae034821e808323c402042898b7e07e2004c3ab052e0022019ca21051201640194213945e084a0bac94302ea102a419cd4f0ad9010602084e6905328ec4bd839706d91e5e24b879706991e4e4e4869712a2115c30489f31ade1e4c6b8415b883e056a407c0e501b213fa123c83f0e8616a40d58162828737046e18249049e091c0a147fd893e16d22dfc5bf11051eee2d481ab02c5167607280d90b39144e5df8513177916167138a271b2e356c6b189c30a36161471c8e3b05c2244c4888549148915b63fe856c8d1b15ac36744f190c213c2303c6070fc914f671c8e3b121614f4487868c8f3b035c2ac47798da606a21eec3dd0b261b8218ecc95193a2874527831d02ea31f42284759881605d44a1451b9b2e146a29bc0e5142e1bcc29b453d864e11bc22f853d0df50d5635b80e506aa1fdc36781bb1231094e50b857104a5036e06d80d909e112964f281ea837322f43ce40358d5a0f02019ca2103720e5c11d401b8d3e1a644cd40198036006450a8373010a1292012c025006a02ea010c021006602ea38fca231b56133c6da8dcd1b9227aa384ca231b56133c50746d9879220fa1d2ca231442083c36c8708842727cc109880e84870eac1d28a34829318642b38dcf0d2a0cac0a4423d8486223c11e8a1303e2219c34384e6803b007413c4719884231fc1d4456394520d8c2b144f18d0e13c2378c39712f51a6e3bc8a1a8d17082445586f1110919de50b868501d6058a247c84b1449122e34286a303aa08221caca23072a16cc2478a13077e21d44358a151292122a334c4c304d512664678a1284fb09f424c440192c205d420045678ace0c3a305c5e1063d17fe34e88f28bd70e7c39a45e182522862293c1ed1479047e402811f06d627245278cbf193a0444617834c86b707dc1ad85268b93291c25386768117022c3a5456d93e6203c253c8bf1ac5111e713876284a7285c493825286370c6c4ba8c450a4509b61df85ff151a09b2077ca2308fe03ba205cc7d0816286a0e1c679118a38a44f98db9038637346da88cd1b3e229c4e187631ac609c46a7845113b110be217820e8817250c3f08533192a1142203c60b1b690e261cf838888070854089820f0d7e264a1fdc4110b910eb64b0827908a10e8622780031b910dae4e284d501650c3622884d50c01073e49387ba81fb0ac4362870b0fee0eb450f40cf9452033c3ca8a18819f288c51480fd019e28ac44a8a19039e1b2c50d8115053b285c493840a839f01a423e847b143a1a6c50a40fd81fa1b1450c40fd942e28a451580fd128a286207ec0cf053a03dc07e8a2914560f2415a8a2308fa28741d781cf050e287a14eca2914560f2415a829d06ba286214ec563053a287c50d8a170ae21b2c342807a853b1c2c50c4287871a286c1cf85711131073e3858a1882df1a7450c870b143d03ce0798a16820b129c36540d3810e191a067ca2914560f245148105019e28840698a1511c2237c334887a820b111c50f40ef9446220443d40cf81a628544148a291456238c46f82b50436286c201839d0dfa158c50b8a29056a237c47180d3142a286c2268a2b0436100c4bd86850ae20dac38f850d1052238444b88dd0ac61ebc1a08a551432049c3e488e70376073c334859901ea1c642c880cf0619034e4148a2914560ad441983c910d2287c06985630f5e0d0450b87f707f620cc0698a2914560f240b7822504e60a1c41482b506821fdc2b18a170f5e21a450f88e111be225c511887b077e0c141d08a130d1603bc0828a170d1615b421b829d080e05b42f086ca820b0de424d836f080e04342b087590ec204120b7ca29145620cc06988e111be05bc50c43fb94420a3410d8273050e09fc509868b0826094c45983fa82df292c1e48485128a024c13440d3945207b40fe81fb0e2a21a450f8a2b0792238c46f82b502de238446f887b01a628620b7ca2104361f2450d8a1d0bd628643158629022a12140948083142e024c04089270d0a1adc3e840d3945207b40fd87151456))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc1e48a28816f28ac09d80bb096612bc51380b7144a1b2c51180ab070502de5148a23016e045450b40b78036289c05b8a1d0ba207a409d80bb13761cdc1dc8a29055e254c25788610d0e104c06687550f661b4c37085650f8e14da05bca2902b628a4157813b08ca1a1c05b81d504560abc0fe837b021d075615887f706960bb205bc0bb095e00c4513813b14520abc06684130db2254c25484c3144628540c984b310c21194370836f0da617e4269898903321d5451d87450ec2097437e80b7075617f20adc115142d043e51d81d4819b28a438a870f0fca0ac437985650fee0d2c41340c18b4e28a205dc0bb143a174400d86c7145102ee514820d145604ec5138a2301760304511813b01760c04552841f145221842328a27055e03340a885db0a5a0dbc3f286d30bf226240cc874512f60e1c0fe821f021e13dc37d8a16819b28a400d86c6818328940cf80ab02b502ee5148687042228a409d8a27006208b40a88233047a2854042886108ca1bec06680bb01820efc034821f128a251a11ec115142d08ce3868115142d08b6514801b0d8d08461008a24841b0f2451542018bc2045412941b98d9a24044688388827728ac09d83c9145104ee09d84af0bba006c3638a28827706e409d41e9943a26ec06f41b9945204543438a17024a094a0c3c15112d504ee5108a25027605444b48a2882b3028c24c413b827628aa0abc7a1089104ee5138a23003628845128a290372392409d8dd51b56086c1cb82af12a608344bd8481076e037c39b8115144228941cb82af043625ec50e8533192612a45df87530fb219144b48e751a8e0d7c6ad8e171b2e1a1c50b8c2f0166021c21085970cc21a5c4a8845713e636e434188c5030e311410081e909862894157866d02b2055c2d2835483d332fc0f48ba709ae04941aa420d9452006c3634201942e1a1c38787e50aca14da0f4c9f70166365c6ad8d47143a14cc649800b0c8a0cb433984571c2e28947138a270f2e10246a788331ac6270c28d846f0b5e24a400f85848373072436341879c4e289c0fc846f137104ee5118a270276176c2518187145218ec08a8876830f288409d8a2b0ba2287451286d91451024e51389030afa14ac049848882831ed4142413d8e2e1ed4276413b80361a1c0ec8a28826f0d3426a849681ab049c4c74093876e0e2200dc01b02a2174450e8a29012627940938a2b056e0f242e040938126285c08a8a288127289c514801b1456195404983c910c211940a8818d0d0e00c43b286fb025a13ec50a80cd010a11ac1638069077e087c4a2894681271a1c00d86530ba228745158a2914421b64512811504a5006e515801b079228a200dc01b022a28a2024c6e70b9500e60fb85628037288c0c68031142e104c5148039144221843928a250036196c32c80d50b3e091438684f106de061c27d8a15010a033423582c700d20efc10882c105461bcc3f283f70dda21ec2db81e904c5006e511803914421c945128861142e1a1c515801b01ca036c36784af0aca254c37087e50ef1006e511803914421c945128a2914560abc4308465142e104c343801b0092285c2098636809304dc115856505da254c3fb82b10e2a07f44c0837b03aa0c54049401b944600e45108725144a28a451582af10c2119450b8413031a00c438684f109f6285404280cd08d60b1c03483bf0582006c50b84130c6d006e1bc80490fee248c15889530e2a09743d9823302360a9400d80928093063427d8031142a021406682c7077e11ac0348a23007228843928a25145621842328a1708261a1c17687e512a626041bf83fd009216da09bc4b31442218437080e786de1b4c0de409394762872024c7cb07e100e65158a290072356c6228513142e104c6d58a2300161d4c626836b0fbe1714343821b1c9239d402484c3096e12bc32e865f0cb21c6c6ea8cbf04a6351c512832d072e1f544b48481143a324c210859712a2039c1af80391ab6311400585130ea631341b587df0b8a351c1968673148e1a7c34c853314521a1c1298a25055e385c7248c2f13ee285c2098dab1446063401887f7124624b415888830e2a258c33c8d4f118a358c4e188091b72373409e88cd114e206c70d844f1b9236d46cf8d9708ca2184131898110a60d54049820e81cf0bb4407843701ce0d7c01c8d5b0092197c65f8c450016144c3a98c4d06d61f7c2e28a29043612dc261871b1a8e0cb433986870cb2094c51287d5084225a42cb8951148e12041db8a1d072e0abc70b8dd5095e39d47248a17082636ac511818d00620bb4407882709fe10dc37087e501e207e41ed84230cf2365c11684770c5623144f985f71b72040c6e68137119a04ec0a088a70666216c22340e78dc21f940fc83db1b2e1e4a049c8710465012651485e11cea392410d8a290072356c6228513185e27dc50b841306be36ac511800b0ea631341b587df0b8a0634343803104a6289470b82af072e254c3ea89690902351c50e8c930842165c1db85330d3a1a6434f866112a21a5c50a8a47093e024c3fb8923125a0ac444181fb03fa258c33c83cf1a9e32fc18f8d63138620246dc8dcd065604f417f827d009237540728355119a1b3c42e88a701e20c9c3b182e905e6389a024c1fb142a0edc70b8a25031a1a1c29e827d1baa233445387631c4e279417986b5012a) (q (ReplayFast.packedGroup 6 0x28a206cca1d029a056c51187a310ea15c43428921062a01de07280d900ed056e08a8a28829b28a408a8a16827f054441d410590ae1a22081cc7d0ae903e604385530b2d027e15583971256200404f40ef9b5615b46cf8db90e3e27a206dc7631c2a229a061c8cd1cea26ba04dc09b0e921a742e882770d8210e423c8530813f0dd43ee87488127288c4dd86f50f5211f44978299013e1d842b04077942e1a14092884e80bf17fc50a40499452012408a80768093288c024805f144e067c08a8a170d0a15c403d852d1076285c2b8868500f614b449389a10de61b2c201407f8d961ba203bc5a3142d017e03b805f1442284c03f8085044616242ef407f942a288c08a807700be284c510827f04360124513807f05860b1419e818480ff285c2b8868500f6249c2ce8a2104fe086c18186f50ae2249c34287430896086c4b488e70daa14b42f282470d9611ec07c859080ef288c08a8d9706be288410d805f142601dc50a80131ab60a346a38c93143a14cc5d48bbf0c4201246228c4d06d6021c1848805026e23b408f895113e61f643228661193a17b422b8dd5142e30bc34289270ae216740028d4f1ac6270c6cf8a211cea25a4724874080ef012450e8a271376288410d85d1083a1a7444386db00ee045450b407784ee1afc493857112d201fc24782b51171017e51180c30092289c03b8841099a28844b4883d0436284c37a80930186012403b8841107a284c08a805e812728541118115142e1a1449385710b3a01ec296812709b2112c3a187bb0bca164407b86ca80bf285c2b889270d0a289c266841f0a5a107437a8a2112d209fc10d80db056a058c480839f0712017c1db868b0f7a024c10740db92d2112c3a181050f75030e50e8049144e01dc42084cd0c92285c34285710bce288c03d8209137611f44174077944601245138141018601dc08a829c8187030c50a80db1442284c1118049144e05042968115142e1a1449385710b3a049c17c8891098a1b2c12340db8092289c50e85d10282192450b85e7113e0be2061c049144e050420f84c10a5a0be203fca1d04ee174434e81b880bf115425e820f03e216c41f6404980be01fc46d8a170d0a249c2b8859d0382288c2998ba90c421f6446d8c2f0636021c2e28a2900be285c007835f0ae2249c3428c451ab601ec2ce807f1b2a1b7c4d082b706ba392450984cf01b603bc02f89a100fe236c50b86850ae2249c2ce85d11452030c4578048818706ac5d4862111b630bc18d80870842324c067805f0a66285c2b889270d0a31142918a2900f6167403f8d95056e284c06189a10dbe14842e8869d08fe2a940bd815b06f2140c11485fb085d030e50a8bbf05c6201408f8429069a15344a28a29142e003c1af8d5b17521884617831b010e10843ec85c5066219cc22b8c93193a36ac73a8e15099e14cc15b8e491426140c06187a31baa149c6a3895118fa070a061ca17124e268436f85710a4217443428103027e228c3768395102a0de43a483a7122e05340bd87d70186196c34441038a42285c34286930cee0de4373839481df1344464838312a60c5c2cf87c508e2351c15081031926108418388a10cc21bdc6d583b70ce603bc22b8a15177e19e408f895113e636e46e680051a9e358c4e18d9f0e3e36d46e486950ba239d433b824d0c6626aa0e0ca1d14460ebc4938a29056e0d740d5819b0bf6070408380cf0dd1070651482b705b225141c740059752284c4028c930009012636f87fb12760c541bc804883570ebc4d082b706ba066c2fd81a9019e1b320d4c6df13420f4c1b286f7100e18d41bc820f02df0ee42e5407f80be28a450988db142e1a1449385710b3a288c0b7827f04360c0c2b88685131a01fc18a416f943a0f7a03fc7d3124101f62f8898d0ff61f9c141405f94520adc510896b1446288410d85eb145211340d48a21145206ac5108a2907be28a45098a21043609fc46d8a170d0a0c0c2b8807b124e167415b87bf0bd611340ad82e3084a0d6402f807d02dd017e5148a210436033c2f5844d0852153421283591146044c45b807f00bd06ae50e83de8353236c0b1ca170d0a249c2b8859d0bc606ac0b1416f8226017c45b415b8d3a11fc0a58473041e1b6c37381c10a4104ee514844d04361c8c04c85e1142a05bc20b808f021f130c44640db88ba036c40a83a681b711743d4855a813307dc04c40bb85de24da055c687145202ac1008a248157288c087895310c202ec25780b714520adc3e38a17019a104c4c080ab0ba2006c34380db10c2104c4c082b706ba00041ed86d30bf2071c0d488e303fa25143a487c90891036e37085650a6e0c52055ca29143a02ac51482b706ba12a450a89530f8e285c4308413024a0f740e381fb132e1212055ca2501561b840008485128a18ba05dca23003628a409d8a29003602ec0a886c6817702dc51482b7017625143f540bb816e28a415b810f03360ebc1b8886101b6119434380bb06d904ee50e85d10d8d043e5118a21016e006c343821b021e28742e889bb03d21cdc09d84c3095212dc2578a1514520a340ad83e90102020a0adc1d5077228a415b821b0f8e10fc50b82f3082603343a886310b561fdc0ad41d5840228920adc1bb128104ee087801b143a17443638a28821f288405dc0b7075e086c343843f144a080451440b79456) (ReplayFast.packedGroup 6 0x83a02bca170ae21a1451483d306ca015c02d82b114aa143416a80f302261454403816d0a421b6c1074091942e15c44d080eb02a2100a01ac013145201240a88a13143a1a7404880db0122004c50e869d145201240a88a13083a107c04f8a2704ee1afc09085e1022a049c36387c5142e130c25d850108b615c41be86cb0d8210f437780350136189c3a483b90db6249c3e889311266036416440db8b4e1b1c0878a2081b3075c464409f943a14cc5d48621002631146268093010e01242a987d91926191407c8331154a107c20e8d5b01221a747248a2902a2284c511847f02f2048408a81270d8e251465f8a17185e130c25d84f50a0e148c1be8bd5177a04dc6a3840906be1a5c4a88a47013e09dc21e814d01062414510409f9ab6351c6a78d6312a20d7c4e1880902a228745ea8c2f197e37542998c93175203647148d471a9e287423f869d099e0bac33d88251b5636e473a8dcd01de23346ca8357013e036a06ccd971b3e36ec28b8c7d0d062334300835712c20b84187844f049a39d2049c4b9063502460098a29011e287203bc90d04f1010e50e85331926125c64e89d918fa114201ac7690ee610e2009ca290092284c50a8013006a1bf404289051442169c5098a15006a02140098a2900921bf44828d95175218845df872d06d6021c0a78cbf18fa1dfc1d4859702a6175c6a3869708ae28844d08c87100a39240a88d5b06be25444f98043022a28a2021ca17185e1a142b8883b124e255c2e7811300f616743ac82e31a9e109c2168d6309961ab44e180910086285c3428a1502a602142eb857100f6249c37e89051442053c0a88125027e105c2cd89710302079c1e0404380fe289a01ac0491426004c0aa8a15145200d40fa8043142e003c3908a20808728a408e88910ac500d60248013029e010c5df8ba914261884396836b010e31f41d48597197e1dfc6438a15100a39245148d5b0126285c61786850ae2173c3ac8663006a289c71384b500ee28846cb8457144639d407a8035144e284c0248013012601dc51188751442285c2b8868502a6055453a8a1514520544093873303d6035435d82210562143414380010fee079428a81130b3a1d1c06c40f59a8e0d7c03d8d4f1066358c62289c31b3e36ec34180b1192a180420082e102921b6470a40d98e5e10d43dc80f70342083a03bc035144e012400981510126285c2b8868502a605544d0883b0566044c3798a2300ee285c2b886851342044c51481270e6607ac44882b10fee03d42ce82150ac101de428892708660f0a01ac093142e15c43428a15002601240a9814f1452054401882b7024a0c9440e87ad006a01240098155145228540188093142e1a140a88125090a00043d685711342044c51180d9142e15c402481510d0a004c4d0811302aa28a450a80310f5a04941ae82b702a629d4252873300ee0ac452a80f50fb615840d440d98e22214449383fb08661eca01aca210442143428a81130c1a05fc51188750e22249c03d83fb0fb60b8c3bb842d03de00d2049c1151451010e5d48a13188a0c22009ca151452284c06c8043128a004a021cba90c422efc509872d06d6021c21087d90b8a01242cb8331142a287406c813b1a8e1a5c6ea8533192620147248d5b06be2544523817b144e050c50b8c2f0d0a15c449385e700f6167462280051a9e358c4e18809008628740a88a230126067c10440439b2e367c5118dab1b76145c6da80430d0623342278e75136105ee5098049142a287406c813b06be2ea43108bbf0e5a0dac04384210fb217142cb83311a8e1a5c6ad8951148e37542998c93100a39245148103197e1b1450b8c2f0d0a15c4493834d00f616742048c451a9e358c4e18809027e365c6cf8a231b5636ec28b8db5008631f434188cd089e18041ab87f312c20b8430b8e75130a38740b1c6230306005c124413f9a8e353c4938685010a37540a889a11446133c09f867b1cea05340778d95120e1c5403e414d819e179c1c1413b810a28a402385d681b303640a681631426287450b86851452003c09d8a2082c7285c342857100f6288c51380b11439056e6d58db4829b04545144143822a28a206cc0d91b2e356c0248bbf1752284c310872d06d6021c21085970066351c4a8835f13e61f642e283310d2e291c0a68927144615c43428a1d0a66324c50a88051c92050c08a8a28828730bc03d859d188a00146a78d631386367c6dd85170d0639d46d58db500861a541ab8103197e02c41268c7d016902c643a80b08207048c51440b58c020d7c6a38d5b12c202d417080170c2e092419b40b18bce1bd44dd88ab0b2211f450440439b920c3c12482e1002e040a019ca23029a15c43428a1d02b6050c5098a15100a2efc5d486210e5a0dac0ad8c2f069a03645108a29024e365c5118875029a356c04384210fb217140248597066228742998c931c9200c42aa82b706ba01dc0bc8221197e10246228c7d0cc6180422b89611aa217642b68d9f1b76145c3418dab1b6a05ec05880270e8e2a8c1af80331c2a0cac0f6800905620d141a782031cea010c0b185e70dea26ec06788ab07da0f940ef417b8d0a28a42f082b706a207b41584143944e179c4dd871100f618ec45588230411010e12481430085058e7148dc90d2a229c1268763066e09c417b8616806700cc399415b822a))) (q (ReplayFast.packedGroup 6 0x12a420a872709b6137426f85ab0c5202b2030c11d144628741e8807f1022193c33584c3142a220423f8393144e075c13f869d006a174451582b70436241c0fd81a5038a07740b3806107aa14e405380590909017e02f84a9098619ac327807f00e20a040f683d1098609ac4a28a2a80e3288436f8a23142a220450e847f07260c044d0869d144e0d741e885d114560adc09d87150e1e2b5c3f282930562251407e86c50ad203cc084826b0ef603740f7819700e201d41bc820f0dce172c1f18807122a078c0dc893908da1734039812f028a090c450413b9456288450a811513422874511888107a217440f781f480bf28844d08a150d3a288c23f88811022017c248807f09b6137426f81ff03c20de409d41dd942a287440884bb0986220423f83930d3a1744239825907aa1e1c3bd85390dda26a4053822b00b2177a0ebca1d142a1a7401a83d10ba207b436384c3120a28aa08eca2b022a047205dc3a309c602ea08ec085023a0efc0eb89450211075e50e8a170d0a15c401a83d1023a0efc4f18a211342075c49386df07620374511881900fe3654440887f15a239240a683790f66083c1dc81dd0b961e0c264891513be120c29a411d9c9228742998c93185e0a443ec864503ae285c49385710d0a289c15b835f1a8e356c1ae8e29006a37541e885d11446079423f81eb13421b7c26781e706fe36545d4831b010e1084330867308ae07bc0fa8715024a251438582731b5603ac65f828b01ba209410789c90fba39d40aa83b71b72047410141eb856e02141e88a21043609fc43681c483cb39240eb8a170d0a15c449383d1143a288c0f281e71b2a07ac2fd8125124203ac107814c83cb285c3428201006a0214510890703f607f41e88dab0436075c1af8d5b143a14cc6498c2f05221f643228d47177e02cc04384210cc219cc6cb84571c9220146ea8a231752255c08f834d02aa32740f242039c2a26fa0fac6df1342285c49385710d0a0ec406e801283df1fec50e41c5943a1a7450b85710d0a174451181a5002607142394013942e249c2b88685144607bc2ce801308261daa0f7c69d07aa03ac0d5866b093907ae51184cf03ae0d7c6ad8a1d0a66324c61782910fb219146a38bbf0166021c21086610ce60f4450b89270dbe0dfc5d4811f12a2291c0aa867b0d0a15c403d80351baa0dbc73a859f01d6311400280ef9a9e235c077414d9cea285c49386df06fe0d7c6ad8a1d0a66324c61782910fb219146a38bbf0166021c21086610ce61f8c622814c81bb028c06e41e787a2285c49386df13421a140428a1d0ba2086c13f886d076201f20f2cdb90d06365c5108d471c5239d463e830d13b2353c46b8d9f0a2e36d446686a5049a113c6e4830f1b82370c00f82e1105625844058cbf0a361edc70a41d7806a0f442938945145500d601a8a23022a287450b86850ae201ec0584035943a28ac1e881d7128a023c2d380351429075e08a8a1d03ca28740478a1d142e249c2b88685144628ac5138841106e20f41e88bbf03ae268436f873903be02941e141d78206311450e88490ba232fc0eb86c683cb023c50a41a5943a25e40a5414d9b562ea46a38a23099e30bc1488bbf0166021c2108a17143a14cc6498005029a06946a7815b13ce0b843fc85c901ee367c30c85670e1219ec6dc871f1b9e1a5412641df942e0adc1ae81ed0aa21ebc247892101a1075e6cb835f1ab630bc14880b30f1219cc22b8087084227244028a17124e15c43428a1d144628ac5138e491cea21144e889d5107a0f442e885331926196c34c82530d9e16640758ba900fe001414480490cf607546a38d4f11ae367c6dd851718fa043c4b082e1061e1a541ab824d1b5602d20eaca2104360adc0f68555024e1cfc1588787040e1bdc37382050e9216540e540ab8156004a0abca1d0ba2055a0e9c8750e221b220e2c1670225070e000852c83831e442ce87868373074c29a41ab942e104437f41a98f7e11cc0a583d4834b28544028bbf18fa15d20d0c5bf0b5101be50a84c100dd061650a81c50a2211d41c9415b943a324c299881e81b3385c5128e75145636846dd8dcd119a229c06c8e1b089e056c6e4418386be356c4a88a471c5228941ff8e171cea353c46b80f70a36133c6d58608830328ac10d86f081771a6c05d417f8fee0d2c413417b8dc21c320acc3490fee053a09ccbbf188a27da070c0b700fd016e09c80e100b505566a38d5b06be27d20a7c8510785047608e892706821c5449a414d8fc607fc24b8ba9061105261de8586828728544028bbf06120c3209fcd4f11ad04164e8810482771b7428440778fc624a403b4137942612a404e8158823b0b7c165838c821f0c8c18640f78e0e129c40440f597aa15145e940d990360f344c240a58d0a025c05281a48093356c5178048813f1a0420640918122269204dccab0c8632a2048c089012e19d203fc0131455015e16782cd039501261af89f2806b02645104013809200d40a98155002628a40a8841d083e015c51385e1022a049c50b84d9124e1a142b880f300b62884110850d0a2a044c0b686bf041e1b6c290894c80b7268434285711076044c03f405780261074024803502a6055453a8a2902a2040415b835d0bc204540938485142e1a142b88057019e249c07980911442088428681130a2a1afc0b688c90db6) (q (ReplayFast.packedGroup 6 0x288c00286f5006626840098a1d0ba2285c34285710bce067c493824500f608241b7847d08ba181431683e1125e104443f8871127d001608a80711b2a289c6ad8a230066133c0098a1d0ba214cc6498a17185e1a142b882910fb2191440c835f124e2ea418d8087084201bc6a386610ce6115c0398dd5024a048c72480eb057e36ac65f8bbf0cf2272462280051cea03ba039ca1d0066289c038806f142e004c4938d951342288c3d188510e221ac40a784950e5639240a6406f942e249c2b88685010a2684511828103da049407580dd00e61e8c43a806e80e7149c13687ab00dd01c613f821b00c2289c08a8033134228742e88a170d0a1b7c4938071142e15c43428a23124e1b7c13f821b060626842e887a310a21ce403783b100f901c614683b100f901be50b89270dbe077a019ca1d144200cc02f8a15011e01c202fc1f70e4228aa019ca2104fe28742e88a23006626ec51580ab04360c0c037811500bd01be50a806f102209dc0a584c312b2241a02fca23144209fc0198a2b043602ac50b805f00c31c54388827280bf1bd418183e3126615c43428a1d0ba20eec3c6852901c61a640538514806728ac0198a271442045415b8a23142a220450e869d08fe004c2e88a170d0a15c401a871503fa07b40fd892700c212a425d807f0a3206ac02f86f30b1e09540d44061942e249c2b886850436288c50a869d0ba2204428e85c300fe149426e84db09be095445481a70ea217ac0af405f843628544408a1d0d3a174437687870a52069405680ff077100d634285d1024a062c2218906806700cc03f8687040100ce5158115144200cc0308013010a017c01a81fb03fa1c545138073142e249c2b88685144609fc10d8303056e28742e8866d04aa03ac3df85eb0e6e1fec1ea4073943a285c34285d10252163a030cd97143a004c51080850066017c0f680350cbe32fc34e8bbf0ea63114626836b010e10844e4815506be356c15d867308ae36ac6dc86830c96196408a8a21006636ac6cb8a23143a021402f81ed177e1d4c6228c4d06d6021c21089c902aa36e41af8d471baa20147148d5b0a66324c50b8c2f04a615c44938ba901d600146a788d71b3e145c46683571cea31f40a1896105c20c3c30b844f0fe638c435781630365017e4828a2a806b28742e8801305f100ce46d8033143a174450b868503b100ce08a8033142e1a1450e869d185e249c6cb835f1ab614cc6498c45001619146a38bbf0ea631341b580870842198433984570d321a7c38881051446392401a8839096e197c32c86b7175232fc0798005023e0a246a780490cf6235c6cf8dbb0a2e2ea46cb88051cea31f4087896105c20c3c34a8357049a36ac05a4035943a004c2e882f8806728745158013022a285c3428125031600d402f801b0065017e50e8013144e288c515835d03da045450b82b714aa1a14092857100be211c385831e80bf166407588750ba2075201ac6850ba20762009ca1d00be01840398a1d00c2285401a83d100e209fc5118a1d00be26ec2e88061142a052c34e8277006a0f4444083b50026288c50e8061142a017c44083b5137617440a5869d04ee00d41e880830ede130c363401381c20fd440884c30cd60b6c4368a2b03ba004a039ca2108822852030c03507a228ac030873d044e089433f406187a2017c50e85d1144601cc51580ab099e268404289bb006a37542998c930dea01846ca8075188a002c32280cf1a8e206436f819f175218846268093010e108433081091b5611045df811f01b601cc02f8a1d14460f4432d865d0f8a17543f280ec81b707a439b80e30ac203f472480db055e39d444540db81b60efc136876d123e171c2bd8581070103f650e85d101c61bd41dd8785077e21fc43889310b1603f2084ca23006a017c03983d1143a174451580ab019e067c36f86f5010a26ec38a80ed03d21cdc071856107761e1443f8871126203f44a2808081fb28743ab875503b6101428f815708fa0f2a076ca1d1446067c51580ab0cb619743e285d5041216841c840cf945625142934075944600d402f807307a228742e88a2b01561bd415b807507a22514293407580ea288c0cf8a1d019e196c32e87c50baa0e0c3e3829c80eb038c07e8a1d0ba226ec39b81e901c6158436f871500ea1e0c43f8871126223a40ab892510be03b207ec0db077e251418240db925e0eec1f187e511f21f12030c6f5143a1744515808513760f4413f821b13c621b4181832f0f0e21ec2ae81e30f22038c30983d50c9a0182039ca2b143a288c01a83d1144209fc361807301c2017c37a80850ba2086c4f1886d06060cbc3c381e301c6288c37a83d101c209fc10d8303010a21b43c385290f1a17443268699014e1f1c06d40e3943a26ec0f487c281b7285c2b88514814f26644ce83ee80e701cc5154075943a26ec0f48737010501ce01a83d1144209fc36180851446287402f89bb0ba2086c4f18905015621b4181832f0776078c47485290bee112423b864d010601862b78a1d0a5217444ae85151332038a02fc03507a22874513805f00c22854038ca2b0d3a174406d406183ee0f44042829504be28840078a170efa28aa02fc03507a2287408e8a1500be287408e8a150d3a00d42e880610d8e1c5426189071455018608e81d7143a285434e8a2308fe22042e880610d0e) (ReplayFast.packedGroup 6 0x392415881fb0d6a019c00c806d015e01cc1488bbf0166021c63e83a880e70c844e480ad02aa252a036c127144e04041ae82a9075e1aec4a2806d00aa03ea028ca29004e28a40288123197d01466d58a29000a289451382a91c520ffc6ea8e171446004451084cf1b2a1f1c50b800f1ab630bc1488bbf0166021c21080b50546351c330835f0ce6115c4e481550cf623143538e490f3e23344b28e410a9e0e64190844500a2386c4618db51b3e235c6a7840918fa321a013c3c9145500460028a25144e1f1c50b8a29004e01cc22686850d220ab400888cb024a0afa008ca2903ee2134008867e80e7289c0028a25004e0ab45148a150aae08742424027800a2894514802700f501c66e1801f006b185c41580770a762902013ca1d00e6356c5148a27089a09fc0028a250f8e285c3428c2f1c9237545118a2b12d20f241cb895304360d7c6a380270d3a00d40fd81fd0f4e170c15d867300e1037650b8215154618da06dc7f31c65035645386a881a3229c71940cf9b76373a062cdb90cf902ee6dc8dce81731f64322400b8016191205ac7d90b8902c631f85c4815f39cc30d40ad9ce60cfa055ce750c3502a673a861e814f39d419f40a58916286a045c48514510046008808a813f174404f40a181661e5a01cc039145100261e2800881270d6c514407f928a28a203ec0a5143501ee36c8a2a80f30c9450f40498426012203ac31b0699011665f8a230602133c5128a29144e0aa415187c7185e0a4450b8e49008a0c6c5d4886108c203342a180b8808b356c1af8d470fb228742998c930c8a0cb4339808708ae10844e48155008901ce5158a2714520014512827f04361b6422689690246287446580270d3a288c5128a270f8e30bc14887d90a66324c3228a2905520a8c1af8d471ab639246ea8cbf065a19cc363807194560a4451384a900de2ea40fe81fb063603e447d8182804f28ac5128a29144e0aa41518d470f8e30bc1488e491baa288c50a8bbf04e6040c0598963197e1e2407c802680d70c04231860f0f4a122a014ca15018e00a4275405b80ce016c50840459cea37546d58608806728540428a21018a017405f80451069009e34b8182800b001451440138dda017a006cd47027d001600283c9145500160138005055e28aa002ca2b022a009c15b8a27000a04b450b4005945604540098a15144209fc035803303ee086c037802705860b140468a2304de16f403880ab056a001450b8571020a195c493807905ae14b40938a17142a136400682170d422754381400d942e15c434282c314420ad450a84d90d76085c02c800d0de6068403480d111fa23fc297839280d72884002883e806704545108005107e00cc50b8071004e004c51180731456285437a806b12661a8c49385710d0a288413f82b505860b1410d806f0cde04140a08587029214b403a81a103e217ba03aca151102240c0c283d68067288401381fd00ea065410e803280eb01c40138013000a288c0398a17124e285444085710dea1c5434281c1145607ec0fe8a2104fe0ad4162874d0dfa1364046800d00b201a40d083930dae04ac35f4073815628aa038c027144e0adc515406f898219a2013c6c5004d01ae44083e2804f004c50a80051446285c342857100f601bc4d08301001e220401386cb033e1bd40e7838310ee11c403f88d307c5009e5158a2706ba041c01382d9128a25ea013ca2706ba0f4c37b8a23142e003c440806b103201fc1f18945144e009c038839c80df0014510806f030101c637e88f880df28ac0388a21142e1a142b8807b124e004c50a800514461d0c05588e70daa1b6c2968515022601cc38a81f711021d7c03783ba80e701cc47c87af06c607cc44086f515ae1e02039c6cf01d6282a038ca21000a06045108005145601ae513844d142e249c2b886850e86145408981250d9e03ac0b6889b00d501be1ea8731086901ae513835d0ae21d0c1508831091d017e440878680270454009405b877e220418180a10179004e5158a17124e004c36f85711342016c15a82af09a1016e0098a2300be067c02d405f942e004c0028125128a009a02dca170ae21a1403d852d124e016a013ca17124e1a142b880eb144e0d741e986f71342041c36f8a230fd6044c10a806b004e201c0b7405790ea09b2013c0eb022608541074013822a004c5138a21010a00145118a170d0a15c403d802702a217742968a2b107e1b2c09e829b0446086c48281fd11dd009e515801301c2289c510827f000a288c111821b0132018418186f50f0e288410d8a17124e15c4342827f000a049c094812109b2166435a874305621cc425f897311cd004e08a8a2b142e15c4510844d0d0a001410d82b70e86145425f8583075e088c080835d002609fc0c980850252048424286b50362249c40180f30b32051c01384e102e602a405781688067015c0ca4013944228ac08a806f01c2288c02f827f0436004c0308303144e1bd438080050446021450b86850ae201ec05885df058a1d0c019406f9446017c13f821b00260184181800506ba0adc3a1803304ae285a019c5d10d0a15c449380bb0a2a01fc29483bb037e1e1a009c5d1000a0a3406a8743022a285c34285710a2a18340ec4005800a0f2451540058066169c08a8a1d002628ac0028a150d3a174450b8685024a048c2c74005822a)))) (q (q (ReplayFast.packedGroup 6 0x110464a8dab1456254c6228a29055e0f2463e82f501620d7c6a3807b1b2a22046ad84cf1c921c540fd81fd004e1d7c35e8e2708de0b7420c809b11b2198433984570cf2231435380ab0642029c2a78e4112ca23343cf81551392293c65f8c9d022200ac643402f9456289463e8a29055e003c5118301099e0ac43fb802f1752119420980cd07b60292029c08d0b5900be5128a2914560abc158834b185e325417a80b106be351c6ad8e491c2e0c6c29183a9190e198418e8c9d0ce6055422b867b0f3e231446680711c36230c6da8d9f11ae353c0ba870b197d00ae617879a804b28a40058005144a288403d401980320e6c00c8a290016285414a802f032628842ab821912cd006600c8a2a8043285c0b8856b0eb61b3a00ccd5b000a28944a9835f1a8e2efc3a9800b00ae30bc0598087016a285c02980d30cc219cc51483c9055e28547248dd51c2e288c0c08a211b2a36ac26784570cf2231400c82b1128a28941a38343010a0f246d582af0302365464a8d471baa385c182865112f60a5c168817718fa38e46438c9d149e05543cf88cd00e2035470d80ab11860c846da80a71b3e153c46b8e411a9e25943f4839d1c4d00660028a25142a021451483c9001636ac51182af030228842678953177e015c61780b3142e014c6ca81931c9237540138e2700320efc0328c7d190e01bc01580250042031c4394019945225140028a250016009c7138a2907920abc37e81fd03f6375470b8a15010a36ac51181811442133c6ad895306be351c5df87530022015c61780b3010e02d450b805301a619843398d9508ae19e446286f51c921af443d80690032016c02a89ad0d4e02ac19080a70a9e39044b288cd0f3e05544e48123197d01be70b8d5b06be351c3a980b3010e02d406986610ce6115c33c88c5144a26b435380ab0642029c2a78e4112ca23343cf8155063a31144fb405b945207ec2424057822a28a2029ca29079228540428057001628a450a8a2303f6016c514800b000a289415783c9030228840088a231376174437a887b0c22014a02bc057077e01bc13440579452001451282af07920ac40058181144228540428011144626ec4a986f510f624bc3088a210d0a174403e838b00e6015a037c225044e121202dc193010a251402d848480a71bf40fd83c9128a121451d86e300a5009e51486fd03fa0f2415781210b81002e514800b079228aa005ca1d0ba228a4013869d001603040fb8a21024e048436384c30e95002e514800b022a285a005c011143a009c220800b004e28742e8869d1452288413f83b500de1b1a005ca23004e220400886f5143a14cc6498c45001609dc4dd85d1029619d44f0847f0d3a39245148dd5000a1c540418e270d46038c3af805f03f211bc05b8ba900ee0dbc3d840779b2e288431081ed1a8e07f40fd8d5b1c2e28945158969079e32fc359832d185e19cc18d845701f2258c0aa8d4f0cf6235c4628d9f0d4e275c05588cd00ee0c82070c7ff014d034606a89b2815f390411c80ad8a9e029a02bc7f70dea189405683bf00ae247c2c5829f05321ca2056c6f50aba26ec36882830f56218c1354077915a029a028c66b0baa1bca013c0771452048c65f8bbf0ea6045461780b3010e10844e48789142e009c007806d00a2365422b801114461bd426785e114e228544028a1d1c9237540028e17144a28ac1578953128a0d041498d4702aa0c146d5867b077e1e7c462855d125e23340388e1b118636d46cf88d71a9e102403a8ba902fe03342b5896c80ef28a408a8a17004e003c0288d951446133c72480051baa385c0918cbf177e1d4c08a8c2f0166021c21089c90f1201b422b81ed02aa19ec4628d4718fa321c2048d4f11ae367c4eb88cd00e2386c4618dab1b6901c670b8a2501a21fbc2a780a706420e6435580d507fe389a028c011144628a408a86f5024632fc2f08121024e28544028085177e28744dd8e491baa001470b8a2504fe1d2c1b483611b561ad4181887b0aba01a447a8a23099e285c007835f0ea630bc0598087084227243c4806d1ab6351c4a88a470cf223140fd87150d0a287429985d1192628ac47d8c7d01ba353c04183b911ae389c1dd8c450e0e02dc4fb879f17522334186896512c21aac17080ab1b420c846da80a71186153c70d87ee804f28a40918cbf177e1d4c08a8c2f0166021c21089c9142e04840938a15010a00447248dd5000a385c5128a231442365c13f874b06d20d843618dab0d6a351c0aa805904821d4c059878900da115c06288c503f628ac4b488fb18fa353c46b8d9f1b6a02ec4668027143a14cc64983ff01aa02ac622832113ee029c2a78e4101a2386c461807109d1009e71389650d5602ac19080a70a9e39043f78e391c76386c4898335074100465148011079228aa008c005002201440138a25008901ce2b287e4808b28a4513835d055201145158a29144e0aa40fd81fd128a1f22022c0730681009e51480271442365451487c7142e003c091804480a328a402883c9145501b66ad835f0ce501460028a2500a201b4039ca29144e0d741548a2b054201fc168897a80db38a40028a25144e0ffc6ea8e171446004451084cf14520aa40288dab1b2a1f1c50b800f1ab60a8c1af8d47185e0a445df80b3010e02d40918cbf065a19cc22b8679118a1a9c0908a15010a) (q (ReplayFast.packedGroup 6 0x288c0138005144a1e8c01083c90022015c388885100b201a400589d513a228a45118875004e1e8c01080110012015c388800f0d0a1bd41db83b30f7a205c40983ef078e019402d85dd0cca1a34014405b9452002c0138005144a0abc1e4801114760174514800b1446009c010800900ae003c342805b042e00a42f080dc80bb0ac402e8158800f013c12282fb00da12dc26380070d0a1bd43d1819d00fa0a6401440078e221a1437a88750f460edc10f83b30f7a0bc440b88130052121c24680970ad60d9c215854b05c60eec1f181cd126612c41de83c7000e19541c5406d824e288c3d183c90e22214402c806880d7015c50b4069928e04841bd4065844e0894320405d8c7a1a3a02cc07b07921a141578a2302a21bf40a986bb05620dec0008625147620a4234845d00a31bcc06e4021800a254c51240119452004408a8a16802328a408a8a290016288c43a80270f46004400786850012287437a89bb101a06742e8802901be1a7c34c8051143a17444dd80df0d321a7c3d189d10cb600840254051809e091432c8021009500a6388885103a60ee43d980e5083618c42f086cf0da61f3a008c00512a62892004ca2b000a2894514800907920112004ca2b00161c440138851144628740ce8a29144e001451287c7142e1a141548069142a254c0088029004e289c0028a250f8e285c005800914520aa40348011048a287434281d90d3e0192014c02900b21bcc36981ae805300240138a27000a28943e38a17002209140058a29055201a450e868503b21a7c03640099446009c267835f1452289c0028a250f8e285c0078d5b177e1d4c61780b3010e108405a89531a8e198433983c9142a324c50e853300160aa40348011009e12dc5d4811f12a2291c3428139100a01d40148d4f11ae03dc33d824506ba002472487a31c2e0d0409181210bc207644a28261197e1ad404f869f188a01ac0998c57148a26946d089d7065636ac6da8a3100b9008650b80211246098a008ca29000a28944a9800b0e22009c4288a1d144e1f1c50b8685055201a450a8a23156e27444ea801100ca01b40c6818f082e014436981ae8023002c4ea89d106be28a40138a27000a28943e38a17001e356c5df8753185e02cc0438421016a254c6a386610ce60d7450a8009079228742998c930d0a0aa403483ff1c52392451184cf0f46385c1a08123024207644a282610d6a32fc34c89c9188a31f44a889f7190e291c2048d4f11ae03dc33d806b0266315c2288961134a36844eb832b0d4e02ac0088e4112ca28c46d58db480cb001451287c712a6002c50b80270e22189451487f714461a1443a87a30bc204d401083eb0dee019413d406d94521fdc0028a25068e0d0c513835d142a00241e487c7142e1a1404282a90016288c43a80270f4617844a280210c3a0fac3f886f708d61b9418582d1071901ae0c68a15010a08d44c882c7007a032406585030e6a126c11b831080d3289c2e88a2b143a0f244a287ea80cb002c511802710ea1e8c1db807d0ee1017670b8a25144e38a41ff80d080b306340c7858e804f009c50b8115145100464658e490021015626a87ec806b385c5128db5019e233403889651c361aac46180ab1b860c844158033814e16bc3ff4031814e08e2017c0ab002100ae05383208053324c64e8a1d0a6628544028bbf13b231f41864027800a2894510800b004e28a403d808f1439009e515800514522854510821b0792026413f8a23060600bc37a8029144a002c342839712a601ec50e82af030e26ec158808504ea00ac3fb8711144209fc41b884100961ef4013824f0482223c0f881bb09e606b2015c02b10860be2015ca15010a288413f827501321c440258027049e09044478059036a1902013ca15051e0d1c1a18085144209fc3fa8189004d00a65158005145228841e48a23005e289415781870d0a002c0928a2903f628840fe83cf1456086c1308033142a0f2404c871104fe0c0c37a807b143a26ec042839700f21a7c34c802b13a221040c686f5142a021401480330e22012c44987bd00d208d425580311262074c2828231113a082a015c31f108600aa017ca21000a2894005802f145201ec0478a1c805f28ac0028a25144e0aac510821b04fe0e5c3428d970016385c5118a15177e02143a98a291c92254c3e3807b12d20f242268d47185e287408180990c3a02cc2998801197e021c2a98597188a0c0c388815513ee00bc5138a211456086c1e48dab1b2e285404c8bbf0ea601ec64980b9065a25a40368457018a0ffc714826112c600cc63e8d4f11ae367c6da80bb06561a9c0558321014e153c7208965146228b46e080351b8500be158827506860d1c0ec87f5031a00bc37b802710862104305402f944e28a41e482ab05620d7450a80851442086c1cb86b90116072c01e82d308d604d41834027944216cc3de84eb005200bc01340539c3601c2017ca2100ba0944120402b942a288418985910f7a01a405f81d1018e009e0188787077208c4105824b1139002e5148353001628a44a28a2a804b055400cc6790f3e23140614011815a0c82005c0190022288c5148025001e00145128a2b12a6311400582af079228ec03d806b0d46365444086f50602375470b8dab088200bc0fd81fd0dfa009c35e87a506de21ec052822b00d207c402986b4804f) (ReplayFast.packedGroup 6 0x28a44b48a21143201dc00f806d0ce232fc50c8ba70c4231140148a1b079a284c3438a2900e6288c02889691442042c2568667095201d4513802d00a6272464a8e271b2a356c1af8087016a351c196867308ae2efc25b8dd51b5601c463e8c87193a003c07a8559061a1f84724802e801f286c00f83cd142601b43438a2900e6288c0288a19055e25a4510810b095a199c2548a1500ea289c0168c95174e1884622802918fa321c64e8d471ab619c465f8053139225447138d9506be021c05a832d0ce6115c5df84b71baa36ac26780710042028c2b98e49001d01de3868115142d00b637a8a150326284c4b48a2110c2119415789bb00ee08a42f48021081e151c275802d02420dea03bca13144221842328947147605942bc85f300421844207821f09ca0efc30a4075943225141ce4051943601cc51489691442286403a8a1300da12dc6ea80711c2e01cc51489691b2a351c6498ba70c42286c50e8533017228646228029010e1084330801f079a2884085835f1ab619cc22b8a23099e19c465f89c902aa19ec46284a9177e04547248a17185e36ac291879f0142014203ac70d022a285a038ca19143601b40388a2880e701b45098a1b144a28643438201145101c6509868704010086510837910c21194394820f0042262a037c10d0e0a083a036ca290f2a2862035c6f304121f94484406794261e2c1dc84ef06ed01761cf8160803f007c1e48a28809f28842ed80e70a5900861cf896e803f284c514807112d228844308a1b08ca0abc03686871432007c38a870f05621fdc1a58066803f284c50d8a1900da00847138ba70c4231140148087016a01ac5118a2900e225a4510804f1baa206470b84cf1b2a0d7c6ad8d47003e025c04e809b118236ac7248c7d190e0ea4330867308ae00640aa8a4f193a325403e86b3142d007e5098a1b143201b401080b7144e2e9c3108c450052021c05a806b144628a403889691442013c6ea84cf10323654157835f1ab6351c0398e4900ba36ac63e801f0dea119415786870ba201bc2bb8299045228ea00fc089014604dc64383a9192a15cc2a48bbf0cc232745278559061a19cc0aa89d908ae19ec006801e80e7288c0358021144e284c50d8a1900da02dc514807112d228841328a1d13761bd44b48a2100de18ac23b85d306de0a62033c19905da1b8438e404f896e013a02ec6f504ca284c43084650d0e0ee44b687830776017c15386b3077e28542f08121142e064c02e86b502ba14fc03380bc80df1744232868707721e0c1dd893312621acc43885e10246285c04f824510a5008650c806d143628a40388969144209941578a2314260d7402280210e2a1c3c385811505621ebc2968a170fee164c19d402180d601b45118a2900e200945d38621143231140148087016a284c50d89691032385c51084cf10c211946ca868706be356c6a38e49022a285c617841303461c34287815d0a7e148c4c08bbf17a6028447686610ce6115c01089450739008650e8c9302b614cc2e889bb193a0554010800d0812276465f86030cbe1cdc08b404592d228844308465055e01cc50e83af03360e1c1b8898910fa0582012c2af1b562e9c3108a19188a00a404380b51426286c4b488191c2e28842678d951c520094039804514390096012871100fe39246ea806e804b38a450c80451b560ffc5d38621143231140148087016a284c50d89691032385c51084cf10c211946ca868706be356c6a384210cc219cc22b8e49022a285c61781a30a1e057429f85231baa2efc5e98131004901ce4b48a21022a01f450b4071943201b45148a1b14262894343820080df0ffc1af8d5b1a8e102c0c8866118fa19cc6438457004b056c012402f9ab600ba036ca290f2a2862035c06b145201b40858a1880db1e5450c40219baa0aac1ff896b1b5636543cf8d9f119a0082035ca291432288450d8a1312d228943ca8687040101a6509845907e5019642a8a1680bb05f40e18094804336d4010405b8c321cea02cc6eb019d01566d580c4804319ec46188c50041002e518800b145901262188198805f00340174035894228a200fce17118a367c00f82b880670a5404a825e803f389c5138dc1003e133c3e68034805f385c5128a211b2a01246cf80c51b6a231406788cd0012259446186ab1b82370c00f80ab105a00cc19040179c36036c02a802f015638a419084b501c1003e70b8679118a351c5128d5b1286353c0068d63001e006400b879d0665015e06b80f50491015606a86ab096a38a2005c00b0491014e3ef8646805f19ec46188c51c361aac7168e43005d008606a8e1b0156036c05740179c2e00643cf8333119a005c1af800908a2270c0104051919a1024004800d092500ae5138183144500a602a831a803b114400e830c804f02a4015402192c2101c46140118c52267a007c35f0e0d002e04886168013385c02940079b2e288446184e91b82370c00f861704960eb41704005945628a40028115142d001651483c9000a289400580271452001c51188790e22003c00480450ebe1bd4260804f00f61a8c42883010f46119c1d2811513aa274434287a3002215ac342881710260fbc1e3863d14061b3a008c5f50da614b40284009811e2872003ca2b00d628a40058a23004e001451280210022002402b800f000e28a4093800b1452))) (q (ReplayFast.packedGroup 6 0x1a1c0078151143a000c51080011432002c0088a168003284c0078a1b0002005c5118a2b0006288440c8a19001630bc50b850f177e2e9c62285230142385c0038dd5099e36543108a1d0a6600a407c81551a8e324c05c80870e32198434b84570cf6231451483c91c9205e465f8409001a367c4eb88cd0012230c6d58db48017045451440079452288c5098a1b000620645128a2b002e12dc0164003945228ac1e48a13002e286c50c8007016e28ac00c82af043628745118687003a285c20980030e2a1c3c38982b10fee0bb410486e108b2204401284e68007284c00e8a17185e28640058019000e004c70b8e2714560abc50e8a231376005c50d8e490006025c04e804f0ad6230450a8bbf002a00041af8d47143628742998ba70c42324c05c8a19188a00a404387190cc2003c51580f90d2e356c4a88a470a461f8c021800d1a9e03dc02a8a231426005c343815103fa07ec63e801104aa11446cb8cbf12c2367c17080590c320cac353801f1c8225945188a2d00ae0ca200ac2b10bc205fa001ce49188a2e9c00e8c2f0a46284c50b84131432002c00c80070026385c00b8a1b016e0004515821b055e0e5c51186f506be351c50e85330c42324c05c8029010e1c64330800f01f21a5c6ad8951148e1a1c0a880231baa05e40238a71197e00844b183390d6a31f46a7800d007e00f407b801b07720eec02f8785077e21fc4388081126200dc3a8875518ae24b40dd84510f420b94026896101e2000c170838b1b420052010c0231426104c51189bb00021bd40e380271426104c5118a1b002e1a1c04480a308be11dc27c802104e60efc43383e70b69009e1dc83bb0ea2219c437402590ce018200dcc7d143a288c4dd80010dea0d7c6a38a1b0a662e9c3108c93017200a404387190cc2003c51580f90d2e356c4a88a471426005c34381510112028c09b8737045e07e42a48bbf0d321a7c186801b12c20eec3c282e110e224c46d0899b002b365c00a40239446005c0008a1b132a074a010ca131436005c34387c107b1007608a8a18803731f4000878f0f161e343c8835f1a8e286c50e8533174e188464980b90052021c38c8661001e28ac07c86971ab625445238a231426005c3438151077207e42a4822f0ab20c344cd89611b2e0b846cf80148027284c00b8a1b0d0e0802003cc45174e003c50d8001002e288c515800b0032284c10d82af09020bcc00d8021185e148c50b84131b560bf450c835d072e28744dd835f1a8e14cc3108c93017200a404387190cc203e434b8d5b12a2291c34381511c9205e465f8c7d190e10246a7800d01ee015401181fb0bc20ce424282e705d2085c01d81b701e2004c2dc8827177e24b4491801d12c20b840038dd5096e068c12d816b0f3208fc4ea88410a0a012a003ce171b4201641958007099e0362003ce171b2e367c02c8db506562334003800880470ac43d786b9090a0b9c01f81bb0091008608a8a188037284c00b8a1914361a1c10040199426005c50d8a190d0e0804512400b9c92008470b8c45174e006c6178523142e289c00c8dab07fe284c00080171456086c1cb8a1906ba0adc714835f1a8e286c50e85330c42324c05c8029010e1c64330800f01f21a5c6ad8951148e288c343815118fa321c0bc8cbf0812353c006802b01ee375402a8859096e1c440d1803104c2096c13382bd1b2e07ec0f88d9f047601646da81bb0656150431886a70b76007c04784850d8e1f8c720803d031a11444b2802312c2002a010ca13002e286c50c86870401006e08a8a188033286c50c8a13002e1a1c1008a24802b016446680550656186402d8014802f28a450c8123143d00060008a29003228643918a1e800300045144015802e0022000ca2b07922884017883f1426286c50c8025143e003c0a88a21039228ac013802f00421b1c00d8a1708261a1c0fb8363055e071c17680150436287434e8a1500660104000845900d500865108a2b004a009c50b802f1426216450f81c9055e104c50d8687001e05440fb8a1906c600e401a81c7108a0082018ca13142e104c42c8a1b0d0e01a409281c7086e164c2518020805f009c5128a13143617840324027822a2862012c7231431007e055854f004e232c0184013944604dc4408013009e020a009ca131446285c09286a3082612a4343835d0552071c36382ed086e006c10487e500ce004a00cc5a71431003e5158a1b003e01b4007802f003228a41578a1310b20f3442089691442119413281a3142e04641c2805310fa262200cca1900a200940228e271426286c00f83cd001e00bc01c835f1ab639245148ba70c4231140148087016a288c6ea8097013a23046a3896b1442365440c8c7d1b56133c70b83a90cc219cc22b801902aa27240918cbe808b284c50d801f079a003c017806d1452288c02e83af09fa2884132804480bb288c1e68a1d0ba207a432d865d00361be40224039945200e40fb83630bc2285c0e3856b104d0096028806d1432288c017801f079a289c02e8a2900490176017800f003e286c5098a290f8e024c2f08a170ad605fa029c05d0709014601782af1451013e2e886290afe018a017ca191436284c512806d0d0e0804514402d855e284c42c868714421194132870d0b1a1e8c0748a170e52013c0de834b023606ec2854021834e01ba007ca1b00e6) (q (ReplayFast.packedGroup 2 0x28640028a29000207b41e48550800b28945148a13022a285c09280648007000c50f80051431000e50c8123145100060008a2b079228a2000ca291426003c50d8017000228ac50c8003055e060437e8a21056221843fb834b0332285c17686d302f5000e50c8a131436005c3438201144900065098a1b002e) (ReplayFast.packedGroup 0 0x50d80031456))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000000a000000040000000000000000000084000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000000a000000040000000000000000000084000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000000a000000040000000000000000000084000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 86, 91, 174, 205, 207, 234, 242] 0x404000000a000000040000000000000000000084000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
