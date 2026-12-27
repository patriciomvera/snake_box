import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xf05d93b0)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x15e6b5294)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x138840)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x14227c4e899) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x105e04406)) (leaf 0x1c23746d89d)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x63e)) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x133e6027c)) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12e82c)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x153876)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x12964b276)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc568ab) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110619268)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1b22644b895) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x144858)) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17e2ec598ab) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(finish h)⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xf55e3258)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x16c6d129c)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x12363f272)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1c62ac51883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x133836)) (leaf 0x10f1dd)) (.fork (leaf 0x16a2744a893) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13b66f280)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xffdf825e)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x12621441803) (leaf 0x15787e)) (leaf 0xc21742884d))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x115623444)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xf21a432829) (leaf 0x1478de)) (leaf 0x2023fc788c1)) (.fork (leaf 0x1fe3045f8b7) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x12c8a8)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1656c3298)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11f637270)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c230450899) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1328b4)) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1e23a4688c9))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x136e6627e)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1762dc59833) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xfc5f13e0)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x15587a)) (leaf 0xf21a41c829))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12be50278)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62b45582b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11361f43c)) (leaf 0x1d239c718c7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0xda19431845) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0xe75c738c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xf75e73cc)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x173ee02a0)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x126645274)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16a2b452825) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x10d613424)) (leaf 0x1c237c68861)) (.fork (leaf 0x16e2644b893) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x141e7c284)) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ee2dc59897) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1035ff260)) (leaf 0x1f63746d8d3)) (.fork (.fork (leaf 0x19226444887) (leaf 0x18ff1862e)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x130e5a27a)) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1e22c4578ad) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13783e)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a2544681d) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1576a7290)) (leaf 0x2023e460881)) (.fork (leaf 0x37c3f85f8ba16c2b84f03e) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 36 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 95 [93, 91, 87, 79, 127, 31] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xf15db3b4)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x161ebc296)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11de34466)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844e899) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x106e0640a)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134e6227c)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1762d4598a3) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xfb5ef25c)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x154878)) (leaf 0x720d414825))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x12a64d276)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1762b45588b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x13583a)) (leaf 0x1ea394718a5)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x149e8c288)) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0xe5dc4386))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x16fed829e)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x124e42274)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a29451825) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x10c611420)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13225442815) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13ee764ea)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1015fb260)) (leaf 0x1b23244c859)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x18c711620)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12fe5827a)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11762726c)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422744d88d) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xde1b435863) (leaf 0x1546a128e)) (leaf 0x2023e4788e1)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x168eca29a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12163b272)) (leaf 0x1e23b45686d)) (.fork (leaf 0x1c62cc528a3) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x10960b264)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x2023e4788e9))) (.fork (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x140850)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ea2d459835) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xfddf425e)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x15687c)) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x12ce524a2)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x114621440)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0xee19c31827) (leaf 0x14fe9828c)) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 22 2 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xf85e93d0)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x152874)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x128649276)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16e29c51827) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10e615428)) (leaf 0x1ce39471863)) (.fork (leaf 0x16e2644b817) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x104e02262)) (leaf 0x1f636c698cb)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2b9)) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x13e84c)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1822c456831) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11ae2e26e)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x15aeae55a)) (leaf 0x4e01c)) (.fork (leaf 0x2023045f8a1) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 4 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xf0dda3b2)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14b866)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d633270)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744c891) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x106605408)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744688b) (leaf 0x1e23b4588ad))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13466127c)) (leaf 0x2023e4748d9)) (.fork (leaf 0x16e2d459893) (leaf 0xdb5af35c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xfadee25c)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x17def42a6)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x129e4c276)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x15a2ac5188b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11161b268)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b22844c895) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x17e2ec5583b) (leaf 0xe55c3250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14f86e)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13a8c4)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x10be10266)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13a2644a815) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13be704de)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x130830)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x18bf102ae)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x13d8ca)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x11662526c)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x10f19b) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xf21a424829) (leaf 0x153ea028e)) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1fe3045f8af) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 95 [96, 87, 127] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xf3de0258)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x14d86a)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x139842)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1c629c528a3) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x108e0a264)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a224447889) (leaf 0x1e23b4688cd))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x137e6827e)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ea2d4598a5) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12f82e)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x184f022aa)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12c6514a0)) (leaf 0x1f23d45a875)) (.fork (leaf 0x15a2ac5288d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x113e2043e)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1762744d893) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0xd219c31847) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1822fc5d8b7) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf7de83ce)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x176ee62a2)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13b846)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x15a29442825) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10de14426)) (leaf 0x1c234450861)) (.fork (leaf 0x16e2644b887) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x1021842f859) (leaf 0x142e7e284)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x131832)) (leaf 0x1f637c6d8d3)) (.fork (.fork (leaf 0x13222442809) (leaf 0x2b5)) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x13165b27a)) (leaf 0x1181f7)) (.fork (leaf 0x1e22c4568a9) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x119e2c26e)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x157ea8290)) (leaf 0x42004)) (.fork (leaf 0x118a2f) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(start h 2 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xf1ddc3b6)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14c868)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11e635468)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1822844e821) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x10760740c)) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b446885) (leaf 0x2023fc608bf))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13f84e)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1762d459833) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xfbdf03de)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1816fb2a8)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13c848)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x112e1e26a)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1458da)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xf6de625a)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x150870)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x125643274)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x16a2b452885) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x10ce12422)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744a885) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x142854)) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x17e2dc59897) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1025fd260)) (leaf 0x1be3746d8d3)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x158900)) (leaf 0x1021fc3085f))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13065927a)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1de2bc5588f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11862926c)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1422744a88d) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1488e0)) (leaf 0x2023e478881)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xf4de2258)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x14e86c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12263d272)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac538a3) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x10a60d264)) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x1a62cc4d893) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13a66d280)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2944a835) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xfedf625e)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1887092ac)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1da2b45288d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x114e22442)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1b62744d81b) (leaf 0xbb56f2dc))) (.fork (.fork (.fork (leaf 0xd219c24829) (leaf 0x150e9a28c)) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1822fc5d83f) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 25 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xf8dea3d2)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x17a6ed2a4)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0x128e4a276)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x16e29c43827) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10f617268)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1422644b895) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0x1021842e851) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x105603404)) (leaf 0x1c23746d8cd)) (.fork (.fork (leaf 0x3103205409011221842008) (leaf 0x2bd)) (leaf 0x1b23244c889))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x13365f27c)) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1e22c456831) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11be3026e)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14a864)) (leaf 0x5a034)) (.fork (leaf 0x202304588a1) (leaf 0xefdd8256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 34 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(start h 6 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xf0dda256)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x15eeb6294)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1388c0)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f899) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x106605262)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15626c4788b) (leaf 0x1c23745089d))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x133e604be)) (leaf 0x1f23d474879)) (.fork (leaf 0x16e2d4598a3) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xfa5ed25c)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1538f6)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12964b494)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1762b4558a3) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x110e1a268)) (leaf 0x1d638c51863)) (.fork (leaf 0x1b22844c897) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 21 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xf55e33c4)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x16ced229c)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13a844)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1338b6)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x16a2744c895) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13be70280)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1005f925e)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1578fe)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x13d84a)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13683c)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0xd219424829) (leaf 0x15369f28e)) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1822fc5b83f) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 53 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xf35df258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x165ec4298)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x11fe38270)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1822844c821) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x108609264)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13766727e)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16a2cc52895) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xfcdf225c)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x1558fa)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x12c651278)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622b4558a5) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x113e2026a)) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a26c4988b) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0xe7dc8250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf7de825a)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x151872)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x126e46274)) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ca2b452885) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x10de14266)) (leaf 0x1c237468861)) (.fork (leaf 0x13225c49817) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xc217c2e859) (leaf 0x14267d284)) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x103e00260)) (leaf 0x1ba36c6989b)) (.fork (.fork (leaf 0x19226444885) (leaf 0x2b3)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x130e5a4b2)) (leaf 0x1101f7)) (.fork (leaf 0x1822c4568a9) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1378be)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ba2744681d) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1576a754c)) (leaf 0x2023c4708c1)) (.fork (leaf 0x1171bf) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 36 6 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 30 1 5 (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xf1ddc256)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1626bd296)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x11e635270)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422744c821) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x107607262)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x15a27446885) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134e624c2)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762d459893) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xfbdf025c)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1548f8)) (leaf 0x720dc14827))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x12a64d498)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1358ba)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14585a)) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12d8aa)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1706d929e)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x124e42482)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x10ce12266)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x13f6774ec)) (leaf 0x110a1f)) (.fork (leaf 0x17e2dc598a7) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x101dfc260)) (leaf 0x1f23644c859)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x158880)) (leaf 0x1f23643c859))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12fe584ae)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x117e2826c)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1546a1540)) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e2ec5b83f) (leaf 0xec5d1254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 40 7 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xf45e13c0)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x1696cb29a)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x121e3c272)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629451883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x109e0c264)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1a626c4b893) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1408d0)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1ea2d452895) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xfe5f525e)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1568fc)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x12d653278)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1da2c4568a5) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x114e2226a)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d81b) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0xce18c23827) (leaf 0x15069928c)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1fe3045f8bb) (leaf 0xe8dca252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xf8dea25a)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1528f4)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x128649490)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x16e2bc53827) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1348b8)) (leaf 0x1d639471863)) (.fork (leaf 0x1ae2644b817) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x1021842e859) (leaf 0x145683286)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x105603262)) (leaf 0x1f636c6989b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x2bb)) (leaf 0x15a29446885))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13e8cc)) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1e22c456891) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11b62f26e)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x15b6af55c)) (leaf 0x5602c)) (.fork (leaf 0x1822fc50841) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 34 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 96 [95, 80, 32] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xf15db256)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14b8e6)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11de34270)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844e899) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x106e06262)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x2023c4608b1))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1346614c0)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e2d459833) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xfadee3da)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x17e6f52a6)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x129e4c496)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x15a2ac5182b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x111e1c268)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b22844c889) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14968b288)) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1f62ec5589b) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 27 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xf5de43c6)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14f8ee)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x124641274)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15a29451885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x10c611266)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x16a2644a885) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13e6754e8)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1308b0)) (leaf 0x1f236464859)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x18c7112ae)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xb215c29817) (leaf 0x12f65727a)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x116e2626c)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744d895) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1d21e434829) (leaf 0x153ea053e)) (leaf 0x2023f4788c1)) (.fork (leaf 0x1fe3045f89f) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 95 [96, 79, 127] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xf3de03be)) (leaf 0x1ae31c43847)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14d8ea)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x120e3a272)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c62ac528a3) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x108e0a412)) (leaf 0x1fa3746685d)) (.fork (leaf 0x1a625c4a893) (leaf 0x2023c4708d1))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13866927e)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1ea2d459895) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x12f8ae)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x1857032aa)) (leaf 0xf21dc1c837))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12ce52278)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11462126a)) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a26c4981b) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0xde19c31827) (leaf 0x1468dc)) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1822fc5d8af) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xf85e925a)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1776e72a2)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x13b8c6)) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2a453827) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x10e615266)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xc217c2c821) (leaf 0x143856)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1318b2)) (leaf 0x1be36c6989b)) (.fork (.fork (leaf 0x15226448889) (leaf 0x2b7)) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x13165b4b4)) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1e2304588ad) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11a62d26e)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x157ea854e)) (leaf 0x4c018)) (.fork (leaf 0x1822fc588a1) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 26 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(start h 3 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 11 (by decide))⟩,⟨(up h 96 [95, 88, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xf25dd3b8)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14c8e8)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x11ee36270)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844c891) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x132834)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2344280d) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762dc59893) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xfc5f125c)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x181efc2a8)) (leaf 0x820e418829))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x13c8c8)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1d62b45588b) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11361f26a)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0xea1b432863) (leaf 0x14c69128a)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0xe75c7250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xf75e725a)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x1736df2a0)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x125e44274)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x10d613266)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1428d4)) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x102dfe260)) (leaf 0x1ba36c698cb)) (.fork (.fork (leaf 0x15226444887) (leaf 0x18ff182b0)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x1306594b0)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x118e2a26c)) (leaf 0x1f23c474869)) (.fork (leaf 0x1422744681d) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x156ea6290)) (leaf 0x2023e4708c1)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0xecdd23a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xf4de23c2)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14e8ec)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x122e3e272)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62cc558a3) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10ae0e264)) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x16a2644a893) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13ae6e280)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xff5f725e)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x188f0a2ac)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12de54278)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11562326a)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17626c4981b) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0xf21a432849) (leaf 0x14785e)) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1822fc5b8af) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 25 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xf95eb3d4)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x17aeee2a4)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x128e4a492)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1ce2dc53827) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10fe18268)) (leaf 0x1d639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x1021842c821) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x105e04262)) (leaf 0x1fa3846e8db)) (.fork (.fork (leaf 0x110189) (leaf 0x2bf)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f4bc)) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e2304588a9) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11c63126e)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14a8e4)) (leaf 0x5b036)) (.fork (leaf 0x400608bc1702c050040) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨⟨(bitC h 3 1 1 (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 30 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e2a5c7cb8f0ec52f0e5c7876097432e843a34bc197421d12542ca850e6d2efe542873496bf2d7c3934bbd96be1c925c5cb8b0e2d2e6e5cd870497772e6c3814b5d96ba1bca5dccb5d0de12d6e5ad86c6976f2d6c3624b87970e1ad25dacb870d652ece539869e976318442b84b09961211f45aa4baf862617da5d6c4050c052eae01185f4975317f45d3c32b073d2e965cf804b059209cc2fa4ba38c2615842c44aa983822aa40e24b9d8c1204740a581329507182421a843d0c1604740994b65931a2d944c74b6390aa2d8c42b4b9797261e445cb8a8297272e3c5c98b9c972f2e4c5cb8768971f2e845c7874897272e3c5c9874c97431d043a18b9f973e17e415285f6973f013c2fa82a90bed2e763b2876f0eed2e3e5c78a850e712e3e5c78b5f0e512e3e5c58b8f0e312e2e5cd8b8b0e0d2e6e37f870117232e442fc82930bf52e4601c85f5051e17ea5cccb8917321f925c4c7d716d21f625cccb99172e2e4c3e987c30ede2e243bc87670ed21d643a58743057a17da5c4cb6117322e2c5c78b5f17262a143e9876f0faa1ef45ca87a90f1e2e24383871917221ca439c874c972b1f0c3e087970c8a1e625c8cb8b171e2d7c54287c30f821e3c3c8877d0efe1ddc3b28b890e0e1c6439487390e921d043a1806705ce17e25c4c77f0efa1f0c3e086ff0e0201a417485f897332d845cc87be96c31ec45b087b297332e645c98b970f5a1ebc3cb879917121d2c3b48a830f1e2e363be86410efd2a0e3b7877897131e643cb87410c7e1d0a5cbcb93172e1d425c9cb93150a1cea5c9cb9316be1caa5c9cb8f17261c6a5cccb8b17312e3e5c58b8f0e112e2e5c58b5d0de92e2e5c58b5b170e1b7c37086d50dae1b1c35986ad0c561aba5cccb99171e2e4c5cb8a8516be1e543b787790f261dfc3be87090e361cac39d87510ed21d2c3a687410e861ce439487190e0e1bfc380806b05d617e25cbcb97150a1cf25cbcb9716be1cb25cbcb93172e1c725c9cb8f17261c325c7cb8f16ba1bda5c7cb8b171e1b925c5cb5b17161b225adc6c116b61b0a5cccb990ede1dea5cccb9917262e5c5428b5f16ba2e2c3b5876d0eae1d645c486f70e1a1c74396873d0e9e1d443a1873b0e561c6c38486f515061b2436f86d7057e17da541c6c115061b0a5c4cb8f17161b8c37286d70d922b443614b9997322a145af8b9717262d745c78b8b170e1d4c3aa87410e7a1cb438e870b0e1a1bfc37b86e30dca1b5436580170d5a1aca5c9cb5d17261be25aec6ed16ba1bba5ccca8517321cfa542c73116ce1cca5cccb5f17321cba5afc72116be1c8a5cccb9717321c7a5cbcb9717261c3c38886ff0df21bb454286ee97332e645cb871297332e645c486fc97332e645c686ea97332e645c886d297332e645ca86be973329fc53e86aa972f2e245c986fa97132e345c486e8971b2e445c686d097232e545c886bc972b29f453d86a897272e245c786e697132e345c486ce971b2e445c686ba972329ec53c86a6971f2e245c586cc97132e345c486b8971b29e453b86a497172e245c386b6971329dc53a86a2970f29d453986a097072e0c51b4b85946a2e0e3078a3296ef2ddc4904b8196ee247a5bfcb7712392df65bb891a96f72ddc48c4b79922e2dde302891496eb0024339800a96e70024338800a96e30024337800a96df0014334800696db0014333800696d70014332800696d30024323800a96cf001431e800696cb000431c800296c7000431b800296c3000431a800296bf0004319800296bb0004318800296b70004317800296b31844303862296af183c302862096ab181c308861e96a71814307861c96a313f40054b4f89f6002a5a6c4f900152d2e27b800a969313d40054b4789e6002a5a2c4db00152d0e26c800a9683135c0054b3f89aa002a59ec4d300152cee268800a9673133c0054b37899a002a59ac4c900152cce263800a966313140054b2f8016130c0044b2d801613040044b2b801612fc0044b29801612f40044b27801612ec0044b25801612e40044b2388f6001a590c479000d2c7e23b8006963b11d40034b1b88e6001a58cc471000d2c5e2378006962b11b40034b1388ae001a588c455000d2c3e2298006961b11440034b0b889e001a584c44d000d2c1e2258006960b11240034b03888e001a580c007088a001257fc0070886001257ec0070882001257dc007087e001257cc42d00052bde215800295eb0dbc0014af386da000a578c32100152bbe18f800a95db0c740054aeb8636002a574c31900152b9e18b800a95cb0c540054ae385fe000a570c29d000d2b7e14d800695bb0a640034adb852e001a56cc29500052b5e141800295ab0a040014ad384da000a568c26b00052b3e0f68008959b07ac0044acb83d20022564c1db00112b1e0ec8008958b075c0044ac383aa0022560c1d100112afe0e78008957b060c0024abb8302001255cc17f00092ade0be8004956b05b40024ab382d60012558c16900092abe0b38004955b05940024aab82c60012554c16100092a9e0ae8004954b056c0024aa382b20012550c00502ae001a54fc00502aa001a54ec00502a6001a54dc00502a2001a54cc14700012a5e05b8000952b02340044a9381160022548c04500092a3e0218004951b01040024a8b807e0012544c03d00092a1e01d8004950b00c40004a83804a) (ReplayFast.packedGroup 6 0x35a627781e70c25359e5ae8b9a9acb150c3064d638ba6185a6b0c1790381357e4918413124933ee67d860c9abb069c0b781c89ab317e46918d589ab717e40ba8d411ab32d4c02480749aab17e43008d231aa9355e2fc81970c0205d46a08d5580ea03c407b822715122d4a6a9cd4f030e063c6938b531aa305bc0e14d4f838a07040ba8d269a8f351c69c4d4d9a8207026a5c04900a2349a6a4c5f9199a01cc0288d229a8f053c3068cfb0c11351615882b716a9350e01b804b199935060b78d3f82ea348a69ec5d50c2d34ee30b85cf0d16175269cc53f0c1934de2db86149a6b109c3054d338b9e185a698cccd009617d2697c05b00e9342e16585f69a27344c6854d2d860e17e2695c5b90c2934a61ed83e10c0202e42ff4d27834206945a94d25877617fa5d7cbaf032e01d2691c05900ba2d4a690c43309be151a68fc60101e22a3c07a4d1d8146027c5ab4d1b86c60d7c5a68c1c9a33145428c8d1784761852688c0e51a2217da68ac0b9018a0e9a689c10707ba1802600c2c9180209ec3044d118c060c1c2014d0f860e065c6664d0d820604243018d0b87c617fa684c6150b32175c60d4d078bce14542da4c7380c631cc5a94d058bea09a433c826499e733cc2b685fe9a071514342853c9a0317e401b807099ff1834661853d0a7e137467ec50516b12b260a1860a952717d40108c6715262b245ab4cfb8a861a4429f4ba7974e17f267cc2fd0bf1311e0fc8123188d33de67b822d0c2d33de2cd85a70c2a08a43004bab8c2a165428085ba99e333c43148baa99eb163c3094cf39846083c3094cf18bea2a1c546801c99df01e42fc4ced85a217da675cb2316a933a63098467199d339e2c3861299cb10dc3054ce386560d7a670c381070e337e079860099bb0ddc2fd4cdb972200dc656860a99b310d43054cd786ee102266ac6170bbe15841f085d299a7065c11b4bed83fe2fb43094cd18c16052c08e8142999f184c2758586999b01bc2fc4ccb8c16141c5a78428999317fc1c083eb0775331e0998608998b17e417d867f05f932fe2fd85f9197e186c17b8ad706c1330e292852116b133060fe81ff073d31f62fc8c7d16aa0b5417d4cbf850a0a2430d4cbd8a3e0d7a65dc6030be632e61bb83fe996f18541288221196b08fc331823c996714a42918b589963040c07d8c7f195f0e043004cad8bf6145c655c37706bd32a62fd850b06960d82653c6130bba2e8a652c2410c29327664e89ba9937326c5044ca3993a26f2650cc9d137d327e64d8a0a993b26dc5b689b8993728145b98a0699331854113823c987b0d2c61e4c9781fe17fc07f80fb020618041c083b8989b31344e74c95989a2742649cc4d13a532464ef81af13c1323e0c7815e991b17e463e8b5505aa0bda645c0fb022d32265b881d2990f18540af823d157a2d4a642c3db0809320e127861699030dfc29d4c7f879a180263ec2a1055e2d5263dc49b093218540ce860a98f32dac0fd815e98ef17ec1af8369169230f263ac1390c1131ce16d80650c0131c6301830707fd31be2c385890a922cfc5ac4c6d8a9a1554635c2370c2931a62f285df0be2185430b82210475319e09b860898cb0b845aa4c6387aa1012630cbf10b0e2ce42718b5898bf180c2ef8c5d87c2101262dc23d0c2931662a6855518af08e430a4c5586c617ea629c5fb069a0d8a628c30707fd313e23f848916a931364e58b6f1399312e1008c498ab617f2623c1df03a531162c68612968f14f429d8b3f168e2d62621c51f0b693106242849116a930fe2e88616987b0d0c5ac4c3b87020e9261ccb710a1e30e258ac6170b9a2c742e94c2d81f603e407e810b185a2c54271860c962b185c2eb854d0bfe15842c98b15010202242fc85f7054630ac2cb84870ba22c7c17d4b158c2e17fc2b085d70a9a163c2c9866b0bee118c61586170b2e2c542e884a903852c5630b85970ba212a458a81c70b7e198428d860a987310442654c2d81fa03e407d80e5185930de29e860c986b020c18585f8986717fc1dd83b5070a30be5888b54985b185c2eb854d0bfe15842c6858f185a185c2eb85ff0ac2174c59b854d01be17dc6178b5907060eec1dc8ae505820e82618c4a316a930be290860c985b17fc2b0854d0bae16342cb85f7185717fc22f845d18532d541c282b10771309e07c8107175930961a2834f16b1308e2b485630bfe084c30b4c218382307e0cb81930bf20a443054c1d865e0c945ac4c1b8c2a15342dd4c198b76185260bc52f0c1930560ca81c498270c442fb4c118446169c30b4c0f866217ea606c6010b420b841e64c0b8bee0ac414f82ce9813093430b4c0796e62d5a602c17702e22d4a601c60d0a4a13742a14c018bee00ac01785f5054e0b225ffc24b0c2d2ff628c85fa97f70a9c1cf4bf98c062ebc1ff4bf7810202145fac3ff0c052fce2f580810c052fc6309858d0d32162a5f7c13b0c112fb62aa82050bf92fae5388a8097d329bc5404b6596ca265a5f3cb6513292f965b2899297c72d944c84b6396c6218a5f0cb6310c12f7e5b1885e97bb2d8c42e4bdb96c6216a5eccb6310b12e665cc87f697132e243f14bd797121f825eacb890fbd2f4e5c487dc97a32e243ed4b6196c21ef25e7cb610f752f365b087b897972d843db4bc996c21ed25cbcb970f552f1e5cb87a897272e4c3c64bc59726)) (q (ReplayFast.packedGroup 6 0x17da68dcd1b0bf52d1e5a3860c98c331843094d31852234c2763c0d70bf937a607d8de895772aec2fe4c8199021832623cb71188d334e66986149d8b318c3014c8f96d6323a61dcc3b0bf92a0e21c8a829b7b36f42fa4db39b66184a6e0cdc10bf9340e681860c9d8703dc3004ec181e2180275fcb69011d3af606a85fe9d770f443004eb98806180a75bc3670bf53ad61b285fa9d670d842fd4eb186c617ea757c5450c193ab620386029d5710043014ea987921802753c3cb0c013a9609a86089d47173430b4ea185f617e274fc0210be93a761da85fe9d3716243094e998b22184a74bc3cf0c013a561d085fc9d270ef42ff4e91877617fa747c3b70bfd3a361d285fc9d170e8c2fe4e8985ee17e2743c5b50c293a16212860a9d072dd427f4e8196da116273fc2490c2d39f6214860a9cf709942fa4e79819e17f25d8cc23176139de10e86129ceb08fc30a4e7386d217ea738c2f90bf139be17a85f89cdb09a42fa4e6b80e617e2734c2c90bed399e1cf85fc9ccb01d42fc4e6380ee17e2730c1450c15397e03885f89cbb0b3c2fb4e5b803617d272cc5410c19395e20c86089bcf2d346f34e558c1a05340a5853b09ca1822729c0bb072217fa728c2750bed393e309855109c633d2726caf30a4e186a6f6c4230c15304667b8c110c0133ce295852d0c35379e5a18de69847308c6794b0385ea33e45818b1b1bd92ea62fe82a317512d6e5ad86dc9c972d6c36d4dcf9b9e21a2724cdcf10d5391e6e7886c9c8b22ec45f4e4391762302720c8bb117938fe47188e69c7b238c4744e3b91c623926e6cdcd11ed38e66e688f89c6f373447a4dcb9b9626c26e4cdc913b1371e6e38a009b8b37145084dc39b8628626d2cda51479367e6cf8a449b3b367452a4e359b9e21ba719cdcf10e138c645d88c29c5f22ec4624e2d9176231a715c8e311d538a647188ec9c4f238c4774e259b9a23ea711cdcd11f938866e589b29c3f372c4da4e1d9b92276a70dcdc913b938666e38a029c2f37145094e159b86286a709cdcf10e538466e688fe9c1f367452b4b8997121fd2706cda5147d382e6cf8a4697332e644074e0986a20d1c5ac4c23841a308c3094e078c26118c2c64e0583ea07dc5ab4cab995617ea701c25f04ba186a700cd2301e537fe2fc818b00ba01d26fec60d0a2a0ddc29d4d699ad218326fdc4690bed32062768c809bf3158467a4df78a7618326fac5fd074a2b741cf4de18bf62e1c1b18ae71bc137ce0a7860d0bf614ec6a384dd1a3534c62fc8b91051a34c26f8c27704de186a6f7c5610c2d37ae24a8dea9bdb2b845aa4abb81262aea6f5c5130b7d37a607c80fd0c2e17fc2b085d09bcf2bb45ac4de58a26182a6f1c5fd070a0a7c1d34de1969a2d626efc617044218026dac5fd070a36d26eec381074d376e08e860a9bb30b5416c8b549baf099c2fa4dd582020fbc2ff4dd381ca184a6e8c0df01ca17f42a68612978f0df43064b97874e17f25dac5f5003618940104b8786be17ea5cac5fb06860d9a5aec5f705920b4422e845f15be2d525cdc06116a52d863b7877497332e645c4cb8916c22e3c5d08a8516be2e2c5cd8b5d16b61b6c36b8b950bea00b436a4b9596c22e3c5d08a8516be2e2c5cd8b5d16b61b6c36b85f704ea1b525b0cb6117261dbc3ba4b6196c21f445e787cf172a1e925adcb5b170e2ecc34e869b176a1ab431386ae96c32d845cb8bc50efe1df45e387970c821e626e7c60d0bf6219c1be88649b9b37343008dcf0c0623cc07e88f09b9b373430b88f307da23c26e7c8f31a2623c26e6c8f31a1a23c26e5c9ad16d626ba6e4cdc90bf2275c0cc89d49b93275c63d89d49b8f27f45b889fe9b8b283c3068d691419370e50a8b75142d36766ce86011b8618545298c1114a1370e5288a531b3a312e2d186009b3b294c67b8a509b4b28e46d286131b3a18546258a3a9b4b28e451d8d9d0a9e18526cfca411486367c679ccf30c2d367e6cf8da50c25370632480ce9b7f065c0cc8d36957702f40674dad97da36b2552c5f900e601bc31d81c1038a2aa45528abb16a536f6010862d003d36ee19e861a9b73308c2b08bfe9ab3248c2068924953b0c1c2fb4a9f8ac23112550caa1153e2a746ac4ab58bfe2ad455980d49b6f180c04481169b6b0a7c1d14db38cae08726d8c3b90bfd36be30082df071631fa6d4cda90bf536b62d982369b57045c3014da986e6338a6d1c60107aa368a6d3c387018a17fa6d2ca41041a290a6c9c3a70bf936865318a669b33016c0308c0496932d345a4860d19ca34e46cc85f91b42364c2fd4da3870231fa6d0c089061a180a6cfca411846290a6ceca3917da28ea6cdc0db0c060c1c2fb4d99969a2d243068ce51a7202146c985fa995f348c6574d9781ea18026cac2cd0bed364e5a48b4d16a20d2c1be83770c02180c6c886131ade045c06f8259183617f26c8c0e50c05363e05080a716ad33960a68ce49b1b35840bd8ce69b17012403a8a8f019d358612b8d609b1317fc2bd82c30771361e30684ed1ac935b66b686169b0b1d5c15c87589b07091c30b4d8184b6184a6bfc0e50c2535f63fc83370ff535ee3068d691ac935e631680729aef182c213868f084935d60c4819116a535ce13185f49ae317e46a081bb00e935be07d80f901fa185c2ff8d6d8ac2358a6b5c5bd0c292fbe09a862917dd) (ReplayFast.packedGroup 6 0x17ec3058325065e33fc28b8cc319ca10cc6bd86091ae200ac0e48cc7156a04845a94d338bea0cb42fd4aad89522d52779c5fb1de60ddc3064ef3860e17e42fd832d0bea0c440cb83130c5a39ac55e8ed3009a011c197832518223bcc12b8c0517b2071c30b81a70c1a17846618aad1a653bce18385f90bf60cb42fa8311032e0c4c3168e6b157a3b4c0268047065e0c943098ea50c12119430685eb09d63a6c7788aa519ca2d1a778c61309d63a6c12786171db6157467e4aad9dba3b8c1ed85ff0c02347461380ef156a071c5568aaf1d793a962fc8197005605bc30685eb1dda185c6618cff19ca07040e482311562334428b84331af63a92776c6751dd93b6e30982591db62eb2777c029035606c430c4ee792ca10744b14bb9928e250c5dc8ee69ddb349c0e34eeb81ba17fa774c55d0b253b9e4ad895712e225b4772ce3b189737344d0899f189639244f88e349dc70f541f08dde9dc3183426e8d651dbf2cfc74d4edd843e089430b83db0c013b6e30684eb19f6172c74d4ed987ca0f5c6ef4ed7805617d276ac2210c2d39460168e510be93b4e023804d16a52e2e22e8b5497b3349c60281c69c1b25444b54e1592a2259a5bcc92912712ef65de893e96fb24a449f4e379c6e2df2650cca116f12f4e71b8b789c8722547214e41912a39026e7cdcf10f5327e64f88809c3b20544174e179c2e20d26e4c8151069388e3f687fe97a31fb44024bc997922f42712ce25177b2ef47118ca19942372470e8e1b9c36327e64f8dc59b8a385e70b8dc39b862f4c5b0cb611c292ebe1838bae96c32d847064d079a0e18525adcb5b17b1392e7258b8a9787392c5e14b8f9c962e3a768ce4b17b138967258e24977b392c5de4e239c96388a650ce4b194137267258dc89c3b392c70e4e1b9c96386a64fce4b193d37167258dc49c2f392c70b4dc39c96370a5e9ce4b17a538567258e149c1b392c7064d679c96359a5b0ce4b16c13b3e1fa85749d9b16ac2504b938b560b925c7cb8f17252f665c7878697872f0c5ec4d679ace1e0a5c5cb8b0f052f665c5878896c32e2c5b04e0f9c1e297a5c1ca2b1705386670c8a229c6b38d45114e1f9c3e2f62719ce3317b1312e70f89e8976738cc4f44b6592ee2d92709c9771c252ee64ba8e129777252c4af4b5f9292257a713c94b12c12dde5bb89329c5b38b47134e119c5a3842626cc4d1c212efe446889e9b4b222c44f4b63907e2d8a5cccb99104d2f3e5cc8824978b2f145e74b9397263692542cbc51b49359e6b3877297172e2c3b94bc194c2299a5dbc6ad176d2e863578bb69c171ab47054e478d5e382a6e3cdc7144138867108e4697b338844f54e499c4227926e5cdcb13c5391e6e589e697172e2c3ae4b8f97162e3a6b3cb8b1acd383e5278e0e9b3b29346ce4b8394622e0a5c2ca2f170938664fb8e189c6b27d470c4e1f934a387a719c9a31c3d2d964c58b649c2726245b24be7930e2f9a71dc98517cd2f964c18be49b9b26045f24be392fe2f8a71cc97d17c53896712893a977b2ef44954e25977a249a5bbc91316ed2e064888b8096ff243c5bf4b7d921a2df25bdc90b16f9388e7118b7a96f3241c5bd4bbd977a2de2711cbbd1211389e4708e269c23237c7134e2991ba38a264ec8db1c5138ae46c8e2a9947235c7154e3d91aa38f271fc8d31c7932866508e3e9c6f233c71f4bbd977a38da650cbbd11a138b645c8e2c989b22dc7164e2f916a38ba64ac8b31c5d38c64588e30992722bc7184e43915a390a722c8ab1c8537266e48e449c83229c7224bbd977a39026e4c8a9177b2ef44494e1d912e2ef65de88789c372ef443e4b6390a62d8a5f0c85117c1326e4278be097bf21345ef4bdb90962f7a5eec84917b9327e64f8bda9b9f21145ed4bbd977a373a64fc847177b2ef44164dc590622ef65de88129c2f205c5decbbd0ff9370e4008bbd977a1faa5e9cbbd0fdd2f5e3e68bd697ab1f2c5ea4e159c2a2f4a5e8c7c717a52ef65de8bd09c2b2ef43e44bcf8f4e2f3a6d2c7a5179d2f363d18bcc97971e845e64e0d9c1a2f2a5e4c79d17952ef65de8bc89c1b1e7c5decbbd0f012d865de8784971f2e3c5b04bc397862d825dec771177a1d6a6b3cbbd0ebd2d6e5ad8d669c97392c6b34be994d62fa26cfca6d17d12ede34d8bb69c171a745db4b839706382a5c2cb851b3d2e0e5c18e0c970b2e146d24e199c3238526e3cdc71b85386670c8e169b8f371c6e24e199c32327a6e3cdc7193538664fd8e189b8f27e46e34e1f9c3e386a710ce211c39372e6e58dc89c3f387c6494e219c4232526e5cdcb1899387e70f89c89c4338844e34dcb9b96271270fce1f194138867108ca29b97372c64e4e1f9356387a710c9a91c41372e4d38dca96f324145bc4e279c4e3842714ce291c4538ae7158e249c7b38f471c4e3f9c7e373271bce37119a38ea720c8a51c812d8e5b18e1297c32f847194bdf97be38d25eecbdd1c8d2f6e5ed8e489b9f373c4218bd897a31f145e84bc98f362f225c5cb8b17412ef65de8bc097172e2c5424bbd977a2efa5c5cb8b16bd2ef65de871517761b645dc4bb7976e2ecc3584cf799ee312a6fdc17b1bf61822765c54f1d932fb430a4beb94d22fac5328a6314c22fa4536867714d5355e0b78d569ab705bc6ad4c6f98de184a687c3131a1d2ebe5d785f89ae306fc6b84c019802))) (q (q (ReplayFast.packedGroup 6 0xc4c2fd860d17fa17ac75b8b871722343c5528b9f1692339469c8df7166e13ac2718b590c122bbc0a58b971a62182a75ecebd19ba183272ac1c71cee2dc46118617155a30fa75ec3111d7a095c60783070bf2065c189860d0bf639542fa8d7919b62af46878aa51da62e7c5538ce502e2330463681c718d62acc2f385151c0539562fd860d06223af412b8c0f060e17e40cb8313054e327c660860b18d6179c28a8eb7170e2e445528ce51caa2d246fe8d39166e2d640718e1a9c0739dc6b48df69def2eb477185fe9db3140c5ac4c3993be2ab44f04cbd851a32f275ecebd18721832752cb5907120d0c74b4ebd860e17e40cb86131d7a31b4607860d1d4a184c30685eb06220c1c2fc81971d7a31b455a86090bf63b643008c0f0626327c305814b03822a946fd8d8d17222abc2718c76955f339c59c8c449d7b3b6430086131dba18341bb85fa9db72d646618eda98730ddc2fd4ed99db217ec1bb860c98d3147c2df4ed986220c1c2fc81970c263b6463682210c2e31a41138c0f062617ec3068ab50c1230e4752c5f519b63a9261cc2a71cce30e41d44ab58c2611946674c398c1a356c0e08ce50296182c28b8c39051a0dac5778e4c9d4b343c553cb9f0096399a76dc55d1ac53b66110861706220c1c2fc81970c2631a41138225181e0c4c12c860d0bf60ddc62f8bad0bfe041c76c85f51af2336c0778d0f173e012c7698e671b26154476d85f9044e3b4c026805901de336c1bb8225032e2a9c752851715de3ada76dc60908ca13ac76d8e9b0a2e308c2e5860b1a06339456481271a3a2ad475e8aaf03913b6e30984651db53b6618882590c2618342fd83770442185c62f85ff060e17e40cb8c69175a041c76c8ef7045e0894607831318220a9c68a8c9f0c16380c5c88037006a00cc5c38e730a223bbc761806b1cda18246828af11de139b630685050a22185c30981971a82052c7368cff19862d6429a855d1d3634f41638d5d1ae6348c08f8c8e9cdb2da45788bbf1cda047c73d4eef8c1a185c30980b31c1202c41a38b7309ba15742928cff1de22d5c74d8d3d19ca18240f1811b1bf6331c77781c89c07184c188860d04b20ddc62f85ff060e17e40cb8c69175a041c18783130606343c7358aa70c12119413984eb1db6333c74d8b330b963bc46818ce508622b247018019081e375a64fc28d19592ab62578aac9c372bbc6c94aa79a8217fc305814b03922b24553811b1a46347455a4bbf83c607745ab4a85944e14bc5124b6189ba2d625adcdc316b62f2c5ea87f116c22f4440c8dc917ba2a145eb87f3100e207c5c48bcf101a20845b1883b19362efc70d883717b622244428c9f113a226c44c8e111c5e38c47218b77193a328c71f8b5f1dc930e62a884e318713b965c08b7f16f624c4497892d128a250449e895b12ae254c709897312de3b92736cd051cda39446634efb8d2a30da6b0cd610c113bce5a98c05034e071a607c311060e17e40cb83131822303c7798efb04ae07e40f0860d1dbe17ec19683770bea35e455e8c8915823bd43008d990c2e17846234ef584ae065c02c8ef5180a013463c4c89957a07846448c6b0256179c77a86011b32185c623c3db01ca2eb26cccb711b32368c06e85fe96e3071c1228e769dbf18347798efb03c207e4607831306220c1c2fd832d064a17d46bc8edf0c1607c40938c889dbf17e41bb85eb0a2e3b7c6728b710c1213ac6fb4b71957a17d40fc825716e2065c0bc802b02463bf46238cff1b7a08d430b8a8d034a2f647698b6b190d3b7e12b81970436070277ac0591a4630145a0c1c7156639da77dcef316e2303c18883070bf2065c18986130c1a17ac77d85fb065a0c941bb85f51af22af45a08b91006e182c28b8ef518aa18041a58c1d1dbe182401581e3024637cc6de8cc715522a340ba8b529dbf3b7c3094ef5832e088430b8cc31dea3bfe6a08bae96830ddc5a04efd838e19740e24efb8c2618342f58ef316e20c1c2fc824f0c2e17ec196832506ee33fc2fa8edd1de233946bc86010c12350401581e31df3048c6634daf9bee33940e04b419af22af430985eb06220c1c2fc81970626343c5528a87009a3b4c6728ea50c1213ac2328b471d353b7612782591dee185a5d7cd4703813bc630984651de135e618385f9032e0c4c6bc8bae9def0f6c77b4ef3860e17e40cb83131de639946668edd0c1a17ec5c88377060e17e419685f5006e182c28b8c55065e0c94188830f06260c0c5a08ce51c9a185c11086011ae230746d780dd0bfd36be11086010622095c55e83070bf2065c1898c111dc6368c1c08daf1b320b8402d8bd916d631e46a28b55024215bc30483bf09be395e6f38e589c9b17846618d389683145c62a8257032e35840e08aa90c1237ec0bb84331a4618046b88349183a137c72c8b411c9a09c472b4ef78bbe2eb276ec313060e0c442fc81971de633345c88e650c263b7430685eb0bf60cb41bb85f5006e182c28b8c551dee07046f98b490c12307476fc4eb08ca3b7c6904ef78a2e184c6fd8ef71dc2307277bc51718aa35c45a686011a823bd630484eb0866151a545ca8f15163af26b8c50b06963152699c34b16b13b763068edd06ee17ea76ec311049e185c30685e104b2184c18385f9032e0c4c7328abd199a2eb462f8edd07b617fc68e8601020e03bc02c8d33006e) (ReplayFast.packedGroup 6 0x3d5e672860c97af0f842ff4b6387aa0f6c2ff820b0c2d3d3e7378f4f19f139c66208e709a5f34bc2fc4b5b9ad2085c6734e51887610e40e04c4b8342071a79fcce5086a070279ecf3d1e7e312a5dccf3d1e7e2ee278bcf171e7e394479e8b5a9c433cfc7104e259e2e39447124dc59ca23c5c6e24dc39e2e39446e14bcf979e2d8a725ce511c952f0e7288bc29acf39446b34e179ca23c5c70b4bd19e2e2f425c7cb8f17ad3b467288ed09c673cfc7194bbd9e2e39445de4e1f9e7e387a70ccf3d1c31388e78b8e229c6b3cf471a4dc79e7a371a5d9cf3f1765392679f8e489b973cfc6e54ca19ca23c5c6504f559e2e1fc27a9cf170fe52e265c4880c9bcb06546f28f518332065c7434f4f95be2c6c5aa4f4d9d9608043094f4b866a026c2fa4f499a1a185c1f083db0bfe309c3004f0d8c1a14547864bed97da16b46088c5a9e8f0a8c7454f458bf237647504f438c2611742b38bf09e8300dc0cd8ccc9e472e441468f2319992f16611856118113a8e30b85611d453a9e3008ea70d123aa25c6c0df0bfa17dc1c082a31d15325e6a28b550ace325a70acbb71c292e662d08d369ca703047298600979f2e245e7881117321fe432687fa971f39445c787990f2e2e345e24bb792f22edc4bd4f3f938237ec4e14f3d943e2ff450e4b8997123c5e78b85f50fd2026c3f34f178bf61fa419a87e69733202c5cc4bc59da22f1256dcadb1e2e1822788cb911e213cee2af8e9a9e7315847034f3588ca3cd279bc46308d63c9a79ac46308d63c9c3044daf8eae36bc3ac4f338c2a304473a4f31924604944924e019c021802797c615033631aa796c3d508113cae70e8dce9e5317d408e8e5a9e4f052c0ca81c09db73b6c30b4f258c0230f474b4bfd97fa1832791c19b0c1537566868dd49e43159474d4c3385160cb45c34b1d963a170c2e48c329e3f02cc7604c17944e305c5124f1d926e196c49a4f1b924604a44924f198efe0b6c3be4dd79c7e20cc7228dd711312ede4b2865f12c5358e30b8b59198615ac6b14e0b9c1609845db4f179246103c4924ea59d4a1802664cb3f19913c5649b812f12693c4e5c88f071e230bcc6664f0f980e3822786ccc31ac93c2e0928e5a9e0b10cc7824f0987d215847484ac3998e2b0c5ab4f0798f6125c2fc8f05832a182a625cb7d12b225cc71d8b7912aa25bc6254f03865a17d2780cb6d16a9321e26e856519e9311e30a8599183139864ef84a713c12b365668e609b33142428e8b589d33157474c4dd59baa185a644c33f19113bd62b08ac184aa185a617c7fb1b1e1fe258fcb1f185d322619c8b589bdb102c6f64edf944e38145124ee585ba0b5c5aa4dd797ba21fa73dcb831c1d2b6e491811f12492b7656e8adb1b61323e217861a9ae70de42fd4d5d8bf2348c7324aab8bfe35145aa838f1d252fbe5f7860898cf319c5558cc69de3182414582910bea182c5cec02b17392bc64158e09105134161438c251d65394636a8e510dad380e43a8da710ed356e4b289631ab6106c30d4e6d944e32cc5124ddf87b20f9c6ef4eef8ff602943fc4b47835205240e54eed8c9602b277bc99b19ca2662618c4a5186136be02a805316a536366728df699ab02a430c4d339d6e2e546994abd8c2615442748ce69b171dfc02f877c9ab7259420f89629d8724dc0988934995732ac2fe80e30c1a32ac2fe8311060e17e40cb83130c2617ac7618d5b0bf60ddc6c58bed157a185c66a85210a4a36342fa804b199a2e4401b860b0a2e3ac46f08ae7166231846fd8dae99ab17f46088cd501ae17fa55ec5fd04422af43004d8b995617f476180970c1a17ec1bb8d5b0c2617ac18883070bf2065c1898c111b163bdc02580510bea0c9c1998eed0c2e330c66a80d70bfd3bb63098d271dda071477e8dfb19ca18242758b471d353af62fe86531cf1356e30686131956093c12c86170bf60ddc62f8d790bfd3636193833319852ae65748ae51d213bee77d8d64985f2b7c6174ec38c1a184c2f58cab0bfa0c4418385f9032e0c4c2fd83771ce6182c7618bed045e2ad43048efd02962ae40e08aa51bf636346ad8b91155e138c75e4ec3995617f43068ec30bea0c4c18883070bf2065c739860b06ee3bbc7368b871722380c5524e6d8a2a07cc6354ec3860e17e466d804b1a1d3bbe65585fd049e096430b8c5f01ae17fa739cd3119593bce2758dfc9cab33940a58df709d618226f1c4eb194d2dae2b08db09b1717f46c585f8968335142b38db09af3035c2fe4abd81be035c76285fe9def17f477b8dc09567159c5aa4e1b89c2139c5ac4c0f8bfa17e40248e65151e370277bc0df0ca63bda75ecc770c0132ae3068cab1d7a303c70d8b91028232b43054e1b9c360c443068ebd156608cc1188c0f060e17e40cb83131822343c7358a87157a30140718d7907fa0fdc3288c05168236cc5a985ff16d6378c72a4d798ca22dc46d986170bfe03942f08ee31759386e188860d1956339475e8bfd156608c460783070bf2065c1898c110bd6386c2fa8d7919b62af46878047154e01345ec8ef30b0615f461f83f71bed386e3068ebd19562ff46078e038bd633942fd8377193e37dc30584eb02961822655cebd0c1a2ff41188c0f06220c1c2fc819706262a945c88caa968305c45a04ab3956617ec1bb860c9567184c75e8231181e0c4418385f9032e)) (q (ReplayFast.packedGroup 6 0x39cc32e8aa49ce72e447584b2789c618327b5cce7155e3dac271860c96532f9c70f899f1f4f37345f28bb712d13c362fc86150bca18047868fa716522c9c2a48c610c193c367a88d751d9615342fe80491e193e9e2fc86011a46182430a85e51f4e3b2c2a685fd1ce62a846a48efd16a62e4412a822b0c1a0ddc5d68ee11e923b047048eb09f4f17e43008d230c1218542f28e8718322abc6228ce7163235a47d38fa31e962bb42fe8f97183a17d45a8802b1cd62e4401b860b1d62123c6b98eed0bfe36d45594aed8c0217e46a48e651722012c30685f506ee0c9c5ac8b511d613e8e3008fa31a922e443068377170d3e8e3008e67173e35727d3c4ed0c193b7e2fe85f900923b7a7c8cf910c193e762a68f4d01ae39cc2ff860101be3b127c8c615060e0c4418986091f22182c7ce8fa70a92147c7d185e506ee2bb47d08d311a8e2da426e8de095db2bb41bb8615060e0c4418986091f22182c7ce8fa70a92147c2fc85e51b7e3b1c6a38b6916962d82763c6150bca0c1c2fc83111f22182c28f8dbf19ee064418986091f3a3e8c7d38f4d0a9215345768ec70bea012c1bb8ef70b8e32cc5a58b5916862cfc6e08e53197a349c0e1825504a62eb45978f491cfd32f66e08e53197a02fc2ff8f591a493bde2fc86150bca147c6df86091f46012c1bb8fa70a9a15247a68ef716b22dd42cf86011576319c76fc0bf1b81319e3048d751af62fbc015812d18ce2bae0918b569def0ddc30a85e509ba3bea65ec0951d7939fe0c88d751a4e084473f4ec795da18541838311062618247c8860b1f3a3e9c763860b051a0ddc2a4851f06220c1c2fc83130bca3ac46f38cbd16b2137477d4ec79f22182c1468aed06ee18541838311062618247ce8fa70a92147c2fc85e51d8e0cd477b8b59197a3ac2739cd4b1a4e3c3605f8dc09def1854183831106263e8c2f284dd16d218542f283070bf20c441898fa11b7e33dc26e83770a923bdc6a5804900da070c6ba825504a63c345d68d651e9214a473f82110bfe2cbc7628e5319bd3bde2a68f4d1b823af47298ef69d8f0ddc5c34ef781c62cba5b4c14f1bf932f65a88b491b7e3e82597c5ff0aca137474782c31d352bb61bb86151f22182c28f8aed165e17d41938cbc95db2b945768eb6965f0c1c18883130c1218547c8860b0a3e3e747d185f900961e644bc8fa7165e18046c588cb108215245968af116d23bdc1bb854d11223d34648894f0f8227b42f28d9f14b21fec76385ff1b0a370405f8e73064e0ca45738aeb06463ac47d28e471022037c7c380e3172235d401589011b421dbc5248f151cb6383c0928123124a3b7c78b8a2d170539ce7a6854d06ee0c1c2fc804b1b8202fc7298ec70bfe15242a5860b0a3e182418985e51ce6336c7898cbd1a0a36fc6778cf701ce3e0c04a8c8e965f18545968b2f06ee152c28f85e517322e545628ae901ae17fc1ea8d451d252e6630a84831731323e18385f90bea012c3058303061e0ad46a28b210056037c72d8bad024a0f7c6478e7c9f07064469385ff0c123d9c7478f8317fe15e473f81bd1aca07d4702802b177e3be27d3c6150a3e3e8c2fc85e51ea23e840a78dfd0c1a0ddc27184dd1a8e34c46f04fa59a623ac27d1c5f90c2a17942fe8f970a9a306c2fa8f511f42053c6fe860d06ee13746a38b4b183a2a9c66d8ccc9ed7167c7b54fa1839219b40e04f9d8c2a3e4430585e50a3e3e742fe854d1d0e185c60d8595060e3e5c2fa83131f413cae0598f2a9f4317942a68fa106ee18327d0c5f91ea23e847888b87180630727d0c5f9154e300c60e4f9f95622fba7cec6171f0e0ddc3064f9b8abe11746224e9d9a8a3a727c8cf9106ee18325b3c1a716cd2dae5b585fe96cf068c5568b6716a53e662cb8b549f2f17f42a68bfb865a2fea7c8c313060e17e40ca86151f223e5c2fe854d1cce2e7c15385f5006e33326a1cd430bf13e5e18385f906260c443048f27032a052c0e4866d1f0e185a7cac5f5012a00dc015811d0096396a7c8c6150bca0c4418983070bf2182479381950296072433686171f22045462f8d790bfd3e4e30a8d9916b2165460c4f0d8c2a17947864f91865a0cbc19285f5173a35a47864f8f8c2a15342f28f8f0c2e3bcc1298ab50c193bce0ca85e503823d5c779860c9f1f185430684eb1e193e362f58cb8973b2e743044f8b8c1a37dc7c4cf051ca12b1659a8ae516b13b6e30b85dd1db52b1e5638ac518113e1e07180df01ae184c62f85fe9f0b3cfc3064c478bb6311a789c5f91e262e1a7c1cc2301a63a3a7c0c77f0efa3c6463986009e572bc47b68c069c7b38fc71e88cb1c823dcc7954dc793de371c5144f558bea2e840098e4697ab2f547aa4f7390560d344144e1f9342387c7248f729efb3df449b4f7f804e003474f4f7d882a24d27bdc389172d3de628a860c9beb30746fa4f778c26036c2ff8f390bed3dd623285f695b706140d081c49e373c6c56d85f49ee727c471a4f718ff632243fc4f6f973e3a2a7b5c5fd1ed62d62701c87510ee380c1c686009edb20ac414834d016a18027b5cc1d07123a327b4c6010ace15946ec8c3d1d4d3d9e2ff8e930d163a3a685c5f71a161a046ca4f658bc618327b1c5ff07023a4a7adcf5b19dd3d860b881a503853036300838118193d7e2f5860c9ebb06546664f5b8322348a7acc3d50c01) (q (ReplayFast.packedGroup 6 0x3e343014f7781ca3dda7a0cf410bf13d1e7a385fc9e133c242ff4c33986617ea6c6cbfd1b1935c66b885fa993f327c2fd4ecb9d962d6a77dcefb0c1935266d38d969b33180407d82211b2d3b662878ed89edf254c4aa8f6f129d356e4bc8b7d12b225cc71d860b1e7a387c49b8935133e37344b68ee71ab6105c5aa4bb18c2629242a68a5b1c1d36563438eac9ab33c6c6ac860a98df0c1c1518e6e98933d346244d438c060f5475c4aa79b9627ca57acc2319ee17146864fa58c060c445fa4d0d8c2e34345ff4e1b8c060f8475c4f399e72184a7cbc8751ca621da774cc1b16323a1a6fac5e51bea3ba25b7c6150a3e120c7434ee99eae37f27c8c6150bca0c1c18883130bf23e442328ee90c2e2dbc2fe8f970a9a17d470d8c1b1ea23e9457a8aa7009a011c60e8d27155e094c10d81c695eb0c1c18985e50bfa15342fc8f970bea386c7a88ccd006e2bd43054fa59c362d2c7d283770c193e962f28cfa9e2317e47888eb09c3714543064b6f8c2a2dbc28a860c96df2dbc70d83770c19386e30a85e501be2eb27b7c94d1e3a2de25b7cb6f1dd23e44188830706260c0c1fb8f6e9ec33d846ba8fa1038a06846024e8f8bfe35147474f6f8c2a3dbc70d85490a96185c23285f90bca183457a8cfb09d6182c6fe81951eae3e946a18b9f00962a942fa825304e60c9c74d8ee118de36545a58d45162634dc5d8849d1d9a15ca7d2c1951f4217945c88de104363b826a1c5f90c2a2bd430581951999386e30a85e5183217942fc8f511c36350c2fa867b1d61350e6a18fa50c15386e2f2846515ce2d4470d80e319cd3dbe2fc86151ede180457a860b032a36647358d4900ba2db45504f6f87aa035c2ff4b6f9dd2185c7c88465060e0c4c18183110c2a179457f8b6f1ede3de41fb8d2b1e1a3dac305860d0a2a30642a48aa10bf206542f2860d09d637f47ab8fa10a2a3b7c69981c504323b82550c5f9032a18045508ef29dbf17e40ca85e50c1a13ac6fe8f571f4214546cc81b515493c366958b6f15fe18542f28b190b4218047868e871d96153476f8ef31f3a182a57ac5e50c1a13ac2198dfc9de717e430b8d0d08ca17940ca8d431de617d41398d99199a183467d84eb15ea2c9c74d83f107e63b3c7708bb09b332e445c34f0d8a2a1832695c5f90c2a17942fe854d1a562c64743851f0c1606547864d2b8c2a17f42a685e51ed634ac3058f071e193de67bc86150bca366460c8c271e413c362fe8f970a9a3c342fa4d998c2a14543064f798c2a3de428a860c9ef3185458c85e51d0e3c84613c3770c193c862a685fd0bca037c5d64f6f9dd2185c7c8846506220c1c2fc83130c2a17947b78f21184e17f47bc80df17593de61bb860c9e4318542f28f211ef218542f28c1b0bfa037c5d683770c193c862328615163216747bc8e871d9615242a68d790bfa17fc6e0804b01c617d41938e1b1e422d627b7cf9106220c1c189861507ee3dbc2a6832f064a366458c8d070c19366630a854d08ca17e42f28c191ed636643058aaf04363e3a613c32d0bea0c9430a854d16de17e42f28c27183234ac7b58d991e0e182c5578ef3006e2a245478e62984f0c9430a854d16de179458c85a10b3a3a1c3008c1d1c36147c55785930c16159477980c30bfd3dbe7b786150bca309c58c8d070c19309e30a8c190a2a18327b7cf6f0c020f546134ef384a630147794c278bfe035c2fe4f6f86260c1c2fe861507ee17947c88f6f0b3a3dac3058d430bea19ec6134b27973e01446ca83b31d36094c5ec4c278a122cac2a48de119f53dbe2fe85f90c2a3b2c2f284651ede02e42ff8c270bea350c3058f9d8c2a179430684eb086637f2613c549064e386c5ac856501c63a6a7b5cf6b0c29350e2fc81951a853dbe2fe84651af217fc6e08b9f0096038c2fa8273064e365470d83b31d353dae28f84831a6d3ba630a8ee91ed537d6275860c9dd33ba41bb860c9dd315347c385fc9ed73dac1bb860c9d672e447594f6b8c2a17947b58c190b2a0c1c2fc8f511f220c4c774860b1bea3dbc2708e1b183a2b9c7d285fc9beb16542f283070bf23d442328df50b26386c6138e8d15de3ada613c3131a622e1a6fac5c119f53ba630a85e50bf23d447748f0d0bea3e1c7cb4ee98c2a179460c85950bf23d442328ee90bea3dbc2708c1d1a8617f27b7c4650bca164c2e08cfa9dd30c9c1998ee91f253dae30a85150c193c362fc8aa7006e3332774ce1b1dd13e4630a8f9108d618240bc8f0d0c2e3dac7b7860b1bea153461383770c19309e7c385fc9beb18542f28e8718322abc6228f9b0906123c2ca856116aa17fc06b8df50bf92e6e02d8b9a9edf0c1c2fc81951ed63c3430b86091f2205d40b7817908d60c4c30a8f6f184e15347c385fc984f18542f28c19188a311c67b8561184e17fa7b7c3770c19309e2fc86011a46309c66f8d5d018a02e47b74f6b8c2a14543064f0d8c2a3c3428a860c9e1b18241888f9102ea05bc0bc846b060e17e418986150bca3c347b58f510a9a3e741bb860c9f3b17f406b85ff01be3b127b5c30706220c4c7c8846b0c1205e40b781751e1a3dac7ce83770c193e7630a854d0bfa05d42fc85e51f3a3bf412a8ec501ae17fa7b5c30706220c4c7c8846b0c1205e40b781751e1a18542f28c19155e339c7b58b270c1a0ddc73982551d8a035c2ff4e73987a) (ReplayFast.packedGroup 6 0xe4c78f80dd186a0af41fc85ff1aba34bc6d88e931b462d1460e4a998c2e2ffc0d68d2718122a640cb8d0f199a397c03f8fad00ae180475683d50bfe2a2c5638a9719aa2d5a5ebce87054e17d41518b9f17ae065c64780e5151e2cec5c88cdb16c217ec1bb80dd175a2fd45fc8c550bfe0f5460286009677343c59d4a8f9d0e2f5c0cb8c8f054e17d45478cdb1dd617ec1978325186a0ddc6618d8f1a712a3e5eb8b9f1a1e3baa5ebc0e5053e0aac30a85131d0e0a9c2fa82a3173e2f5c5478b9119b617ec197839307362dbc1bb8cbd1ea203745aa8bad17f2315473285ff16a20f0c60e86010ade3eb47478177167a379c79f8546951f1854289829f05562f5c74382a3173e2cec61a8ccd19de06447d6860117322d545b68d75151e0ddc2fd4a8f951e362406e85fe967733745fa4bd78bf60ddc06e8bd717593a1e74385e704ae1852743c2570cb20a9c2fa82ab053e185428982530c2e3bac61a82c5057a3a1c5c88cdb0bf60cbc192839b16de0ddc65e8f9316aa3d4c59d8bac9d0f0a8c5cf8e8719993bae70d8eea9d0f185428982a305560a7c5cf8c7b1a6e3a1c1cb82530c8606240c886171e0233ba72bcb3d1cad3e6669c8f991bed3c7e2fd8c550c2e3ab478f860116c6314c61e83d518122ffc5b985ff1596349c5ab8d1d0022031c75f4f1f878a3eb47608f1f159e3c3a602c617032e39946ff80591f5a30147b081fb18f22d241218121183a363426f86089ecb3d9412d82550906184c6b586169f5b185c02c8fac9e03165c7808ede96772cec59c85c91d013d6e7ad8ccc9f332cdc68d4b6186222d826b5c54d1f362d527b2c25904b6095430a86130c2e144c7b2854d1ad63e6c7cc4abf98b62afc68b4fa996da3d0c0fd8d229e3f3c7c3004d0183363402746cb5b012a3a325dcc61519ee306428a85fa9c3f3a744a3894312ba25c471d8b651c3e2ee44cf8a891f513f1658a8b5499fb144467e4fc388c2333a7e0c95316533a745944f7b9ef617f2731c5151cc52ca64b78b289f7f180405f8d5f8c02016466f4f1b9aa235d46a74d51834a35426d7cd851b5e17fa7a9cd6515ce330a5e7cb8910822f3a5c4cb8f1712201c7a98eef0bfd3d4e5c78b89100e3d4c7cbcd7d1021380e7018f970bf935666ac86091e36357c3054fbd865e15447334fbb849e349c77e4f8f82963e3c6c64b8f971e3cc63e18c350f81357e6af8f310be93ee62fe83811e8d3ede1d88e5c9f6b0e047454c658c022e7c14f82ab1cca319463f4fb3810236aa7d8c5fd0546399a73acc490a9a39d2759cdd507aa36aa7d7c2a3173e33347d78eb29e6716b47994e478c020e046ec8c7e97432e8400a8e469f5f0d0c2fd4dc7841239da78ec94712b625744a68f1d1281372e5fe8c490b62334a724ce491b9627c46e34fad80ba349c5a9820917fd37f630685e71bf93e0e60f8f829593183421985131bed2b9e5c38ae71d613a764cd8f5713312d8e3018b631d59301e70480b3180d2bee2ff856715fe2bec74e4e559caa1832566cacd15913eae7588b87166a30f25adcb5b0bf5376e2fc8e6f1bb63312583ce6f160e3d3a5d1c0db01ca2e8c2ff4e51886639440c9860a9f5324f46e6895912d93ca61108e7499cb31ec2598ce51f413b261bb8408989331247644dd78c0223247b98dd69cff17e42468e7e992f03fc64b85fe9647180461e8b231e4934162318dfb08ca182412c81931a093b5e76b8f289bf317746fc4b138bee184c22e8e5d16262fc26f7c0f901f637bc2ff4ef9969a2d2c74b4e059dc63ab26d1c60107aa0e046d18e7d96a23aea6edc4911bb13c8e5c88f23052217d46ed8e5a96472c8c75d4c8f97fa144c68b4f8398f6065c6374d0582960702789c24f034a071a633c6130ac2177c6224bfb97f617f26c7cce5086a10cc6b04c4398f606540cb860b18861852644cc891b1d3d260868bc71e922eb255dc2a30bed3d6612986169cff0a447374b2f860e102276cc60d0a4a330c76c84e31bed32f630a8515183139ee30b8bc1150a39ea77bc1790c1209e42fb4b61997617ea783c081039931ee63d8f070bf13b1e0078618956717dc6a28e5c99132dd46444d7386ee1832576cc411cdd3d2e2fd829119593e8e63d8e73983e065c7374e6397fa145c613860a9513253c78e894c9f1f13c43044d079bee2cdc69c4f4d9e9a038c3094f2197fa14547974c278c2a064c6354ecf8c2a2fb43318f32964f0ddc2fd4edf9a462d4c300805b0b320f6c63f4d898c062eb46df8f4907aa0f8467b8d890c2e08240d28d0c9b1318040c88dbf1a4633dc66f4ef399862c5261acc350bed3d367a6854d01be180c77985f71f3b185418385f9032e32ac62d4ef381be180c2a686150aa60e646418ef30c2e095c3068f9d07ee17dc06b85ff16d636245d185611dbd3e7606f8ef30c2e317c06b85fe9de7153412786149907177c6414bc7978e17ea791c28b1e453b7e6a28f6b8a662c52786c61517da316c1108f2499a7185412c8cd29a5718546558615060e17e412c819718b53de62fc8c7b1e892a862fb845d056e39725c4cb8910453d4e5c48820971f2e3c7a94b5b866a17d404e83310bf93c1e783819f0c2930d61898c350c053c8e79185f89dc33b843094d339a6617ea726ce4d0c192c0e58185f898df31bc2fc4f7f9efe17d2623cc470c293e6e7cd86129f1b))))) (q (q (q (ReplayFast.packedGroup 6 0x182c01b82a3173e3c1c75c4f418c0618342f386151a6e182c3438a8d1a260a9c2fa8037173e343c7564d499a921802783cc351e0d3d760408f5c9e0f06546664bd797ae180a742c3551d4d2a3607285fb151a3a1415385f51a6e182c1518b9f1e0e183260dcc1b0c053c1e3018377006e066c78382571e8234046878e8d1d5a3b8c1ea8c5b1d82180273dce7b0c19306e1888cba9e0f180c2f08f0719992a3606e85fe9d0b0a9c69b860b173e0a8c30a85fb0bea065401b8ccd0c061834746c5e71e0d34de69b860c9a5f180470080c316a52fae52e8bea952b18046918a949cb7048472d4fc196fa25646ac8b2992e62ca25d0cba10be92d062ff8b4116a92ca65b28b289aaf1a347564ec183f63eb254ace01152a3b027b1ce3915312d166d88b451ec52dfe5bf8d569f23180c30a85e51f222fd279ecf3d16fa2a244ac8fc097bb2f746974cb19c962f22795c82b1e5620a27d7c75705761d625bdcb7b1e3d397e67786431cbd3ea670e8dce964f35a46fb4f659cb604846934d37854e17d415182ab053e2e7c69b8f6501022c9c0cb82591e82333473285fb1722145c7d480fb01fe18042ff83811f5e03943098c970bd20b846588bed16322c847468d351aee3a147ab8609024a3c6c0158a8d1b793ebe07d860101fe17fc1c085fb0a2e2e7c1518ccd1722399415385f51e8209646ea82ab053e03943098c9705c232c475d8bed16322d44590834318c234d46fd8f3e9f533d9430b8fa90bba03943094fa98c2e3d9469b8dd51f5218047d78393073619540728c1a9f5f3d9459385fb0a2e2e7c1518081032e33345c882591a6e375415385f51f5e336c6548d910caa037c30985ff1876154476dcbed1db53ea630b8f65164e17ec28b8b9f054602040cb8ccd1cca34dc6ea82a70bea0aac14f80f91f520e4c1cd80e518353ea607c85ff01d2185c5c88259032e375466d8b871b22184c616856118b631247d48cf51ed73dac5aa4b279eca185459385e301ca184a593cf651a6e2c9c30b80fb0c02185428982ab053e2e6464b80e50c252c9e30a85131eca020415385f505462e7c2ec8b270c0234242cc86131b7e3064666839b19b63642593cf650c2a34dc61680e50c253d9669b82a30f320a9c2fa82ab053e2e7c30189011a263d940cb8b270bd617cc2f086870bce184c52589ed0c2e3ab452d8253192230d415e8d0f061e0c0c6558be91e8239946c7876f0eb22e4466d8c8f18b636842fd88411786338c5738c55073a0e4c19781fb1c1e2f2c736888f1e6237fc3008341187a31945b68b9b0efe392c5e48e9d0ade03446d84e9d919220445c7881d1596326c68b889d0c023dcc41b8bdb1812226c7178c9d17022d845e78e1116ee25e42ff88a31dde324c4018ca310322dfc7018d5716f6251c78f8e27128625747098e231c3a373c7208bd31d3a28b45c14c6587260a8c155829f16aa31945908b191a6937fe7328dff00b22f62593c6031a262c9c5d64f659a6e180c68986150bce2eb41bb85fa983717fc3098b6b0ac20b045f84ce399c617ea69bcd370c26306c2ee8bf30bd6185c30182550c9e36aa60dc2ab053e17ec7838c1b0c063d943278daa9837306c2fd8d370c263a1c6558ec91f1a3b8c06d85fe983734dc3098e870c2a33dc28985e3183534de7438d371a7e381430a4ce386ea338a702c0e501ba180c2ff8cab0d0e3812701ce031bad35666ac8f6e9e633cc45ea4e9d9d3a35646ad4e3d9c0638f279ecd591d3a3cf278bcf311ab23a7478b4e259c063cc46ac8e249b8b3cc46e24dc39e62370a70bcf311c2d2f267988bc896f335645bc4e339d3a38ca5dece031e622ef25becd5916f92ece74e8bb29943380c7988ca096ef35645bb4dcf9c06373a5e7cbcf1c063692697ce0310fd3c7e6ac892c95333a744ce4b89971220ea5c7cb8f10112b2e5c4883c9813380c4414d179c06221a6abcd59125d2d866ac893096133a744cf4b239d3a268265ccb8f100d34fe2f380e50c0534de7438d371a7e32e465580e50c0532e665c80e50c0532e62fd80e5197134fe2fd85171722185467b8c19073632b46c84d3785462e7c69b8197199a3c1c2fd4e7b945a39ea783c0810c060ddc5fb4d379d0e0a8c5cf8d3718f63334040860317ee0ddc2fd4cdd92ae24f47e0c9731f813ba6048809916ad371e0b98dc69a6f185467b85131a6d3a1e74386031dd2020466e86130bba185c12a864f1b55337674380e50c053ba6743860305560a7c0408f650c9e36aa7b2c2591eca1852678c5f5151a33c2743c2a70bea0a8c155829f173e3a1c30985eb1dd2065c66e81150102323c6668e650bf62e4466d8377065e0e4c1cd8ab501b618242ff8df31e862d5478383fb058a0c445578aa9038234fc5914f0786ee02042f5829f1d923cb41f086010c2e01646a08d4f1e7e3c1c2318b09035e12da66ece871dd2065c30985eb054e17d41518b9f19ba2e4466d8b610bf60cbc1cd851706ee3e3455a8bf718aa0b143048e6519ce2abc0158df31ad230f470486011aae07245f78cc7156204846914cdd8c2617ac6878cdd17e93ba630985eb05560a7c30a85130a9a3ba45aa8f430bfe036c2fd8bd79f223e32743c2a70bea0a8c5cf8e8717ae17842f386870c2e18540cb80e5191e345c62d8abf03f608546048bff159606946938a991722336c2fd8b5b065e) (ReplayFast.packedGroup 6 0x37040e08f57038e17f42fd8ebd0bfe317c30b8f13174a18041108fbf040637f462d4fbf8442180c0cb85fd1a4e35747df8a9d1d592e963018ec50bd6183275ec0d70bf9305e60b8e2517ca2e0a5f4c5fd0c9217f45f480df0c052fa65f485eb0c192fa65f48081186a17ec5fa83770c192fa62fd8be906ee18325f4cbe90bfa17dc75e8ba50c2e037c6bc8c5f0bfd2e962fe804900a217ec70a8a99032e37046a58fbb038a18245d28df51f393af675e85eb0c193af65f485fd15323af42ff80df01c639e42fb85fb1c2a065c6e08ac9181e185c63385611a52394c5f68c3f05622ab470d854b1f39303e2fd8c0f06ee1832607cdc11c2a2a642fe81970bf62fa42fb8ebd159217fc06f80e318e23b146868c0f199a39943008c5b0486349c5c88bfd17ea3ac45738e151532065c6e0860d1dc2333c2a48de119f63bfc3044ccf999e31843048b4917652b262ff85fd01be071477e860915920ddc3064ac998e234346668c5b04860504564860a9f7f344c7df4d0d9dc632ac7564be98bfa03242fe8a9917d202043018d0d0c2e38d406b85fe9a1b2fa404086031a1a17ac3064fbf87aa3efa686cbe90102180c61a85fd153207f41018c49188a308c06b85ff1c6a350c30082211a1a3ae25f4c5fd17d2037c3014be9953217ec70a81971b8217dc30685fd03fa080c62485eb199e182477e8be90c2e38d406b85fe97d30ddc2fe81a501ae037c2ff8ec50c0231c46ae4ccf8bd6333a543ca8700f539ee73d8be89b4336845f44bc197822fa254cc5fb0bee17f406f8bd70c1938667ab8dfc976738546e0819102ea07026cfc4650c11315e5738c56977b38945de895512de2f925f4cbe91e82367a5c7c803171d2f967068be49e433c8428b860a9a4b330c6f38aef1a492f8e2cf8c689c2b17f406f85f70bf6180c1888cbb0c19343630b8dc10bfa344c6868fbf1a4d3cb61bb8f2c9c6b31240fe8c6696632cc42fd4d5996fa3562598cb871d622cc461e4f6d906637247b68c2f1a6d371e6e3861297cb2f9471a89f11c423d8c70a8be2954f2a9c5d94e339c6638625d9cbb31c3138d67198e3497c72f8c54c4acb95962f825c4cb8919353c7e5658c9a971f2e3c40f4bd1971e207265cccb910392f265e48bd09c6f38dc78f4be797ce2c8a5f2cbe516112f865f08d169937326c68b4bdf97be30225edcbdb18112f365e68f309e1b31247864f1198f63c427a9cf530c193eae7d585fa970b2e143064cdd99ba180a6cecddd0bf93bd677a86129e5309447944cf198f6127a72fce5f0bf12a1e5438cf09d9f31247674dad98f636b25c2c4e30a1e37da66ec3d517593c56304894f1e2a33725b3c9df16ce2782672cc3519c93c764ad8f1d129d3e9e7d38b851b39394e7298d2916d52bee57d8aaa9c7738ec5914b8197022d82594c9531651382e70585f49b833704711825b0c2536ee3fd87f9067636ea711cdc104b637042fd8f411c463ef468a8bef0bfe183477a84dd09c63e7c2fe8e8b07063e4c5604ef59e823bd467a4f9f81be37025f7c0db1b813ebe3ab87591f5e0acc5aa4d159b823ef430a854d01be17f27dec2591b81359e3b78d669f23185c1f48d6c976f17d401b8ed69d33184c26e8e9896cb17f41958e669b8317ec7a086031b820ddc3064e139c262d945db8970974b11945d24fa59bce0f4a62bcb5116b137063018dc1175a0f842ff80dd18ae184a6f1c61308ca378a62bcdc11f0e180c2fb8c571b8217ec71185fd18ba2fd45d68fa51f222fe46388fbd0bfe344c1ed8601032e18346018cab1a2a0c941968e391c9a330c2fa86091eae35ec0158bef0c5a01347358d231a823e7c0e44bef8c1218040cb85fb1a1e39945c88d411d6207245f78cc71c122ac40908d549a2b18042fd8d151d6e38246cb4e398c1a330c67d4fa796fa35644ac896f12d23e9c71c8b091532392262bc5fb18ae2a3428a860c951b095c30a4c598c060c4465d4c578bf6315c28a860c98af370462b861318be035c2ff4c578c2a180c2fb861317fa17ec71185fd17ea065c3068cab0a2e315c62c8a8d0be9317662e86029b83185c1298dc098af185430185fb0bfa2eb41968fbd1a26399c5cb8c9f1892182c0cd8c5717fa07c40f78eb7078218046038d489b83184c30b85fb049e3e442fb4f3b8c26117479d4fa99c963ea27a0cf410c19388e71185fd1b82037c3014dc19c4617f40718dc099131fec64487f897972f2c7984dc18c1a37041bb85fa9b83388c2fe8f870c26370430685f70c2e09545eb85fa959318342758ac89b8318346e08e230bfa184c6418259049e17dc72986171a52035c30986170bfe3e6c5b5856116160af41608d451d362c542998eaa9b83184c71185fd0bee093c12c8c83173e370462480d71f37185c3098f9b0bfe319c2b083e1058a2c1467a8add1ed63aaa711cf070bed2a465488d5e996332c47114f418bda184c7a086150bb23d627a0c5ed04ae184a7e1cfc30c253d7630183e11d7131a62458c689f532f247d44c4b8312312a7d4cbd31c463ea47204dcd9b9a2c2269bcbc91c453c1e78382a70bea34dc305803705462e7c7ae4f07973e0a8c69b860b054e17d401b8f071e82184c3068f8d0bf52a3655a86090c1600dc0ca8cd09e830a9c2fa8d370c1600dc1518b9f1eba3d02541c02b15053d067a08a8d0c06344c15385f51a6e)) (q (ReplayFast.packedGroup 6 0x179c6f28bf718360cb42fa8325065e2e7c025862d008e01342fb8e8b156a0e2c3048f371f76185c1ed8cc3165e351c5524cdd95323b14309854d0bce37941bb8bf718a2306c19685f50a2a2fd466e8c850bfe185c5eb8aaf1b363332557ca99065e2e445a48c551bf62abc61e4bd78c26011c02685f7156a2f5c7dd860898a32a6460d832d0bea0c945ad8ec50c26153428a83770bce31447e18609005630b46a68bb70c1631a421a848b1f26318466c8f0b19953e4e23185f699b32a641968cd90be935363098b9f00963a2c2fb831108c63b2462283af01b617fa616cc5118b217da643cc870c2531463008a9918360cb42fa8325065e2d6c76286130a9a14541bb85e717ee37946288c2d1a9a01ec02c8f930bee2ad4304802b1cb635027c9c25904aa185c6018f929a9b184c54c854d1bca2fdc19685f5064a14545c880371b8231543058d4d1cca37ac5a88c1d188e31826a6cdc117ee184c54c85f7156a18246f98d4c985b1804762861315323144616854d0bce37941bb8bf718360cb42fa8325065e14545cf804b0c5a011c02685f71d162ad46d38609022a35047358cdf19ee2ee411a8deb19a135066a08d2698a32a6476286130a9a179c6f2837717ee180460d851517ea31446748b49199a31c42fb4ce986ee33a4304817502de357463885f696932a6419685f5006e182c6e08b9118aa2fdc3098b491e7e307426e8b3e98a3179c1bb8ec50c262a642a68de517ee180460d832d0bea0c9419785150c5a011c02685f7156a31443048e6b1a8237046934c1b8bce0ddc5fb851506ee306c5c38a991d8a184c2a68d2305e2037c7334c1b8bce2a6476286130a9a145460d837717f2310c6664c1b9a462a6476286130a9a2e7c06f8e66988f37ec26e8f3f167f33d459f85469dbb3b7412a8c470c2d2fe65c88b869a472a642f383770a2a3b14309854d17ea348c5fc8de5183633345c88b869a470bbc5c34c1b95322e7c0658e669d8b37041bb85e717ee17dc76280e51835336654c8b91006e33647cc4ec581ca2a64762832d0bea0c941978d231aee179c6f281c11eae071c28a837718a230643048b691a8e2cdc7268c1d0c2e2d345a58c4b034a16fc7698f1098330ddc54c85e71d8a0cb42fa85151a4635dc6f281c11eae071c06e85ff18ba185c62581a51da630645c88f989d8b2a646bb8f0701c6399a691c0e50bce348c1bb8ec501ba17fa691c6011aee14541bb85e702f237940b881770c1217dc69180e518e1348e6918a991aba33bc5c8862d1e062e1a6bbc0e51aee0ddc2f38ec501ba17fa6bbc3770bce2fdc2fb80e506ee2a642f38bad1a2635dc75c832d0bea2d6c300854d1892145460d8c511f1218240f28f270056037473b860b0bfe0f8430b8c4b0412081c7698f5b1722315470a8f3f1f3138562fa86011c2a06446ba8cf71a3e2a5454880b515d636f27c4ca9918360ddc2f38c51175a0cb42fa854d189214547c48b271b6639dc2ff83e10c2e312c1048ed31eb62e447cc4d7786ee179c5fb85f715323ae41ca855901ca2a6419685f50c0214541bb85e7175a31440bc8d130c1205c40bb8d2319de2e44316803718aa35743058c7b1c2a06cc0c48d7719ee2d4457a8d2f1642348460e4eb99d722a642a68dd2969b2d445a68dbf175d33be6778e6b18f63c140ca81891bda3b4c2fa4eb98bee0ddc54c8515170e2e442f38bf51e9a0bbc75c8bad1a262fe475b86010aae3c1c60d8d9316922bbc5ac8b731b7e39ac0e08e190c123bfc59b8b689c33137c70c4b7396e62a643008da706ee14545c38b911d6e15342ac8c490bce33dc66f8d4900ba02cc05a8b571f16182479381df0c162e2c64f8a9b032217d47698ccc9f17137c7c54eb98bee0ddc54c85e7175a344c5fc86011e0e364c6d3817102ee348c7008e6b19ee3852690cd2116863a3a5a4cb51169236fc0e04c9f865a327a5c5c1791b6617fc73b8c2319ee2a645c58eb907ee30346a28c291b622db46574c0d9532165c60686171b8e348a614cc290bfd2e2e62e8cdd17162eb275cceb91c36350c5c5cd131f5a180260cc0dd0bfe038c54c8f070bce37947458ccd060e34441d68ced9cba19f46764f379532184c2a68f371832167c5c54f379532184c2a68ab50c12144c280860b1e6e318275ecda70c012e2e630845f17153ed6301854d1b5630b432a86011f6a17fa5c5c6130b3e16845c58c60982f0e047454b7d870a2d5270bced11796200c40c8e1717ba22646e28dcf1c8638fc5bd8e4117a635645e8883917b6226c6498ca316fe250c5be895912de2b2c44e8c95193a2e045e78c4d16ee251c713895b1c263cac60b4ded8c160a346f64be987aa3ab270ac1950c16179c2898dbe95332a6430980e30bf9349e0e081c71eae349c7268616953317f454c80df0c05349669c85fb0c1a349467f4a99953238545f48ebd0c1a17dc65585850bf637847718cd69bc317f406b85fe9c2b3af43068be90b0a17ec1bb8e1501022fe270ace151532065c6e085fd0c1a17ec68c837717d23af4349860909c613742c28dfb03823c9c6a3860b1a623782692cd2515723ad275ec5fd1d7a037c3014ebd9d7a18341bb85fa9d7b3af43068bf317ed3af675e80df0bf9320630685eb19013af670a8be91bf6370454c8197038e17f475e8d4b1f0e185a75ec6031c2a2fa46fd8a99032e) (ReplayFast.packedGroup 6 0x17e4183861301be3e343064fa996ce3c52738ce710bf13c565e18bcb17a220dc5ed889b1926328c5bf8803103220cc5ee88991c8a38fc5bd89431712227464a8c9d17022f3c7088b77128e389c78e8e131e2a3f047c08fa899db0eb46764e719bb239c26b9c25b1e8235cc5fa4fa38c2a08847d18c5a9c1b37347068be51ec627b47108e61154d3dc67b88eef0bfd3c764a38f1c9933061c64c4ec58bfa3b147da4cbb8c2e17f43098f430bba158454f8e4f08be32ec6608603198236ac2fe82a30c26185c2ee8a9f08be15847278f4301b637547e28e9118563a545728ef29983184c2fe86170bba2a7c22f85611c9e3d0c1f08fc51e8d32ee2fc8cbb17ef31643014cbb8bf217f478386170ac2177462c8dab1baa3f147454b119c9e330a586cb0d1622397262ccdc10c1a367c62c8cbb153217dc7838bf7062233042318e5d0bde32ac06d85ff0bf63b241d68d2a98b331643064d2b989203347454c5997ee17dc62c85fa995718540cb8c5a997718346cf861519763b8c2fb8bf7198217bc1888ec90bf532ee2ff80db0bee2fdc18885fb19761832660ccc101ca184a660c5f717ee0c442fd8cbb0c193f1630b8383070a330c7e24bf7953217dc7838bf71982367c30a81971ac217ec6558d2b1e823d72695cd2b1bba17ac3064ddd9a56367c30a8197153217dc7838bf71ac2316c6ee82210c2e17843064ddd8c262a642fb8f0717ee330430080e31bb934ae6cf8a990c2a17dc7838bf71ac233040cb8c5b1dc617ec6558ec90c1932ae30a8cab1a56316c7a0824f0c2e18341bb8c5c9ebb09641278f5c9e9b3d341d44cc19b822a646cf86150bee3c1c5fb85fb1ac217fc0cb8cc10c26183462d8cab01b63e32660c0dd0bfd358662480cd1ccd2fde670860c9aaf355c5fa4ce1953217ec192832f1b3e18540cb85f706ee370467085e119862fdc6b08613198217fc72f8c5b1a3231246a38a9f1bf60702660cd610c2617ec1bb8a990bee33842f08bf7064a0cbc6618dc1065a17d45ad8cc11b3e18540cb8f071c9a316c68c8c49019a2ad474586090056351c55481c11bf62a8c7658eed01b63d246428c711a92380430080ed1cc939362fd83770bee33842f08d9f0c2a32ac06d8bf49ac317ec1bb8a990bee33842f08bf71b820c941978d9f0c2a065c6b08e5f1a3239326b0c0dd0bfd39367268e391eae3582670cdc110822a642fd8325065e39b41bb8cc11022367c30a819713da17dc783876f14b6185c6d08c9119c217ac3098a4b1c1e2eb46c28bc31a1a2afc62d8c89189203340fd8c171972223c745860111963c7c5e7889d1b163cac7d68e111c9620dc689810501f62f345ed88a112023ab4401889b192a2ddc1838819192632743cc883319462e0469b8bdd16fe387444c89471b9e39147138e411c7a38dc5e9894312ba3f045168b829a1b17dc5d68ce10bd6184c2fd83771b3e18540728d0c975b33842f5861301ba17fa670c6171b8217ec1bb8a99065a17d41978b5b1b3e18540cb85f71e0e2fdc6708bad1cbe316c68c8c49019a305c55a8c871d161804304838718363bf40158d97034a06847048ed31e4631525d6c6130bf60ddc54c85f717ee370419685f516b6367c30a81971e0e17fc5d68cb118b6346462480cd156a3a2c3048efd005606940d08ed31a1e3b247918c551be60f046af8f1a9e472e447918ccc9a1f2a6419685f51da631241bb8d9f0c2a065c6878aaf16922a8c6974cb18bee17ec1bb85ff1b3e18546558cb099c3185c6e083771532367c30a81971e0e338472f8c5b189203340fd8c171d16180460d8fac99c303742ff4bad9a2603fc5d64c179892033460b4cb181b62fd2721c76f0bee391472188a31b9e36146588e1c998318346e08cc119c2184c27685eb06fe32b46cf8615032e2a642fb8f070bf62e9c7318bf718b636a475b8c811e6a32ac6b28ad51cd2335c5798af91bbe37c2660ca99065617ea670c37f1b3e18540cb8a990bee3c1c12b8ce10bc2185c66085fb174e398c62d8eb71956088430080e51d5a2fa41e085ff01b2364a660ca99065617ea670cce11b3e185412b837f195a065c54c85f71e0e2fdc6608c5b18d632ac7c78ef70381338654c832b0bf52e9e62480cd174d32b60558cac9f5b2a647d68ce0995b32b42ff85fb1b82183454c85f71e0e0cac1b98d9f0c2a065c5b886130bd62d9472f8c5a96e32a642fb8f071b3e18540cb8cc118b632ac7718e5f1dee3ab42f58b709cbf32ac771840896e302042f08b710c2d32b63058d9f0c2a065c54c80dd0c2618341bf85eb0bf637041958517195a2fdc7a58c8117223d5c5524b65989203345b24d5f8c02030c6af4d9f9d8a1832735cec50c193996732862d1cd531167db8c44980317dc600802b1b3d39ae7358e5f03123b4a77bcdfb1dee39a2762cec50bf53d767ae861699db33b42fb4b7d9e862df260dcd1301f62eb2762c5e71532145476286130a9a306c5ad8325065a17d46288de51f8618247c98c610b3e2f8c2df860b182600dc76b8f95173e3a2c589838b189d37966288a9918360cb42fa8b5b1d8a184c2a6851506ee179c5fb8de519ba3b7479b8f2d199a17dc55a8b2f0c120f6c0158efd150e3d9430b4f2d95320ddc28a8ec50c2615346288cdd0bce379460d8aaf1e5a036c2ff4f3795320ddc28a8ec50c2615346288cdd1dba))) (q (q (ReplayFast.packedGroup 6 0x185430680e51d5e185c30985dd153215847278b2d1656321c6018bed178e358c0408daa99a7367c0cb8614957b2af43064edb8c263abc30b8a990aa6117c54f4b259baa3abc30b8d9f0c2a1834072861301b617fc2b08e2b1b82177454c8f3908c62fb45928de91ade1294251852118493ece3278fb2957b0394757861701b617fc6f185f69e5f37047978bfd1b3e2af47c68edb1892334a76dc5f701b617fc3278fb11d5e020465d860c957b03947c64f2f8c2603947974eaf97ee367c30a825118b202047578f429b0f18346c385dd157a330a5d1c64f17452c9630985dd165a2cac5928edb1d312e8e07286130bba065c54c85f71e0e036c5d185ff1c5639ac2758609153e2fb42a98ab31eee30c60408fb31dfa12a46f44f779532036c2ff8c0b1cd638ac7bb855317da30c46394b958bf60c945ca4c259baa15442a98c251d49361e2ee8d8698e737a47d94ec59ca217f26cfcd9f0c063b14072861298ef3c1c1c08e8a959721045ed4d639baa3abc6b14fb59f6a180a7beca2d0c1a2cb47be8e6d15952b6e304817903ca3bc26a7c14b1a9e063456d4c99993218526bec819103620446be8d3696672e1c5998c7699f717f478383a29f6731647d94c6f96fa18525c6c0db171a17fa762cec50c19309607c8c289a3703945544f8d8c0634b47c6860c9553180c62c85f90bee34b42fd8e3b1f6a3ab47718be49ce731ec7394ebd871a3af2733c5fd1e0e399a65accb50c293e66309860d0bd617ec7588f991eae2aa40e08dfb1dc217dc62c8d2d1a3630f46128f070bf231bc7648cfb0c0233e472e8e690c122b8c58d8adf15b22b440ba8a9318e609fc5c982e295b72b6c6a84eaf81fe03ec7154e6b97ee0964735860c9c5738ac2ff8eaf0c01395e72b8b58971f17a46fb4eaf95323ec472885f69d670f5475986029e9b3d346c94e519e0e3672762cec51b3e180a715cdc10c1a38ac5be8e511c563abc2fb8b8f01ca184a5c7ca991e0e17fc300860d1c5618547598b8f07021a640cb8fb11d16372c59a8bed0aee3a5c7488de71cb20d4c2fd4e518c0217fc728860318c638ec2fd4e519ca23abc5c7860d153217fc30083810bee31647928d2b1a0e2f1c0728dab1992184a695ca991e0e17ec6958f209e4b17fc3008eb315322e3c1c08f251df217ea759c64f1d653c9654c8f070bfe18545c7860107022f1c7598fb11d16312459a85fb06b60d6460e8f25169e3bbc7678d349df318341928c1d19fa3be469c4e518c1a367c5be86029d5f02047154f71964a2cac7b84cc192863302664c60d09ba33247574b8f97ee18346e08b8f16fa18525c7c0810c1a065c6e08f5715322e3c6fd8e51038218247c28613150617ea5c7c5ff0c0218345c78dc11eae2a641c08ce70c1610d46c781c50c263b142fb8ce11e0e329c30b8d2b1c5a316a673c5fb0c1a17fc3008b8f1b82339c34b8c591eae305454c832d0bea00dc55280e518fe193c5c68dab1892329c6c18c5a99cf37045c786010bfe2a640728ce695070cb42fa81e51505339e1c0861319ce3a6c2a685510aca158430b85fb1e1a193c7594fb59c7631c2553c0db1a5a180a549c5f50c1200ac13e4d53849e354a6fccdf90c25374e2318dd2953f2a7c3094d579aae180a799cc491e653ca679486149e5f31643014f859bf63e143058d050bed3e160cb8f84958b2d0c5624b8f9b822e3a631cc630c052e3e62c860301022a642ff860107023ec462c85f71e0e180c30686910c1235a47ab8b5b16fa18547458c49171e182c79781f103de17ec195832d0bea193c0158037023a2a4c0564b8f9892180c3068b7d0c2a14dc2988f57086a2e3c309819717da071462d8f911c5b091c7a1c64f1b552e3e0cb8d8e99932d0c6644f9797a23e5c5c74e6b8c2a39ac76286029f63038c5fa80df0c052efe304860b023a2e745668bbe9d8b2a642a68bab16f93bd65d580df0bf92eae12a8bab04b63bd406d85fe9757137427185e30c2e2eac5ac8ec51e0e17da762c0df15d3399c5748e8a975709645d54b7d9ba22df263fcdd116f92f365e18bcb179a31fc3cc4f0785463c1a5bec0e516f93c1e78385f896fb17dc30985e316fa3b142fc864f01b6037c2ff8fb11b6a3d1c7a18c8715d238b455385f90bfa0a8c7a386131f6a0c1c622845f19d538b62808e2c9d8b2df43098a991e0e193c06f8ec496fb02042fd8515186a184c2f185f901be17f41518b131d16036c2ff8c4508be2df42438ceb9d4216fc5708cea96fb036c2ff8b7d0bed38b62868b5898ff3b947254d519aa22d4a73ece7d18fd33b667685fe9c770ddc3064ca5989215346524aed8bf20a445764d2d8bee31646964e2b98b2180a5efc38b172d3b963bf8ee50ef92b2e5948b82954f124c5534b29928a24f44ad8b28997332e45e18bcb1006206441c8acb113a32544198bdf1136324c7148b8117ba22647228e2b16fe3c744a18cc112e638ec5e78e2d16ee2eec7098e0b177a1df46508e251ab225bc7064cc192b2255c544893c96cf32445b386169ddf31ec60885af18b52a9e2438b5497cb17fc5f280db0c0617ac3064e61865a2e5a5f2c0dd0c252ef65e18bcb17a220dc5ed889b1926328c5bf8803103220cc5ee88991c8a38fc5bd894312ae2e2444e8c95193a2e045e78c4d16ee251c7138f1d1c26382c16b877f17792fd62fd85f718b2) (ReplayFast.packedGroup 6 0x2bf47388d051d1137466e8861301ca2fac3014dd18bee37447718f790c0619547198b451f623b162ff8dd50bfa3ee47628c490aa63b3c15b8cb501d6391a5a2c5f71ba23b8c3018f790caa34143058fb119ef35242ff85fd1f72154c76282b7056233da762c5fd0bfe3ee42a983811d8a37545a28db1183a37bc64b8e7c9ba33de47d88f8d0bfa19546e885fe9ef32fac3018f7901b617fa7bccbeb1b5630d43018dd11f6217f26edcaa11bb52e3e30684b3171d37462fb8dd11f623b126e8c3810bee3c1c5c680e51892374430986151dde2a842a98dd91ef233e462d835507a63aa41f48ed49cff39fc7304b2d965a0c945994c6f9f62223a62acc551d923aea544c83717b52c6e58d8cf899ef376467b4bbb8caa36aa713ce2717762a244a24ef59bb233e2638cc711dea03943094ef598e2183430a8ef518dd31c65f586029f5f3ebc2fb4c5798ae3ac2719cb7d0c1939c66a48e709db3183434c85311db1394672885fc9873324461c86169ec735647b14beb97d631242fd8e330bee31c47a0860d0bce17ac30a86131f06346c62d4beb97d63d7c3094dc39b8621042fd8dc917ba22647228e3f16f6250c7e08bd31c82373c70e8dc51ee22bc25f5ce3317d63c1c2fb4beb8c1a2fac5fa8e8b01ba03946888d2d19d92fae5f5894f17ea223c5e78e330bf638ec42080dd01ca17dc3b78d2d1ebe17fc450890118e23c1c7338ba91e8e361463b8bc31aae3ab43068a2d14963d042f38ae9065e204430088cb1796185c6d083ab075a17cc736861514b631347cb87fb1cba27b45548f831c1e2ddc78f880315b632445c1889d10322c0c64a883915962c3c64e889b126e2e046498b5f19462dfc4a0895716522dec71f8e4511322f744198abf1e552fae3098f5f8bee3d7c6384bf581c62fd2719c5fd01c62fd2710c6130ace116c74d4f6392d23d8c71089f11c662e0c7078bc117d632447d34cf798823a22608cc1119ee18526c8cf070c0217fc1c08d909ddf18546248ecf1dde182c6a48e6e992f358463f8dd9192e157c30b4d918c0217fc6d88d45056e391c58c8f449ae70d541e38e889b3b36745be8dd11ae5367671d8bc70c2a36746c882591b563ec406d8b8d0bee17fc30080fb1975367630a8e3b178e364412c86131b563ec406d8dd50bee17f42ff8f070aa635b43008d9d07020d4c75d8c7f1ac22d026b6c5f70bfa3c1c2ff8dd50c2a096407d86170ac235b455c8383172d35b62ff86170ac217742a985510bee3c1c624861506e21a141bd8cc31ada2c547518eef1a8a30ac6148b1d095a12ac6d88d0b072a2b4c65f4b8d971a367a6e0cdc11af92b6e56d8d9e97ef2fdc5764fa39f46367a7d4cd9f1b823ea265ccdc11972367a738cbf71ce13c566cf8dc11e293b967728d9e9c8737047214e179b82385a7b6cdc11ed934de6e08d36979337045e44bcb9b822f2a7dccfb91b3d391e7238d9e960f2fdc5834abb9576367a6edcbf71bb53de65fb8f789a17342c6cf4f4f97ee3d3a7b4cf691b3d3e067c08d9e9e8b2fdc7a24f479e8e367a78ccf191b3d30ce6198d9e9de33bc46cf4f179b823c5a712cdc11c4937166e08dc49b8737046e14b0397ee2c0a5d4cba91b3d37666ec8d9e998b2fdc6624c7d97ee31f265fcbf7197d32365fb8c8c9d432fdc7504c419882367a744cbf71d113abe2428d9e9a930a446cf4d938902367a704c28b1b3d34ce1828d9e9b2b0c046cf4b118d06367a7a5c3091b3d31161768d9e9dc70c1c6cf4d058d02367a7ccc2a11b3d39fe1568d9e9d930ba46cf4b6b85a6367a6b0c2d91b3d31fe16a8d9e99f32fdc67c4e6f97ee39ba7dacd9f0bf6145c1488b869ae7096c3068ef50c252eae4bd842112f131c66388fb10bf931c62fd8d9f060e31c430a8bab0a9a184c6b98fb518fe18325d5cd9f18e217ec7da860d175603943094bab8c2a2eac6374c718bf6367c63882591f6931c65fb8d9f18e235845b5860d1e0e0c1c2fd8e3b1f6a0cac196832f1d92182c73f85170522044c7cc4ec99b3e0c1c5b585fb0c1a3b246cf85fb1f6a184c1838c7f17ea044c06d8d050bfe3b8c6228c49196931c66cf8f07060e39cc2fd4d619ac238ec2fd4d619b3e3c1c6b08b6b0c2618341838c71081237542fd8f4b0c162c4426e84e31b2a3adc6998e091b2632d46a4854d0751364e77180db0bfd36562fd8bfd0a2a309a588cd9f0c1a3d2c30585fb1e0e35845888bfd0a2a309a588cd9f18e20c1c2048b6b0c1a3c1c6b28b7d1b3e3adc7a5860b1ac22c446ca8d9296230f045778601196e185c2e58b1096d7367c2fd80e51f692b7e5708adf16d531162fb85fd1e0e311467d4d9581c22fd2688cd9f0c0634446968d949b832fdc3cb4d9f8bf22fde2fd8bf71b3e18543068dc11d5e185c62c8f3b174630d47a18d9f0c2a3cec3068eaf0c2e2a6407280db0bfe38ac3098dc119a615845f88ba3186a2fb479785f718b2321c55e86090bba2c946b78de91dfa148425484af18493cee3068dc101b62af43048d9f0c2a039475785ff0c26334c79d86170bba17dc76d8a991e0e15847278f2f1bf602042c08d0508c611740e0860b1eae3ecc6ea8c291f8a2c5474585331a62349279dcd9f0c2a039475786170c2617742ff85f71db615847158a991e7633d46538c6d17da37ec0408dd3038236347d98bc71baa30c46144c879b3e)) (q (ReplayFast.packedGroup 6 0x3b146118d6919223884646835d171e37dc25a8c7c991b32345888ef49ad335a427584dd1de22b0a648cc8b197627b4648854d0c2a3b1461185531f5e39cc4208f4117be036c4508c6f1e323b445e5832b10222f4478f8b811e5223247b9883717b6226c6498ca316fe3c745e78b89113a38445bb8e27145a17fc2a8832518e20cb42fa860d07362bec5c8835d1a92307c6b28df719863d5c6d08afd0ede2ec47ba8e4b17062efc5e48dc11742370a57dcec5184617fc5618f7b0aca17dc22e8afb191a3bd46728c3697bf39cc7d88e6f0bfe39442fb4f9996aa3e645ef4b5596aa11742fb4b8788c617da794cc8b0a9a31246008f29196e2ff43058d49170d39ce645854d189218046008e731e5232dc5fe860b1a922e1a739cfb91976153452d8e7b0c1a39cc73a86170c02300430a88cb1e82154c2a88ec51f6231bc6248c991cc63adc6018af115de361c67f8cc31c722d644088d7b0c12253c5ba8b5110822e1c6198c41172235247788bab0bea12c43058cd102de05d401589ed023a07c47c08b5316ce17dc3b78c2f1eaa2ed46d78f171d863ba2577caef172e3c1c2fb4e739cea185c3008c011e8215447d88c490b0218347318eb71aca330c5778b971e0e17da6dbcbeb1b6e17dc7838e729ceb322c2a682590c293006645854d0c2a096419583250aa23d04624854d0736300430b8cff0c1a330c19686150aa639d47778c410962398c6018e391aca30742c08b0d1cd2397456c8ad11e9e2c7c54983551a923a8413f8e83162e3b346784c418c1a310469e8cfd0af2359273ac54d072a185473a854d0c2a0c942a88f4118920e6c60086170c1a330c5fe8c031ade2fb460f8c569adf2fac6458d6f0c9e36da600cc8b0c2a09446004f418a9a31247a08eb10c02309c1cd860d0bba185c600cfa3186a3002613cc490a9a3ac430086151e8218342ee8e630c2e088462d8c1f170d3ac62a686151d6217a43064eb19976322c6378f7310822e2444e8f191da22f2c2bf854d0aa615447628bcf189227b4758860b12f6064c613860d145a2ff40f881ef0bba2e5430b8da11cda308c6488cb7176223245c18e1116ee3ed4195881117ca30bc5e88803106e20645ed883311362f747178899193a38c45c08ca31c4e2dfc57e813d12c6387c5bd8e431c7d2bf657e8fa09f6b3ec45f28e510bed3ac67588fb50c193ac66a4857f1e820cac1cd83951022183428b85dd1d62185c5f28ddb186a30046b88c7b1ae62a9c7a64d71991618342ee86171e8215442bb8d49165a0e6c1ca8be51bb630d47628c230a2e3ac46b885531e7e395c2fb8b0101b63a3a6edcd491bb5309e7a0854d1892309a622c6010aa217741f48f7b187a311462a4f7b9d8a13742b28e9a988b14147d88cfd183a2cb46228f7a9e9b32ec2a8860d0c022e547368f4d1922210478c8ed1179617fc7cb8c6f11423c7c5c088c91ee620dc5ed889b1926328c5bf8f1d179e2e2444e8e1116ee389c5168c351f6239fc2a98ec517f63da47d58b2b1ee2137477088030bd2177440c89ed1b42380c5d88b7b170633044a18f7d1f822f4c7208dcf1c3a34dc6b38f551aa6353c7ab860b12f2396470f8ac51dce3a3c2fb4fab8c0230f47d58ec91d4d39d661a854d14b6154c2a88bfb1f6231bc6248e7518da36b47998ab71e9627b460f8c27031e182c5b385f70ede3c1c6ca8d331b5e2e5c744832b064a20443068e631d622b5c55385ff11423d4c110860118fe2c047598b409ea73ee465d88410c1a3b1430b8e7b0bba3d4c6018ed9170a378c7c88af1085e232c6dd8f149e973d2c2fb4bfb84b2322a7a6cf4d188a2e1a638ce6d0c193bbe2d68eee99a3182c0c98cd09f733b145244b8d9d8a2e346458beb0bee183406d8fb10c9e3ee42ff4c0197d630046454b858c1a17745c28cfe971b2e34645808700fa30d43068c711d8a17dc3008fb10bfa3c1c7398bfb19f6399c58985f51d7a2d6c55d8e070bfe3ce46da860b1bf2185c7428d9916063edc5f84b038c1617d42328b030c122e445a3814b1efe02bc5df4df99d8a17746fc8a9f1bc637ec5ce4e0781b6322a79ccc8b18e23b142f481b91e72381c30b8def044236e2598c53916613c7e78f889d192a327471488cb19263dcc544889a99772fac4814c8b97d6180a6dac5fd1e0e36d45fb4fb99f7218046458cba99ef37646624b438bfa3e645cb838501b617fa61bcdf7186e2d0c67e4ec597d603943014f538bba3d4a57dcafb0d123a3a742c21b18452bf62fb8f07186a2acc57e8b1b1ac22c647424f7d8c1225347be4c239f6217f43098c2317d6180c12785f7171a3c1c2a68ec51ef203fc67b4ec597d6193c3014cf799ee3b143054c238c26180461185ff01b63e32611c613049e308c2fb8f8d1ebe03ec7d885fd1e0e3a7c3278db69847184c3068dfb17e2308c2b082210c26093c7c68f5f01f62ffc0db8c018c9e322e6458602973b35a45ce4b8d97d62e343014ac3987a33f47584b3189ba14d45984acd98fe3aa274fcc490a9a3e8a763c10f02223742738ce710c2939be06d8beb0c053106620861696372c6c7374f7f8c16052c08e8bbf1efe3b1c74f4c7598ea2b345614abb95763002620c55d0a4a34f257fcd611d112bf657e8aff186a3102738c54d18e12c066b08b009e8b2bf457f8f44988317dc7838f449603352457f8b011882) (q (ReplayFast.packedGroup 5 0x31bc5e78fb11892096473980db0bee1dbc73d85ff114235b47838de3154236146268db70c12253c7728e4b179a2ddc6358c5b179237045e8822510722b2c78f889b1702324c7138ca316fe3c747098eef0c1625ec0f88c891e563db469b8bdd1c3a22646e78e451c8238fc5e98b7b1ab233044b7897317ce38345bc8ec31b9a38945ab89ed1742118c7048b1b156537367dc8c8b19763bbc4bd8beb119618043068f410bf60dd45e3854d0c2a096406d88a118de20442a98d9d0ede30d42fb8f070bfe2a846c28bcd17a23b947258bc91b8220e4565889b1926328c5bf884118923ec46b68db718d6182c0f88f6d17ba22647228e3f16f633042a88f2b191234dc70e8dcf1c822f4c6ac896f1b9a3c7c5c08f1d12e62f9c4a18ec51b56378c304814b179e31345bb8e271c26253c7398bc11762296c73d8a85145a3ea40ba81191e7a30e470b8f63168632e44b1832d157604fc5d08c749ddf322c6ce8c350a9a185412c8beb0c0217ec2fb8f071dde18347a08bc701b617fc5508c491ce60dec1b88dab0bba35246628bf716362c1c56f8b5d15c62dac5708c0b1ece2b4c679861b0b02340c57b8d3a9b3b322c3068f411b3a17ea5f5cbeb191636c47a08bc70a9a18547638bfb17753b1e6458ec70bf536c6645860d1b5617742a685530aa231242ff856107d20e046d88dd1186a17dc67b8d451b22182c65b8d609ba318347a08c8b1b3a17ea6d5cc8b0a9a185430b82511e822f1c6d580fb0c0237442fd4dab8a9a185c7a08bc7189217ec5f58c8b0c2a09442fb8f071b5630d47bc8fa30c0139ce645861501f608846db8c5a9e833d042fd4cf78bee3c1c5508cf69e8315447a08e731e52185c61e8b2d0c1a330c67f8e6f0b4a3e442ff4cff987a18347398f290c2e2cb42a88f4119fe2cc46618efb0c162b0c6018bfd1d8a157474d85531f623e64600835719163ec42a9854d0c2a3e641ca8259032632945aa8c11159930f661e8e6f0bfd30f630685511e8239cc79483810c2e0fa42b08d610aa63ec461e8c7f0bee3c1c7288ab31802311263fc5511e8239cc79483810c2e0fa42b08d610aa63ec47cc8b55180231fc75d4c3d86aa30f47cc8f7a9ac3185c7378d61162a16947d28f089e53322c7398f410a9a18542a9855104a23ca45ef839b064a0e5406d860d0bfe308c6b08aff06ba0d5475385a9163230747a284dd1ef6341c61a8e211bf63d5c6104aff9ac20c945618b1b15fe3dec61a8c7b1b263abc58c8dfb0382182c75483571ca938866458ec51c4235946ec8cb31d763a9c6ea8c11178a2e1c74d4c239916153430a8f4117be036c2ff8e730c1a0c941cd85530aa2) (ReplayFast.packedGroup 2 0x6bf8fb11f7239c46c04fb19f6217f26bfcd7f0c2a18345be8c8a9f7309646454d7f9afe322c2fd82591f6217f47dc8b8c9aff35fc6454d819b02322a7dccfb9191632ec2a686150c1a3d042fd8375108220446ce8c3517d618044658dab178e296c2a985511d8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x110000000000000000010002000000001200120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x110000000000000000010002000000001200120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x110000000000000000010002000000001200120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 57, 60, 97, 112, 184, 188] 0x110000000000000000010002000000001200120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
