import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc8589310)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12363f272)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf4de23c2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x16c6d129c)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xdedb636a)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13b66f280)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x10ae0e264)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1ec3783f) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd45a1340)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12de544a6)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1887092ac)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xe9dcc252)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1478de)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x114e22442)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19226444887) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 13 3 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 25 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 10 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xcf597242)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12964b276)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xf95eb3d4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x17aeee2a4)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xe45c124e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x144858)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x10f617268)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021f43c841) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x12589a)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x133e6027c)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x105603262)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x2bf)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf05d9256)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x15e6b5294)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11be3026e)) (leaf 0x1f236464899)) (.fork (leaf 0x19a27446885) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 8 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 27 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(start h 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xcbd90240)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x126645274)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1736df2a0)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xe0dba372)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x141e7c284)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10ce12422)) (leaf 0x1d63346584b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x124818)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130e5a27a)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x101dfc260)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x18ff182b0)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xecdd23a2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1576a7290)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11862926c)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1922a44c889) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 7 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 13 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xd259d244)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12be50278)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x181efc2a8)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe75c7250)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x14ce9228a)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x112e1e26a)) (leaf 0x1aa34c49853)) (.fork (leaf 0x14a23442805) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xdcdb224a)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x136e6627e)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x108e0a264)) (leaf 0x1aa33462885)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf25dd3b8)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1656c3298)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11f637270)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a626c4b893) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 9 6 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 44 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 28 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 18 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc9d8c240)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x124e42274)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xf5de43c6)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x16fed829e)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdfdb836e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13ee764ea)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10be10266)) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd5da4246)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12fe5827a)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1005f925e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x18bf102ae)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x12a824)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1546a128e)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11662526c)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1922a444885) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 19 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 26 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 10 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 22 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 29 2 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xd0d9a244)) (leaf 0x114197)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12a64d276)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xfadee3da)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x105177) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe5dc4250)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x149e8c288)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11161b268)) (leaf 0x1e234466851)) (.fork (leaf 0x12621441803) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdbdb024a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x134e6227c)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x106e06262)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xf15db256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x161ebc296)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11de34270)) (leaf 0x1b634c6589b)) (.fork (leaf 0x340580a012223044010) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 21 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 12 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xcd593242)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x128649276)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf85e925a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1776e72a2)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe25bd24e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1438d6)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x10de14426)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3c861) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd8daa248)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13e84c)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x103e00260)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x2b7)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xeedd63aa)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x15aeae55a)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x119e2c26e)) (leaf 0x1b235464899)) (.fork (leaf 0x19a2744688b) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x123816)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0x106151) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfcdf23e2)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x184f022aa)) (leaf 0x820e418829)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x129822)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14fe9828c)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x113e2043e)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x14e23c44887) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12681c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x140850)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x109e0c264)) (leaf 0x1ae32463887)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xf3de03be)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x168eca29a)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12163b272)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(prev h 19 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x120890)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xd214424845) (leaf 0x13a8c4)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xf55e33c4)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14f86e)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0xdf5b736c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13be704de)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x133836)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd4da2342)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13d8ca)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xff5f725e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x15787e)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xeadce252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x153ea028e)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444885) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 19 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 10 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x122894)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x129e4c276)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xfa5ed25c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1538f6)) (leaf 0x3a06c0a813)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1288a0)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x148e8a288)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x110619268)) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043e841) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xdb5af24a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13466127c)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x105e04262)) (leaf 0x19a32462885)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf0dda256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14b866)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1388c0)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 21 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 12 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x121892)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13b846)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf7de825a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x151872)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12789e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x142e7e284)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x10d613424)) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021fc3e861) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd7da8248)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13165b27a)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x102dfe260)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x2b3)) (leaf 0x1021e430859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xeddd4254)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x157ea8290)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13783e)) (leaf 0x1b235c64899)) (.fork (leaf 0x19226444809) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(start h 1 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xd2d9e244)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x12c6514a0)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x15587a)) (leaf 0x720dc14827)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xe7dc8250)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14685c)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11361f43c)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xdd5b324a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x137e6827e)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10960b264)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xf35df258)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x14d86a)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x139842)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a626c49883) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 9 7 (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 15 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 28 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 19 2 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xcad8e240)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x125643274)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1706d95b0)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe05b9370)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x142854)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x10c611420)) (leaf 0x1b63346584b)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd65a5246)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13065927a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1308b0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x18c711620)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xec5d1254)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1488e0)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x11762726c)) (leaf 0x1b235c69897)) (.fork (leaf 0x15226448889) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 7 5 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 26 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 10 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 17 2 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xd1d9c244)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13c848)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1548f8)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xe65c5250)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1458da)) (leaf 0x2023f47a87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13583a)) (leaf 0x1ae35469853)) (.fork (leaf 0x113183) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xdc5b124a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13f84e)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1328b4)) (leaf 0x19231442845)) (.fork (leaf 0xfa1d43685d) (leaf 0x2023c4608b1)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf1ddc256)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14c868)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x11e635270)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a626c4a893) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 12 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xce595242)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xda14426845) (leaf 0x128e4a276)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf8dea25a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1528f4)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xe35bf24e)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x145e84286)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10e615428)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc30841) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xd9dac248)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13365f27c)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1318b2)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x104a07) (leaf 0x2bb)) (leaf 0x1021f43c875)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12b8a6)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14a864)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11ae2e26e)) (leaf 0x1c236464899)) (.fork (leaf 0x19a2744888d) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 8 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 34 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(start h 5 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd3da0246)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d6534a4)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12f8ae)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15687c)) (leaf 0xf21d41c835)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe8dca252)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x150e9a28c)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x114621440)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14e23c43883) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde5b524c)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13a66d280)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x10a60d264)) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf45e13c0)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x14e86c)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x12263d272)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 10 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 16 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 13 2 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 19 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x120810)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x13a844)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xf55e3258)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x16ced229c)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xdf5b724c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13be70280)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd4da2246)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13d84a)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xfedf625e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x188f0a2ac)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xea5cd252)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x15369f28e)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11562326a)) (leaf 0x1ba35469895)) (.fork (leaf 0x15226444885) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x122814)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12964b494)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12e8ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x153876)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x128820)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1448d8)) (leaf 0x2023f47d87d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x10fe18268)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021f430841) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xdadae24a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x133e604be)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x105603404)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x63e)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf05d93b0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x15eeb6294)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11c63126e)) (leaf 0x1b23244c859)) (.fork (leaf 0x13a2344280d) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 12 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 24 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(finish h)⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x121812)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x126e46274)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf75e73cc)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x173ee02a0)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x12781e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x14267d284)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x10d613266)) (leaf 0x19a32c4584b)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd75a7248)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x130e5a4b2)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1025fd260)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x18ff1862e)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xed5d3254)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1576a754c)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x118e2a26c)) (leaf 0x1ee35c69897)) (.fork (leaf 0x15226444809) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 11 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 36 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xd259d338)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12c651278)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfc5f125c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x181efc5f6)) (leaf 0x720d414825)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xe75c738c)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14d69328a)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11361f26a)) (leaf 0x1b635c69853)) (.fork (leaf 0x3105209411822042804) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xdcdb2362)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13766727e)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x108e0a412)) (leaf 0x19a31442845)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12c8a8)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x165ec4298)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x11fe38270)) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 9 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 21 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [18, 20, 26, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 25 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xca58d240)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x124e42482)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12d82a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1706d929e)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe05b924c)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13f6774ec)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10c611266)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd5da4346)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12fe584ae)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x130830)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x18c7112ae)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12a8a4)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1546a1540)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x116e2626c)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19222442809) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 7 4 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 26 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd159b244)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12a64d498)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xfb5ef25c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x106a0b) (leaf 0x154878)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xe5dc4386)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14585a)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x111e1c268)) (leaf 0x1e234464891)) (.fork (leaf 0x3043085109211421841802) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xdbdb035e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x134e624c2)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x107607262)) (leaf 0x1ca32462885)) (.fork (leaf 0x1021f43a85d) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xf15db3b4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1626bd296)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11de34466)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a625c4a893) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 9 4 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 15 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 12 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 18 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 31 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0xcdd94242)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xba1342580d) (leaf 0x128649490)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf85e93d0)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x152874)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe2dbe24e)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x145683286)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3c841) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd95ab248)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13e8cc)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x131832)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x10317b) (leaf 0x2b9)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x12b826)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15b6af55c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11a62d26e)) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 20 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x123896)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12d653278)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12f82e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1857032aa)) (leaf 0xf21a41c829)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1298a2)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x15069928c)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11462126a)) (leaf 0x1b2354698c5)) (.fork (leaf 0x12e23c43883) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x12689c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1408d0)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x109e0c416)) (leaf 0x1ae32463847)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x2023f47c8f5)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf45e1258)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1696cb29a)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x121e3c272)) (leaf 0x1fa3746685d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc958b240)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xa212422809) (leaf 0x124641274)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf5de4258)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14f8ee)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0xdfdb824c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13e6754e8)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1338b6)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfe1dc3783f) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd55a3344)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12f65727a)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xffdf825e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1578fe)) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xeb5cf252)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x153ea053e)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13683c)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13222442809) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 7 2 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 10 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xd0599244)) (leaf 0x32c3585b09e12e24843016)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x129e4c496)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xfadee25c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x17def42a6)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xe55c3250)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x14968b288)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x110e1a268)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021e430841) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xdb5af35c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1346614c0)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x106605262)) (leaf 0x19a32462845)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf0dda3b2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14b8e6)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x11d633270)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 9 2 (by decide))⟩,(low h 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 15 2 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 12 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 18 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 31 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0xccd92242)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13b8c6)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xf7de83ce)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x176ee62a2)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe1dbc24e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x143856)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3e841) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd85a9248)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13165b4b4)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1035ff260)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x2b5)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee5d5254)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x157ea854e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1378be)) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(inc h 8 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 20 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 14 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd2d9e33a)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0x104151) (leaf 0x12ce52278)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1558fa)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xe7dc838e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1468dc)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x113e2026a)) (leaf 0x1b634c49853)) (.fork (leaf 0x12e23c44887) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xdd5b3364)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13866927e)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10960b414)) (leaf 0x19e32463847)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x2023f4788ed)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf3de0258)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14d8ea)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x120e3a272)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 9 7 (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 32 2 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xcb58f240)) (leaf 0x13225442815)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x125e44274)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xf6de625a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x150870)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xe0dba24c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1428d4)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x10ce12266)) (leaf 0x1d63346588b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0xd65a5348)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1306594b0)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1015fb260)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x158880)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xecdd2254)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x156ea6290)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x117e2826c)) (leaf 0x1be35c69897)) (.fork (leaf 0x19226448889) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 74 [76, 66, 10] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 20 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(prev h 10 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 23 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xd1d9c336)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13c8c8)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1816fb2a8)) (leaf 0x10218420821)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xe6dc6250)) (leaf 0x15229444829)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14c69128a)) (leaf 0x2023f46e87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1358ba)) (leaf 0x1b635469853)) (.fork (leaf 0x14a23444885) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xdc5b1360)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13f8ce)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x108609264)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf1ddc3b6)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14c8e8)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11ee36270)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 9 5 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 25 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 18 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xced96242)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xda17426845) (leaf 0x128e4a492)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf8dea3d2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x17a6ed2a4)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xe3dc024e)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x146685286)) (leaf 0x2023f47d8ed))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x1348b8)) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021f43c861) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12581a)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13365f4bc)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x104e02262)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x2bd)) (leaf 0x1021fc3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xefdd8256)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14a8e4)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b62f26e)) (leaf 0x1f23846c899)) (.fork (leaf 0x15a27446885) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 8 6 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 20 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 24 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(start h 6 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 18 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xd45a1246)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12de54278)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xfddf425e)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1568fc)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xe95cb252)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14785e)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x114e2226a)) (leaf 0x1ba354698c5)) (.fork (leaf 0x15226444887) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xdedb624c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13ae6e280)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10a60d418)) (leaf 0x19231c43847)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xf4de2258)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14e8ec)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x122e3e272)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16a2644a893) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 10 3 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 22 2 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32fe5aa8782997b1b941d54cbb8dda0d6265cc6ed064d32de37181f0996b1bb40ad4cb388fa1b62658c0250dad32be18a86dc995b062436e4cab81521b6436d83d1080a10d2654c1b30311329e64c8063086a0f1436b4bad85462eb41534ca5892a12746294ca38dce078c1188208994318fc3208c9f819a32760a2812e992f29b462f8a6e96d324ec62e893c992332344398c9116d132366448c8d192d32466468c911095322664d8c89105532366448c8d105d326e41188251933326436d84090db1326603386d7081e1b6264bc84710a22162644cc891906206a644cc8916de202a644cc8519121fea642cc95190a1fa264ac7e10fc6322e02686db07c6012436b4c9397d6324c4634beb9172318c45d4c939926324464688b5114a21445f5885b1092212c41d882d104a10ac36c4beb98b6324c6428c8916de323464188b510a222dc44f8c8f111621c45f587e90ff6322c405881b105d323e45288a310f21cb443d4c8b990a32245b78c83114a228c438887310be218442c884717d61fa43fd880b103620ac41188250112114c36d4beb90c2217c45288a30fc21f8c04584550db5324e62d8c931141316e4498c5b1129324e6498c8d1922223c448887910f62fac416884b16d221c4643c85f0e5621825b4c85110b52fae43d887910461ca44124c91991a32444194c8d991a320c40e4c8d991a2dbc4064c8d991232343fe4c93990a324a644cc8519121faa642cc8518ae1f5a642cc8518aa32043e087c30f721eec3d587970f221c2c3c94c93992632246468c9119062dbc43b885110b621d4430885f0fd61ff4406881d1066212c416882f1046209440d880b0ff61fa43f087e3011a116436d4c919922320c40f4c9199222dbc4074c91991a32443ff4c8d991232343f74c899912315c3ec4c89990a32243e34c8598aa32143d64c558f4a31543d34c939926214442e4c93992632346488c8316de315c642884d109e20e441d8beb0fb21fbc3ff880f103e20c44198825103a20343fe87eb0fae2da43d687c10f7610b436c4b698f4a2da43d34beb991232143e287c70f761eb45f587a69927324c6418b6f1922323462b8c89190a320441a88371046207c40787ff0fda1fbc3f087d90f8a1f1c3dc87af00321e443cb4c8d98ae32343ed4c578f9e315c3e84c939906324c4104c839026318440a4c9396de324c4084b6f900631644024c939922324c4004c91992232343f887f30fc21f6c3e78b6f0fa1324e6498c910fe9324e6498c830fbd324e6498c870f99324e6498c8b0f6d324e6498c8f0f45324e5b08b5f0f1d32466418c8d0fb9320e6438c830f95321e6458c870f69322e6478c8b0f41323e5af8b5d0f1932366418c890f91320e6438c830f65321e6458c870f3d322e5ae8b5b0f1532266418c850f61320e6438c830f39321e5ad8b590f1132166418c810f35320e5ac8b570f0d32065ab8b550f0931f663e8b1898ff2c5c63ec6ed162931c66388a0098f731c44ff4c7998e227f263bcc7113f531d663889f898e727dc638c6e313e931be004875b001531b60048759001531ae0048757001531a60028753000d319e0028751000d3196002874f000d318e0048731001531860028727000d317e00087230005317600087210005316e000871f00053166000871d0005315e00087190005315600087150005314e37786e50e01314637686e30dfd313e37286ef0df9313637186ed0df5312e318800a989318bc0054c478c5a002a622c61b0015310e30b800a988318540054c3f8c26002a61ec611001530ee307800a9873002c3068008986f002c3058008986b002c3048008986717ac0034c318bd2001a617c5e7000d30b62f280069857174c0034c298ba2001a613c5cf000d30962e680069847172c0034c218b92001a60fc5c7000d30762e18006983717040034c198b7e001a60bc5bd000d30562dd8006982716e40034c11800e16dc0024c0f800e16d40024c0d800e16cc0024c0b800e16c40024c09800e16bc0024c07800e16b40024c058b3e000a601c3f9000d30061fb800697ff0fd40034bfd87e6001a5fdc3f1000d2fe61f7800697ef0fb40034bf587d6001a5f9c3e700052fc61de800297df0eec0014bed8772000a5f5c3b700052fa6173800897cf0b940044be585c600225f1c2e100112f8616f800897bf0b740044bdd85b600225edc2d900112f66164800897af0b1c0044bd5858a00225e9c2c300112f461608008979f0afc0044bcd857600225e5c2b900112f2615b8008978f0ad40044bc580120acc0054bc380120ac40054bc180120abc0054bbf80120ab40054bbd84da00125ddc26b00092ee61348004976f09540024bb584a600125d9c25100092ec61278004975f09340024bad849600125d5c24700092ea61228004974f090c0024ba5800a09040034ba3800a08fc0034ba1800a08f40034b9f800a08ec0034b9d845600025cdc22900012e6609f8000972f04f40004b95827600025c9c0bd00112e4605d8008971f02e40044b8d816e00225c5c0b500112e260598008970f02c40044b85814600025c1c0a100012e0604f800096ff02740004b7d80b600125bdc05900092de602b800496ef01540024b7580a600125b9c05100092dc6027800096df00f40004b6d807600025b5c03900012da6015800096cf00a40004b65804e) (ReplayFast.packedGroup 6 0x1b844eb81b713a939ce73986f513ae153c4ea4e7593ae37bc4ea4e7393ae37ac4ea4e71951a31945474e6f9cde1b6c55b827f156939be55b8d5d156939b656e8c6b15bd39ae57786eb1c3e2bb2734caf518de2bda729ce530dbe39a43798b371a362cd2734cb35166e394c733c6990dbd394e59b8dcd1669391e58d8e470de20c2458e4e4796362c74723865f0de539265918b251c9237266e486f49c93392472986f09ccb05c4399816e9cc71b6c04c80950e4a0a8c1538bad17522eec6264e6181e603b437b4e5f9406159c5024e5d942a285c2bf85770df1396e6f981069cb31b8405781d89caf144436e4e5583b21b82725c6df0a86392a729cb23062e2c92728cb471695393e0cb83150681393603d807f1a15392e2718d609c932c8c6908b249c8f2c6c1878b1c9bef138c6fb4e4583621b7a721c4390db138e637083a71c71390607480e50ded38d6378839f033a38d271fc1fd0ded38f607580f718a1370e1198dc29c770bbc6284e39833e075a71bc16d02ea0c340a68c4c9c370e7c70d4e3586060ce2719c839084620ea718c3a70de138be0cf86f09c5b04dc38d81349c57236c24d88dc9c0b381409a4e1580963852714c70d0131389e0cd86f09c4b1ba42cd87730b31388e1d986d69c43098c3784e1f8c520b5c3784e1d98ae3252707c6db008a383a70dc263054537760a4818f1bb9386650185731409385e50a8a1703ee07fc37b4e158dd2322c022859d0aca1b5a709c05f00d237fa708c4190842313a707c0631b6538362cd86e89bd310dc36c4def9bde37a2705c6f304e60dc2704c4730db5381e37482250e22089a702c70f0265380e03580611bfd380626e84d903b937fe1428289189937f628986dc9bf70c3c19b8d349aef0e546bb4cb3996609f404d4df980f201f46264df78dba150c2894df58dbe06b45bd81b09be703bc0738c509be30dcc3794def838a151c36f4d09886a34241ea86e69bdb11cc13e8db29bd707040e386e11bd3152c36e4de78aea15e46d34de58baa17646274de38bc6178419d4de18dc202a40eb4ddf84e20a141554d55810235546264ddd819a05d26e4cdc90cf61b726edc63518a5376611086e89baf03f46284dd588da1b6a6e9c6d907a237462f084349b9f11cc36d804504fa02526e6cdcd06ae1bd26e6c6930d361bcc1a986de9b97088c3744dc99a420c7c3784dc7887e1b626e2c2891a09370e2d486e89b83061c36e4dbf86761bc26dec1af0dbd34c669886f2993b033c64e4dbb84fa0dc26dcc6e9046236de0f182209b6b04bc09b8b8917c231426d9c0950db536c610486e69b5f1b6c234876708d936b61d081d69b570bcc1b94da9830a1b726d3c44108921be26d2c1b503b934962498d249b470f5c1ed86f89b431bcc18183749b3f1bcc18183769b3b1b5c1f08d9b8aca0eca6ccc6f3072e0d2c6cbc3770e9a0dd26cac397036a076a6c9c64b0c8e314a6c8c6f304e60d241ca83749a071b7468185129b1f060c36e4d8d8d7e1bc26c4c6d70e2236226c5c3790de5362601086d69b0f1b6c2f9847908c535fe6bf8a9a9afb35f45744d859afe2a726c1cd7f153d36066be8aea9aff2a5c6338a989afb2b946368ae69af706d40dc8cb49af31bcc1a883749a7712f469d4d77850a09cc1544d7583721b740dc81b503821b7c27185109a8f351c5574d739a8e2ac26b8cd47156535be55f8291158135b60a2810c9ad706d40ec4d6998d60af26b3c6d10dd5359636886ea9ac70e5437a4d618a421b7a6afc18b0db935762ff85fd0de60a043744d5b98ca0c041244d59860605b26a9cc671aa535360da81b91a9a32d40438d57865605726aac44f01061b7a6a9c28904ad35461b886f29a9f0d2c1b94d4d8db61b7c22780849a970dd43794cb58dbe1b742768cb49a93126c07d86dc9a8f2aac6348aac9a1b130c6864d4585a20af26a1cbdb17c604d26a0cbdd17ce04d269fc5ef0bea313a69ec0c501ce043269dc4b918a534e664c840b080a025469bc0450dad34d63be868c9a671bcc5d58d3186020dc2697c1b50d721bd2696cbd718a134ae1f085969a5302ac23b86da97eb2fd46274d278dba176c2eb8c4f09ce10642884d039a06349624c8c529a470ed436b4d218cf219cc36e83250de9347e1a583749a3b09f413c86db07ca1ba268dc34d0d361bd268cc1351a2f045408d8c509a2b03dc166810a9a27012c3744d118db210641ff843a9a1f0e4437a4d0d898a04646298c6d18a1342e12f825b1899342636c8031006e1b5c683c40b086934161c786f49a071b7424984e50a2534060cf82d7067533fe3688cfd81521b8267dc6f10eea1a3267cc20d0dcd33de5a98b6299eb2d445b14c97992e29da679cc9714e933c664b8a7299df325c5384b6996d22522676cb69128d33ae5b4894499d32da44a14ce796d22502672cb69127d324e64988d897d72fac4624ce397d6230a670cbeb1181337e5f588be99bb2fac45e4c5b98b6227a66dcc5b1139336662d889a99af316c44c4cd598b6225a648cc911119334e648888a991b32344374cd1991a21b2644cc891089333e64488429937326c4144ccd9936209a641cc831031332e641881696df2dbc4044cc996de201a642cc850ff1325664a87e6998f32543f24c5798ae1f52662cc570fa5315662a87aa998731543d44c8199021e62660cc810f2d)) (q (ReplayFast.packedGroup 6 0x33266648ee29b0b33244da4ed9933a3b626c1c99b1db13b6e4cc8eda9a8f265c76d4edd932a3b726b9c9931db93bbe4c88eee9de3263c7774d719ae23bc2776c98b1de133266648eec9ae32634664ccc912dd39be4b98cc99992257a764ccc912c52da649b8b689d8f24e45b44ced926a33b26bec93319d933ae4988cea9b0324bc6754ce9925a33a2673c92b19d139ae7358ce69ceb249c6734cc9999239d2735c929199333244874ec39226332666488f49cd323e4664ccc911bd3b064718cc99992233266fccc911a1338e4578ce299c322b46704e479c8e337a66ec8a919bd33266648cdc9c8f33244554cdb9112336a75cc88719b533664428cd899af220c66c4e499c92335a66ac87f19ad33266648cd49c932204664ccc910c5316e66488669913322462d4ccf999e316a664c853199220f270eccc91081315662a8e1c99eb2d3c67a4cc38efe330a75bc781198531f663e8eb698ff31fc7244c7d98fa3ae263fcc7f1c8d3b167628ec09cdb39b47344ec59d8a3b0a736ce6d1cd53b167628d809cdb39b46be4ec595b63b12736cad91cd93b2e7658ec69d9b3b347644e719ce239ba765cecb1ae13b367668d729ce339c46a34ecb9d962aa2766cecd154d39c67388aa49d973b2c6c14ecd9d9a3612738ce711afd3b2e5458eca9d9b2a247664e71950e39c2639c9e718e53b4e7698ebc9dab3b547674ed79dae3b42774cee91dc93bae7758e729dc73b8c4d88ee69ddb26247764b6996d23afa676cced1dbd33ae6758ee099d333a47794ce799ce3bd273ace75124a339266ec8a719b9335643e8cd4990b321464d4cc999923332642cc85190533266648cca990b32145b74cc999921fdc66387bd1989330e6618cbf0f2937366e68e669ee709947b8cea70dcd3dbe32f830f0de533de5a68cf716922d1c5a28cf50ec22d3a6a6cb7b1a993ac62478eb09b9f11f46e74ded88fa37b2659ccb30db5342668486d8995702bc6554ea5880a3a926ddcdbb0de537ee70f8dfa9b5b36b43704f6d9b4a1b826a2cc6b1a89340668086f09b2b36543704d899b1232c27b5cc6904dd3da60d686de9ecf318c05f4f6583021b727b1c5250dbd317662e84d29ec3157c3704f5f8a3a1b7a7aec51f0dbd3d6e10586e69eb30ce43784f578d6e1bd27aac4690db53d4e01186d69ea3007c36b4f4f8a1a1b727a6c5230dbd3d2e28a86dc9e93144c36e4f478a1e1b727a2c4650db532e66908cb89e8731841fd4c6d98da18727a0c5850dcd3cfe63382569e7b0e3437a4f3b87261bd279cc58b0dcd3cde63586189e6b1ad43794f3383be1b82798c1dd0dc13cbe1a186f09e5b0cf43784f2b86821bc269acd350de13ca634686f09e4f075c3704f2583b61b82791c3770de53c8623386da9e3f118c36d4f1d88d61b6a78dc0990db53c6621a86d89e2f10f436c4f1581361b6a789c2250dd13c4604b86da9e1f10ec36c4f0d803a1b5a785c6570dd5316662c83e89e1316243734f078b061b9a782c5870dcd3c0e2c086e69a1b048c6864f01829e13b436e4eff81b604ba5e4cbc918a13bf61e386d89df7165c3744d1b9b9a346c36f4ef998ca171277bc1b303721b7c34886f49b931bc41cd83151d5934866908dc89d2b118c6ea8c13185e3a5262acc550f7d39d673a894e9deb39d44a84ef39cea254a778c99f13453bbe4cf89a49ddb267c4d04eeb938e272a774c9c713993b9e4e389c89ce739cc4ed4ee59ce62772771ce7313b139c67388a909cdf39bc55c4e6d9cda2b82735ce6b15e139a67348af89c8f391c58f4e499c922c9a729ce5316713b8673a89549dbf39d44ab4edd933e269a76dc99f13513b664cf89aa9daf271c4e74ed5938e2742769c9c713a53b4673989de9d9f39cc4f04ecd9ce22a4a765ce7115293b267378aba9d8f39bc55e4ec59cda2b8a761ce6b15e53b067348afa9d7f39d44ac4ebd9ce6278a75dce5316752fae5f588d69d73391c5904eb79c922ca2649cc9311e13ad606180d718a1348618b8d210de13ace17c82fb18a13ac62b5863b0c313abe179812e9d5b0cfc3784eab892212046294ea98922123470286d69c3f387c3754ea78bc61b62748c6eb0d8e3a42752cc9908063a040b64e9b99323a6a751c5f11c213a861e683bf0df13a7e33886f49d3b322c02584629d3713ec071816c995332a436e4e9986320d1274bc1a302e53a566008c4e9d2706340d981dc9d230d841b386f104ce39e2747c44d1ac13a3637a834b0dbd2fe65fc8d609d172fec5fe8d609d131b7427584190a213a1e02f8c4c9d0b11142268c4e9d07138c2804e7d82a239f2740c0db0dad39fe27084df03b939f606381729b73322c1ef83e51b721b5a73dc1bb0aa21b7273cc6f1033e0b5419c4e7786920e3a669c6f106720cfc70f83150cae1de437a4c918dae007438180229983036c0308d5899fb1b3467e4c8182ae05da647c4071c21315e36c8435087e175c2ed8bfb189d3256692851298b7214442b4c9399262fae5f58c5b1912326c6418b6f190a325462b8c550f7e1eec64786d700661ee2647cc5b1912326c6418b6f190a325462b8c550f7e1eec36c83c70f71316e62d8c8d10a2215a62dcc5b1166336c4588c8f110d315662a8c81197e1e043bf8cc10f221c143c94c5b98b63244668886110be334c43c872b10f539d64a58147129939ce73986df1cea) (q (ReplayFast.packedGroup 6 0x11f45b5835f1ace1bac78d86d71c5201145de8ded16e601947bf86c50de93c6e78d847b0dd62dac6b3836306be3e5423986db04fa11f42058bad0552386c39d8ead0d8a0df437a4e1b9c361b1437a4f1b8da21baa6b3cd670de12eb623986db04fa11f413186e7078a2eb46f68f1b177a2dcc6854b6b8dd62dac1cf84730db609f418186cd1aa12e0e55f8f9d15812eb6645804b008a2eb25bcc6e91b37366c36b4bad9c4615943744b6b8de21b443754d9b878a366a7cec6051f392ede5db8d5e9c1f2c1c3268b049f2b15647ca84870dae11cc36d847d04fa383a7cacf9516d61bac17f82ef08e61b6c13e839f0d9a354270dc2a906fa3cba5b5c6f10da21baa6e7c2a90e8e0a9a689c5db189d32ce2d286e89c5311cc36d827d08fa38a46594f959f2a344c2458dcf0dad344e375847b1a260e7c23986db04fa11f47ca8f151b662dac5de80d31a36373c69c804b00861b5c3748e1b1b862eb46a08b7917061b740cb8df31f16043470f82d51dfa1b9c2b28f031ee60aa45cd8cb7046a356c11b8c8d1976384c1c1837d1cc12e0e6e1827d177a0e7c5c18d1b1c96393403d82a9173639047c38cb71ab63dfc36286f4996f1ba436b8573040e32dc11a8f7704712de61a586c50de92eb623986db08fa11ec5de812b175a2de46fc8f090d8a1bd2784c6dd032e11ec1cf84730db609f423e83150d9a34c47bf8b7b16ee36a26fcc39f04fa346c7258e4d00f61b1436686f51a62384a5bccb7901fe37cc6fc86dc96f30d1c36286f49bf3346c7258e4d0da238d25d6c34b0d8a1bd270dc6d70922120423986db00961ba423d839f191609f423e846f1c360a8c5d686e71ee6097c6858e4d0b4a15941e28e431bf231845bb8b791c963c247818d2318522fbc213861f08523aac6298f7d1c2a163c65e4b83970601d46424d33991a072a689c6f10da21baa730c07b1c963d92720ce411cc231427b2cb7b16ee3d92731c6751e513e3636f8d1b1d1a3e327cec603189d384e3af8e129f2b1bac7ca86c50de93e561a4847308f611f47ca8f9d0dd60e7c36d827d1cc61b9c6898f7f00ca1b5c2b286e905e61b346994d138db601745b986d71e3615946894e639f3a1bac3688e629f3f067c0a281e09f3b1bc436886ea9f372ee46264f99948a16345214f97944e288c6628f969c2737fc1544e6384c60b5471a4eab808a012c37486d70c663aaa7cac47b08e61b6c13e847d1f2a3dcc731839f05521bac3628e130de9398e37886d10dd53e5e51d8a3714a229347738e679ce62a0453f8e6719ca2b447704f9588f611cc36d827d08fa3e54378839f1f2e387c16a86eb0dce398c78183c50d8a1b5c37a805d00ca3e0a731ce630db53e5e23986db1f2a1bc437586c50dea0d2471a805f1a153a362a185491d193e5636886ea9f27141c67d4e639b8616946898e629f23133c0974f8f8dbe3e362718f4c9f1737cc0cb810a9f1334847564f8782121cec0864f8580621b5a7c1c3491efd3e061a586f49dfb00cc77e86d69eff37fc642cd0b0551391e36c83d11bd135361ee86f899bf28c45254e499462291a761ca09143133266648a1e98e7282450f4d859b0a31ca771cee318e53bbe4b88eee9ddb25c47764e6b9cd6258273ace7512c139a673489109d9323dc4884e6f9cd2245a6b8c8f7122d3b4646788e099bb233c4734cd599aa337263acc75199333247688d859b0a35c47378ec91cd739ac7618e699cd23b067608e4919bd2e065c08d4c9c9339247234eb18c463ac2659c4731965392662d8e489d273a4c3704c5598aa3212667cc55199d322662a8c889eeb31547ba4c7598aa31d2664cc5519913b4662a8ed09b0b31546c24d7198aa35c2737cc551cdd3b2662a8ec89cd731547354ec398aa3b0a734cc551cd13b0662a8ec099bf315466f4e4798aa391a724cc551c91387662a8e1c98b7315462d4f7d8ca60eb27bdc29700e53de619583289eef0cac0f94c8d86ba0d6a644cc8919193dd66448868999f333c7ba4e1d9c3a2192642cc8510c93dd6642886a98b7321462d4ebb9d762d0a779cef3168531f65868c7c99372c2c63e4ec59d8a2c0a770cee116053b2e7658c9a9dbf3b7c64d4e679d962b2265fcedf1591325e52b8c969d7f295c75f4cc594aa3afa663ca2b147d2dbe5148a3e9da728ac5204c7198e2284a76cced91da53b3e76c8ece9b07360c7674ccb92d6260275cc96b13052da64908b689d8f24847634c939926242266dcc93120d33466688cda991b323475c4e1d9c3a2152642cc8510a9320e5a28b4a99871e446614ccd8f26330a75bc7911d6d3bd63c98eb69cdb39b45804ecd9d9a3bd264dcecd159533967668ac49ce339c45614ef59ce22b1a642cc85107d32266428c889c3b321470e4ebb96663aea779cb311d75394e5978e5298fb2c4c63e4c7f962231fa762cad71d893b8656a8ec49d972a147654edf95063b2a64bca6b192d3afe5348c9699e7299c6794ee794ca33ca678ca6319e139ce5308cf099df297c6774ee594ba33ba63acc75143533266648a0a98eb33245034c7193e631c263dc9f118f531e64f78c7898ef27b463b4ed19da231d2639c9e918e933266648c729da333244f54ed3938a3b4a767c9c31da53b564e08ed49d7b26fc76a4ed7937a3b5a6bfc9bb1dad3ba64dc8ee89dd726dc7744d859b0a3baa771c9b31dd5) (ReplayFast.packedGroup 6 0x3b2e5408ecb19ca41da83ed07d142d41fe2038c4ea0fb15f450a507b8bc21b62642cefd020932b66f9814b19593fae7f58c850dad41e60308c4ca0ef2b4477050758dba3d2c3b78f46a0e70c6c7954e438db237a43b48e42a0e30bcc6a8506f8d8e1baa836cad118fa2b3c736506b942e15ec50a506984c639e2659c2f319661baa82cc40d20b1417e82f86cd0dd5419e378825b062636fa832c45b0d423582831c6d10dd5417e82f86eaa0c31134708505f8de61b442d286f10dd20e9482ec27905e6407282dc445089a379282cce111bd1370e6e186eaa0af3f7c36b50558a86151436e83150de938ee1758e3aa0a73c7c8248dd4a0a334fc7904be397122f8a712c6e90b4a389477d8c310ac2313a671c6f50de60d1c6878bdb1e452da61ba86f298eb1bcc1a382eb1b1532363798e8d1a95399e26c86eaa09704dc825812e975b2eb436c50239b86169c1515021a042408c7334f97a042408c7cb4ecda0463b327eecfdd191a31d2760cfdd191a3b0266dccdb16d13b1e66d8ec698ab323462a4ccf991a333a70ecc8d1c39316e6468c5a9cdf32347ee8e6e99bb3f7466e4c899912338a7bacc8d1ee93b7e8118ede99933f746468cc89d97408c7654ec5a0423b12768cfdd1da13b868108ee09cdb40847364cbfa04632fa672d02319c939c68118e709cd332347ee8e689b0b32347ee8d849cd732347ee8e6aa09f3f74469504d9fba23525f5cbeb11dd412e5f08b8f18a141265fd8c2f189d3dc61338f709edf3dbc18486f0a08f003c37b5045861e1a9c68d8d4aa08709dc62650038dce15948015041825e04d45b68b950ded40fe36d8e851ea940f60238c9ca0771bc42eb867719f540e60dc8d338d761bd280ed01d0de53eae36d85371f552ee65c28bb91a66072281bc5a70dd534b625d84b70df12f8e5f18d2ca06b0c0c0cd8172a067104c2438500a0631b6c78e876b1e3d40be36c840307863c62816cc8b07ca04ba6bace11189e19dc6ba502b83d6159c3735029948a16445214d078db20f0c68350278dce32c47a88efd0ace3c0a812c0c101a23142668c5611df1321e7728cef1c933f847244ff18a7a14ac7f84c93993213fc7ea4f0182aa3c0436f4cdb97d6336c4798c9311b61cdc46e4c89991a322443d8879190e33427f0ca591fc2296a811caa11ee62a8a810c6eb15fe403457e4beb97d63f7646480df1195324e4768c9299a33dd46684c85990a3f743734c1d983a3064711501f87a23c6280ec3031aa1406e08587170219343665e8d0d0dbd40663a48f2aa02f20e45b9883aa02b1bcc68d8f22a027280c0f58a04a0231584781500f8dae078c7864dcb9b961d0c789500d85ea19043794c0387a21b9a5b2cb650ded30067ae8c011e992ffe5ff8c031ac1402e78084e302e9402636f8d3b1e99401e6ab8f48a00b031c0ba4e7b9bd639ea801c3c91e053f5e1698fd69a472ffc691500185a60b3468c4fff822a031c09b4ffd819605d27fdc0471dfd3fe636d83df08263c7a7fbcc17184a3a12681c4e31a053fd60638d669fe70b2c1888dbe9fe3346436f4fef8db60f847dc8f1e9f8709d47e14fed942e1d1450a4feb940607bc5024fe990c2113c42f4ca591ba329446d4d0d921a34344854fe7862631327f2ce1f1eb132d60d08cb49fc72afc5608295052631327f0ca450e96290a661c2d118a13ade75b83a919853f7e06a816c9fbb280c2b68a049fb7188c2b58f369fb329145218217041e1bda7ebc2cd18a13f56066816c9fa706e436e4fd1942e07ec50a4fcf8ac23bea5e7cbcf17c631427d4c6950d1e3ea27e6c48908fe314a7e5c1eb1e193f266458f1e9f8f291410a8a429f8b19c47a44fc192ea3f026aac4511aa93f0e1388c4c9a9335742fd86db04f61ba2652cca518de35227e0cef11dd631da733cc731472294c7738ec3146a293c7334d559aaa111c6338c4e9d6331ac7584fbf957e18045604fbd9aaa36f273dce7b0de9355e2518d569f7729141098a429f73100420a8c4e9f6f2ff46128c4e9f6b237471e88da9f672afc5608287051631326abc49f18a532d65ca8b8f039232d46ab81cc9f63322c0974faf960e3acc5824fab8be217dc7d54fad9d3a104c36b4fab8db6313c74284011ba93ea637a81b50dbd3e9e2288447189d3e9636f8151022a39127d1cf330e823c9a7d0cc9b1de5321650181e5140932f6486811d121534e669c84050db5385636e8e11189e13ac7a54f7d99323c62755c4c50986314a5f7c6db07be3c262018f1e9bf31b6c1ec8f1d0886112c6274f7787a63c62726c6e707be0f9436b86e9194700c46514e619bd61bd272dc70701b2396a709c405081634dc36d4c8d8f723bf43dd4d93960e364c5824cb791ba03c446d4b9b851a08bc1554e1b820a1cd40844e3f83ea38fa5d6c40b078a3c627cacf0f16e701bc0368c4c9a9335246eb4db18032006c6d84f8381f21bda78ac0c71e2a2f546284f1582ca031c6968cac9b6f1ba40238db6997729142c98a429b6f36dc3744f7f80be01a47bf4b6b96d632ec18186eb08f611cc36d827d08fa06740668f151ab201a47c186c50de93e0e1cf8f8299771bac36886f09a6734cc65d4d8f9be6363a714ce110cee395a78dc17502162e2c6964f9199163e42732c6e7078a15947814f158db6017c78a8b7b1cc9359e0a5817296d711ec23986db04fa)))) (q (q (ReplayFast.packedGroup 6 0x175c7878c2b19f5311e62784470dbe06d41a58dbca237446c62391190dc20c0c378816702c60c3c88e911f1b5e327478f85f50bde0e8c36c90ff0bae34fc742844721fb1b7c370868121fa07443758dbd0d7e3e0287ec6e11e623a4c73d8d26a1ff3c3c7948c2b2091327688c86e106061bc40b3816902d60c3c64583e50ece0f8436b86eb028a32741b48f310db21afc37a81b9036a1b7436f8c7d089a3a1462b85db21fe3be487e8fcb0dcd3a7e0d981b51d3e1b7288fc4050db1447618186f10eea1baa88dd11906061b8437586f10d7e1bd41cb8d48988f44643708d2907463522624cc49188e3d3288cc3030de21b443754da99a7e33426afc6dd1abe1cfc6d450478dae32c45b39046a22f06e47b04c4b98963d8a88ac5f51d093d4665887091ea1444e31386eaa223322c09c50919aba17e46f84bb39ff61ba25ddcbbb17664242887cdf3203544362ef8f730551442e0e28deb0dba154437a50f3a1e6352a884c03121ad31be6378e3ca20f1bcc1a482731a9539860e981471ec21dc47305105880a1b62881c3990de944065d686d6a1ff104466850fd878e0f5436b80310dcd43ee1f28f1e9b971bc416a8dbe9f431bd46418e0f1f412f863748be117d2372a87cc2630dce0f4436c4b8587122e1465c81c91ef33de40e64d4d87b235326a4d08b0dc1417682e86f29eaf1bd43bc8f569abb35746a486daa1ef355c36e4f9b97623e6a87ac5f1207d355e36c8e111e1d368e20f841d1b4531be6378d56a1c7055c87150f386fe3caa725c19d020e04346cec0c31fad305e6f98e3d1e91439e34390ed833a433c27f84f91ede43b48738c171d4e1d5406686eb0d8a1bd48708d910db22eb46848f0f0dd2342c36b8c6100c205dc0a68b7d0dba32c42108c8b008a434e69f8f1e9b0f322c8784c17a1da098c37350af808e1ba2873c6cd0dd5401e80386dca1db1bac36690ed019a3dbc0ce90e71d5a3d6486784ff09e613e437990af028a305c6458d86982f0b5437382cd05a604bc09b8db505d6345c0868fd70dbe046482a86d91a123d8c60b85d51d09361e87690e71ede06747ac8ead215e051437980cd05aa1b9c86784ff09fa13e48788b691aa2350417986e91b0e024402290d30dae0f2c6ce4d878de643b48738f6f09f213fc86790f11aa20bcc374819d1eb2033475690af05aa1b9c659900d0dd6348416984f31b0e1b143b685570dea334c36e8e571c963d22878cd5d01263c7a857c6f3019a1bac16682d3033a433c27f84f91ede438437490af1aba09f413b82731e3e42a464586d70d8a1bd41898c4d00c205dc8258b7d020232c2877cd17026d42be37590cf09f23dbc85786c50de942be18a86dd191a42ba876cf6f033a439c7ac86eb05a63ab486784ff09f2399c36286cd0dea1bcc18a86dd21d643b47b08e8d1a9543b627c84ff219e1b5436686f321d61b7436286f51a4213cc7b785571cae3d240668e4aa1d7357468ecd1d04fa3c7a725c6f31a9641141a5837d068e1b7c72582a91c7a3fdc0ea8d09021943a6806864321be1ba2873c39f07321bcc35e86f49b832f6408550e5945e3fb451650cfa19e4394378839f0de637041d386e09b831b343754b7b96f63702872cf151ede1bac36690d10db1438e0308176a1c3438437950dfa1be1bca870c2f321bf09e46a850dd9a52155473d8f249d1f1b7c34b8e8ea1b71b840cd8f26a1b30f141e386e721af0b5408250d58ae61b5a83cc06b20f1358e0a384df1e4d34a669486d89e2b1b8478a908aa19f3dbc32e90cf0dc2358c86886d8a1a70bbc0668177020a04345e98b8b18a1434637984730db609f45b58d4a9ac7433c370865d1ac61bca7e2c0f701de3f126b1c6c11ac5433e32e86f3219e0e5c37a86bf0dd5433e2ae8f152115433665986e69b771bcc1d18dbaa1970bcc374500da01a1baa864c27d1a9531f636c85d708423c3a736ce6d18f92fae5f58904a09b2fac4814c899912413278acd290db135266a482830de534a623e8d290dc12ee61c18bb8979b2f3478a50c78ef21baa832c45f20c93a5674a86daa15342a436d50c58da21b8284ad0950db13fce7f986f09f23037c7c850c18dae100c86050c38cda198c7ac4e458dbe06d41a58e44a1830f0c36b83e11c4542fe3bc8f0aa17b0bac1a78f22a1771b3c37550b98a5e1b7a85bc6271a6942765198a35213a28ba85acb6906fa0aa2859c63d1a57169469550b1948a290c50b8a150b1a15ec6274c218d761bca782cf0518423c0a681cd030db9407e36c84051bca407a857c76d1ec142b636b841307923672855c2d504c63d62854c413214f0f8478f50a5819e1b5a72fcfeb1cbe1ba2851ce7115a5428613186e6a13f256c780895c9b1f363c36e4bf5a11e2fd47a5509d945a3fb47614bf9851a1bda7e2cfc50db92fde5fb8bf8a13737cc087509999e63b2c53f90979ce633c47f08a489e9f38447a74f9d85160a1c7ce8c6118993d6e36f86911e9933e636b86e719f23d6c0f283c71c45425623984031e31328e65186e69ee31bc40ce8f711eb1424e36d847317dd34ae37485651a55324e7b78c92a1232ddc626508f9e9230ac7a5508d8d7e1bd2845c199028a3c9a844cbd917ae343a843d0230dd52ebe7ac8baf1e55421656790839cda2c22827c6d7199a004c77a4ce199c2413a840c1ef0dad41de48684bf1215) (q (ReplayFast.packedGroup 6 0x101464c90950d8a1b343b686d11a961bc41808e130dea09f46f68f11216a1b7c2938c6d1ec234142a18dff17762dea84ad093201e0e5436286f4a127403c36686f2a16b1bd403c90b4a01f403c370906f87460e9c379906f0de1403e37080a91e493e5e6a58bcb1be13b2e7578a27144628f45288ee7192e3b2c7cb8a7f21ca403a6edc63b1bb5386650e8cdb946642667579098a1d318fc874504d8dc206640a28f32990f337c6435099949e426280bce33202e1b7264acc950db93b1e5f58ec7209a1b7c66d9077124541365f58cbd1d8d2fae6448beb11d2413465b86dca09b32245f588e9209a3fae71588f29cbf397c3738feb1c321ba2763c91d1d8d373e1ca8dff1b9d388e36b83c50ad6388a70dce1b1a7a3f5a753c6891d4e3ab26a7c6f3072a353a644cc892027229469488a29c33386480986d6a1c70e0c6e750ad8dae121c85650d1815209f469c50bd999a005477a4fed944e28ec51e8a2d1fda28826d4cde51b52313a842cce51ce22b4484250b580fa37fc6268e3f86263412864d0c90de541c683886f2a0671bac36690330db238fc85a86db0a7a11cc37582d50dce1cec37980cd217a352c80e90d117ba1b7c7eb8dbd0da21b1475686f5062a1b7487186d7078a0f7c84990951b8e3754617910188323792871c6d11d5a1b1437a83150dba0c4c88390551a421bcc871910102ee3c0462690ff1cae319483051018da21b1475686f5220e0c4c83c4dbd993236f285ec6db1d4a43aa868c6eb0de6352c1a586c50de942d637584d9059a1cec85a86f321a209f46a5901d17ba3ad47eb90bd0a7214a40b981510dbd42f613e86eb0da21b1436a8ead0dea0df41a582a90dbe02a463650b58d9a1baa819c6eb0d9a38fc375873b0db21bcc81990b5217a1b6c13e8d4b0da21b1475686f5220e0c4c1a586df0a4e3f54743c0691d0d42f637980cd0e7614ec29581730dbe054485e8fd6a16b05140a390d10de61bac39d8e610da21b1475686f518da1b7c1a58d9f1f4a0bac7eb5033a0ba1ba436c90d1019a38fc16982cd0e7640cc85a86db1d4a4404806901d025e3fc481690f0a2031b6439d8e3f21a240cc85a86db1d4a03346548fd70dd60b54373905d0dd2169437986d10d8a3ab466986f50dba441c18991010dbe39f47ff834b0a76322c8788d4aa2031b6c16a86e70db214ac6d7844d088a37948808d5718ca313285ac6eb05aa1b9c82e86e90b4a1bcc06682d3059a1cec13e8d4b203a403436886c50daa3ab466986f50dba42d41a58c8d01521b7c7b085271faa05cc047904aa0671db43754ca999521bca67cc3c52129440616a86e7059a1cec8804e3f84be096c19986d91ee60b5437386eb059a1cec36686c521a21bd48838c4d1c7e440675a91011fad38fe37a86f3068e352c79182991c7d44060ab90e3220205ca71fcbdb1e7542062b690809d2b37fc79d4ca99a820bac7914bb78db617e487d4eaf94f6370c53c4cad85a61b746568fd698db1b8482a8f60980b30146364f859c3e0b5469a4dbd880a05b2802c15120092dc61f090ca9e9f1b7433b8c0d180e3d3a88ac6db1e3e44546d750fd9e3e306c8294bc797a604bc5e38db49bf70f5436c500f943a39cc51c8a4ca23f0d2c79151198db617cc87d511ba2361b6c88c86e10152447a6bac1b91aea1b7288fd11f22320514370511fa2321b840b383a31e4d446e88c911b0dc20e8c84550ff9a360d2c6b0511b9a52446c37491190dc20c0c378816702c605a4186816b06160c3c87f911f015241ec60986e7201e37ec87e8b711b7a37546458f85028a3aba6dec6dd185e3a1462786df18c2111c0d98dbd069e0d446f98c4d176e32a25b8c6dd0dc214bc36f814507463a4a87ec6e10de2403c6fd907b0dce02a469490fd028a0bcc7fd812f026a1b5c6458b7100823a5427a852f0dbe346408882cf0db23dcc05282311c7e33e274ac145025e322c6098e951baa414c28090331d0a311c248901b0dbe1bd46378d190ce203bc7a350fd8dc21bc48078dfb20f61b9c60980a91a5215047c28dd5185e3a1462784470db20e8c87e4dfb880a1b62807c5d70db13a562788e949f0b322c1ef8f85201d311e6178e85188d447e88c86e1028a446c37482f3223e150487f8d2922321b840b3816906060c3c36c84051a123c3c78c8dfb020a12cc2418d351e52140437a8507072e1b740dc8f309bf7357488c86e106061bc40b3830f1c3e37ec79486f50d5e0e5c7988df11cf606e40da8d1b0dba19d42839009091a140288fd0ff1aba34a488d86e922321b8418186f102ce05a41858ffb026a1b5c2098bad205e3424373901b020a1bac5c482cf1bf61b1c62886f5068e0e5c6f850ffa1fe14bc88f50ff8dd634a488d86e922321b8418186f102d205ac0a290ff1ff20bcc097903d1f5943fe187830302d605a40b391190dc2446c37490ff0dba05143788cfb0cee19c437a83971e6206d436f84e31a5202a436c84051e3e342478c8501207e322c1d78ef921023c327fccd29015241ec7fc86e70dae00c48078c8b1e3e101436c50ffa2321b84181816707461bac0a286e10de23cc40dc86bf0de9446e88d91190dc202a488c90ff028a1b8287fc16722321b841d18f26993b0bac1a78df0a237446c297911fa2320c0c3788167223e1bd435f86eaa23f1b7c3708397028a3db288ec6d90de2) (ReplayFast.packedGroup 6 0x1baa5c2cdff16fa3d42813d1370dd61b446a4510f831e443a67acef31ca13e867d08cf49ca3394467a4c83990633d2731c6211cc5397e66f8cf119ca2b4472f8e6c9f971b1c3754eab8bc21b9a5b2cdcd1e752e66085810517322d92878d0f11d55332684f8cc9146a293c6774cf5a26e33d25cec9191bd941be4728c889e231bcc29a86971e6935f61a48d4a9e7b1b5c06a810499df337c6774de98dba3d3c70884a91bd13a6612e8e9897ab34145ea8f3c9cbf2b3c7248e7098e731cc72f4ced9dfa3c62762c3c51e312f863748be105da04ca7c4cf891cad32fe70f86271eb13eee1828f5899df33c47708ad11d9a39268308e4919dd3cbe6df873d1e5d3f8e6268fe31f75428e8518cbe9dbf3b7c7624cbf997e3b12770cedf1dc142d665f8ee099df33bc85a4ded9bda33b25f5cbeb1af933f66f68d7c991332244804cdd991223fa807d00f11fd335666a8cdc99e733cc67e4cf199e23c42676cced20dd35f66be906e99d733ac5ce4d819b022e725dfcbbf1f953d467a890269c37065c70d4cad8e7632b25d8cbb117092f360b08bcc977b2ef436c50b7a16e1bc2753cf6f1d4d3e5e7cb86f0a23f0e5c88f4c9d993a1bca876d0ed0de143661e190d89eef34a47bb5019a0321bc2840d0811df12dde486812312153e7655f8f9d15812ef62ef8f189ca730ac7ab508994763fb45174ce999d2422263fcc5105da04e284bd09718fe394a7a7cf4f1c293b9e7738cfc98f731ec5de4c799afe31e45bb8d7119ce42244ba8ef11dd631dc7b28a231d8e360c6388a271da634e48688c9b1dc62c1c5828eed0c9639d470c8ec89fc304bc177904a9f07288c50e8a25147a28dc623ca33188d3ade75b86d69c3734f470d8fd71f053f7641c883b1fba106c6274c9789623c626b3c0c31acd38764288e1ca27f44fc5de4ebf9d7e325c7f08a509f771ba452d8fbaa12f31cc72f8a39149e292484b8ee51e2242d48424ed19da2293c6438cfd1ce6448a8a0cfaf18c6364a7d6c6df135a38647758faca27f3af463d513d833a3f5289dc6370c8a314a89bd1370dd544e606e830b02d9440e7718e6b1dd93b467738cf31fc22932809c6e914b63f647654e4191ba31bc46d4fc7948a290c7e38217041e390266bccd720253eee7dd8eca9997332c76851378da61bc489b86f30d76440a89bc6d3073e1bc289ac915177625d2899cccf19ae404c47288fb122a35c44868ed10a3633544308c54a2630b3416990efa04a43ba897ce751dd933668098cd719b221ec896cfe918a944ae7398f10a25333547684e3f8dea0d2c71f4fa19f421baa7e5ca5b0dd22f147e38faf1f95449e6ff82aaa24b243408c890a9bb31ba417881ed1bb1384e70986ea9f5b3b2463b8e751eca3bb45118ee31f593f067e08f6499ef2d0467b51239e2242d4836cce51ce241b2890cbd91e553f2e7658c9a9f0331346ff825905553eb651e8f469ff31b5c77a8ccd001a004437b4f4798e628e472f8c4794a6311a85ed0bd0dad38a636e8e29189d311e64b9098991b1dc47b05083a10631fa878cc6b18a13fc60c886dca0c33b9485a4b7b9afe336e63c8b769c332434755890a9cbb1b9c5168e5d146e38625fcc28f17f13abe7768ee31d5e31cc8728a3919b52d9e5b386d69777339c84450959afe3bac670cc7918ee2ddc6704f83832e396a665cc5519a93f7641c84251075408663b8f6498b30f3c62c4b67805a3e1c5b38cb099c33d947654d399ae2339c84489751de23b5c63c8b771d963d9463b908b9dd63ba44d68eed197a2fd67648e749a4b34945fa4f519ea21b5a834d0690de1372e37882631b95427637986970bda3cd2868cc731472397c526909714923c447728ce5216a2b447388acf1cdb2c3c7364e139c264344709909d0dea1bcc366839d0152422a84ec6bb0de5384e27b8e130dc237bc84e827d0eda3d846948d38a13b1b8436686f2a127158c7814e139c261bc4849827d19fe34e2849ce130de21b1c3794e139c26424a72fce5f2139404e8098ce09d5f397c7579020a13f427c8098e5f1fb93b068098ec09cdf404c7374cd5a0263352761ce5f1d853b7e7578ede9993427c8098cc898e7397c6394cbf9d5e32fa734d0131cd1361684f90131b0931c672f8c709cd7404c84f8e6a9ceb427c73a4ec79d8e427c6654eb9a13e3b1c75c5089a13e25927b2ce5f141942d67578a7c97d72fac48e4c89991223aa6f6cbeb123d2e7684f8966a0df427c4b44b779cbe283a5dece5f14213c467578a7e99fb3abc540500f991223a2849d093080a3264807827d1b6634a405486e10d8a1db437a834b0dbe149c7b08e8d0dba065c64c8405201e09f46d980a90dc2424c3b686c50dea33fc67e8c99080a09f46d980a90dc234a41a586df0a4e3d847468c6d068e3c445de8303073e354475682ef1a162ddc6c7500f8de61b3467e86e1074e067c7924fa1961e3e8266dca5319b5356e1308d5aa03340647565093a126403c37080a920de1ce472a4f9786220b2c7974d6985fe0b440f482ef01c235a26adc1e71ab5403e80786d10de1403e84984051932403c36286cd0eda1bcc13e90d11be2352c7cb83010662343c5ed8e130dea34141478dff1a1e2e7413e8ded1b663c4405390b500ee1b7c2938f610a861b747b2908917323e0c628500f8d9a0e7c3795093a1264344849827d201e))) (q (ReplayFast.packedGroup 6 0x32bc756514d8dd6137c8a68e1f096a0b54373819d09be033436c8d650db611cc7a58dbd20b2371c78c8dd3184a17647569053191632bc82f914f19a61b1436685570dba1bd437985051b3209e436f8d4b1d0a43fa8a7d00d1942437a657cc8d195e3d828a6c6eb019a1b646b286db08e63d2c0ce914d0dae36f482c8f591ba6328a8a6c6d91aca1b6c2398f4b205e1b447b8514b8baa10847214c1d8db61b6436b840307c23c2460e8daea147066c1d38f58a093116c6e38f191826412260ecdc71e323074824cc2520913efe8958cdf19de41845668ecd1f7e428a65fc71302e134de81386daa1e73574784508b9dd6422c4d7912d2251429e36d85f9214d3e7e5bb91251fad3a3610d8219055542ce37485f9216531d629f852b16f21b7a79ccf391e55348e6918dd49e731d547964c598b560f6c62c4f418dce3d0479c83c118e93d2e18186f30d9a1baa6a0c6e90bf23c7a6c7c6db0bee101c78f4fbd9f7a1b7a653cc2520a53c2636d83e11e112dce36d8c0b181e0ff481f4d5f883210846d44ea38bee3a8a63ac5a31b4d42166f790849b67111422d8de51e2d3fb65dd8fc11fd9422651390889767403431f863d17653dfe1398d7896f31bcc175834f1b3d3a661658e989ce71bcc1cf868b0d8a3ab437a91071fcd34ae69586e8984f39ec74781b50d761bd260fcc1f184e3c5a7a1c4e91e852dae16682d322913e561e180350dad359637586d5226e409c64386f3223635928a4d0251a3135968138d650a4e1b7c64386f304fa352c375834b0d8a1bd26b2cd652292409c64386f3223609f4378839f16d20d2c37586c50de945268a486d10dd545268a490270db2384c7ca86df09c614045b58c870de6446c739827d0de243b41cf819d21561bac3738b790eda1b1486486f5015236447bf8db296d7409c64386f30db2446c13e8b6b226e2da27cacf950de21b443754f959f2a1b143754f95990e1bcc13e90270db2384c37a86eb1f2a1b4463a4f95990e0c0c3794c758dba0c540cb86f3073e352c6a88c751c9e36447568b6b05de3f5c7b9825f1a1637cc7ca81591abd45268a486eaa28b1bc436e83152289452636291490da21bc28a4cc870de609f48a482ef1a61452664386f30dea0e548139149098e14e413e86d116e6329c88d8b6896e7321c3798395204e452426c853904fa1b647098b7322362da25b9c6f3072a1b7418a81971b961b9c36c8b6b068e0d2488b8b731b1d45263758c870de609f481391372292446c5b451498db2452436e86d10de21b1437a8d41190e1bcc7a582eb0eda44dc06f827d204e3a341a583630dbe149c7b08f8d015205140cf8f9f20d243cc1bf86e71fae3ab408c8f73026e2eb469b4d41a26e321c379827d204e2dac88d8b689e97321c379827d204e0e5488d8d5097db1b7436c841f1b8e2fb47a55149990e1bcc13e9027229244dc88d8b68a2931b148a44d318de60e7c17f8d50a293321c379914905de09f481386f5072a446c6a85149990e1bcc8a486df06961b1437a4b7398ee2dcc0cb86f3073e34c412f8301201a32cc6695149a292037c73990270db2384c64386f30a4e44dc3b686d10d8a1bc437a8d41028a3d841819146a22f37bc88b4d41872a35046f986d9197e065c18a8f8705aa34243738f730bc2446c75651498db21b448a44ccb90a21b647788eef130e39d47198ccb1d9145268138c870de609f45b586f1073e446c5b451478d8a1bd41a483470da21bc46f785531d1a415436e9145832e393c75682d31ee6097c7ca8d8ea2872fac75c8d8318e225f46a38ebd18f6331c7ba8cd720de24646c089791ae635fc66d8a2714763afc4728a590dd2214436c8a21146e294c7739099216a28cc5688a1d19ca40848958eeb149a3bc47cc89751fba2eec62a8915225223f2739c6eb1ce61b443784e739ce6450c64386f30606409c29386df190e1bcc1cf827d16d20d2c36286f4a287321c379839f09be09f481386d91c260c0c5b48b6b20b21b4436291430dea0c541be834b0dba0aa436f80a92191450e379839f0db22da47568b6b20b1448e6f781b51ec139ce375819d0da21bc2643c6cd0dd5349634a86971a49421682a8d0e994f0d2c7c64eab8db234240188eaaa10317dc84050599ee643e478c4e5d9dfa3d967b281049b3b03240708c5098ef31dc36c5109819e4422772d0d90dad2de68138e131916012c0228b789bef37dc36e4c779e1e1d946e34f659eca04327cdcead1f360aa2813d0270dc202a489b8d48a193150c7b05027a04e1bc489b90c918ee3b94379827d203a2f746ce90c9226e409c3788ee50de609f480e8bdd1cba1b645b5830318ee018c36b805f033a42ac7eb81730dd61b9c0a586c5078a1b7437a9059194e3ab2772c6cd0dd53d9607f8bc6994f409c37886f3060644dc88383131d0d31de89b90270de231dc37990c91cba1b645b58303033a42ac7b88ca70dcd31de36686ea997f35047c54caf8dea14246574bd19eb22f447564e5d9cba409c89e86f09cbb1bac81386f106061b3437950c9a1921b343754cbb895a129c79b50598db23dcc6858f1918d241627f6c6e71fda3afc5168a231d9628dc65d8a531cb9432681386f10de60c0c86450aba1561bc2850c62b214232fa864d1372191339e5ec8dbe99ff342c1a250c7a18e3c2a6d4cc4f080e36a2813d02719fe) (q (ReplayFast.packedGroup 6 0x44dc8198f61226e1b7437881970dc206e4636c6e1028a3cc27b0cf610dc2051436e8f610dc206e40c991371e613d8636886ea9bdf198c6684e4f9c9e1bc2733cf0102e53ff6626907902ae3ff25fbc6df181e2fdc88a4fed921a242c83b84c112463fb27cbc6f3061a09dc68f4db78dd208c46db4cc9999e335c66e89191b0225e46b98d7f19b6239447d8915177625d47788eeb2042288c51b8beb12fa351c75e8c7b1d8e360c6388a271da6422475f8eb7088e21846644c818de21b44375507f87fa41fa68fcd1f0de536ae13c8daaa0a3414436d4db78dd209e46db4c75819a31d288bcb0f19360bbc7d74c759aca1b6c657852b1e9614fc379839f18ea14ec88b82ef0dd61b1436886f519023e5c3734c819aca1b6c657853f0de63d2c1cf852b0dbe445c37586c50dea0d2c6a582771aba3644177900d21c231d429d8d2b0dae06746608d0b19013e5e36f82631f2e31440ce8e7ca22f359436d8caf0a561b7c7a5853f0de60e7c791834b0dea1b143754cff8de60e7c1888d9119fd32be7a5819d195e1b9c89b90ab0da21baa657ccaf033a033436c8d650db611cc7a591171cce37bc78c8efd020a051c0a286eb0da23d8479c8c6d0dbd3d8636c8d650db611cc657819d1cce033488b8f4b1bde3c6477e8105028e05147b08c8d226e448c82e8e3f0dd137be89b8deea2471b343754e67a26e32bc37591171cce067406686d91aca1b6c2398f4b0d9a1b14368876d0de61bd46c8905d0dd2448c67c834705d6367a67cc6d91aca1b6c2398fd719f239840a290c92289448e37986df16f2448c1a58fa51fad33e636c8d650db611cc63b8daf17f611346f28f1919f23bf436b8f651a7a322c36e84212229397663b86db0db236bc2fc844d17f63c7c6f28c8b1cba3c6287acc0921e9415677e8c8b1ec9445e7a580cd033a32646b286db0db210140b64e9b9b1e414a733ce670db2359436d8473226e3a6c657819d019a3d2c2ab911720aa3ef437a86eb0d9a1b443798f95215643ac36f86e7220e352c63b842121ce40d40b68f0116ea43fc6858e851d5a31947f350e7a1ce3a0a82ac6d91aca1b6c0ce80cd1e9636f288bce670ab644dc88b4e678db2359436d819d019a3d2c6de8e66a0a33a148284e678dd61b646b286db08e644dc73387710dea3d2c3668f950dbe150c82a4e678db2359436d84731cce3d826f7c68b1ee13a6e0ce86d91aca1b6c2398f4b1d361b5c20183df17de375482483c50dce418c8554e9b9cce3a6c88b50558dea41546f786dd0db2359436d84731e961b3486286f320be43ac8a38cad1b162f6c84251178dba067436c8d650db611cc7a58fbd0dea1bac18a91170d9a1b4479c8ce319593a6e0668e9b1cce453c36f86d91aca1b6c2398f4b2192150c37586cd0de643ac6a58d1b098e3e347a68f0120693a6e0ce8f4b1d35453e8a784fb0db2359436d84731e9644dc7de86f51f2a1b343754fbd8d8a1baa8a7c19d019a3d2c0b6817319322dd40a89137033a1b646b286db08e63d2c8a786f50d7a1bcc8758d4b069e0d447eb8d0b0d823d628a7c6d91aca1b6c2398f950d9a1baa7cac6f3069643ac6a54cafa26e033436c8d650db611cc7a586eb09be32bc87086e90d8a1b447ca8f611c7e1b7c82a85430dba06448a74e3f9bde3d2c37a91070de6033436c8d650db611cc1a58d4b1aba38fc7848ba302a61b5c83c8fbd02ee150c7f84f95995e44dc7a586eb0d8a1bd488386d121c21ba426f8f95019a1b646b286db08e6066c82190591b9237dc36f91231ab537de36286f50da23d2c75683131a423d6436c8d650db611cc6d7844d088a37dc78c8de505aa1b9a6fbc763094a1b5c6fb907902d9356e37986f51ab60d2c36b90f31b41356e37986f506963ef46d04caf8d9a1baa821c19b1b79453636d903f0be238527cacf950de61b343754f95833a3e527dec6df0db6357413b8e3f174601840a9816f1f7a10147aa4e3f84ee09cc37a8dff1c7e31327cac6eb1f2a1b648a683c30dae43e489b80cd1aca1b6c2398f4b09be1b3464686f50da2441c7568c6d06261b7c83c834b02ee352c0a990429f2b1b648a683d10dce3e541e190f9226e03346b286db08e63d2c0cd8dbd195e1bcc6ad90eb1aa204b478686ea9ab71b648a683d10dce32bc37980cd1e96066c1e186d721f244dc3758d691ab639cc6cf901d0262382c5f3827719033d2c6404e738db2033489b8f4b033632bc379914d07a21b9c37583c30dae35a487c82eb1ce609cc13b8c818d8a1b4437a8ead06260c4483c8c4d19023142739ccaf229a356c36c80cd226e066c1e886e70dd60f0c7ca90f91e1b3d2c6a586d70d8a1b4436a86f51d5a3d64883831306fa41e415582051e19356e6b286db0db211cc06691371e96066c6de90e10dd21bcc1e886e70dd60f0c36b8d6921f2322c6c38f1f1aa217bc2fa82eb0d8a1b4437a8ead1b92441c18983110dba41e46288d5702ee356c0ab8e72995f1b34375514da29a1b34375514d9aca1b6c89b914d0dd21b640668f4b195e066c6de84731b5e412478f83e519163c2482c8c1d0dd6051409b8ca91e961b1436886f51d5a3d64883831302063f5c83c8b91196132be65786eaa29f36f482c8eaca0bf064418a8f38995f44dc7a58caf033a4282657d1371aca1b6c36c847309be1b440668f4b096a06746de90591b8e) (ReplayFast.packedGroup 6 0x1b6c24d84190a823d9c69f8fff1a56005c36b4cbd8d1645644f28c870de609f436d852f135e1b846bc81b3130a32f42a0892317d61b7442886d91c66333c43c8cd71fd624646c0897f1a8e3af463d8eb91b0631c471588e507463dfc7438ba3173e3ecc633905d14b21ba4277819b1ee606d48858b3f165a3ab46908bb51cae28542188433144a3b4c73c86e7145a17648a68a3b1f4e3e6475f8a5118aa3b9c5b28915177625ec6b98d7f19b6288451b8a4d225633945688ee11f4134ae36d8d2b1cf21b9a7bfcf7f0de53a1e06691590dc2066c6438d790de60e8c6d0817720ba1ba47b990791d0e1b6c85686e70d1639e28aecf7322b21b840cd8c870de60e8c3458bd09b431bcc0a981a31b4209dc1398c4c9af345643708c870de60e8c63650279a52321c5bc91590dc2066c37983030db2409c81a8d591cfa1b6c0a98c99205e3c6436b83d100d61b9c6b48c511d3231341398d78a2b70a6c6824bd3820a2f4c08651598dd61b4463a86f0a2af321c3794b6591f623f44798e2b225145562b7866b1df1415e70990270db6326420190569a6f14b42998d36a1f33dcc87c8e429cbf35bc5668e5ea2071b1c3794d8585e60bac37490d32261316e62d91291d9239d47768d84a1cf050c0de8f309fb3422437486d7005a00bc7ec8a511dce3bf44f28e3301aa23cc6b790e7021634a48a6896d12ea3bc4775902114462efc8098fd721a242f4881514d9c26440678c91011b8d334e0df80a519a537ae63a89e5130a1b840da89ad0dba38cc42886df19b23fac83b8b9d1d72360c638891911e6359443c8fe918aa335447d891519d625fc6a38ebd18f6331c0a286eb18ea279437081b5135a261436e8e3310a21b7c66c8feb20ee24644798d6510f23fa462a8cd511f6245467588dd22523b24674897b1ae635fc66d8deb229a2cb45ce897f1a8e3af463d8bb714b61ba40df81bd0dae03547b78d6f07322c3c39d82d3190e043487380ad1f8e454c6fe91511a423944756829d05422b343568b3d1de645545b28d610d4a3d525b2c6df190e11046d38d2d09aa31747a6865116c9455662f8ff91cd625dc7788eeb20423b2c64d8b070c9e2c128a9c4e31ccd3b162018ec4a29b1b746438c7d0cb645328a8c6bb0dd5452e8a586d89b331bcc3bb8f3499a705140f04cb18dc205147984d138db231f46894df59bea37fa5c8c1a31b412eae1758fd71c7644dc6438d4b04e6453c7ea8c871a962eac066817316ea313418c8d0b0689431686286ea995334a478c4c1d8c4e428437850eda1da31b268ecd5d1a39382e83c8fde9b2f365c3794ff79fee3c62891cf4b1d4935966b280a9224539ce6458fe09acb44dc6b28d48988b384c2804c498dba1b7c2718c4918893c3670986d8a1e7236c07588dc9ab7288c7274dad828a067c6d650d7833e435a5ffcbff0db536ce22b8db298b3136c62c4df78dba1b6421180709b931bd436e86df0a9a072279ac6f3190e3cd2670d12d19c12ffe6438bfe9a4b349436e4de99bd21b626d9cc2f1b653a6e6438e9a98b311c462c50a3a1461bc273bce770de936ae6d586f29fe31afc3784f8d8da21bc2731ce630de1363e6438d8ea14f321c8534f399e721bc2636d14f18d9412622b90489e5f3cbc3784bb7990e2eda88fd11f0de53a3e6438e8e9eb7321c7ad4c93a29e324a66ccccf19b1340e64386f2a10f09f48434c4589123f346228d029fd733747f5906ea29f067464081990dc1338e01886d708061b62842ce7b0a8a3cc279ec6d90cee41fc6ab4dfb878a37ec79e4d8b9a5e3cc2878c12321e132b62398f14a28f0bcc13c8e919d220dea82fcc871cf606d47474e8383363a0a709c4051c261b6a741c6c70de13da60928f689fcf44dc7934c87990e3f9c36f86e11d061bd40da839d20be1bc40cd8c6c99871bc47ac8e7d1985417e36386ea99db1b640828de319d93a0e35d86ea9fcf14dc2988d36a1cf1b841d390da9e671b840c681b31d261cbc799504d9e621cbc82651078d8e1baa875c6e103720634798506d99be33c4724906ca1e304648784fbd9c9e3d1c6238ee31dda39d4764890d121604840898e16a28b34a4054902f0db5312e6258d60a193302460386d920fe3c62691cefd1c3e12cc0824d859dc636147f489ae9f7317bc36b8d3f1f72348a730c6c90de533e67b78f28a1a71b6c1f290d29c7f2e347a94e098db2359470451239aca1b82646cb7119160f7c0974e978dbe033474b5033a23625b27d3c8611f4e217a7dfcc47193544b66678cd711ca23ec48a8d71197a44a489686dea26b35fc76b89ad1de232f489a4c47944a287451d8c4699c3403c6678cd711ca23ec48d8ded12fa351c67589791ae63b5463d8bbb12ea3bc476b908b19c133268078ccf19ae239447d891b1bda25f46a3891519d625e46b98ed518f62eec4ba8ef11dae336c8448a231c9e294c7738ec71db231c46638ebf1d6e332442f8d85213e31cc5278fbe9c9f28e451b90e514393d0e8658df09f3b35bc7ce86f4a0e71bc47eb907318a13a2e6ae8d1b0d52352a6bec6f3072e35f25ffc6df17fe40fc2f88c4e9bb7403437582cd05a631446318ddb028a2daa5ffc6df17fe3a2c7428f42a05b42948164f618dba063c36e91371ec2393c81986d10dd542961f090a4a0671b7489b86e1037205147984e77850a39da7b0cf610de2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4463a86f0a15f357468d86a91be13f266b2816d025e32647e450279ee63dbc690867f1d59424684890a2a14335948518daf089a315a796cf2d18ea1bc284dceab019e064c84d4f2d8da21baa884c4e302e1441685181051dfa441488486e71d563c646768f731e59398673086f121421b8436886ea9beb37d437a4e61a14231d437050a1a1421b9c63586df028a39840cf9027215e3dbc61e86670cd61bcc1d08e45018240947eb9121020d391637983a10dbe05140cf8f6f187a2f4c6b681051a2e31445c58e4521da1bd283ace1118ed43b68518d651be61b7471e9159192613cc86790ed20ea442c60b908f1a42414c7538c8b027234446c250af9cc2067c36f814521421b9c63580cd17a61bac68b8c5102a242bc37a8ddb0d761bca6edcc6b033e05140668bd318a2054461a81051bb6387c68b86eb206a392c2468eb11e6e1b5c2b190cb1d51392e635819f028a03345e98c510742054481a8e4b1be61b7461a81051bb645645b5914d195e3522857c6df1c8a1bcc366839b1ed93aa675481391e6e158c857514da1463594694819f028a041470f86eb05e632cc37485631e6e12347b28c8b1df617bc36c914d1c261d9486b50278dbe42840a28e61033e31ac0668bd30dd6345c628910302a2391435f86f4987b39f40668bd318a1398636f814521421b9c63586f10c4a453c0668bd31ada345c6288b8b1cc23dbc33081729cc3453c0a286d90de21b7c2f091371a6a1bd47b68e451cc142868518d651dfa1b9c63586df21421ba461e914f019a4564813830305e61b647a58ea50dc236b40a283a11a52371c78c8c250bb2378c8298d17222134ce1cf905ca04f1bcc8a78efd1e961b840a286eb074e35e27a5d0a30db2448c7a590269b5b36b43704d798d9a35e46994c3da1421ba436f86e7226e1bc43128c3d1f96178436c4fcb8de234d437a914f1f961bcc36486e1028a3db27e5c2f304f20d2c7e58df0987b1bc47b7865921c1428677e86e70dbe158c8508c3d186e44c46ee86f10c4a3c0c2d286ea9bbb1b840a28e38a2631b840a291370dc23c9c36c819f0bc21bc261bcefd019a1b840a28c6b1a5230dc36c8f1918ee1784378819f0e5e3cc40d986dd083244c26f1c5e10de20b346f151319aca178437885d50bb2456482990d319163ffc8988c511bc7042c5ec8de2986f428c77e80cd0dc205142b18c6b186a30dc64c91051bba1b748a78c9302da40140ba8c511e02054c7e28f7320f61bc41818fd70de6042c89d913717b2340479b4fc5a26e428c3708c93229e05146368f6d22161bd436c8e43191e31a47e28e1f059a34d27e2c10b17b23f146df8d0b0de130f637385631dfa30f461f8f030b4a1baa61fc6df21421b9c8518f7301be1b840a28c6b229e30fc64c9105200a314483d86f11fae44dc673810a987f428c6b291591ee6310c61f86e1028a3bf436c85e10bb217543788f331c721b746948daf18ee41248298e111916133c61991311c6a3cd2850c6e721423d2e36c85e118ea1bc2796c75d1e59428685190a1193244148a78fd51e963e3437550a19dfa409e7048f18a2bb359443c50a39aca1b6a6afc129024a049c7b2500197a604345c58e3a9bc300c40874d458a0e140c7ab4b798786371a6facdf51a0936de37482f31b6d3fde7fb8dc69b3f0e748754fbf8dc206d41cb8f30a09b1b840a2914f209941f66c08ceb124641dc48a4c39961e1bac61c907d1b263efa726c6e704c60b5472650ffa1fe36aa7b5cdff06aa3daa7dbcca91f6e371a6bcc6e11d063db28acc6eb22b21b848a781451af21bc489b86bf1eda1bd26bcd1590dc203348a78c870de60c0c1d08c6d1af240d473e81a31756367a6bcd1590dc2321c3798dad1af202a436d4d79a2b235e48a780cd190e1bcc18186e107422de46368f1509ee1b6427c81451eda3a4c36e85411a8a1ba46f090d720021b9c63b8d5f0bde428a800cf730dea1afc73c50a39ee61b641818c770bc2175420c90a3200244c48068c8b22b9435e37486d91e1e344468484211a7e04147b290d72002322c373900d22bb389478e4d459b2e069c7164d79a2b21b8464386f31af206d437a8d4506063fc26a2d1590dc235e40da86f51a8a1afc3784d459a8a4564370814522b21b846bc81b3190e1bcc1d1819b22ba409c0da86f5214236ec36d8d070dae150488584ef09ee421c06690db1a5232ac82c86e71ad2368468c900d218d421e370819b0dba051c86d8ca9195612a43738dfd1a4219c480c4dbb8dc237846dd8147201a42fa6a2cc870de6456437083a320ba1ba42d286e704c6351436d80a9210d35168ac86e11af206d437a86d9190e1bcc1d1819b22ba409c27c905d0dd2169437382631b4213d45bc80cd0a8235140a881771a0e3e1436b4d079e2a341a7c2c5a50dce098c6e186e10dce06d437a81451ffe3e146d84d4598a238ec6b48d450dae15cc8604da18d7e2f42813d15d22b21b840cd8c870de635e41d181b50dea033481a8e7d204e068c86d8d9f028e403471d90a11b4242fc74c90cca2bb4564370819b190e1bcc6bc83a3019a457474390351cfa068c71d8d9e9d0f181c64391590dc21bcc36c8d7903661b741d18f7f1d0e2e8c5cf8c6720ba1ba4277915d1ee6066c88580cd159a32f480e8d4b201a38ec0d381a302ee1a2c7568f9b1a4207440548f491cae) (q (ReplayFast.packedGroup 6 0x32143748d6505e6321c18180cd22b241c436f8d5d1a6e3ec48184c85990e0e8482e830321f630f46d68d29033e0e846588145190a383471d90b91a2d38368168bc29a2f428c6b28c851a6243ec61e8dad1a520e840a2819f201a0bbc1758e3b204a34b429786df1a2e3d6c77d8f1d1c1a30c47df913d0dea158437386bf215534b681a8bc3171e3d6a89ed0fb05d6409436e86d9187a0e846d68d29028a384482182d518ee1b9a642d0a3190e1b6487d819f187a0e846588dad1a5205146ae85f50bde35441758e3b204a42e436e8e1120860b5463b86e6a087428c36c86dd1c22067c8218f591ee643e46428f18a0871b743458d56a173428c0d990b91fe934c66b290a30db243ec61e8dad1a520e840a2819f1b8634c418180cd208644f481a8cc11a5a1b9c16a90df190e456436f8d371fc2322c8188d5d203a41c471d86e904c63fd45c585f50bde36c436e901b1c222de436b50dfa14635940cf83a1187a36b46948d3106061b640669043206a330469686e705aa3c0487d8cb11cf6051486f86e91b5e098c85583451a4205e436e8c7d1cae2fec69f90d31ce63c7a86fd0a305e6067c1d08c3d1b5a34a469883030db203348219035198234b437390df0d8e42aa696d0a31e021b6461e8cb11cf632cc2d585a50b461ba486f8279190e0dec0d186df1ac23d34220905b1e320f141e086d71a5a376a698cdc321f630f46d68d29033e34c47898d330dce32cc2d286e904f21b647098145019a323436b80471bb2381c09c8be918a22e246688f730bc238d2646d0a30db2384c1e28c8d20a62eb2699cd3307421b1c88d90689a673c4c69886d91c26370c87d819f187a0e846d68d29028a34cc81b85a50dce098c5f282ef05d640946f08d5d22360aac7c78d4a9bc3359485186e71e3e3c246458e4d0dae36d46f04f8f833e05141d08c3d196236b46948d311a6616943738be506c60e0c85586bf0de92f966b286d91c2640b478f8d5d203934ce69986e89e270b5437385a50dd234cc0cf83a1187a32c46e18d3105aa1b9c65985a51e261b740dc86bb0de93c4e85186e904f20b5437382d30db2384c87d819f187a0e846588e7b1b5a34a40a28c771a663a8c74e8f1322360dec6c28be5204a3f5c09c81191a2e3e3a698d0a321f60e840a28c870a5e150436f8d310dd2169437382d52146051429786df033e30f437382631f7e446c37a83a10d7e3d62698c2f304f234c464e91489def3dcc83d8eaca1f70c0c166819f074243ec7b9868b1eb143ee0cf83030db2415c61e8dad1a520e840a290fb019a0b3477b8bd919a13bde16683451a1241645e950fb833e0c0c36c9057059a30f41d08cb11cf636b46948145019a40d478090fb1e560d1413186e71ba633b287dcd2102f22f646fe810b09563c6282dd05b21453d6e8518c8b07ca04da847d0a30606033489e8173193206845e18c8b026e04e41f290ca9723067c61e83a1196203341d08b91206936168518d651982346c61e8dad1a52067c1d081451b0a3efc37a80cd211e0bcc17786e90d46352c14f8f5b026e150487d4f5b8dd6345c35f8bd0a11f0e8435190149b2f12bc8504d859aca428c36f8c3d1b5a34a4660852f1eaa146428d8d85207e319c6068c0f2062346c0cf83a1196239ec0a280cd191a1b5c6cb86e9205a0f9417782eb211e05dc83c86d91eb60b543738de504e6352c77b8d570db93d6e0668145198230f46d68d290742067c7ad8db5181633427adc0cd0742346c7ad82731a95423e0668137171e3f847eb908f0dba37cc8398eab021d423e851852f02f6423c68a84ab094e3fdc2804f5ba146330436f852f033e30f41d08cb11cf636b469481450d4e3bdc7ad86f50622423c28084a72209365e68d86a31b2d33068518d1b187a36b469483a106063a2c5e18c8b19820f9437486a31b2d2f0e6b290311e3e3fbe8ac86de9817175c7b84cc19aca428c1818145019a0e847458c3d1b5a34a40cf8173196204dc0d086df2062323436b8d1b0d4633026c2c6a31aca428c1d08d1b1e860c0c6c28c07181630f46d68d29202a365c6a582ef0dd203343758fef0dae2f0c6c390d319821b640a28c3d1b5a34a40cf90c31b6a334470f82d50dce16942b08f031dfa0f447b24cd19a12043a861c6d707423d0c6328c3d1b5a067c16690c31df2334481586e70062324474c50c387420a7c8614cc1828a04dc1d08d4b033e30f46588e7b1b5a2dfc81a8cc11fc20b34139829f19fe382c1a2831d19693a661d0819f1d3209cc6264bc3a14635941d08d1b1e860c0c80a8c3d019a36b4694814522b21b7c69b852f206240d46458fe117862eaa7f7d0a31aca1ba46048c07187a36b469483e11fde40c48ac86de9e87428c6038c0b1aba17dc69f8f429bb70bcc81e4d859812302c1d08f730db237942ed86e7060639e25c3cb8b170e0432753cc3d1e61320664086e0a2133c048844c17977633a449190771d91442e1d386eb0d8e1bc28adc36522b543b637890591e323bf406681049a8335948518c8b008e3502890d0a31aca384c6ae8d871e123d9475586d69f73436477e8e1b0dad3c168518d650dae1b9c1f090a90aca16947828fb89d233a446a84c13a1462dc485283e50dae00c47b2502da05a428a829cd651b8e30948298c131e3d329e6b28ca69c8b05cc79190151e02068c7a64c3d8dd6) (ReplayFast.packedGroup 6 0x3f7462a83071f3a41fc1fe830502ea25b45f182d5065a1b9c8358de52146457416a8a2d13ca3fa47ba8cd719aa32245b2891b20fa25e46b98d7f19b6288451b8f9f122a1b9c5878ded12fe351c75e8c7b1d8e360c6388a271da61bd436b88510db23c5472388f317b6322c02386e91df6158c8a08e41193644a46238c171f812f6e851915d11e63fa47ba8cd719aa2d947cf891505aa1b9c58782cd1c3e2794644891b1bda41f44bf8d471d7a31ec37a8b67179e04e45ed8fd71f6a2e4c5c58b8722523d4460b8a5b1fb12f6e37a8bdb05da3cec5c286e8979f1bd45c78bcf18a23cec08f8bf897c732640ba8f011e5e348472b50f9a1461bd41828335053a0cbc87c8f3b02163c6c5f182f717b62e6401f81389f7735e470986d8a1db43b437550d99a0606d437a8c1f0de61aec3755123a14635e40cf91230db1340e8518d79028a067c1d38f3122461b626bcc6eb183e1bcc35d90a3183e1bcc37586d90d9a35e436f83a71a0605140cf86f5019a43ac78a904d1c72334c87386dd21ea02b486c829d051a0e247dd86e71d6644048818ead060e37fc6308de51e323b1477e86d7021a380c8234fbb8de61b1c6e550d9a14605141d38c1f0de61bac36c86cd0dea3c5406690ed1a06067c86c86e705aa098c3638ff31f7640e415582310dd217e46f050399aca428c0cf9039028a1bac1d38c1f0de61b6436686f521d61b7437386c71b9634841318fbb1fe60b548268e7b1af21b7c78a90f51c7203346818d5d1b0e36645e18f551bc232847d485191c9a1ba46fe8db51946042c08786d7078632547bb8dc71976305470850d9828a0e9c60f86f320721bac36686f521d63c540cf8d790dbe033482690d918ee428c6b286dd21ea440473d86d91a061bcc75184191c2236647aa8de51b9a3ea428c8f191df23cec77e85691a42401c08651018db20f448804f719ee23c6286cd0a31aca307c6bc86df0de640e437586d90d9a0e9c78a90f5028a1bd487586dd209a03348768d03033e0e1c86c8d01055635746c38b730d8e3eec6e58f2f0dce379478c8ec51dfa0f440868f6517c62edc09c86e917b6087c71f8fd69a03428c0a28c1f0de60e9c37586d90d9a3c5437a90eb0dba34042fc8ea30dd208c463b86e69d67359485186d9191635046ea86d720b63b12680d0a31aca1bac6e1819f028a307c3798d03074e40e406686d90d9a3c5437a90eb0dba35e436f90f5209a0e1c86c8d9916e62f0c34f86c719163eec6e58d010dce379478c8ec51dfa0f440868f6517c62edc26681390dd23c2c10e8e3f1d6543666b290a30db23dcc1318f190dce3bf486c83d119da1b5c08682d31a822f8c5e38139176e2f6c3748fd7171a3d4c8408d56a1eb428c6b28d030de6303487a50ed983e1b2c3794d79828a307c37986eb074e35e27ddc2d31f7540e61d386eb183e1bcc0a2819f20721b347b686bb0de940e636c83a70dd6307c37981450d9a40e48758c1f0de61bac35d86f4a073359485186dd207203347b7819f02e63c0460f86f3074e1bac3668c6d1cf63a3c0a28f1521da1b7c6818bed204e3a8c7088f1f1eaa3a74332865b1fee41a477e90d917e61b9c51683d11bf63d947c382d322a231bc6f586f4a04f3c3c8138e56a073307c37986df1ede0e9c32e866920d21b9c86790390dba31dc8518d651a061bcc7518421207d40e660f86f30dd61b3482690390de543b685186df074e1bac60f8d030de6067c37490ed05a60b5416686e721661b5c8518d65019e17e47b78145195a3d545db8b731a8211348258173203e3972876d0a3074e32b460f86f31ede0e9c0a2819f0ef63d647b990ec983f067c36c8c1f1b5a1baa60fc30320ad36b61818dac9b37033c6cd4c859aae1b726d6cd65214630f46d68d29190a307c6d78d310db243ec0cf83a1196239ec0a290251e3e3c2464590a5205a0f947ad86d71b0a0bbc1758e3b1b6a43bc08c8d2d0dbe3d3427186dd19a20b5484d90aa99a31b64694819f0dce416c6688e1f1956158478183d11f7132ae85186d920b611346555025a146307c6428d310db243ec61e8dad1a52067c1d08cb1028a35742fc8e8b0ece17d42f78d4b1aa22f7417790251722315c3738bf7036641d436e4bf79aca1b9c69486d91cf62fdc6f290431c3e399436b8cab9a52355c6848cab1c361b72821cd29208632ac7c54c579aca428c5c890fb0742357460f85f91aa2352c5ee902505de17bc2fa8c3d1b5a34a46428daf0db2067c0a282d52156410c62b909b1dc92e466b290a321f60e846ae8c1f0bf235446a58bdd204a38ec2f785f50ece3a2c61e8dad1a5232146d786d9033e32c473d814517223fd481a86df17ee1b748218e1105aa1b9c6f28e471b663bf48004c1f990a067c61e83a1196239ec6d68d29028a1ba41798c1f19820c0c06690351e02423c6ae86af1aa1423e6b280cd06063c7c8478fc909923d3260fd0a30dd20bcc64290fb187a36b4694819f074232c41818c1f1d3a36147c886dd03721bd435d90e09f23428c6b2814505e63c7c7c88e9d0db2394c8708669188a138c6bc86de9ca7438461e8cb11cf6051472986e7228e359473d8d57181a2ffc69790aa9ca7359436c82f318ee09e4210837b17fe0d3c0d390250271307e1d08d5d0d5e3542611cc23183e394c78b4c23983e308c7ab4c85987a36b469483a1028a))) (q (ReplayFast.packedGroup 6 0x4382622cc451beb43543798fbd07463dcc7048d8b1e5a37d40da834b1caa0a7414f8d0516d2348467c4c45a1aa2e9c5b386f31f7a0e8c7b98e091b163cb48678f29188a1b740dc8e59195e31e2622ce091ee6362c7948b671f7a3cb437884e31cc619dc7428c451f9a312c73d850b1cb235e2622cc450db132be6578e84a1ab3dcc7048d8b0dea433c69a4c799cb21b647098dae9beb38247b98d8b219e34d25d3cfbd1c12362c79690cf0dbe1bcc1d186f11ee634d479486f51a423a7c1a58d0505320a746a78b691caa04945d38df49f7b425c3704d8b9c121bc431386ea9c1338247dd86e09b131b1c3784b7d96fa2dd46c44e819c723a04872514b87a2452a86cc6e121b205146c586f0a1cb32647098174998f455c3798fab1e3d3b4e7698cc721ca28925face851ba93dc682b8f70a29744048a5907e996f35cc76e898512ee32dc5fa4fdd9fba1b62845c2f31ff53b5e51786e7159a3fa462a91291dae336c8968c1712ea3bc484590211ab629348448a531dce288c7de8c6b18f13ef65668c5522523ef464d8faf224a42f48ae909f18e6397a828cd371fae4142815d02b21a93b5e6bf8ed7135e3bc46b889749bdf3d446f74f0da12e1b82711ca4f1c4538267048f0c9baf237446d90f31bad32967158ca4a193176c8644bbd8db23cbc5de50fd89c6433c6224eaf8db231fc7088eaf20fd3e5e36c8c1f0bb63c62757c5d71c853c4664c900b1fd93bee77d8f109fdb43e463f8e289b4b36943704ded945a333c66b906f11ca3fa462a912911fa246c6f6907d12fe3b1c6a38ed918e225e46b98ed518f6331c6b889751de23b5c66d90891d7e39bc7758fed204239ac5118eaea1ef15847424f95942e080c50a4e2399e6397a6e6ce1318ed2e0e6b78b830de938de83c8e36a12f31d437886d10dd5329665286dc99ef3e7c37450a99aba09e485486e89ae335c460b4def979e37ba5b4c34b072a2da2641cc731905449e1ca912697eb44a45fa4fb3868e37c282cce6702e605ec7a44f0d9e1a4162677cc5522523b2473a8eed1d7e3b8c6398f47149e33bc7d9904f213d320e52490611d9a2b4476f8c9b1de6320c67b8d6f212d42fe85f86ea9a37346c6e686f2995f30ac6bcc6d91c263c3a813ce11204d433e27c90cf1af21b8465786f09af3433c37884ff1af1433e89b84f9219e13fc7b786630cba1a143798e231f2a30f487086e91b5e43dc36f8f971e661b6478786dd0832108469f90fd2152322c36b8eff1ffe38ec37586bf0dea06d468f834b1caa0a6c5ea4f978dbe1bcc89b86eb0d7e1bd40da8f970696447c6aa8f68a1ef13fc86784f90cba388c89b8f6f21c21ba46d786850cc643b489190f7028a3a9c36c8d750dea1afc37550f7831a43da7cac65d0de6388c341867d0d0a1984343913709f2433c27f84fd1ede1bac35f86f51f2a43a468e86df208a39ec700908d0a2e12dc69d8dd5226e1bac73d8e0121d23d8436c8f0f1b4614243248c051e1538068a78e00a11b13448708fd70dd1411637990451ede13fc86784f91f2a1b7c279908d1ac1388e37086d10dd5423637886632246433c27f8f6f211a1a146ab8f60997f399c7808cbe98871b5c71c8c431c4545768ae8c5b21453b1676290a296cb45745b2514ba296428a79ecf3d21452dc65b890a2a19343248514ea39d46428a656ccad2145338e67190a29acb359474d505fa0be428a859d0b3214541fe83f90a2a14b42948514b739aca2dca6c7cd651b1d316662c90a2a14f35948534f959f2a428a7a0cf41214533268ae8cc9214541466b29050984f309c8514ce1a14645746704db39b66428a845d0a322ba422a896d0a322ba44b2665d15d1995450e8ae9142a25345748944cd5a2ba335266bd15d19ad44ce8ae9132976f35945db4da99b52428a6decdbd214544666b29118a1fb359487e4d4d9a9a428a88acd652229368e6d190a2a15335948544e439c86428a832d06521453eae6b28faaa07f359481f502fa05e428a818cd6520613fa67f490a29aab35548514df99aca37e25f7cd6517dd427e8ae909e9d8345747604e6fa2ba39ba734d15d1cd139ae8ae8e6a9b7336e48514ea59d4a428a742ce852145379e6f390a29b5f35946d74da79b4e428a5c0cd6517013d462fa90a29eab35947aa4d3f9a7e428a7a2cd651e892e4e2f790a29faf0f948514fc18bee428a77dc5f121452f6e2fc90a29f3f0f848514c8987be428a63fc40721452f3e20b90a296cf14bc8514f2f88ea428a723c47321452f8e3b490a2a1f30ff48514e398806428a881c45f2145323e23090a2976711048514e8f88ba428a649c45b2145448e22690a2a1db11148514d038ed6428a6eacd651ba93c866b28f209e3f359478f4f1d9aca3c72768cc471da1307e36c8e111b8d3eee37590a321b23eec60f86f31af2033464c819f02ea3c046818e7b20ca428c6bc90ed1f76448c0a28c1f0de6324c36c80cd1932067c0ba8f0121b2340c73d8e8f0dbe3f5420186d717661aec37a81b90dba323c1d39103165a2cf47288ef321ce41fc63383fd1c7202940568f15159a26b46cc8dcd21f22f8c7238f2f1a42395a723cdc30dea1b5c36c8fd5060e0c140ba82d5059a0cb43738de50b4a391c37480471bbe2d9c7fe8bcf18fd2f8e8518c99019a3f5471c86d908061b5c36e8c8f21f226147f48851080e) (q (ReplayFast.packedGroup 6 0x1b6482b8c7d1e4e34a465886eb182635745c98f5117b6354417582ef1a4e3f540b990011dfa1b646948f7d1b8e41ec70886e7221e1b72693cf5117261b648318d27223a372436f4c13828a30f48a78f271a5205145e18fd7182531f661e914f19621bac63e86dd03721afc37a4c7d828a30f48a786d91ede415c7938d29196231f46c686e921c209e41798c870cba196c358837b207e3a5a6c6c145187a453c36c8f6f20ae3c9c6948cb11cf636347df81b90dbe3fb40668c131b1240c45b38b931836399c8134c138db2322c8168c131eca1b9c77e8dd09b1b418c3758d8d0de937265b38e851b5d3de636786ea9f47064c7d14f11981a1b6436e8f1118f932e665c8f791b9134267b98e131a113b5676a8c7a9f771b840a384a91e6239ec7a450839c161b5a75dc3851d75340e64590309c8b399c36f90151c8a340c7af4ebb8dea39441c08ebb160a420a831d0631f761b82831c6d10dd543163708f3121d639ec72b4bf59a6e2fd267dcc3d13c93f067e086650ad23be2786d0970dc23eec37586f11e1a33ea61cc6e7145a30e267dc6f1072a1b7c67d86dd038643148318193196133ee1ca86eb19f63dbc3789063229e365414f86c71a3d33ee37886eb1ee633ec690867106961bc41ca90c520c606d4682829d1b2a1ce46b586e09fdb1bac786cf0d1a6e44dc36887750d8e1afc37086f30dea42a48a78e7b037206d479386dd0db234a47f686e905e609e4838905d1b563dbc68d903b21fe30bc2648db91eba3d3460086e72246344c7c98c76985f1b6481d8d37185e37545e190ed1d0a344c60c8f0f19f619d42838f4d2012131c2658f36a1ff43fc8284fed8db21b7469b8c091fae362487f8feca22b302469b907f22293c360a28f0ca1ff3c048a78e810db1414669b8e7b072e31fc87c907f20a23a1482f90ff0dd143c68788f62a2071b7c64c91031926402c6b051159fae4452617cc2f1e3d3ece1748fb2990306340c88c8098eb44dc63a86f5212e1b840a290ea9c531b1c3794c7598ea1bc435f86ea98eb31d47dd86e09f4730f40d98f309b8b0c8c35f8dc497c7074484586d91c721b5a604d123181138de84b86e1031a38da6e2c6f503723712604cfd7181a304469f8c0920a234dc5f14f4587421bc25f1cbe31e893a4e18186f09fcf1b840a28fe6a27344dc6564d599ca232647098e390dae036c6ac8b2b187a44e43788e93167e3bcc49186f5072e42ec6698acd1d023c04752830d1ede25b476390f918fe2e0c4f2908b21d63cc47df8fa310a21ba452c86dd130a39ec0de86df135a02b47198e291fd2360c62a8cd918d23e646388cd516ca3fac48d907d19fa25fc4bc8d471ae63af489a8c7b19b63b4c8448cc514a23b9c3758b0f0eea34bc7948d210cea338471590d11d9642d48108ad11dd63394778912b12ea29345dd89151cde24344859125209e3bd46668ff921e237fc6268d7b001a08040af8a151ef628846fb8a371e7e096451650d192461b5c06d896d19362c1c5828faf05fa0bec8928ffd217a412c48a8e69007e2eec73a86f712ea3bbc7768f951dd63b8c510902121a133864b68ec71b0631c44918cd91fd633f47f48c5519aa2d9448d907d12fe351c75e8c7b1da625e46b991390dae036c37a88f319c2326c5838b0522823ebc32a8d431e3643cc5c38ed70e2e3bf48494ce192462b3437a8ce11a723ed47608d43068e413c74a4d5983363562749c6c70dd534be70990970dc238e436b80db1cf6326421786811cae3c048a781749c8f34a47238f26a153453c8544d8998fa4452854d0971e6143567b9907b1eb1455e8ab86f31fae2f6c79050cf8d761bca747ce8b1d1e3d72642c6bb1aa1349e73d8e131d3e06cc6938c849fdf1bac7f786f30d8e3eec3784fef9fde433c1d1909722363eec37890d521520514826914f1e2a033473d86d91c261bac88e8d891a5e3a4c74f90e11a9633ec69386e9034e2e4c7ad8f1e9b131bc436c8e13028a0e8c36f8d8921c21ba485091151fae4152854cfbb0de21bac36390a91a523fbc36c8e1322360e8c87086e91b5e1bac7dd90cf0de2447486a9097028a3ccc36e8ff10dea2da436f8d9721f93cce3788d9f1e661bd436f90b71beb176c74250a9a12e0e8c6a450d59f761bc413c86e91fde1b6470990d51a5242a468e86d701b637d40a2914f224137d686a829b1a521bac7dd86f11bea09e488d83a31fde3fc437a8ba70dbe06d41a58bd51f4a38ec3638f22974f1ba436c8e130dba1bc487e84af2141435684b83a31a9137d63758fbb0de237d435f86f49beb425c1d181b918d93ef669f8bc29fdf2d9c7f74c2f985e3752704ce091f7a362437550b19ab6311c8588eca9f7b3ef40a286f31f7a0e8c6fa86e9223643826facdf5135a43546b78ba71fd23dd466b8b670de63ef41d18b3f1ee638246c58f2d13ca2cac3788c45180e31943318bcf1bde3d448aa8ef91a6a3ca43738571205642ec7288d2104b22b3477986d910a233e452c80cd1cee39ec0dc86dd130a446c7158feb1cc638cc87e8d9111ca38647e68c55090631246268919173a40a45b28923160e413c6c08eb9122a39a44bf8d83177639d46a38c7112f625dc75e8d731de231ec6bf8eeb1da6336c8108ecb161e326a73bc6d90e8e3dcc72a8e591cee0a7c7bb91151f0232466458c9099f31bcc7de83a32236) (ReplayFast.packedGroup 6 0x38cc4288c5516ca246c83e89791ae641bc74f89ad0dea382466b8e7b06de2cfc7288ef321762b346088b93229e376c7f380cd1e2a35646888ca91e1e325c6fc9031222e12ac20e8f5b18be0a347508f3b0ca2130462e506f86d231b25e5c6eb17961afc37a4bcb8dd61afc1b4909706de2cfc7288ef30bbe1784373836d1ee60da45cd8acd1fd23dd467d82eb1cb62f2c8198d2921b234444288f29229e376c7da90e718da26b4875906f11ca39ec36e89851c6631545b2891b20fa25e46b9911718223abc2558e14a22f40cc7638d831e0e248c7ba906f19fa25f46a3913f1da62dec8448ebf1ade0bcc52c86e91cb60dbc59f8d3f189e3e645b88ff91cde2eec4ba8ef11dd6425481091171cda44948978ee296e32dc471c8bc29e0f3a4c7948fed0dbd33ee1b48c7d1d2530366068c0f1bb60bac67d80cf0dce042c6b68cb31bca387c77e8f0718523c5a72dce5b1d260da463e86270dd5396e6ed8e930bb631fc1b78b3f06c62f2c1b490331ede396c7f48f7505e63d0c0668c7d1fda1ba452c86eb161e3be44918d9d205615c48318d0d194a34843be90bb20de239437a8e51159a24648a08d6f1de6360464d89791c6a21445f54e358dea31fc6328e351cb234147bb9031192237fa5f5cfed12462fac4be8ec71db63b647b785db18fe3be47f48e9f1a3226b436e8985227e38cc6b98ed318aa44e45b29031122a16545dd8a4512ea3bc484a4e4f96fa05d272dcf290dbd408e3758d291c8e408c0a390be99f733ec7888e5b2035367663f8f511ede15bc77c85db1d25429e5ed8c871c8e429c78f86d71b3a3d6a830cc9b1de53cf636c86810cee3cf483f8f51178539b6736906098fb31f47275097a12e35227ddd0971f753f9e84b8fe6993f327c7274d599ab2393a862d097218937166e28e4e9f7f425c7df4fef9fde393a74fce9f1c9d369684b8da4a25744ac6f64cefa25633ba72ad0971ca93a467488e4ea217442c727515da2564572873ce4f212e439a669ccd31c9d413684b904c9963425c6584d9f9c9e425c6cf5145a28a393a82fd05f1c9d43ae84b90eaa10b42147274e839d06393a636d09718d933268958cc8984f309c7274d7d9afa393a8a1d12b2285408689590209f5b44ac7d64fa19cda3e82834d0691c9d3c5684b8f14a1bb43747274e7b9cf6393a84fd12b213d3bce7368ef29dc744ac7714e7f9cfe393a73cce791c9d396684b8e589edb425c7b64d6d9ada393a5c0cb811c9d335e0de8e4e9ecb06d47274dcd8282393a688c0ad1c9d43660528e4e9a1307447274e09837e393a707c1cf1c9d34660dc8e4e9c6b425c72a4f31a12e3cc2793d0971e4d376e0a28e4e9e4b425c79250cb8746393a7d1cf6f0efa418a794ce4f1fde425c7948e2f0db23a4c82b8fa31e8a32c478a9159019a34740b981a31a960dec5db90ca9f47393c7948e2f1e8a05147d18ddb1d2638d40668bd11cfa2f8c71d8d189bb73fbc7274fa39c9e425c37586d91e523d140a28fa30dba38bc7238f271ee6388414f86e7019a3b1436b8ddb0dd2383c7098e091a1243646888dcd020a3d942108cd7191634fc6a88f1d201a3892707d0971c9e3ca47a28e2f0db205147238f731c421b9c76286d7019a33647cb8cb11c1e3a4c626905702e63dfc0d08d41026d34e62eb867720c53ca684b8e4f028a453c7df86f50d7e1baa7ead14f1fa93f4e7278d210cee3f4c6824eb59f563ab25e4cc4d17922dd475a8172979305c40b681571791418e8318f2898f70c1c3784ebd860a1bc27d9c3110de13eae18986f099b3096c378503d859a1bc25f1c2d30de138be7178e4e9e230b543784e319c62393a67dce4f032a1bc2713ce271c9d3d167a28e4e987b0cbc3784cd7866a1bc27cbc25f0de13dc68a78f70a1632e0c8584e8f991e3a3a8adc36b22b53dae5d08f6a9773346c5dc4eaf9d5e3e5a829d0531e3137ee1e88dfa9b6736cc36c4dcd9b9a1b62864d0c90db13bee77d86f29a83321c6a04ec59d8a1b62638cc870de53b668958ed918e13b3e8958ecf18e1360e8958d8318e1333e6678cd69eeb3dd466b4ed5a2563b5289fd12b227d2dee8958b7a9ef31b2c379512f9cd244ba67ac98702fe261284ad12b212939b6595906316593b7e72786eb18fa38a2707c15300c205d2641c27904620aaa858c6e914b242c2672ce4f1fde25b2895d09713c9393e84b86e0a0c3288c6ad8a531dce35bc6398a4920c2393c527912b1ce22b3c58786eb19ca320c5688e0f1dbe39b467a4c7d819a1bac63e86bf0de931f663e86e905e63de413c8a5b028a30f48a788510db23c9c0568cb116fe34a473d8acd19f6418c5958b0f11e63efc0dc8d6f0dbe26b436e89851e223fa47f68e3318aa248c5f1903d025e33647f78cd516ca1b5c6458cdd12da246c83e8bc319fa3b1c4bf89791f56360c6a38d73167e43846d58fb318e23af4185838107060e147da8c7b160a39448948ed31de6326c69c8a431f8e3a340868f731dfa32a263ecc7d1ef2051461e914f0db23c9c0568cb116fe34a473d90630dd6349c0669001182635745c98f51061a447469f8c611fe23efc0dc86df0dba3fb47a78d5708323dcc83d8dc7224e1b9c77e822f20362f4c07580f51c7641027f8d0630dd63fc437a5001828a30f48a786d920c61bac7f886f51f7e1b7c7f68d589a4f03340a28c3d229e)))) (q (q (ReplayFast.packedGroup 6 0x399478c8acd1c7642f477e912522ba427c6af8cef18e6337c72490a7149e33c47388ecd167e352c8368ad3159e3aea5d7ccfb195a44dc7178bd120d21b9c8068ddb1e4e391c17986e9214a387c79489ad19ca3b1c47986df1fd23dd466e892319fa25f476782eb05de3ed447288fb123641f44bc8edb227e3b4c4288a59196628b45d78ead1e563bdc7cb82a1207a39945668e3b217a449470e8915177625d465b8ccb16f63bac84490211ab6288c5298ee71ace1b744c28e331e3233bc77e8fa11abe429c59f4d67995a44dc67d90690dce32cc17986e91c5e2f446ed8e47214a387c77b8e650dae3cac81e8e3b05de0bac79486df1ace37cc69e8b67181a3bf46d790111d092ebe67d8cad226e38bc5e890690dce376c6588f271c8e0bcc37490a51c3e2dfc65982ef05d63ca436f86eb175e40f471d8cf51ace37cc5b38d6d1b5e3bf482d8f051e06303487b4cf5995a3ca44d688f3201a33ec89b8ddb1c5e32c47938b7f17a241a437382f30dd242945d7903d1c76449436f8fe91246339417582ef1f6a3dd447288fb122a2eec4ba8ccb1dd6408466e891b20fa25e467a8d7316f6348437a8ec719fa25f47678edb227e3b4c73d88511c8e296451686dd1c6638f46b68efd1e3217742ea85d920b62b346e48daf1faa05cc6438fe1167e00647d08cc9216138f636e8e3d171637f42718172975f38bc5d7810b02fa2e5c5ec8cb89c3f38bc70f8d2321aa3c62852c0df214a366a604cddb1bf63c62806c2f3195a3ca44d68ce51d8e23cc36f8fe91eea337483b8b9d12fa3b3c48c913719f641a437386eb18b234dc7178bd1201a1ba452c8fd7181216947e78fdd181e384463190f311ca23ec83e89791db644fc7698fe5223244545db8daf20622b3459f8bb31d163c347d090bf1c3e188c30f8f2b18a621448148c55225235c44ba8edd212a32c467a8ef0a17f1bd437385d521e61bac2d28ce511e642fc73281470dae42f48428851184644ac77e8d3d13093c3689b8cfb20d21b9c79486df0dd23f9488a85d518ce38bc5e88bb71a6e347437585a51e1a35f47ac8e1f1cca3fbc8414fe5a26e38bc6ed8e46981f403489b8cfb20d21b9c37586e90b4a3f5c7e78e2f1e521b7c6b78b831f3a1bd460782771f2e44547f290229c2344dc3748e2f1c222f746ed8e4697bb3ca436f8e2f19f634dc89b8bd11a3a2edc6a58bdd05de41ca708d00d195a44dc67d90690dce1bac37485a51fae3f3c79486df181234dc7178bd10dba384478a80cd1786376c71d8daf1b663bf45e94fcf8dd23d447e74bd199f6415a656d14f226e32b40668bd119f63eec37383d10bc240627ddc2f30dd22f4463a86dd1f760f0c5b88b931d5d3eee67d8ea505e61bac5e88fef02da3eec37a86c71b2205cc5ba8c651fa2096472d8c750dba454c7f48f751fd63fb44918cfd19ca25f476389851a8e3b647288b3f1de642ec5668d6f1c5623947199137161e29644288dd318aa28bc5b28b6f123641f44bc8d731daa39f471d832103f2354c2118f0f0d02376c8624e7d944a28ec42891251cfa42f448a89ad1cd233a45bd8e7512ea28847778eed146e3bac7718a5320423b0c6398ed097a32f443738e21226e33ec5e88e790dcd319663a86dd05e61ba483c8c4d0dae31941e18b711726307a5e8ccfb18ea1b747dd86f505e61ba489b86eb05d6396c31583d10b4a2f4471d80c722a63fbc0b9816d16ea400c6948f2f21ba3e247928ba919b238846268e431e0631a42b08e109e4b3c947568f591d6a35dc1c48bc904ee0aa27c4cf7308623e22801ccfb1cb60bcc37491371f761bd463a86dd0dd618ac2d28bd11c76031c75283d11fde05b480c8f7320b63ad46d78c871b2241e436b910117262dc280ccea51e312f461e88bd11f663dcc80c90031e061b5c2b08fef01b63dcc0b68e431c2231a466c9078a0c32cfc8304fbb9f761b7467d8c811fde3fd4375913705d60bbc35f90729f771bac3618e5b0a9a1bac17986e919f63eec69c8dc31966168437386bf1fde0bcc374913705d6396c67d8e271c4240645e88d211c76330c0638ff522a63a2472b8f490842107c20e84971a7e35345e18d291c8e3c941528dcd176134e667d86eb1cb615347dd9137201a34e469b8c2b1c4e30746b190bf1cfe348480c8ead0dce3dcc1e88ca89cff44dc3758e271cfe051c6948fef19f63094654914509521b5c06d9058984b389c17986e9226e0bbc72d8cfb1ee62f447568e3b02fe031c744915302e6395c8258c2519163ef2615c6bf0dd53eee75286bf1c4d34e689b86eb1cb633ec69c83d107861b9c36b80db0d7e3fbc375900d1c4e388460e8bd11d5a454c0b990bf1c7634840a58fba9a733fbc89b86eb05de33ec8068d391ee630ac7138c1d1ac62f4485f8d291c76051c26b9053018e322c7e9d04b02e530ae35f86ea9a731bac6548d630d7e389a6b1c6eb183a358c85f4e5b9e521b7a67dce9319f63ca436f4cfb8dd633ec31382eb06c60da47b78e5b18ce175c69c90630dba34843378c2b0dea3f4c68c82851a1e390c1e186d70dba446c5e68e369cb73dbc72d8cfb0dd6189c5e590630efa31d436e830d0dea42ec1b68f07189e41fc6ab8e1118c234a47218dcf18053c1e1b483631cb633ec78382f30dd21bac3138f6f1796418c690877d18ea26148198fe91eea1b747f58e2b11ca) (q (ReplayFast.packedGroup 6 0x1bac86786f50de63a0c6d289ad21d626147bc8ce512461b7436f8fe91eea3fac4288e3318aa33545b2891b1b0225e46b98b7b1d8e360c67e897d1a8e44fc7698f3119ae38a458790d91a2234a459e8e511de635bc5669125018e24545dd89751de23bac8108d5b1cd238b45c7811717123a0470b901b21ea44045178c4719362c141c38dca9cd33d1437590cf0dea1bcc7418da5135a43ac4c28f7919ca248c36e86df1fd23dd47f58cfd12fa351c89f88511c66315466a8b65123636044bc8d7316f642248928915177625d47788eeb2042288c8798ec71b063b4c7988e29161e34a459e8e511de635bc56686e917b63e7c85e8e691cea3bb47718f4719362c141c38dca9fdb3fb48344d4181b635047e94e938462377a7f6cf451c521baa790cc870d42146c7904f299bb604127a2cf451e521b7a7a2c6eb229e44dc7a28fed1d2632b47528e451aa2357478a90311916327a722c6c71e8b389c7a28e451bb6391a722ce45195a44e464f4cd999b23ad2722cf451d2632b47228d5d0d5e3542722ce9320ae39142649030a2733a4c7a29057191644e46ae90311bb6391a89ccf451d26415c6458ddb1c8e40c47a28e93195a1abc6a84e939d2644e48658c7ca27344e474986eb21761afc37a50bba176357474982790dd23e7c36b80db04e60d9488d906321961bac6e28e36a0c73a4c85d8d5d04f21ba483190cb195a31b46ed902d1a5e40c2831d0cb20c6425a7cfce391f3d418e74986eb0c4e3dbc8318d211f4642ec6ae8fed195a34a48ad91451a12383c36b8d591a063bfa85dce930dd6189c8658fed1bb642ec2f083d11f46425c654914f1ab142ee7b78e930dd6189c85d90cb195a376c3638df10dce3e747d190630dea36dc8718e549b6f1bd46cf8fed0dba32b469491450dae3bfc6db8c8b1e7a2e4c818914f1ab13e7674986eb2196376c2eb85db1f3a313c35f86810dea367c7448e7b18d93e761868e930dd642ec2ed8f9d0bae3dcc37390cb195a376c3638df1167e214470989ad161e3fb4491903318d231d480b86dd1c561afc37a8e5117363bcc89c910d21b234446368c75130a3fa47ba86dd1fd6315466a8b65123636044bc8d731d8e360c67e897d1a8e44fc7698c1121962b34656838319ae0e046418b050dd2296464d8d3f1f324254778902d12ea40c45dd8e391ff239ba886ce550706443276ec9751a8e25e47788edd227e3bac5bd90211f05384e74986eb195a384c6a786bf0de9384e74986c70dd539166ed8f451e62391c73d8e451c263a4c6de902f1a6e32b40d281ab02e20dec3898d5d17de1b5a817c0df1a6e40bc6568e8f17de036c36b4dbd9c263a4c7228d371e8a3cc473d8e47195a36f40b98e67034a3d3468d8d1d06f5384e7498e129d1f35747478d510d661342709ccad1e8a391c7228e131f7e1bd469b86eb1a3a32127dfce131a6e3cc473d8e471a323efc36e84e321fa3d342678e8b206139166568f451c8e39147498cfb2062322c64f4cfb995a35743578d50a05f40bc67d8e459d263a9267dc147205e3d147238cfb195a3a4c7f78e450dae3f246438d5121c2357467b4f9f9f3e40c27e4d02f1d263d146568fc91aba1abc6a84fc9995a051c67d902f1e8a391c7f78e93019a3f22817ccfb226e31f40a38cad1c8e40bc8898f31177a1b5c77f8c8b211640c45b68fa31ab12db663a8d2ea117051c89b8f31195a33ec7238c7d205e2ef436b8e05035226b484586e91dfe2db45ca830b061a444c85d8acd1e4e34448198b7f1cf6248c7f4890d1ea242bc5ed909117263e7459f8be722a617842eb8df50dce28bc69f8f5f1c2e13ac36e89871a32375c8a18fa0a2a739ec7d191531bd12ef671c8cfb226e31f41e181471e6239ec7238f27195a45145de8dd32192371c7b985d71bea1b9c6d58d5d215e323c6538d6522b237c47af8bfd1f6e34fc63a8c2d0dba35143748383190535166a286ea991f39ec6458c8f026606a47ae4dab9cf640c481f8c8b1f3e321c8ac81330dd22e5413c8dab19062f8463a8bb8a05f33ec89b8c7d028e391c6568ea51ba61b9c7f78e450dae40bc7488d5d04f233de67b90309c8b3cc473d8e051dfe036c0d48d411c8933ee89b8cfb1d263b7c26b86eaa2a7346437a4df58bae37d267dccfb0dd544267988e7b1b4a43ac7a686dd22121c4c8a94cfb828e3fb47a28f311cf634dc6568f2919f638bc7a686a3202938be066915299f7415c0a38fed1e8a3cc47238d37195a1b7468c86f51a3a1aec6a84cad995a44dc63e8ce51d8e44dc65688f31e521b7c7f48f7519ba26b45878cfb1c5e41a45e886e7201a248c17582f305de376c6588cfd0dd23ed472388511cf625f44728ecf11f6246c83e89791db644fc76990a5175e35bc68c86dd130a38cc6b98c55225a2dec8948bbb211225d475f8ef11dd640846ad8a531dce34847d9838b070e38ec7288b05224a38f47648d6d1cea3bf47768f191dc6177482d8c73159a36bc84c8c8720c13b9e80682f314b232b479489ad19ca23cc36f8fe91eea33744918cfd12fa0bac1778fb511ca23ec48d907d12f23b6c89f8e2f226e32c45d78d19130a35cc5bd908910a21b74719912d177625d47788eeb2042356c5298ee7144635bc67d8bd120d21b9c6ed8f271c8e1ba48528e1f1d8e3b3c7698cb3145a2c3c7568f2b1dee3e5c14f82a1207a) (ReplayFast.packedGroup 6 0x1bac7a286bb0de5334e6698ba5174631847a28f150dea1bac5b286e71fde453c8268ddb019a3db436f90f5221637947628f190dae3bf47fe8bd319a9334e7a28f15167a394477986eb16ca453c37a8cd321ce35bc6728ec71bce2c3c4798cfd18c643cc6c9900f193641346ed90971eda449468c8d110dbe26b45ce89190dba26144288fe912fa38cc6c18d471eea3154896913f11ca44a46758ed311f635c4764897912ea35cc7788b7b1dd642248108a231ab6248c73a8eed1dc63d1c7bc8acc9ab7356c7a286f31ade28b45db903d159a311c7f18f95202540f67a286f30d961baa67ecf151e8a1bac7148cfd16ca1b9c37a914f207a3ecc6df8f73181133f667e8b65209a33563758f4519aa3de45664cd590a21b7c7f486f51a321b747198c55130a3d1459e8e511de61bcc6b78ce51bce23cc66a8ebd17c6376c6fd4cd5935a1b7c7f48f7519ba335447d891b20fa25e46b98b7b1d8e360c58786eb228231447208c9b16ee44a45ce8d7112fa25d46a38ef1227e3bac7698a272042356c5df8c39176e248c7d64cfd8dea453c6ed8da4a2173d147144de78dd6453c6f386f3219e442c37a8cfd1bb6369267ec9ad19ca3b1c67e86df20ee23cc7f48f7519ba2e744be8ecf123238c47b786eb1bce1bcc31c8efb0db2442c5b286e71d622f045168b3d219e3944779914f0dea334c8738d6f1ef22b347148c7b18e231ac82690971e2a346468886dd130a21447198d4718aa44fc66a8ed311f641f44bc8d7316f642247418c6720d6288451b8a5318b23ed46289129217a35c473589751dda3bbc7718ee91d8640847a38c731c45316636c86f322162d9451689ad19ca1b7c83b88f31fd23dd466e89191c66315466a88fb20fa25e46b98b7b144228dc48a8ec7173a25f47678d47227e3b4c37386eb18b22cf48678e511de61bd46b78f79159a38a45878bc51f5e326c62390211dd63bc44ba8c1722523b0446e88db1dea413c7fc84a117e237fc6268c5f05ee369c1aa91571e761ba461e822d1bbd3a0e5b286e720fe3a0c7aa903f20b63f0267ecbc11c623dbc36c8de70de6442c5b28a2d0dce2cf437590cf1ca23bcc37a8d6f1ef22b3431c8c7119ca3b1c6358b0f229e23cc491904d1bb63c547b68d190dbe26b436e898510a23fa47198d831eea315466e8cd519fa23ec4be891b20fa351c4bc913f1ae63b4c5bd8ccb178a2ddc7d7891519362eec4ba8ef11dd640846ad8bbf188e2f6c84e906b16e636a2665c8f31fd23dd466e8cfd12fa351c89f88510db238cc62a8cd511f6246c83e89791ae62dec8448ec71b063b4c59e86eb219e39447798f79159a1bd4379863918d63ed4628912d225244945dd8ec912ea39d46658eed1dd63b8c8108c731ab6288c7a38a4f14a633cc72f8ec3213e41ac85e8e391fb63b1487a8cc71bca0ec475b4bc19c623dbc36c8de70de6442c5b286e70dd6433c37a8e29229e2f0481e8fb31b7e3dcc8268ddb019a425c78a8f6d1812398473d8d1902160a7464c86dd17ae402c79d90651a3538c66ed914f1fde379c63886eb0de638c488586d9219e1bd47148cd920d21b9c82b8c6b1e62391c6d28c350dae035465f8fdf00c2382c0b98dc11a822edc3748fc31cf6011c5fa8f191dfa2e1c62882ed042204e47b5811f17012fd636f85d50bb2416c5fa84c91ec530d636f8f311cf61b6472386eb0c7230d47588fdb21663b1406f8de320b6399c8788e2c9c63379c3798fef18d6453c32c8e3120d21b9c36c8ddb1eca1b5c6218c8b191203340b9904b9b82412a7b2cde70de61bac7b286bb0de937ee8a78e310db2391c83486e71bf63dc26e0d03d1b823ce27b2c0d51bce1bcc32c8e31229e3fbc36c8ddb1c8e415c83486e718d63d946a0903d1bc630227b2d14f1bce1bcc32c8e311bb63cc47b286df18e21bac36c8e470cca415c83486e7188230ec62c86ab0d3a3d5488484b71d09379e7a286d89d0b1b9c7428de720b63d02741cf450de63a0c8678c8720a63a8c36b80d50dea1a845b286e7209a39ec7b2910318ed414e37a86dd1a324132643cf4516ca1b9c1e286f3190e38e4644905296cb3d143758e290de63a0c5b28f11212e34a47f98fed0dd22edc0668ce31e513fb67a28fed0dd6433c37a8e290de63a0c7bc8dcb1fe6425c7f78c7b1f5634a47108c871d2608c4626907917de35741558389209941e636b80310dae41e406a8b7d02e92d965b286eb1fe6135c84b8d291e8a3fb47b790cf0dea1bcc3bb8c87215239ec68c8feb17b63f5c5db91571b32363c790851909a212146924feb9e8a3fb437590cf0dea3de43798e2918f6388474186e91d263fac6268f1120cd3fae7a286eb1ef21ba41188e291c42433c37a8e93212e3fcc8548fef1a521bcc7418c8717463fac1c482ab1aba2fbc36b907901aa00c472750a99bb642a25b2cf450dd61bcc74190cf0dea1b7c6ed8da49fd73d143758e290de63a0c6e54ff3a12e376c7f94d1b9a3636627f9cfed1e8a1bac7148ebd161e3de44288d2912461bcc74190cf0dea38847f98ce51d8e2cf47288ef31ade2b346d290eb0dbe26b436e89851fd238cc6c18f7518aa3fac66a8b6519fa246c4be8d811a8e25e489f8d731da62dec66b8faf18a2326c5bb8915177625d47788eeb20422efc5ed8f9f0dae3fec52c909514862f7c5f48e049ff70bb47fd4cd79e8a))) (q (ReplayFast.packedGroup 3 0x4392638c6d9226e3d146388b3d0de6379c58786eb229e23cc5b286e7145a33947638fef21f231fc82b8e3917063dbc36b8e29219e3de406a8ebd0dea394456690e522823bcc7808c9b209a376c6868f6d1cf6309c68c86df135a41947ee907f0dba26144288fe91b063664667906b1c8231548998cdd11ca2dbc8948b9d123223ec6b8897d19d63b727f7cf151e8a1bcc7f78b650dce376c6cf86dd1d4631da6cfcd9f174a1bd27f7cb650dce3d1437986eb229e3fbc6698ba1173e31ec70586d7216631c478a8f1f1916322464f82f1019a376c8a78fef02e6441c8254c7b9c5231ea669c6eb1e8a1bcc35d8cd2974b) (q (ReplayFast.packedGroup 1 0x44de89b8e290dd544de89b86d91e8a389c0668ddb1e2a31b45b286f518421baa5b2c6d916ca1b9c7a286f318e2369487586df0dba452c87a905f1e02) (ReplayFast.packedGroup 0 0x89b8f450db1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20000000000000000010000000000000000010002000000001020220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000010000000000000000010002000000001020220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x20000000000000000010000000000000000010002000000001020220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 53, 60, 97, 112, 184, 257] 0x20000000000000000010000000000000000010002000000001020220001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
