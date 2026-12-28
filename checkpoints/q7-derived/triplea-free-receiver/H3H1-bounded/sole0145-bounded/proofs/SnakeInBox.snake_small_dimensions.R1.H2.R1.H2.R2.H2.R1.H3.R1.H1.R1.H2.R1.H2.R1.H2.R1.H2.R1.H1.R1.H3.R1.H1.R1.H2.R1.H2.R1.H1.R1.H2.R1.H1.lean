import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10d1b3)) (.fork (leaf 0xc21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1521a414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a20c02803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1171bf)) (.fork (leaf 0xc217c2c851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e474879)) (.fork (leaf 0x1a626c4a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1e43b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1842e855) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23d45a875)) (.fork (leaf 0x18e29c47887) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc34851) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe21b41882d)) (.fork (leaf 0x15a2a452825) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ae32463847)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b22844c889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb9d6c2d6)) (leaf 0x1622b4558a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21842c819) (leaf 0x121892))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x110a1f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3205c0a813)) (.fork (leaf 0x1c629451883) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1c619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2644a885) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d638c51863)) (.fork (leaf 0xf21dc3a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb3d60234)) (leaf 0x2e0580a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1842f857) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1962ac4788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1d638c35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21e438869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x64048)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfa1d43685d) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xbed7623a)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21642a819) (leaf 0x120890))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1121ed)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1f43886d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb21240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822c450841)) (.fork (leaf 0x380400610bc16028020) (leaf 0x12681c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb0d5a2b2)) (leaf 0x1622a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1922a448889) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436851) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x42004)) (.fork (leaf 0x13a26c4981b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10317b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc571238)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2981b) (leaf 0x122894))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c476871)) (.fork (leaf 0x3105209411822042882) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1b635469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x14226410819)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462885)) (.fork (leaf 0xea19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e25c49817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e47b879)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f236464899)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da374668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc1d7c23c)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x16a2cc52835)) (.fork (leaf 0xb215c24819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1e23b45686d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3a05406805)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21742c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a62cc4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0x108609264))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x15229c44829) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1f43085d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15226444885) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1e21c437851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xa213424845)) (.fork (leaf 0x1ca2a452885) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc788c1)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xbad6e238)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xce595242))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1101ef)) (.fork (leaf 0x3105209411021441004) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62cc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x19a32462845)) (.fork (leaf 0xda1a432863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023fc778df)) (.fork (leaf 0x13a25442815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394718c5)) (.fork (leaf 0x1f21e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb55632c4)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1be1842f84f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a27446885) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1e43a865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a25446885)) (.fork (leaf 0x16e2a453827) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1d63346584b)) (.fork (leaf 0xde1b435863) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf3)) (.fork (leaf 0x1422744d81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc0d7a2f2)) (leaf 0x1822c454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21842c849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12223c0880f)) (.fork (leaf 0x1822844c821) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x400608be1782c050040)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10ea1b)) (.fork (leaf 0x16a25449885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1d639471863)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1e21c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x10c17b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c458871)) (.fork (leaf 0x12e23c43883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b634c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10613f) (leaf 0x15229c14827)) (.fork (leaf 0x16a29451885) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c44819) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8569236)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10c15f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x14224447889) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1111d9)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622a4538a5) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3785f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc3d8023c)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2cc52895)) (.fork (leaf 0xc21642b819) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1521a418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x9211404805)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc588a1)) (.fork (leaf 0xc217c28821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1622a453829) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0x123816))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x19222443885) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e21c437869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ce32463847)) (.fork (leaf 0xee19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c819) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214424811) (leaf 0x11c808)) (leaf 0x15a2ac5282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b216424819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x3105209411822042804) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1c43786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1a624c29813)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2744a885) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f21e43b859) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb45612c0)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1be1842f857) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181f7)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422805) (leaf 0x15229444885)) (.fork (leaf 0x16e2a453887) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b63346584b)) (.fork (leaf 0x1d21c434849) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x70060)) (.fork (leaf 0x1422744d88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23a454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xbfd7823a)) (leaf 0x1822c454891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 4 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215424819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822844e891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x20230450841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a25449885) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1f42e81d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe21b42884d)) (.fork (leaf 0x15a29442825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a432849) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x5a034)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10817b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbcd722e2)) (leaf 0x17e2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d84d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c474871)) (.fork (leaf 0x14e23c44887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1c43784f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x19a31442845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e25c43817) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xb7567236)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10915f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e23c4580f) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1622b4548a5)) (.fork (leaf 0x1101a7) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xc2d7e23c)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x9a11406805)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f841)) (.fork (leaf 0xc216428821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x119882)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1922a444885) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21b434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xc216428849)) (.fork (leaf 0x16a2b452885) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104151) (leaf 0xbbd70238)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 3 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe16c2984b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234464851)) (.fork (leaf 0x1de1c437867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x16e25c1b817)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x19231442845)) (.fork (leaf 0xd219431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023fc6f87f)) (.fork (leaf 0x16e2644b893) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f21e434859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb65652c8)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be1fc3085f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2344280d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235464899)) (.fork (leaf 0xfa1e43a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107145) (leaf 0x16a2944a885)) (.fork (leaf 0x1ce2a453827) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b632c4584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e07c)) (.fork (leaf 0x1ba2744d895) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21842c849) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14622c42883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1f43682d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1c619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x101133) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1d639c71863)) (.fork (leaf 0x10c177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x3a05c0a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15626c4788b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x15229c51827) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21c434849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x43)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x11d88a)) (leaf 0x1e2304588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18e23c43883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x108a0f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a2ac1682b)) (.fork (leaf 0x15a2a452885) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1422644a819) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8d6a2d2)) (leaf 0x3542e8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23d46c879)) (.fork (leaf 0x340580a012223044010) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1e43b867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1201c02803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc458123c)) (leaf 0x3643c85d0b616628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 2 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1141b3)) (.fork (leaf 0xf21842c857) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc3785f) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3205404805)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x118a2f)) (.fork (leaf 0xc217c2c821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c879)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1842e84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15222443885) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc34831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452885) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce32463887)) (.fork (leaf 0xde19c31827) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x14226444819) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214424811) (leaf 0xba56d2d8)) (leaf 0x1622b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf216424819) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x117183) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3a06c0a813)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1aa334648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1f21e43b875) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852088))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x112a23)) (.fork (leaf 0x19a2744688b) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x130830))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf21d434865)) (.fork (leaf 0x15e2a453827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a424829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x6604c)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a464869)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbf57723a)) (leaf 0x1e2304588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x16a2944a835)) (.fork (leaf 0xf21642a849) (leaf 0xc958b240))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1181ed)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b42682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x20230458841)) (.fork (leaf 0x380400610bc17028020) (leaf 0x12689c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb155b2b4)) (leaf 0x1d22a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ba1f42e84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1922a44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a428831) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc21742884d)) (.fork (leaf 0x1ca2b452885) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21c434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbc5712e0)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x17e2dc53897)) (.fork (leaf 0xf616c2981b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e23b458871)) (.fork (leaf 0x12e23c44887) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1aa34c49853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229451885) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1ca33462885)) (.fork (leaf 0xea19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b886)) (leaf 0x1762ac5182b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11e22c4380f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f236464859)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1422744c895)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc257d23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668ad)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a09406805)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc50841)) (.fork (leaf 0xc217428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x760d419813) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x119802)) (leaf 0x1d22a453829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1842e81d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444885) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437831) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19231c24847)) (.fork (leaf 0x15229442825) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xbb56f238)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xba16c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x114a27)) (.fork (leaf 0x3105208c11021441004) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62ac51883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1aa32462885)) (.fork (leaf 0xea1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc7787f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1da394718a5)) (.fork (leaf 0x1f21e43a859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb5d642c6)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1842f81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x19a27446885) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x1ce2a453887) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61b435863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x7c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc216424819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14621c42883) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1f43684d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c629c528a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x400608be1782e050040)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x110a1f)) (.fork (leaf 0x13a2644a885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca38c51863)) (.fork (leaf 0x108177) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229844028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x60040)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11d80a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14e23c43883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10716f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe21a418829)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x19e32463847)) (.fork (leaf 0xd219c31847) (leaf 0x128820))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1b22644b819) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1de39c718a7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10f617268))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xb85692d0)) (leaf 0x3543a8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xc217c2e859) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23d474879)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10a175) (leaf 0x105603404))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xfa1c43686b) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3783f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 2 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11221404805)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1a626c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d22a453889) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x123896))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1111f5)) (.fork (leaf 0x1922a444887) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc28831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16a2a452825) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19231c43847)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x11c888)) (leaf 0x1da2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xbe1742d853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x3105209411821441004) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233464891)) (.fork (leaf 0xfe1c437867) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c51883) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32462885)) (.fork (leaf 0x1c61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d434859) (leaf 0x10c611420))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4d622c2)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1842f84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19a2744888d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x19231444885)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a424829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x73)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc057923a)) (leaf 0x1e2304588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 21 [17, 5, 85] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ce39471863)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb255d2b8)) (leaf 0x1d22c454829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15623c4688b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1e21c434831) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ca2d452885) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x13a26c4581b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d2394648a9)) (.fork (leaf 0x10a17b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbd5732e4)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1842e85b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023c468871)) (.fork (leaf 0x18e23c44887) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1de1c43782f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1c628c31823)) (.fork (leaf 0x15a29451885) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d239c718a7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb7d68236)) (leaf 0x1762ac4582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x12581a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a879)) (.fork (leaf 0x19e23c4580f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1ea1f43a835) (leaf 0x104e02262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1131a7) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ba2844e88d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc357f2fc)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21842c855) (leaf 0x120810))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10e1ed)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11e21c07807)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x202304588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a62cc49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb0559232)) (leaf 0x1d22c4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15222442809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b428831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe21a428849)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x112201)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x102a03) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 0 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 63 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf617c2d853) (leaf 0x122814))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc74871)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43784f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc216410819)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219431825) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea394718a5)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb6d662ca)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1be1842f81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b446885) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x109145) (leaf 0x1d232454889)) (.fork (leaf 0x16e29c51827) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da334658c5)) (.fork (leaf 0xf61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21842c819) (leaf 0x121812))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3043085109211421841802) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105133) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc3a869) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a884)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2b84f) (leaf 0x124898))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19626c4788b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e3346584b)) (.fork (leaf 0xf21c434829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc3)) (.fork (leaf 0x17626c4981b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a454869)) (.fork (leaf 0xfa1ec3685d) (leaf 0x115623444))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbe57523a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18e25c47887) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc36851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae32463887)) (.fork (leaf 0xee1bc33863) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb956b2d4)) (leaf 0x10f1ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc217c2e821) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a625c4a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1e43b857) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212423845) (leaf 0x2023fc608bf)) (.fork (leaf 0x15229c52829) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2a04c02803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x3643c85d0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fea1c4c38907470c8c5f2438987020e261c48bd287030e6c1c0c38117710e6e5d8839b86422eca1bfc37f18bd00a6014839b87260e6e1c3839b808a0e6e1cb839b86460e6e1c4839b98e60e6e63a839b98be0e6e019839b98ae0e6e08b839b987a0e6e615839b98360e6e605839b97f60e6e5f2839b97a20dfe5e2837f96262f1a08bcc5f022f30bc08bcb27186100ce62f8033988a00ce5958c46805300a4019c39700670114019c39300670e1c019c32300670e04019cc5b00673174019cc450067311c019c37f00672f94019cbfb0067302c019cc1b006730ac019cc3d006730fc019cc2f006730a4019cc1900673024019cbf700672f8c019c033022f2ee408bcbcd022f045c5e24033976200ce0198bb286ff0e241bfc38106ff2f441bfcbd306ff2f1c1bfcbb906ff06bc5d9402986fe00a61c98029870e00a60228029872e00a61918029871200a61c0802986f600a66208029988600a66178029985600a660d8029981600a65fc802997f600a65f6802997ca00a65e8802997a600a65e28029977600a6014839b973a2e8a1cbc323072f0e5c5f3432397b60c8e1918bdc86ff0e4c1bfc37f18590e4e60f8393800630821bfc38706ff0dfc60e4387981e0e1e1948c1086ff01141bfc37f181901161d18045872e01165fe804597fe01165f6804597ce01165ed8045808a2f721bfc37f070f0e8c600437f870e0dfe1bf8bea870f0e4c1c3c38717b10e4e1cd839387262f0a1cdc3a507370e6c5d743a59f0e0e967c28b9a87470dfc1d1c39717d10dfe1c3837f86fe2f5a1c3c393070f0e1c5e0439387360e4e1c98bac87373e141cdcf8317310e5e1bf839787122f521bfc38706ff0dfc5df438787260e1e1c38baa87273e0c1c9cf81172d0e261bf838987022ef21bfc38706ff0dfc5d443879f020e1e7bf8b9487030dfc1c0c37b174d0dfe7bf837f9efa2e4a1bdcf7d06f73dec5c8437586ea3d0a1bbcf4106eb2b9c79f400b801638921b9c00b1c450dc60058e2086df002c70f4369801638721b0ce1b00172b7470c40098012002e5b0800a86b300241accb5f0015001e004800796ba002a002c005000f2d6c0034357800a0d5e5ac800686a300141a8cb57000d0d3e004834f966e002a001c00500072c9400340018002000e58f8002868f00041a3cb1d00050ce600083399636000a194c00106532c64001432380020c8e58a800286430004190cb0f00050c3e574830f95be2bea17fcae705ff2b7457c42fd95be0bf65748af685f32b7417ccae715e90bd64fc800a85d327dc00542e793ea002a172c9f300150b5e4f8800a85a727bc00542cf93da002a165c9eb00150b264f4800a858f26fc00542c39372002a160c9b700150ade4d7800a856726b400542b19356002a157c9a700150ab64d2800a8557002c155c9a100110aa600582a9933e0022153c00b054f267400442a580160a964cd80088547002c151c99900110a8600582a1932e002214fc985000d0a764bf80068537257c003427f92ba001a13ec957000d09ee4a9800684d725440034263929e001a130c94d000d097e4a2800684bb250c003425b927e001a12cc93b000d095e003825792720012122c007048b24dc0024239800e08e649a8004846b001c11ac933000908c6003823192620012116c007045b24bc0024229923a000a113c9190005089648b80028407244c00141fd9222000a0fdc90f000507e6486800283ef1ca400541f58e4a002a0f9c71f001507b6347800683c31a3400341d78d16001a0e9c689000d07463438006838b1a1400341c38cfe001a0e0c661000506de32e8002836318fc00141af8c66000a0d4c4f50011069e2798008834b13c400441a389de00220d0c4ed0011067e2758008833b131c004419b898a00220cbc4c3001105f6260800882f712fc0044179897a00220bbc4b9001105d625b800882e712cc0044171896200220b7c4af001105b6256800882cb12ac004415f895200220aac00902ab129c00541538012054e252800a82a300240a8c4a30015053e004814f8942002a0a5c0090297127c00541478012051e24e800a828b10cc00241378862001209ac42f000904962168004824710ac002411f8852001208cc4270009044e1fe8004821f0fdc00240ff87ea0012079c3f1000903c61f7800481df0f8c00240ed87c2001206dc3df0009036600280d987b2001a067c005019f0f5c00340cd800a03361ea800681970014065c3d3000d032600280c987a2001a063c005018f0f3c00340c5875a0002061c3ab000103061d48000817f0e9400040bb8746000205cc263000102de1308000816b097c00040b384ba0002058c1a9001102be0d38008815b069400440ab83460022054c1a10011029e0cf8008814b067400440a383360022050c17b0001027e0bc8000813b05dc000409b82ea000204cc1710001022e0678004810b032c00240818192001203fc0c7000901f6062800480f703040024079817e001203bc0b9000101d605b800080e702d4000406b800201ae057800280cf0004033c0ad0005019600080658156000a028c00100a302a4001404f8002013e0518002809b0004026c0a10005012e000804b813e000a024c0810001011e03d8000808b01dc000404380ea0002020c051000100ce0278000803f0124000401580860002009c0410001) (ReplayFast.packedGroup 6 0x1de42b3cb770acf0c3c2b3ca5f108112d600384b48ac3143c2f1455995a6156636e8559931a1c022a5c5270a97147c17f454990ce227229fc85915b1149634b85258d560bf2170c2e115ad114e4c8845395da114e2298ae287d70d441f5c56b07d5147656a851d8ada0ad21ffc57f07ff0d5c1ff451b95da146e28685e6829b1b6c0a6c14d15b1145656d85158e26225a1ffc46107fd14162f18aec89f316fc2f344f790c2227227ac41b15c113ce20884f3880a0be2278c86f113913be2f48aec83cf1da40f3c1e715ad13b656a84ed85020af2275ced109d70014769442d8f6610b2274c3190699139656d84e583260d120cfc19f09cb06a412844c78c1e131e0d18612898b2634262c98f05f9130e55f8aee89831e9c18744bf8fd6207225ec0e3097b1a8425ec69d0977058c25cc08f15a112de3f5881c89672bb4259c0ef096315ac2f144af80f212be25384af81de123a254c0070953280c25444ad832e0bfa255c66b1201018e03184ab8c9e2b42254c8b31365129e08b84a7891e129e08784a782320be2251c4dd094512960d084a5834e158a0e1c1c305f9128e1e0855c8943109c24fc767061d1276358883e892f0c3424bc32707951246287848d84de156a244c3c915c9120e26f848389c2120e32987988903111c240c44309032b4c240c67115c511ee02f844981ca049a21fc56d15d910e60e78248886b170421aca9515dd10ce1288431842610c610d82fe885f1854577442d8f7210b610b842d861e10b61ac82fe8857103c215c40305f10ae615c8ad48853184c577442795ae109e3ad84278fda2102203c40715c1109644b8ada87170e2c570441d9ef23e221d3c3a71d3910561d38e9a88270e9c74c440d874e3a5a1c4c3891ac110261c48d5e88030e246ae43fd8712356a1fdc3891ab10fe61c48d56805300a46784115822a33721fbc11519b50fd608a8cd887e7045466b43f1822a335219cc339196d0fbe19c8cb487db0ce465943e9867232c21f3c339195d01160228ca487cb0114651415b82b6321a1f1c15b190905660ac8c5087c3056462740e981d230d21efc0e918650e4e1c98c2487bb0e4c6114387870e30521edc3871825055e0ab8c04812f025c5f943d9812e2fc2191c32317c10f5e1918bde87370e6c5db43d587362ed21bdc37b17490f4e1bd8ba287a33dec5c743cf95ce17321e6cae70b2d0dae56e836a86cf2b741b342bd857a2b521e5c89d15b500fe01f8ad0878b160456b429995b20a662df829984260a6614c830687871fac1e1c7f7077f0b7c56b43bd89ba0eba1d9cad507631cec40c43af87820ebe28783af84e6156a1d6cad5075b0c641d6c311075b2b5c1d6cad9075b1fac40d43ab8eba0eae3b6830e875314941d4c52d05fd0e9e74983a780023a521c4cd5307130d1c6aa411789222b92022c15b008b322c022c045022d0e06084838182160e0656b838185f20e0635b838186a20bf20adc15902b70e040ad4045870201160228c5882b303a40acc159186d0e060ac8381871230ea074cc2f01d330c4071c0e301d32b4c074c6a901d303a4568415b98aa056e635815b98da056e0198c4e82b305640adc393184d05660ac815b870e305a0acc15702b30e046034157812e055e0ad8bf4812f2fb404bcbef0127025c049cad3012719b4049c09315a100a608a80298052337a08accd1022b0d3c6694029805204560228115871204566668115997604561d2811582ae0456637811598ae045662c8115988a045661c8115822a30ba0abc33902af00a40abc15b02af0e040abc38702af0e240abc39302af33340abc3a502af333c0abccb702af0e5c0abcca302af32240abc15902af2fd40abcc0702af055c1d3cc17074f309c61d43a5997a0e9665d83a59662317a1cbccbd072f32ec1cbcc91072f2cd4649415782b6055e1c08157870e055e1c98157997a055e65d81579912055e645815798ee055e63c815798d6055e62a815782b2055e5fa8157980e055e60b8157984e055e61b8157985e055e618815782ae0e5e3718ad282b331e40accc7702b332f40acccbb02b32fb40accbef02b305641cbc6e515a500a619c8029805232e219cccab06730ce4656402980520e5e1c48397808a0e5e653839799520e5e648839799260e5e1cb83a598720e9662c83a5822e0e9664483a398ee0e8e5998c78822f045c637439799260e5e6488397985e0e5e5948c30808b0e24022c045187d0e261c48397872630a21c4c389072f0e1c60c438987020e261cb8c088053056c014438182b60e061c48bf682b7056c1c0c32317c5056e1c0815b8736056e1bd815b979a056e5e7815b978a056e5e3815b976e056e5d1815b973a056e5838b9e805300a40adc38902b70e5c0adc04502b70e4c0adc38702b7323c0adc11702b731bc0adcc8d02b731e40adcc7702b72fdc0adcc0902b730640adcc2902b730fc0adcc5902b730e40adcc3b02b730bc0adcc3102b7309c0adcc1702b7301c0adcbf502b72fb40adcbef02b7056c1d1c6eb15a5045e02281178702045e19181178712045e1cb8117870e045e1c981178066045e08b83a386fe0e8e61e83a3979a0e8e62b83a397c60e8e63883a397ee0e8e62983a398120e8e61c83a3983230a2022c04507470e4c6154045808a0e8e1c38c1a808b0e5c022c04518150e5e1c48397872e)) (q (ReplayFast.packedGroup 6 0x26e04d873795ae1cde578873780aa19d2397c2f50e5f0b3c397c3bb0e5f0f24397c3c10e5f2b84397c72d0e5f2b44397caed0e5f1cbc39ac68d0d411cbe20f872f85ea1cbe167872f87761cbe1e4872f8d121cbe229872f8de61cbe576872f8e5e1cd621f87358bc61cd62a685ae8e5f0ec4397c56f0e5f143c2f1471d85d21c7617a871d859e1c76395871d87921c761dd871d87821c76570871d8e5a1c76568871d95c61c76576871d83321c7620f871d85ca1c76445871d84e61c761a6871d8e3a1cbe3d5872f8ce21cbe56c872f8d121cbe188872f8de61cbe362872f8b661cbe2b7872f887e0ec2396cae30e5b19ac396c8a7120d1cae56d872b84e61392394c1990e531c4c394cadb0e5309cc1a24727800a0bf2392c7f10e4b0a5456b47239e9a1c8e2c18f4e8e4306d4390c1cd0a951c7e39d881e8e3b1a3438ec2730d43143c340416795a6059e571816782ce1a860b486a181261a8658486a08e37207c56a470d9ee23dca385c5810b691c263f5853e837f06e40dfc1bf15a906660cc87098e2e2b6a383cf450e0f15bc7a341dd8fd607722d8caeb0b63107c2d845898afa1622382c30715b11bee28c824c8b13162435d44bb903612ee40e84bb81c612ee5b684ba8df3143c37cc3c90df30f0437cc24d0df31aa457046f78a2e0bfa375c2730dd3143c12846df8abe1b7e0ba855a8daf33cc36bc76919e91b563b28af28d031a0412846a9812a1aa2270c4e115d51b362218aec8d972b8c365c9050d972e0448146258c4a2b42362caef0d8b163435d438b870a0e2e582838a8d830c8c04b46bf95d61afe20f85b28d772b0457746af8832123a356ce270d5b22d471446a995c61aa604986a9811e1a8648386a1914e2b4234cc24b0d332d04129469395862bba13ac2750d271fa456d427984f21a4e287824c8d1f2b54347c89d0d1f211c40f468d8f721a3610e8ad88d172bbc345cabd0d172df45614689920a2b8a330cabd15dd197e330865e8d0f2bb4343c4370bc51a1639e86858c9a1e62341c55f0d07156c341c1a30d0705d417f439f95c60e7e1ce839f961a0e7a340cb0b049919fe433867f90de19fe56c867f85022b5a33dc4590cf7118417c467985762b522e7c7430b9d19de32e867789e619d62e58675820e04a2241c4dd0907120c570413f827604fe09f82f883bb2b5c0eec8611081022e56c808b8606022e045830683ab07740eac1d505fd19ce2f38aec8b9718dc2e5c1270b972c842e5466d8b0216c2334c8dd0cd3239c5794661864e19864348ad88663111c572431f863e0cc6198866195b6197e4388ad68cbb03dc32ec0d50261196e45b865b917e17da32cc9650cb325b417e41db81ea04aa0a4c14903b7053417c41d983b2076e0ed8af08caf219c44d458d8b1a195e52e8ad685bf2b5c16fc29505bd0e661cc8ae287630ec456a464f8152193e109864f87862b620f8c1f105fd191e3838ad282c71c4c0b1cad302c72b940b1c08f02c7111c0b1464595d61916083864581ee191617c86458ad6191620b85b28c8703542e5c0e705f117262e485cb8b962bba2e4ca950b932bb42e4c5c915b1190624a8ae48c7f18dc31ec41f15c916362c68aea8c772bac31dc6530c77195431dc41f0c7716cc31dc1290c77049c31dc56b0c772c8417c40ef81de18ee091863b80f60be231ccad70c730b7431cc7f70c730a5456c4637825218de581812c85bb0b7456b46358b6618d65b185b08c67277c318c5b115d501f656b807d80fa18c603c82dc8c5f1fac317c7f1060b0c1456c44b189622bb2316c1c70c5b072c316cad10c5b19243cc462b888e178a2b7c56f15d518a61d486298ac618a63008629945e12a2313c1bb0c4f023c2e0462395a6188e381862396d21c020d0c2490343094c0d0c0a90343068417f462182c62b4a070c5130491034e07080d381a60be2299c2a90a670a84299c5330c4317ec577461f95ae187e3f5861f90f221021c1c38315c11876569861d8e0618765b887068c370c441a646158a32179a300ca190c03285418745fd8ada17f62b7881885b70b6c56b45fb943e17ee510830e8bef1b242fbc6d315e5127e3ad849e8bdb038c2f6c0e5103d179657685e58ada17aa2f0cad10bc319ac2efc8a70c49176657685d9886e17662de85e88ba72b5c2e9c33105b106fe0dc81be8ba309cc2e8c50f0ab506fe0dd81bf837e174656885cf8d4a20622b9c54b0ac5128656b84a18942210221dcaed087710ec2b945cd8d4a17363a1881e8b8309cc2e0c50f04910b6616c8ad680732b4401ccb0d007116b62f68aec807300e4568436b95c60dae570836b91520daa2d1c5a31d8116662cc8f108b57168c76145a98b463b122d2c5991e25168e75e85a386ae3afa2cccf0d0b330d6478744c18f5613022cbcaed0b2f10dc2cbc5e90b2f04d424a459588b2165621b84948b270c642c9cad70b270c642c9c3110b270c7c2c9cad90b271fac41f44eb89d63b522c8c4eb1dad163e2758ed88b0b12142c2c6090abd11b6772846d88da3b9a2bdcf2d0af714cc797457990c215e6433857990d215e656b857995de15e62c082d88aef156c2bbc55f0aef05942a54575856a2b522b9c5bd0bcd15c6139834a8acf2b6c2b3cad70acf2b542b3cad90acf1fac2b3c8610acf20742b3c89f0acf21742b3c53f0acf1cc42b3c7450acf) (ReplayFast.packedGroup 6 0x9640f0c29d03c10d1e56a83478d3a0eca132c34704c91f7657287dd88861f661dd848e8f571eac3ecca010f9d1f5e3f5863886730ce45e547098e12359a3eac7091ad11f4e3848d6a8fa336e46de47c99b7236fa3e1cdb91b751f066f08de48f7f37846f347bd9bc2378a189c3131be91eee1898df68f6b0c4c6f947078e0e3ada225c44b1dbd1bee37d8f088df31be478c46bd8d7a3c82349c6931e911a3e3478f508d531aa47b147af8e1235b23d1c7091add1e5e6dc8dc08f2b36e46e147939b7237123c4cde11bd11dfe6f08dea8eef37846f64775862637e23b9c3131bf51db63838eb88ed71c1c75d476388963b823b0c44b1dc51d7637d8f0a8eb31be478d47578d7a3c8a3aac7091ae11d4e1898dfc8ea31aa47b24045808a33ba3a7c6931e951d2e3478f52805300a468440f1822603c6078812c8b07160c575474195da1d062df87418a1e17aa39fc0e30e7f1a9439fc1270e7f017c56847398e861ce639d873995a21ce604784388e6f1d0c568426195de0986130873784d62afa2d9c5b315d510862108ae48e5f1d1c397c7430e5f12e42e0472d8c9a1cb632a872d95a21cb606e81268e5716bc575439b8fce1e620e2cad5038b20740e2c1c510310ad656a82b581c60ad634d82b587360ad2394c0eb05f107860f082fc82ff05fc394c12d0e5302741a6472395ca1c8e0c9848e8e3b1b6429f46c595de1b162df8ad88c2717d4309caef0c270c6c36241d383a2074e0e9853e892b147424ac0a70571124e3f5881e851f035c14743e58d9e0f9636c82fc87a71d2425443a58e8a0e963988600872f0a241cb439b838e2b421cbc1b30cf10c6e18d839790fa2b5a1bfc74106ff1cec2ba437b89262b92191c5bd0c250a3e0d9828f851e0afa15dc49515c9050e0a182f88237127c4204115856a045615d811581ae045633f81158cf62bba04bc37b18cd00a60148045822a01161bf804582b201160748045872601161c3804582ae011604b80458646011619c8045979601165e28045808a046e664811b9976046e1f0811b823631121bfc37f072f056c1cbc045072f33241cbc3a518cd0dfe022837f99960dfe1f7837f99920dfe1cb8c9e86f70dec1bfc03306ff0f84634437b86fe0dee19c837b97960dee191837b812e0dee0ab837b870e0dee1c9837b81d20dee0198c4a86730e6c19cc37b06730f4419ccb8d06732e2c19cc3d306732e7419ccb01173d011619c8045808a0f961f183e598f20f9663b83e587ca1c76648871d9666324a384cd630e1309d46b243138e120c4e56c83138e3a0c4e56d83139be20c4e1898dee8e131c24391caef0e4737c4391c87b1bdd1c766f8871d8cbe37ba384cdf10e130c7c6f747079d661c1e1a88eb488972b94225c70708972b4c225cedd0897112c76d47079dba1c1e2298eda8df73c1437dc0071e0d1be678b86f989c23c5235ecf1d0d7b002478f46a98d521af656c86bd95da1af67b086bd886a3d7a354cf610d5317247af46938e0e2bb2347cf4d0d1f3d3c347c68f0b1b1634577468f8e462baa346c54b085d198604a86fa8bc715bc2f145e78c9a179e3a187988a9f389c2a7c8a91c5113b671d84ed9c7a13b646384ed91762bca015c02b15d510fe07d843f82022bc2183c73b0f31063606a818d81ce19ea0b3c6f102cf1bcc344402b80562bb209dc73b0905026e41f8ad680570bd4015c2cf00570f24015c3bb00570f04015cae10057026c015cad30057111c015c18d0057059c015c41f00571254015cae300570b94015c2e90057153c015c7ab00570c1c015c43f00572b64015c90700571af4015c13b0057229c015c8a900572b44015c1cf00570374015c13f005719ec015c62100571194015c10f005703fc015caef00571a4c015c66100572df4015cad700570c9c015c13300570b74015c02b09db0a04276c29509db1c7c276454f85ea153e167854f8792153e1dd854f8782153e570854f95a6153e223854f82ce153e09b854f8d1a153e354854f8df2153e310854f8d32153e2a9854f81c6153e06e854f81be153e069854f95a2153e56a854f81fe153e3a5854f8bfa16da21fc2f5087f0b3c21fcad3087f111c21fc167087f2b8c21fc7ab087f2b6421fc307087f241c21fc8a7087f22a421fcad1087f073c21fc13f087f043c31b430795a60c1e04983078cde0c1e310830781ba2b420e7c441039f039c1f5419995b20666430870881370bd404dc2cf01370f2404dc3bb01370f0404dcae101371cb404dcad101372b8c04dcaed0137107c04dc00901371cac04dc71d0137026c0ccc093033319c40ccc6f103331cd40ccc68d03331fa40ccc6990333154c0ccc1c70333073c0ccc1b5033307340cccad503330bfc0ccc5fd033322740ccc68f0333207c0ccc65f03332b640ccc72503330c1c0ccc5bf03332bbc0ccc86f03332b5c0ccc5870b71026e38e809b85ea026e167809b8e52026e395809b8792026e1dd809b8782026e570809b8e5a026e568809b95da026e0cc809b883e026e1e3809b876a026e344809b88a6026e379809b892a026e397809b8a9e026e2f1809b8bce026e2b7809b887e026e09a809b95aa026e1d8809b8fd2026e40c809b9036026e44e809b8d1a026e134809b839e026e423809b8cbe026e34c809b95b2026e041809b8b7e026e392809b95de026e184809b90de))) (q (q (ReplayFast.packedGroup 6 0x16a619c868e8b470ce42d5459d867216a21f9c33907e50fa619c83e88b330ce42cc453d8672168a0acc33902b114ee19c887a87c30ce41f0447994c625e219ec33d0b3911de19e847888eb11dc23a40718a7a01c21b6c53d0a75056e29e836c812f025c0ad487f812e320243dc09710fd0f861f0887a90f30f8443c45998b3231f22d1c5a318f903a60748c7c90ff1664641487b8b46320a43cc0e91905056607481588ea31d447b547bf8f7e3daa1bacf3506e91ef679a87bc8f933ccc3de458f8b1e3caa3ddc7bb1e55112e22587c88f6b1ed43e4487588963bba1d3ce7d074d1ebe73e87ae90e739ec3d748719ca239923eace4f1cc91f4e7288e668017002c71c4789801638da3b1c7891c6d0ff63b183fc8eeb1d8c3ba47618ec21dd23e8cd831b351bee6c18d9c871334e41c445a59a721bea014c0291a410fbe0148d1e87c70f8c1f7415b82b616922ccc59918c503a60748c628b4703a42d147c19ede3dca1e8cb9f07a116465cf859089d713ac794440988121f023e4c4091de11f0e2048eea8803100477447c188023bb2074c0e91895025e07480968b3303a42cc47519eba1d423dfcf5b0ea11aa67ac86a886eb3cf41ba47bd9e760dd21bbcf3906ed163e77f858e8f773bf42c7444b9d56112a3dacea908950e9e74883a68f5f3a3c1d344159d1a10523d1ce8b0829104e74484128f2f3a1c209440d9d0a10323cace8308191e4e3c98e4082af055c717479382ae38aa005ce1700151e2670a800a86e7384c1b9477f9c220dca1b8ce0d06e10dbe705836e8eef38241b743698eee0da21b0ce0506d1055e0ab83608eef055c70343fd9bbe0ff23bacddd07f90fee6ed83fa8ee737641fd43f99bae0fe23b6cdd507f10fc66e983f08ed737441f843138ed60c4a1f3cdcd0625055e0ab83e68ed7055c6e747639b6e1e4a3b0cdb50f251d766d987948eb336c43ca47579b5e1e5a3aacdad0f2d1d4e6d587c88e9f36a43e4474b8e961f421efcda50fa1055e0ab83de8e97369c0abc1571b111c266c6815782ae35da383c1571af50e266a783888df735441c443dd9a9a0f7237ccd4b07b90f6e6a483da8d83351c1ed43d99a8a0f6235ecd4307b10f5e35e83d687ab34fc1eb415782ae0f5235ecd4102af055c69346939a56055e0ab8d0c8d1f34440abc15719ed16ae67d815782ae33922d4c15719d10fde66383f687eb33141fa43f38b520fca1c9ccc107e5055e0ab83928b53055c66143ef99420fba2d2cc9f07dd0fb664d83ec87d316941f44387992e0fa20abc38702ad169664c8387870e31ea0acc38718fd025e0ac809687c30f8404b4387870e31822d1cc65070f0e1c6244599870e313219cc3390d8110767bb841c87a32e2c1e84591971a0f421bac3750e950dde1bb868e86eb0dd43a7437786ee1a4a2c7c58f0ead13ae27586bc8b1f163c3ac44eb89d61be22c7c58f0b4913ae27585988b1f3c0c3ae44eb9e021bea225c4eb0ec1102620487628803100422544eb8b46163a204c4090b21100620084ea8b47168c767440988123b32200c4011d95168e38385a8881310242d544018802168a383ceb10ed51026757876c88033ab438343619c060d821fec7770ea50fee3bf877287f31e243ba43f18f7e1eea189c7c106250f9e3da83e79b961ef21efcda30f850e261c4875487bb10243d143db88021eba1ecc3fd0fa50f5e1fd87d487ab1c241eacd3d07f10e4e65f83f082af32541f340e982ae03a21c3c38707bd055e0ab8392870f0f541ee415782ae0e1a1eac3db07ab300c1eac3d907ab2f241eb43d187aa0f461e88ba090db194c436c65510d7038c093456f8ade2bb239fcf750e7f3ddc20e4115822a2b5225dc4bb15a9058e38c81628b2f165c57244a7894e2b9232ec6530cb9103e2b08aec839f103c0e7472f8e761cba15ac69d05691cb634e873e8c5b194c396462b8c562bb20dcc1b90c59195e32b8ada8b9f173c56a45cd8b9a2b521a2c34515b512de25b8ad4895f12bc57245af8b5e2baa31ac63515d5217644e8ada807300e401f45958b2a2b92263c4c715dd0ffe20183fe81a3000c06840538642014a184c30915b10c0e1818ad883570d3c0d5460f8c1e2bba42dc85d15b1216644d8ada90af227c56d485590ae2b621c2c38515c1214e2d78aea909f2ae457747038e062b4a01dc03b15a100de01b8ad0907b20f456b484d90b62b62421c84315ad21064208ad6903b207456a481b90362b5237fc6ff15a50f3612c83cc90972424571483f800a262a41dc90315c51a460018690870303e41c0483986b2270a41ac8d315c118463088aee86030c0456c46178c2e2bba418c90b15c50ca600389b2817b0ca405e434b86962b6a2dbc5b715d516d62da8aea905f0d1456d434986922b6a24cc49915c917ae2f58aec8e031c0456946fd8dfa2b4a40cc81915a905a60b48ad2873b0e74571448f891e2b9201ec03d15a100d601a8ad08cfb0ca433e482791a22b8240fc8d515c1200e4678ae0885b088c21647fb850e1fee3fd8ad690030934400c2491003086c400c213100305bc17f47ff8776156a3fec90115c517260308126886b172421ac43515b11fe64eb87f9939a0c3a32ec0630cbb193432ec65d15a11fc607b87f1820e0be23f4c35112951f86575858d8b0216ca2c1c49f0f3d09662c1858c83c31bf40f0c64703c3) (ReplayFast.packedGroup 6 0x1b65e3806d80da0f8e57083e38caa2f12036cbc700db01b45e240299a0a00a21c8c74b07c50d561aa839187222b824bdc4230c6111165728445883e11124bcc56d0a09252647e894992922b624bac64d0c4924ce5768933886a17aa288c51115d91a36713868d86ba38a2088c1a505fd0436086811182220be229dc68d15dd0f861f0853b806614ea3ecc6df0fb324cc2af4445888a1f624b9c4dd12e30f042ad495d8abe25765a7856283db13744ae41d783ae07b60f6853e92df1fec4b7c7eb0579251e0bd83be92572774495c92b128d0c6e18f831a92d710b442d49698c9a200a4b3c7f5103513f62ae84fd8abe13f626484fc927b24f43cf49638dbe258e2af896389a624ca250c7eb094122c60d988b092c3133c4afc57d0c6115c62b88ada92bb0ee44aec5130ab517ee79785fb8bf63cb24adc0f505f124fe39d893e92b33a844acc4891d3d255e25781288bf717ec1d4490d8c3e24324aace3d12ab2d2c71d43639c4e0d8e1b18e2891e7018c479c64d11e723cc093495395b6254e18c834892a30c341a4494f98f2253e36d8c76929b35f46c7494b99ea252e48b8cf2929334944a4c42d1a45251e270872a927715d449dc8531277072c49d4109988a04260848c46928b22943fe48b59b1e1d3a456ce6b115b2d4473443d393a20f4a1c8ce27072322b4714436795c60d9e5688367916a0d9a1c7ce6b071f39a41c7c391071f0e3c5784943938e250e4e8830e875733d41d5c3ab19e5250656d894184e620ba49fc583127f127c49ecb6f0f4124ee270879892731dac49ccea512731ddc49cc797127338c449cce75126f390c72c46b18d620e0249ac1751267069c17f49318f4224c63cc893193a2127a497c2f9125f0a2c15c492b88462b82491c74512471cc4187492181f20be239bc0630e6f018439bc7370f31247604986fc92371fc40964919988a24663588c46920b363c48246dd8e9e1daa046c6dd0119048e03f812382460be248bc3ab122f002446749058e9e24163b587768da31d34568408d82920236368808d86ae0bf2043c087011b0234578473d8e7a2416479837e8ee3042c17c44fd89fa0bfa3b7c14906090c6e18d8aee8e4f1adc393c72705f11a9e3b8876e8d2b1a54353c6a705f9112648284498f361126568844980c6112248acee5122b3b9c48ac45d122b119417c476f8ede0c3a489c8a70ff9244656d891183262422143c28712230a0429f490f8d4a2b42486c31115b1242e06e890b8e6e2062484cadb121309cc41745298a52242629082fe920f1b74483c6d105f924163cf890596ca1e6a481cad912070a24481c2130e0924063e487be91f723ec56d43559c4e0d561aa8e2891fb349447ec21d1a4523ee139834a8fdb2b543f6c7ed11f71cc440e48f381ca2b4236ac75f0da923be3af88ef8eca17da16fc3c305bf0b7c56c48ed95a623b609f8168897b12f4476c69d15a523ae071803e8f671ee43d9c7b3061d1d1e139834c83971d1c0e5c1cb15a9239e1dd8ae487170e2c570460f95de183e18f860e91bf0c7c57745db8bb6158a46ec07911bb044c17c434386861092271cad309c70f9430e449189c612461e0849091b335cc46cc7251ae9235e28788d587821b7a469cf2f11a70ea479648d19cd6234673488d1918e234646f8af283bf33d40efc1df19e50a4656c829184260a461488308919f079c0f848cd95de233617f88cd8a7217ee1a785fa919705ec17f414198f205060a08c76918f39ac463c8eb1cd1058e57281638e26058e5698163888e058e575816382c6231e56a88c78ada231e2878504917f127c3cd48b7815612b23e5c0930f9522c61418678915f1b141e541638a1e058a455c4c91157134c17f489f8d8a2b5a44ec9fd061d226e772889b912e3b9a38ccf2f0e3317ec796416395ca058e389816395a6058e223816395d6058e0b187198e32226e25e889b8bfa1412325c0930c970254325c08f0c95177e2ef8ad08c971894325c8a715c5177e32585de912f265444b442b95ca10ae17c842b8856226e232864082c71c4c0b1cad302c71d0c0b1cad102c703740b148998c8222662f985b690ff2b6443fc43510ff1b1443f489793260bf2237c13505f111a6234846f88de2bc243ace6b10eb239473448739c9a21ce724887390e621d2446c42d10fd21d673088759cba21d673b88759ce621d63d188758f2e21d675388759d4a21d643a888d8f86223677c87ba8d8b2184362c86f0d89082e10582fe910716ec441c5c511032bbc440c86715b11f2e3e5824890ff1fac42646af95ca1abe1e086ae9097162c2d942cb90960b2e16587fc894b129443fc4ff04a121ee3338af290f3395c73847539cae39b21f3ce2d1c7d0dbe7168e4486c30f9c1b7431386260d82384c3e706c10f5e1eb87528e0f362c3a943df87ae0f7a349cd8b07bd0f561ea8d7887e70fcc694468f9a1e34a22d5c3f31a5d16a66878d2e8b47339c67c439399ce33fa1c3c3870725055e384815782ae0da61b483138626167638383d78d260f5e34783d787ae12ee2d583f3867216a21f4c4bb15a50ce62d183398b3a0ce61f9833982b20fa2074c33901d11e4e19c8878812f0ce404b474b867221fa384c3390f25055e19c815686d30ce41b4431386720c4a383c3390e951a4e19c87088d1f0ce438343d786720f5a2d5c3390d25)) (q (ReplayFast.packedGroup 6 0x22c456a473780d21cda1cbc39715a925864b08aea8f97072c3e54a25955211ca511c7250e0928862c582f8940710dc501c673140704d43204975846225d6116897595a225d633589758d2a25d244eca03113927ae72c89eb9cb627ae4f58e54943f18dc50ec437143b11043f84a1b95b6286e3f38a1b959221724e7c7210abd266657589998b02266632286369273018c49cc06911cb1784570458d95d6163620f858c87eb1d2c1fac3ed07eb0fd4472c99911cb2b5c472cda111cb0424472c75511cb03a4472c76d11cb0e1c472c37111cb0e4c472c9cf11cb38cc472cd2d11cb391c472c6bd11cb3974472cd7d11cb39e4472cd8f11cb1e8c472c74f11cb24e422548c19cd6230673488c19c7a230671d88c191ca230646082fc94232b5c508c8611421207e40f8a1b84c6200a250c4a115ad27b619289ec94332b4450cc6a5143319342f04a178c22285e5a286169427167c30b4a118fd60a6a506ca0d15b5283e7238a0f9c86283e72e8a0f9cb2283e73c8958941b1f9c2124a098d4a282633586fc940b06ec568454f86aa153e2a78ae293ff1c4c4ffc69d0df927ee1f289fb89c627ee38089fb931a14924fcc087049d27de56d89f790c221624facaef13eb0c7c21449f388322b824f8c091049d27be6b989ef851a35d2079c12701e703cc09841c38536070e0e188428da32b54368c0e30da30374368c6d1103127b62c0842e93d7394c4f5c95507cd256673a8959882a25664f1895893d3119c57849e7906a279e5c0882692b326c44acc95913cf3a942254143876a123a09ec13d0285279620a89e58896279675289e38f2e278e20989e3915a39ba4f0c5810b71277e1e0811693b72cf43e7400388ca000a0fac1f5061d000e22e8003912e000e00182f893b3144c24649d595d6275620f885289572b8c255c8a7095526de4db8aea93a701fc17c497b92f62baa395caeb0e57108c39549cf9a26273e68a89cf9a16273e0ef85a28537210414dc29b1085065e0ce8197832e10ba1e4cae507930f2424749cb80c604a21dcc3b9139713742b249c998f2272663b89c9929e27260a48ad8829b31e40a6c14d18ed271e77b89c589d63cc200dcad100370f4400dc01b0b21270e62289c381f2311a4e0c3f51331257e264895e937f1fe44dfc1f5127926e600c80d083c7078c17f497b89ba25ea3d6cd250f5b1eb4691444b9d4e112e22589b98f8626e2462c8c51c7926f602b89bd801e00ea304c609022d26ee57289bb80c626ee32689bb95c226ee20d895792ae049a462c8c51c750d8e0c98ae486ab0d8c1aac35515a126e677c87ba8d4f33d4353c6a719e523666b988d99aea236646c89b98fee2b623f9c7f3103926de26f8852936b3be43dec7bd136b3bdc27549b38ebe26ce3b289b38cd2127a4d8cf37136315ec3e449af9c7a26be4608e3a935b2b5c4d6c7eb108507f60fe884e8ccb233c6794255836a09561098254848f2b8c123c665048f1f3c123c1c10d9509061208247848e156a325c08f0c972b44325c7430c9526ae57289ab880626ae230811693532bac4d4c403135315fc31849a78cf6045a4d2cac915dd268e22189a38a32238a4d0c6cf13431b6432c479d893e1e724cfc0e3133f072c4cfc8130ae9267656c899b90c2266e433899b95ae266e2c08aee8def140c37b45098a12266e269855a92fb1a6c56941d183a21bf2496c09115a107460e8864690e70384439c24d10e702944b14793898a1c02256c0a90959143628687fe8cab106c32ac061025d140657685018b76140628085ac8bd324b4247459d8bd22bb2204caed081316ec204c5030b590f8e32a83e392fa21ca0abc97d081101b61f1806d80da055a1b4c3e306d301b41b444bb87c612ee036859c871301b41c4c3e309750ce61f1833980da0ce2014c0290711169601485a481d301b407445ab80da1e4a2ccc06d0b3114f6036853c82b301b40ac43e180da0f821fbc06d07ef0f8c2d5439387c60e4a04bc09707ed1d2e036874a8f6b25f43da43d787c60f5e03683d6889725f4225458f8caa163a2d1c3e30b451eee32a87ba89d7195427547c392fa1f0a200c97d08010fce03683f387c60fca1efc3e307bf01b41ef431380da0c4e1f1831293330f8c675499787c633b2022c0451a0d264e05682fe83a307444c9c29d05f9264656a89918fd617324b1c9630ab5262e576898b89f6262e44185ea892f0c7c24bcaef092f21bc24bc867092f2b5c24bc49715b1232e0d188ca8e571374395498995ae26262c38989832e0efa24ec49d15ad261e22082f892d32b844b4c8a712d12616124898584a22616021898581662bc24c1c0631307017c3cd497995a625e61f2870292532494494c9290ab50e461dd839091c725e457648db91c6236e46d8af2895b069c25649818e7610e24bfc6a512ff1d0c410496f94160ca2474c09311d319c4124435d86ba23a64548ae08417083c10547fb9cd61fee4748e688fd316ec17f41bd92de06f63f58ad4835b06b40dec1bd05fd1d4e45187e887df1e541f7c40d074722b43a9439189be156a146c28d07231fec56c4029808a00a61f780299a1600a6014839199e60e4659c8cf4812f01b404bc0970723324c1c8cc9107230e8c1c848ad9cfe22b64568e8092fb3b1c4bec4211d91195679386558a223c92022c04507c733841f1c1cb19c5) (ReplayFast.packedGroup 6 0x1a34358cad70d631ac446cc1df1a151a3604b868d808a1a3636b8d008a9f23642a7c9ef15a90d562a7835595c20d561aa868d8d1a2b8a2d2cd350b492ac627c8aec95530924554c24d155302943ec4a9b812210e204bc097129b32f44a6c189197512de56a84b78e7612da356ca810d5b2b54356c8d90d5b3614356cd2d0d5b0f6c356cd7f0d5b364c356c7550d5b1db4356c3710d5b38cc356c3e30d5b38c4356c7770d5b1dac356c68f0d5b1d3c356c3d912991a36356868d8d1a2b4254cc35707c9038604880e092b339744acce4312b339e44acce5912b30e9c4ac4a978ade17aa4b7c8a512dd26c64d887be89472b94251c4dd0947128c54bc3c1152f16dc54bc603022d0b5e17382d785ae1aea54ac84d152b29643d94a8f812221ce2898873877621ca546c489151b0eec546cae3151b19c43444a1995a228663a18a1891b72b6446dc7eb11b70f9429f47f991b620fa00ec3d1003b00742c846e18dc22b623cec7f90f39255672689559cc2255673189559ca625564aa8e469517364c3aa4a898cb22a2653282fc938f1f0c4e3c401138f3be44e34a878afe10a2542c73f150b0ddc542c6a91ed12a0e0aa8a8382962a0e3e08a838f7e2a0e46987c895033a84540c4891d3d22f645e883894ff09643184a7d8fe218da53dc087073929e6288893294a31f9c450486995a621a637e886994a2187212ecadb04bb216412ec9f704bb21a41df41d18dfa074612e81d08bd324942f4c5e914f32b8c53cc44315c929de13a8a778fc620ba53ace4314eb1e5c53ace5f1ce529ce270885292a3254456d490d86322432538c7e31141237609388dd91ba04a2537c5a114df0b340964a6d886a29b62df853e94d7140c535c5c50ce529a656d8a6984e620ba172c09305cb19c42e042d385ca0b4e169884c94cf2b4c533ca1113f52996262875290fb2b5c43ec2e110fb2d1416d440595ca1016202887c94c716ec531c4fb0ce501fe03f830494c316f4530c4370ce5297618c885694af2bbc52bc15514af16ec29d4a5595b229564308a558fd629560cc82e985d2216a529c56d15d529464c783e4949f2b5c527c3bf149f0754527c8cf0f3d293601f8a4d960a00da525ca0915a11ba613a86e98fbe1ba2524cae514930f04524c41b1493111c24749d3832a19ca09bc13713a7043c4e9434383120d0e13a8342876f0edc2474a479142291e42c8a4784ea0d3243ecae510fb11843204327864e21f618f887d95ae21f643e8aee948b1bac522c273148b143c522c4ad0ac5125e02f8126867f0cfc24bc275092f125c1e548df867e237e13a88df884a237e42b88df96fe237a4f3c6a513cf017c568497d831225f61a08856928f06244a3c34110b107a6256894683c707a40f140958126025604a897d92fa1bf2005cda10017025c005cd0100170114005cd17001734dc005c6f900173604005cd9700171d64005c773001700a4005c7d100171d84005c77f0017002c4f3ce3513cf1d2c4f3c3ed13cf27044f3ccfd13cf344c4f3cd3313cf1b044f3cd7f13cf364c4f3c75513cf1db44f3c37113cf38cc4f3ce4d13cf1f4c4f3c0e913cf0e1c4f3c5a313cf16a44f3c6bd13cf35f44f3cd8f13cf1d3c4f3c76b13cf1ddc4f3ce3113cf39244f3ce6313cf1ebc1fa49e193ce2b82351c6a30ea521ee20f89e088232b94208c37b0823123c208c4110cf5198e331887a81c309cc07049a393462bb2229c5fd15d906562298195832a2b4a237c0ff08dd290e26286fc948314140b0c09302c128f64308ad6932f1b142f5416188a605860b086fc9327114c4a0c4811283111c37e48e59caa23964aa8e52800300042fb447b88f6239657188e58ade23965728817902e2bb240ac81515d9205e28c881588861412407c189101f222c407c31b0691139e4ea8ae488b7138422dc4df08b7137422dc79908b72b8422dc41f11e5100e57584038806212a22bc45b08af115c578447b902e11ee40a847b901e11ee2b7847b948611ee572847b8bd611ee282847b823e11ee576847b888e11ee569847b89ce11ee282847b95da11ee223847b95a611ee2f5847b823e11ee575847b831211ee13a847b905e11ee4cb847b8d7e11ee4ea847b883e11ee0bb847b89c211ee3ef847b80f211ee23d88e5948223964b988e589a6239657088e58bc223960e388e58bda239634088e5833e23964c982be89cf2bac273c18909cf2504273c6bf09cf2754273c41f09cf1384273c07909cf1e6423dc4e708f711ec472407980c601e64e58079947a01e603c8126928306244a0c9971281290e2878aec94831e6451fc275147f1f9c4174a3d80c628f64e58a3d824e28f60898728946703c4519c40b0b6528be16782f585ea1b2a516c275145b23a4516c66b145b071c5684a0394062b5a2e3c4350b8f171c516c53f145716f4515c5c7110128a60bc8a2981560bfa501c6b70135265e576816281e704c4079c0f313a51c5e09384eb80be13ae031879886eb13ac1ba4045808a3472358c0451a35025e04b899688ab311422acc4708ab042422ac6b115ad065622a8aec831306240cacad3032b1c5c0cac19515b526ee5018ae48c9319244dd44fd8a1213f20f0c1e115a525d64518974944f124c56a493980be24e24f6c9ed15dd28265048ad293ff27fc56946d181be1b424dec9bd15a123ce32988f29163)))) (q (q (q (ReplayFast.packedGroup 6 0x168e34985a387aa168e34785a38b461ad61c386b581d21ad662286b5988e1ad635986b58d6a234259dc0c716751ef627087bd840e0e6a200c4010f790f5e02283d78df20f5e55e83d795660f5e3a583d787da0f5e3e883d799fa0f5e68c83d79a620f5e36083d7957e0f5e6cc83d798be0f5e2cc83d7870e0f5e2d183d79a2a0f5e69683d78d7a0f5e56383d79b2a0f5e3ae83d78ee60f5e3bf83d795720f5e34783d787aa0f5e6c883d78eae0f5e3b683d786e20f5e55d83d787c60f5e56283d78eee0f5e3b583d78e9e0f5e1eb8b3f8212367a59ec063024d2cce1c38b329677102c48d4b3987da1f4259bcd2d166f2bd46c746e18b4a1b8637082fc8e4f3114393cc470e4f042c3934b35830a2b6a52bcadb14af21bc42c49b985b226e65a182da91db296c17e4727988a1c9e623872792321c9e4e1872690270a5c4dc43e98296295a09fcadb027f2b9409fc187027f2bb409fc447027f204c09fcaef027f2dfc09fcaeb027f143c09fc505027f238c09fc56f027f04fc1f4c80507d104fe572813f95da04fe223813f897a04fe0c3813f949204fe570813f95d604fe20f813f888a04fe571813f8a1e04fe282813f8ade04fe471813f81c604fe4dd813f91da04fe56b813f896204fe15d813f8d1a04fe56c813f827e2cd6087812c91db107c476c4b11235204e0718813897a204e56d881395da204e476881395b2204e5728813888e204e0c3881395d6204e20f88138b2a204e2878813966e204e56b88138fd6204e43088139672204e4098b3590220fa639c83e9966a0fa259cc7eb16732bac59cca750a092cde5758b37883e2cde2c68b378ad6246a476cae511db061c476c44711db1014476c5bf11db2bac476cae511db2924476cae111db111c476c18711db1114476cae311db143c476c5ef11db15ac09fc8ed027f04fc59bca19166f023c0b54b358dea2cd613a885685eb0bd43e749178ad2245a598cb310e112cce2d18b318c661a4a596c94f01d11e5e3cb8ab69653137c5734b27870e168a592caeb164b137c4ea44778e120dd2239c33b08e711dc2394b2386be0faa511ca2315b12a1e5778a878b7e2a1a590c67b09312c7e6928b1f842e348a58ec21505fd2c3e3478b0f8eee2c3e1ea8b0f958a2c3e3498b0f9c922c3e3848b0e82e305c401a447188e21862482c90515892c6e0e0883a8e7f3da439f49b58f8626d620089b4963309d42124b178eee2c5e5628b179c922c3258acac7162b0f6458ac8fd0d1d2c4e2238ab096232b745824b0f9cc62c32524c1871491004656880118b2200461e8801180222c3e00b8af0961b0dbc586ce5f161b2704584ce791611007600e8ad0960b2b84582c955160b3cdc582c57b160b1f24582ce49160b0f8c582c95916092c261d385a4960f2dfc42b4b0590ea0bf2581c00705fd2c063ca8ac2858f026c163c2c7135926c64d8870c95ff144c3ff4afd8eda2bee1b88aba93b30eec4ec4af99a4a2be63d98d228d632b84358ce530d6313b4358495995c225667298959935e2562358ce5d0d6127a623589e8938b1ddc4e24af78a8e1842284c3bb0a112bd635e8ac695d30dc4574c77715d32aec4e2488d95b22236430888c8fe71cc43f94ae78b0218c256fc53b15bf15f417f4add8eee2b12565c1cb0d31010671d8041808233ca09dc7df02752a062188a8193d62a060da869893d710c44f5c2ff13d713fc12649c5958a0f8a0a0c14118ed25362d4894d8d7a2536563894d9b1e25363a7894d87f225361b8894d957625361f1894d958a25363bb86ad8ed61ab61f886ad9b8e1ab634986ad91fa18ce34783d486eb0dbc1bace5f06eb27041bace7306eb278c1bace6f06eb2adc1bac79506eb1f0c1bacac306eb3be41bac40106eb3bdc1bac3750c6715ec4e2454f84b218ca25ecaed097b2b9425ec447097b061c25e435586aa1ab2005ca810017153c005c94d00170d5400549c186aa27aa3e8c94d13810fd62a783f5929a0fd61aa83f595020fd2036c54f00db2534036c35500d90da62a78369929a0da225dc54f0977253425d4389929a0e2219cc94d06710fde4a683f6870f25341c3478986aa1e221f3c35507cd1ed654087b486df0d541b743d78a9e0f5e4a683d687e725341f943df929a0f7e2a783de8627153c189c94d06251d8e1aa876287ab153c1ea402980521f462a787d08df7153c37dc0290df52b1e2a78d7c958b0d547184ac395023a8a022c0451a69025e04b8d029583011469b4abf8a9e35fa55ec54f1b012aee1aa8e3295730d5471a4ab795023a9255aca811d4d2ace04b8d0094eb15bc53ac56d1039232671e88c9919238ea526c56f149b15b425b46e1935e24da0a0cc790283050437045178afa145e26785b686b715a41adc4d906b70d6c28bc517149b073425a4019803229324f7c99b13df10c456c48af8ad217aa053c0a5014f029c3824729915e2b6a225c0d70e510f8e54083e39c9a0f8e72483e39cc60f8e73b83e38f460f8e1d383e388960f8e1f189ef9d4a27be4728a74877f16041df44f989f22bb24f2c3bb0d05236662288d9965a311a332c66519e91ac672186b19cb2169654085a48d1b12fc56a43ef90f20fba2d2ce7513c9046e08d8ad680530114014c5a500531a34014cad9005300a4358c7ad1a751a36022868d91fa1692022c097008b0114346cd010d1b) (ReplayFast.packedGroup 6 0x10162b0840590b2101658c84059216101636284058bfa101656b8405897a246a0b1c163080b143c576413d95da04f621a813d95ca04f620f813d888e04f60c3813d8ac204f62df813d880a04f656c813d81a604f648d813d95ae04f6562813d827a06620b1caed02c729240b1cae102c72b940b1caeb02c7111c0b1c50502c715bc0b1c4b102c7061c0b1c41f02c7058c325c62d0c97242c325c64b0259058e576816286eb21d41ba438b82fa0e2a0d6c1ad08652d762498b5d8fd62d6e23d882096b315bc5acca5310311b761ea86dd95ba1b766c886dc960f2c1c2124b578ade2d5e5298ac484a708641294a5d95da29762b4850492ab197c52e493794a6206a19bc719066f1f2419bc955066f392419bce5d066f39e419bc3a7066f0fb419bc9370b490286050833696ab34b45aacb271a2927be2c389ee96a715bc5a9ca5307612d462198b51966a2b425a7c65f169f0c4442b4b4d95da2d362878504926f231449b4b4b81c62d2e06f8818817b017405e4b49843e2d2610a88aa8b93108c2e4490b8ac2242e071890b81be242a540c1cd15012d1e57f8ae4815702ac16e4b45933610ba5a1c91b15ad2cce2df887e9633143c58cc56116331cbc58ccb190e7104de09b812c8a7b1d3c29ec7070a7b368429ec3d50a7b1b5c29e46f59dea1bd657286f595de1bd620e86f588da27ca353c5610d4f05ac353c1690d4f023c50c464b8ac2192e320864b826e192e0b5864b82d2192e37a864a86e701141b9cd9706e71d641b9c77306e7291c1b9cd3106e71b041b9cd9306e71d541b9c76d06e70dcc353c0290d4f1d84353c7890d4f2bec353ce4d0d4f1f4c353c3870d4f344c353cd2d0d4f2bd4353cd8f0d4f1d3c353c76b0d4f2b74353ce490d4f0f8c353ce630d4f2c34353c7fb0d4f1c24353c6a71665201e4038b438ef22102589c7db16252d063f78ad6967f02ec307450b8492142e2858698966b06d459ac1cd05fd2c4e43183ca8e4b1c945684b0f9dca2c3e2348ee696131904584c48f161302ec584c0a115e12c0e14682be83bb077456b4ae78e86114a392c7430e4b193455e44d78e4a2b62266c26f099b02d4266c563099b133426bc4d704152b163f5881a92272b8c489c66f12252b0e1968ac3865e0042419caef106720cc1e2456195861586572856195da15862238560833f067c562c251158b02b44554ac395d62b0e56a8ac38ada2bb255ec9dd07352a264298a8982ee16ca27fcaef09ff152c27fc2ff09ff14ec27fc61709ff13fc2c2490192021f024f9cae113e725544f9c3a713e7394c4f9ce4913e70f8c4f9ce5d13e7231c4f9ce790d6125360e584328f77054456146ef93ba1bbe4f987ba827b1bbc09e469f85fa1a7e34f8a888d6b1dfc35a42f385e6094220ec94d08392a0e541841c8e1b1c3420e47c18f8210722aec55d157b2af42ad4ac389fe10ca560c8a90ff92afe2b28abf9682157255ec50b0a952ae658187b2956f34c41ee4ab599fa025a206c879081929de5008a779416127a519c6050ac528862818a218b8a17ba142c28514411f8e53b87e38fc62cd24faca3315d5270e62289c3988e270e4e187709383043c4e0c11313e905160a2867293630eec572436f86de27024a6c9b115dd199668586659a5a19962d4866593c619963328b26917f108c45fc4dd10a51eee27088528df3250c45f440d8826103637c840d9df210360ab83a396020e8e1d1840c8997152c265c4cb05fd1ed629487b595e21ed6295894c8997132c2ae469988621a62200cb01080310043df458f8f6a163a37cc7b50f7510362068ac287bb2b041ee4045808a1be2559cac10df1025e04b8d18948f025c68b43939566345a1c3c38707250d861b08ac4882b105455a441388262ada1b9c37315710f761ee8abc8df31be455e43db87b62afa360c6c1157d04f6569813d827a05a2251c4a315d50d26523834894cb08b453249bb93762bb248cc91915b52b1e2498ad492db2b9c57547f38fe62b5228bc51715d51a8e4b686a283d3051c0f44a6194c22bb2229c45315a929ae5358aec937326e456b4abb96262bb2524ca4915c9285e50b8aee94e715bc53949478cbe251a4afc95f15d5178e0ca85e293c734944f1c2231a451e566c787959a261e524e8c9d113c71d243cc49c79dca271e0018ee6929b148c17f49198e262162456ce61115b255472a43d987b22b1a3bbc777115b0ddc35443ed8e320fb618783ed87da1f223d7cae30f5f39fc3d7c7fb0eed1e8e3d18ab48eff1dfc55c46bd9cb22c222ccc3770b3339d41f7c9e307df0fbc35e453d964e1a3a019c599006700cc29e43a78f5e0e9e1d388ad915a39da370c89b0dc11f4648c87d185fa1f4662287d18d6e311a3cacd2d15e91dde1b7877793821dde72f87779cea1dde737877793c61dde3ca86bd956e1af656189c689e313c456d445590ea115235ac8711299168e56c85a39b8e168e57c85a38ed62c3a1f6c7fb07c50dc602283718df20dc655e83719b2e0dc601483718eb20dc61fe83718ec60dc655983718e960dc61f683718fa20dc667e83719a320dc669883718d820dc655f83719b260dc63aa83718eda0dc61b885a39576168e72685a38fa6168e68985a39a5a168e35e85a3958e168e6c785a38e9e168e3b585a38eee168e56285a39c92168e1f185a39cc6168e58685a38e12)) (q (ReplayFast.packedGroup 6 0xe064628a0e86f712641bdcb2f06f50dae26a843085cb3494172cd2305cb1eb4172c7b105cb34ec482428f95b20a3e6e4828f91fa2cc2144c70905130fc458b41d195ca074627989a6837b219c48c419f8a3e067e27d856281af110c30a40b18f262b4a01bcb29006f2bb401bc817006f143c01bcae3006f17ac01bc687006f238c01bc933006f065401bc441006f111c01bc9d5006f2c9401bc6bf006f138401bc4dd006f134c01bcae1006f00dc058c8ab01630024058c7330163262c058c1a901632b64058c0b101af072c06bc1c701af25d406bcad101af19ac06bc8a701af193406bc79901af09d406bc88f01af1a0c06bc70101af12241cf40b195b202c626e80b195c202c612c80b189c202c620f80b1965202c637480b18162035e2ba80d7857e035e50c80d7851a035e14280d78136035e29f80d78236035e0e980d78db2035e3a280d78702035e24180d789d604aa058c0e30163035c058c0e5016311bc0584037965200de4ea803789ba00de57080378d7e00de220803795c600de2878037836600de147803785f200de23780378afe00de577803796fe00de01b819f95b2067e1cb819f8512067e50c819f81ca0afa01bcb29006f1afc01bc58b006f2b5c01bc57f006f0d5c01bc155006f275401bc4d3006f137401bc447006f110401bc195006f2b8c01bc41f006f0e2c01bc0b1006f039401bc2bf006f0a2401bc3cf006f00dc0cfc5d5033f056c1b540b189ba02c657080b195a202c650c80b18cd602c645380b18c9a02c633c80b18dfa02c631280b1831202c639e80b1822e02c62a9819e806f2ca401bc357006f1afc01bc58b006f2b5c01bc38b006f275401bc4dd006f2b8401bc259006f111c01bc195006f125401bc2bf006f06f401bc1dd006f236c01bc0b1006f02b401bc09b006f1ba401bc1d1006f25fc01bc6a3006f00dc172c9f505cb06240b041d188f607460e882e585ca1a6a1c5c0e3071712541c5c2bf071706f41c5c52507170a2438e435b95c20d6e20c835b86b60e2e17f838b899e0e2e28b838b87820e2e1c58abe8a2f2b2428bc51715dd177e0e585df838e177e2ef8ad085e70bcc2f5479387ca1e4a5b1c08d18ed2d862208b61886e2d865778b618cf62d8654382f89067143c4b946cd89a61b363dd88aa8d372c1c34dc83310ad0e6e377839a8a032b24280caef0a031b34280439f903e0f92088c111073d177e34d85de823304d408cc1190b592d7e26f89d4968b1dac5a2c6ad168b37245a2cb2d164d276626f89d8965315b4576476f8ede2b6258cc193069919f6235867c824704b4091c123026d284e50985629577064455dc18115e1249e20f892788b2249e242891a891b137c24647078e961c1e59c8707956a1c1e55b87079b2e1c1e698870799fa1c1e0748707964e1c1e68a87079a5a1c1e1ed87079b261c1e3ae87078ee61c1e3bf870780521c1e1fe87078ec61c1e57a87079b1e1c1e3ab87078eda1c1e57d87079c9a1c1e3e987078fea1c1e1f9870787aa1c1e38389278ed6249e56e89279c92249e58689278e12249e34989278976249e6cf89279652342a1c8c513072119f62338086826f04dc32046678cbe2d120f4c1a703d307a417f460995ca1826456860995e218261e386098c12157a328c7e50ca31944333c9270ccf199c33e40d181a20be2514c65b13c1274602289d19b2e274664889d195a627464a789d18e96274659c89d1956a274669889d18d8227466c989d18eba27463b989d18efe274601489d18eea27463b189d19ca6274643889d199fa274668989d19a5a274657a89d19b1e27463ab89d18eda274657d89d18fea27461d389d195c2274636989d18d92274627689d193e627461fa89d195ba27461b889d18ed627466cf89d18a7a274646c80e8920b2bd4482c90513e522b61da88ad8a5e157a3face4d11590efe1df8ad68e672bb4399c5030e6717142f246f98fce1be63fa86f98df21cce5688733919e1cce56a873383961cce07287338a3a2bb237cc9d10df31ccc37c48cf8e62233e3a286f88feb1f9c49840958122025656880958e260252088c6df022304442af46c3827a2b6a35ac7630d691a4657586918b021a4641b86918c8a0b62325ca2905b917f63fa869082bb057448d4405919e0b7a0c3c3b5087d058e20f8aea827f018c09fc6c3024d04f6575813d8bfa04f6576813d95ca04f6223813d883e04f60c3813d891e04f62a6813d8ac204f6576813d95ca04f6223813d95d604f620f813d830e04f6247813d880a04f62fe813d8c9604f609e813f84ea04fe09f81638e722d6209ec5fd027b2bb409ecae5027b2bac09ec41f027b061c09ec9bb027b111c09ec673027b158409ec48f027b190409ec163027b192c09ec59f027b15ac09eca53027b15bc09ecb07027b215c09ecaef027b197c09ec6c5027b2aec09ec67b027b04f458ccad716332b6458cc0f7163312f458cc7d71035192e2a685048bfb17f4325c50f15d917f620285fd82c617f657685fd95ca17f657585fd830e17f622385fd883e17f632085fd8ce617f628285fd95da17f62b085fd8c6217f62f985fd95de17f658385fd827e17f613a85fd8e722d62202c4050bfb143c576440595da10160b1840595ca10160c38405888e10165758405883e101625884058ce610162828405937610162b7840595da) (ReplayFast.packedGroup 6 0x14fa3ebcd150faf1b5c59343c58fae0f163f583c4957f06141a644bb81162d8219cc1530673054419cc8ab0673051c19cc50f067309cc2b94289808a0a263a5828996720a260748289870e0a2604b82899a620a2636082899b320a2619c82899a2a0a26696828995ea0a266ca82898eba0a263b982898efe0a2637d82898eea0a263b182898d1e0a261ea82899b220a263ab82898eda0a2657d82899c9a0a263e982898fea0a261ba828985120c7619c831d8d1e0c761ea831d8d260c7625d831d8dae36820c1c31d0307060c1a648b785b222de45b82dc94971374575434d84e60d324a0cae312831a044a0c5e3149524de045867a8fef15bc49b470f95d61c3e2c0870f8c8a1f5a35cc2731631198e0ca894083732b4c0dcc5f7037318740dcc6ff03731c3c331407984b201e6225807980f206e635c81b983721fde581809a89eb2ca427ac56f09eb135c27ac5cf09eb038c27a44d79652114a259c7f709ad102e093840b8a0a102e2f5840b8966102e08f88dc880b102c202c57f0b710b062028ad683eb1e640fac7a103eb0b040fa43b795ca0ede20d83b695732b5455cc4bd103101fe03f82f8933b15a417f460f95de183e308860f8c1e26762df899c955f26ec3f849a5934a2282540c0e3150304b4482c4bd120b241415a4a6586322996188813c89eb172456840df81c6037e06f871a86632494198c33109eb13d4572413d95da04f609e8a658ade2996287862a827b2bb409ec50f027b2bb409ecad9027b2b5c09ec13d14cb12fc532ca530c55298e5ad871a85a712f4563413d95da04f6397813c85872b5c161cad905871fac161c2d30585079e67981e783ce33d2150c2a114c70a9c1d546e99c921ba2520c06314830184401434584da0d120e9c69703a506f60de8ada93f72b1456a47338fbe14522a4c54915b5124e2498ad4828308c40a0471d95b61c76430885c86672bbc199cad706672b64199c87706650cd656d833595ae0cd6577833590de0cd2037c06300dd1a463c98732863f0c7c3484235811e29020e9c23503a51486290871c926327ec56948cf919e24c2285ca810a15277e5948ae6917f22fc57549b595be2bba209c41315c90c8e1918aee8ccf219c33340d781ae2bb201ac03515a119b63368aea8f77052c3dd45498fbe15224bec23514c925de21089768ca31c5432848d98cbe25f21bdc37b15c904fe0c4813e918b2c1c56d48798ade24ca066c0cd16751ede5318aec897f12fc56a47398e721582397c72f0ac118ae3158ae4827b04f456d414184720502198c331079113de27b8ada85871d14161c92305870b0c25047b18dae2ad23cac1930e591ac61118aae83e720640f9c1f310351a76571869d9cfe1a7643a87328283050434ec8c515a515761fd86b489b310c434044bd8d3a12f2267c4cf09b3136421844bd897a2b4a265c75509971d5c265cda10997363c265c6d709972d5457a441992f62b821bac38706eb1e5429e41599b4205666cf815991b205621afcae306bf39fc1ba42538106094a0afcdc702bf1dac0afcadd02bf39240afc6e902bf39e40afc3a702bf2b640afcaef02bf11b40afc70d02bf10740afc7bf02bf2c340afc70902bf1a4c0afc3d502bf1a3c0afcd2502bf348c0afc9e302bf2c7c0afc7b102bf1edc0afc6b102bf0f040afc4cb02bf15740afc15f06bd104e20c89de874721e41d1c41307470e8c4da4aaf842e2ae2174c2e90a7d29060498a41812229060588ae292332bb448cc50f123329042e0468d95aa1a36346891992322b12319cad70c673684319c1090c671a4c319c3390c6501fe042807e94f710d453dc5bf14f71b1453dc19914f71b8c42b4a4381c6290e3528a438072290e5688a43815e27c2502c083049d271e2ca85ca934f15bc4d3cb2907611dc60428770915f2b4c457c6711485141e57685078a0e22ba4bfcb6318f11a8e3518ae485eb2b8c17aca0105e925d621a89758b7e25d60cc897595b225d63718b5c92db15bc4b6cad512db2b644b6cb5712db1a3448cc6e312332954491490596522b523ecc44306f50d7e6e3835f8ed60d7e56e835f9c920d7e586835f8e120d7e349835f87aa0d7e347835f9a460d7e1d3835f8ab60d7e3ec835f800e0d7e26a835e91b704d446dc11f0c81231663c88c5920e31da425c6bd0f910d7e1c085a2806b0d7c01ac0e700691e4e2d5879396721e4e67e87939a261e4e69687938b521e4e47e8793964e1e4e5968ad88e8f1db43a3c3f90e8f371c3a3c74f0e8f23f459b46bd9c961af672186bd9cc21af2399c3930e6716ac399cb390e6733f4399cd130e6734cc399c3dd0e67365c399c7590e670f6c399cd930e671d54399c3fb0e671dfc399caf50e67363c399c74f0e670fe4399cb4515d11c76571871d8a261c760d2871d8a4629ea03ec07d12351c2e575870b89be25b2374ce5f0dd33974374c8e51c851a8e5af8aea8d370624320462588da18964e38aee8bfb2a4c29f44ef95d613be205884a83af06540ebc43509dd074e56c81d383ae074e0e985fd87ca17f227dc4fb11d1082602f82098376082230acaeb0c2b2ca459245178632145e0c9874689e7137c43d447b95ae11ee279847a89f719ac502432388b20c8a279c4df15d512565578495954614fa23dc70b15d50e7e1468678871706241c5c19310ad0e0657083819ca6))) (q (q (ReplayFast.packedGroup 6 0x1c62b5807195aa01c62ca80719242164a037c15300df107c037c90500df064c037ca8100df0bbc037c6b900df0b34037c0e300df049c037c01300df018c037c0f100df09cc037c17f00df0afc037c5d100df0ebc037c50f00df0f1c037c0b900df1814037c17b00df0ed4037cae100df0f34037caf100df166c037c33d00df0db4037c07100df0cec037c33300df0864037c06f03ff1f7c0ffc9d503ff05c40ffc56f03ff15a40ffcad503ff1e540ffc73b03ff0c1c0ffc81d03ff26fc0ffc9d703ff0024466406f8dd601be340806f83fe01ba177c41f0c610afe28785628403054c100c189040318f439641f796520afa0d6caed035b16fc2f540ed95b203b657680ed95de03b62df80ed956203b621780ed81da06b62a581ad842606120c5cad903172bbc0c5c5bf0975061649b8aee82e72b240b9caef02e72bb40b9c5bf01ad05c659489d482d72ca42dc415d80ea32420a9c07515a5051655981458df605166cb81458eb205163b081458ee605163b181458efe0516360814590e205166c981458eaa051657e8b02827b138409ec4830e2d01d6576807580ea04f62238ae4827321bc4e040f3948e03ce55980f38df603ce6cb80f38eea03ce3b180f3870e03ce68980f39a6603ce56f80f39b2603ce3ae80f38ee603ce3bf80f390e203ce3aa80f38eda03ce35a80f395f603ce59380f387c603ce15080f395ba03ce57c80f386ea1daa06fcadb01bf1f7c1e540dd82e605c2066c0610255029e56c80a782a6029e0538432811f018c0fa407582ba01d609e807595b201d6576807595d601d63618075811e01d628780758ce601d65a680758ad601d62b0807594a601d62b7807584e601d63978075897e01d60c28075957e01d6485807596b201d653a807588a601d618b8075862a01d65378075819a01d62598075828a01d606e807581be01d607980758c8a01d617c80758b4e01d616d8075827201d62e880758bb601d600a8075817e01d603a8af0828b05142b0415d95da0576575815d8d860576047815d8a1e0576339815d969a0576397815d95ca05760c5815d877a05760ae816b95c205ae177816b888a05ae571816b8d4e05ae07184d682d30c341a6414582d605160a284b882bb062c1a6414581c605163528168811f143c047c08f028b09cc39c408f811e051620f8ae4811f143c04740df81ba037e06f81458a0a0516227815c81bf15bc06fc56b01bf2d2c48d408f811e18aa06ec43d0289023e2b5808f830a023e04780dd827a03762b080dd937603763f880dd96b2034e07180d3897a04b2047c185011f28fc047c08f01a7107c572408f81a6023e397808f81ba023e55f808f94ca023e577808f830a023e04780df868a037e56480df84da037e18d80df89be037e31380df94fe037e56880df81be06b657181ad835a07de2238ae4835b137c0d6c50f035b2bbc0d6c505035b29ac0d6c673035b15bc0d6c569035b06b40fbc43503ef054c0fbc6290d75037e22880df8a36037e175866081bb061406ec72f01bb29a406ec0dd01bf292457040dd8c5a2af2069c56101a70aa4069c2ab01a7248c069c56101a72afc069c30d01a7023c069c31b01a7034c06ec26d01bb0d3c06ec42701bb096406eca7f01bb18d406ec4d101bb080406ec6f70865034e15580d3854a034e56b80d38b06034e2a78426811f0614047c08f01a7281c069c44515c5023e0c2808f84e6023e417808f957e023e18d808f94ca023e577808f9592023e2b0808f94e2023e39d808f888a023e571808f8662023e069808f95ca023e524808f888e023e20f808f95c2023e04780dd827e037655e80dd969a037639684d681a72b8c069cac901a71584069c73b01a71f8c069c0e301a70374069c6d101a7037c069c9a701a72b44069c66f01a71f3c069c50f01a72d34069c1f701a7178c069c43d01a712a4069c91301a7034c1e9c40714e5023e0c2808f957e023e222808f95c6023e310808f82d2023e287808f811e0f4e33983d395a20f4e17783d395b20f4e0c283d3888a0f4e0c283d384e60f4e41783d38fc60f4e2b083d38e760f4e33783d38f9e0f4e3d383d38a1e0f4e3d583d386620f4e55f83d394ca0f4e57783d395920f4a254ca3b09531804254c8b309510f4e4a183d394760f4e30083d387a622ce4598b318bc61ff2597c21b0d0112c622084b08c5f16fc317440188021f02596c431011524de49b84288e3f1c7c56a492d839624b639d892d8e8624b649685c0962f12f458bc7eb10350bf61ab82fd8b160bf65a082fc88a712f42294b0794b2248a0f7ccf503df07bc67948c990ea232646482fc96072b8c581ce7f160721d4581c3e316072b74581c76b16071d3c581cd8f16072bd4581c8fd1a592ba653a8ae996da1fda399c73315b52b9e56d8ae786220d2a56fc6c115bf0f6c56fcd3b15bf1eb46964ac781c62b1e07289fa826304ac098cb2f0261259e4b38ad4925f240c37b48d588fe10a22efcaed0bbf16fc2f541c995da072628781c98a0a072622081c98bd607262e281c9902e072657181c98d0e07261cb81c9958e07260e581c98392177e0e385df85fe177e34185df95a2177e46a85df8916177e33585df95c2177e2ef892f8c9a24be2f0892f925e2b7e07189f4958f0bcc33c492f889624ba562cac9158b00dc575487795b221de3f5887790ee) (ReplayFast.packedGroup 6 0x6572800180de0006270800194a600062e7800195a2000600080438312010e389804382c6010e021809d8e761112021cae500870ec4021c1530087143c021c56f0087294c021c5cf00872b44021cae500870004021c16300871c4c021c189008718dc021c043013b015404ec103013b26ec2e5404382a6010e2b7804394a6010e2e7804395a2010e13980438a1e010e037804389c2010e00080438312010e389804395ca010e0b18043888a010e4c080438122010e57180438112010e3408043808602763e5809d8e8a027631b809d813a02ce05980bb81760c5e56b83178e2a0c5e3888317887a0c5e5848317832a0c5e1da8317822e0c5e4ab8317818a0c5e0318317840e0c5e030831793060c5e2af8317919e0c5e570831793660c5e4fe86ca8177054c05dcae5017715bc05dc0010177058c05dc7130177062405dca530177173c05dcad10177143c05dc06f0177138405dc27301770ebc05dc63701770c5c05dc1010177287405dc69b01771c8c05dc0bb088f1114223c73b087911165ac844589d621aa21ec1cb087b260421ec08913090006575800182a60006000843d95ae10f62b7843d94a610f62e7843d95a210f6037843d8a1e10f6139843d8ad610f62cf843d862210f65ac843d96a610f63fb843d930210f6340843d82c210f6339843d83520d3e259834f95ca0d3e20f834f95ae0d3e287834f80de0d3e455834f81520d3e327834f85b60d3e1a0834f93761912188cae50623107c188c50f0623038c188c4bd0623064c188c9bb123500060a980018ade000652980018b9e0006568800180de00060b2800195ca0006287800189c20006139800180020c46577831195d60c4626f831189ba0c462648311883e0c465708311815e0c46071831183260c4609e831190da0c460e583118e760c463a283118f360c462198311893e0c4656c831195220d3a057c56f015f27ec057400195d6000603a800182a60006037800189ba0006570800195ca00060c18001883e000626f80018ade000652980018b9e0006568800182ca0006287800189c200061398001963200060c98001862200061d680018fba000656c8001869e00060718001897a0006436800195c6000625f8001949a000621a8001824e00063cd800193a600063288001839600063e5800180ba000602a80018ebe00063b280018e0200060008984869f054c1a7cad9069f143c1a7c273069f15bc1a7cb29069f29341a7c5cf069f12fc1a7cad5069f0d3c568442795ae109e3f888b685b3220c16cca2b05b31b1416ccad705b31fc416cc64b05b10cce4588333913e0cca1d8c19306990c6e18d83b1869a0ec60c98ae486672b54199c8b1066728f448142fd95aa0bf6072851c80df01bc57242ef80de2b92068cad901a315a4068c57d01a316fc068c43101a31a04068ca2301a31cec53a40af95b201c62b78071965201c62b4807189ae01c61d8894c80df0ccc037c07100df2bac037c17100df01bc057c853015f15bc057c0af01a31f9c068c6b901a30c6c068c3ad134902be03a80af82a602be03880af95d602be03780af82e202be56a80af866602be42980af93be02be56880af8fee02be25980af96b202be0e580af96a602be2b580af8ad202be17780af84e602be28680af857e02be25280af8a1e02be2e080af8dd602be57180af82f602be3e580af82c202be21880af8c3a02be17f80af8dfa02be56c80af815e03464c680d1931e03463f580d18db6034617e80d18ce6034656b80d1963203460c980d191b6034616680d18c860342203c055024d0f4e31e8aea875f064c1a6434f8e8a0d16446868086672b94199c41f15d50cc60cc833191de077218ac0d715c507fe56c81ff839607fe39e81ff8aea07fe33c81ff84a207fe07281ff851a07fe56881ff909a07fe3a487b2837f01d40dfc153037f038c0dfc44b037f2a6437f419d95ca067620f819d8d7206762c5819d859a0676096819d8b2e112a078c63701e3125c078c1130c8501c60a9807195ca01c63898071831201c6139807195d601c64ea807182e201c635c807185de01c620f80718ade01c62b4807195aa01c62e7807184b201c656880718c6e01c6166807181e201c6038819d8402067624b819d837e0676104819d87620676257819d948a06760ce81ff8aa210ca038c15300e32b94038c9d500e32bac038c17100e31ae4038c2ef00e30964038c18900e31c4c038c41f00e315bc038c5cf00e32b44038c63700e30b34038cad700e301c40ffcaef03ff03c40ffcad503ff15a40ffc88b03ff22540ffc89103ff09cc0ffc50f03ff07fc18ac431062b1a0418ac3b3062b1cec18ac0e3062b1bcc18ac6f1062b207418ac4f5062b04fc18acae1062b0c1c18acabd062b26fc18acaff05e907fe57281ff8d7207fe0c481ff883e07fe31b81ff859a07fe56b81ff822607fe0bd81ff857e07fe0ff83159376190a0ffc18903ff04fc0ffc5c903ff233c0ffcae103ff28540ffc5e903ff27740ffc58903ff0b2451d40f182a603c656b80f195aa03c656c80f192da03c63b3861e80e3054c038cad500e30624038c27300e3186c038c90d00e31d9c4b6406f82a601be20f806f920a01be0c9806f950201be177806f8d7201be18d806f81c601be078806f84b201be037807194a201c6564807193aa01c60b8807195de)) (q (ReplayFast.packedGroup 6 0x134c57540bb82a602ee00080bb912202ee3ef80bb8a1e02ee13980bb8176038613c80e18d02038656880e18b9e038635280e194a603860b08504817702ec070c0e101ef2bac07bc15301ef000407bc89101ef1f7c07bc06f01ef03dc0bfc8ab02ff029448c40f78a1e03de0d485ea81c3054c070c0bb01c302bc070caef01c30004070c89101c31f7c070c31b01c3143c070c06f01c309cc070c4bd01c31a94070cad101c32bac070c4c901c310c4070cad901c303dc070c16301c303840bfc1cb02ff2cd40bfc1c702ff12fc0bfc1a902ff2b5c0bfcae502ff17bc0bfc41f02ff064c50f40e182a6038656c80e18002038603780e189ba038657080e18d4a038656880e1815e038644980e18fca03863ed80e1912203863ef80e18636038628780e189c2038613980e184920386070817f812605fe571817f82fe060e32d818395ca060e20f81838326060e436818393c2060e499826082ff01d40bfc85502ff075c38041638446058e10b88aa81ef054c07bcad901ef1a9407bcad101ef1aac07bc69701ef149407bc3e501ef08d407bca9301ef092407bc85501ef088c59a40bb80de02ee05d80f789922baa05dca530177000405dc8910177143c05dc06f017709cc05dc43101772b6405dc0bb01ef1fdc07bc0b301ef27ec07bc9d301ef2bac07bc1a901ef167c1a740bb80ea02ee0a980bb800202ee07b80bb925a02ee57180bb94a602ee2e780bb95a202ee3ef80bb84e602ee28780bb887202ee04180bb886202ee56c80bb8ef202ee3e580bb841602ee44880bb80de02ee25e80bb8d5602ee57580bb94ce02ee2b580bb8b4e02ee05d816396322b9207bc15301ef10c407bcad901ef082c07bca5301ef173c07bcad101ef206407bcab901ef12fc07bcad701ef2bac07bc06f01ef09cc07bc56b01ef169c07bcb4901ef02ec07bcb1915c902ee13980bb81c602ee0bf80bb868202ee06980bb824e02ee08080bb81ee02ee02e80bb95e202ee25380bb876a2b92057c153015f0004057c7e7015f224c057c7e5015f1f6c057c891015f1f7c057c31b015f143c057c06f015f1384057c273015f02ec057c56f015f0594057ca53015f173c057cad1015f1a04057c0af02c72bac0b1ca4b02c715ac0b1c59f02c70ce40b1cb4902c710c40b1cad902c7058c0c1c183031f29d40c7c4bf031f2b5c0c7c319031f2b5c0c7c20b031f0d240c7c18f03ff0b7c0ffc64f03ff18e40ffc4ad03ff0bfc0ffc7f103ff10fc0ffc5bb08e1060e0a981838d56060e34b818395b2060e57081838d02060e3a281838f1a060e21c8183925a060e4028183885a060e11a818395c6060e514885a82c7294c0b1c56f02c71fdc0b1c3ad02c702cc0b1c64f02c706540b1c7b705fd02be57580af82a602be57280af800202be3f380af8a2e02be56b80af832602be21080af8a1e02be3ef80af84e602be05d80af8ade02be52980af8b9e02be56880af8d0202be03780af82ca02be19c80af969202be58c80af815e058e0c181638416058e0718163897a058e20386088177054c05dc001017701bc05dc50f01772bac05dc4dd01772b8405dc7df017709cc05dc505017717ac05dc5bb017722ac05dcae50177110c05dc19301772b8c05dc4e90177286405dcad701771a0405dc217166502760a9809d88620276400809d8d02027648781608003143c000cae50003000404ecaeb013b107c04ec5b3013b027405dc18901770d3405dc0bb02c717d42f540bb82a602ee0b180bb817607fe57581ff813a07fe0c481ff912a07fe38981ff800207fe57281ff883e07fe2d981ff8a1e07fe03781ff95de07fe1a681ff8bd607fe49981ff881607fe30981ff80c607fe1d287bc82c7054c0b1c0bb02c70c6c0b1caeb02c702740b1c18902c70d340b1c89502c71c4c0b1c00102c72b940b1c41f02c716cc0b1ca8902c7143c0b1c06f02c713840b1c27302c70ef40b1c4d302c71f740b1cae102c72b8c0b1ca1902c718dc0b1c2cd02c7044c0b1c5eb02c724cc0b1c68702c7102c0b1c61302c7190c0b1c4eb02c70dfc0b1c1cb02c710cc16140bb82a602ee04e80bb8e2602ee0c480bb800202ee18d80bb95d602ee57280bb883e02ee2d980bb951202ee28780bb80de02ee27080bb84e602ee56a80bb833a02ee56b80bb936e02ee26980bb88b602ee22480bb839602ee39e80bb8ece02ee21980bb926607fa04ec153013b000404ec31b013b2bac04ecae5013b107c04ec5b3013b143c04ec273013b228404ec09d01772b5405dcac501772c6405dcaef017717d42f540b380ea02ce37e80b38f96206204ec075013b02cc04ecad7013b000404ecaeb013b2b9404ec41f013b2a2404ec50f013b01bc04ec273013b141404ec5eb013b24cc04ec817013b065404ecae3013b282404ecad1013b027405dc0e30177134c05dc193017704f405dc1cb01771cec05dc745017710cc1a2409d80ea02760a9809d832a02764c9809d8dfa0276340809d813a23a2059c15301670c6c059c8a101670004059caeb01672b94059c41f01672a24059c50f016709cc059c7e101672bbc059cac901670ef4059c505016717ac059c817016712c4059cae101672b8c059ca1901670c44059c99301671a04059c919013b06a459a404385f2010e321804381f204ba000c00100872b54021cb2915d500060a980018ade) (q (ReplayFast.packedGroup 6 0x1c020dcc0750df906ce1cf8ad4833b26840a9418f80ea1bf20c1c06f069505fe2368ae482772bd409dc3d9027734ec09dc7ad0d1d03de04180f79692093a005c15300170574005cda10017253c005c74b00172ce4005cc5f00172b5c005c109001703a4005c3870017025c005cd13001734cc005cadf0017364c005c75500171db4005cafb0017394c005cd3b00172acc005c6fb00171d84005c7630017365c005c75900171dcc005c77f001721c4005cae1001703cc005c7fb0017231c005c3ab001713b4005c79300170b9400540478256011e01f8047808e10fa05dc5dd11a901c6575807180ea01c60a9807180e202ee56a80bb965202ee57680bb81ee02ee38980bb817604ee09d817f82fe060e28a818390b2060e32f81838666060e15a818391c6060e4c581839156060e0ca8183968e060e37e8183945a2b8a0bfc06f15d904ee0a9813b95da04ee3f3813b80de145205dc50f15d901c6576807182a601c603880bb80de1cca038c15300e304ec038caeb00e3143c038c0f700e312f4038c71300e301bc038c51500e32164038ca0d00e3197c038c0bb00e31fdc038cb5900e31e34038c6c700e32cac038c82500e318e4038c5a100e3167c03840bb82a602ee38980bb8a1e02ee07b80bb897a02ee05d817f82a605fe0e5817f849205fe0b0850482df054c0b7c1cb02df09240b7c1610a0902ee03a80bb82a602ee38980bb80de02ee50680bb8a2a02ee57580bb8a1e02ee07b80bb817605be0b7817f93fe05fe049817f945a05fe571817f90e62b920b7c50f02df065428240bb82a602ee38980bb80de02ee42c80bb8a1e02ee25e80bb8e3602ee40c80bb817605be577816f80ea05be2f1816f8e0605be424816f8e822b6209dc15302772bac09dc0f702771c4c09dc13b02df01bc0b7c85902df28340b7c15302df01d40b7c42102df143c0b7c4bd02df1c4c0b7c07102df13740b7c4c902df134c0b7cae102df25940b7c16f02ff16cc0bfc99b02ff2b640bfc80102ff10cc0bfc0e102ff024c0bfc1cb02ff178c0bfc1e1104105be0a9816f80ea05be25e816f8e2605be3fb816f96b205be3e581e080e3158c038c85300e318c4038c99b00e305ec038c07115b104ee210813b95d604ee25e813b96a604ee09d8852817703dc05dc50f017503de0a980f784ea03de13985148177054c05dc075017715bc05dc06f01771ccc05dc1bd01772b6405dcaeb0177178c05dc9ff0177024c05dc2490177093405dc0a50177086c05dc8ab017716bc05dc41f15c902be27d8152813b1104253406f95d601be037809d89c20276287809d800202763f3809d813a02be56a80af817602be07b80af912202be3ef80af84e602be59480af89a602be26e80af815e05be0e3816f836605be568816f8bca05be341816f891205be4b4816f93622b8a07bc19501ef238c57540bb813a02ee56a80bb8a1e02ee05d80f7832a03de4718aea817701d405dc0010177224405dc7df0177143c05dc06f017709cc05dc0f701772b6405dc0bb02df1bf40b7c09302df20040b7c4c915d502ee0a980bb813a02ee56a80bb82de02ee03780bb81ee02ee56c80bb872e02ee07180bb856a02ee05d817f857205fe002817f851605fe575817f915605fe510817f95ca05fe220817f832605fe17c89f482df02740b7cad502df2ca457540f7813a03de56a80f781ee05be5948aea81ef01d407bc15301ef027407bcad501ef000407bc7e701ef224407bc7df01ef143c07bc06f01ef09cc07bc0af01ef05bc07bc1c701ef2b4407bc62301ef1b6407bc0bb01ef1bf407bc09301ef28b407bcaa901ef2b8c07bc3bb15c902ee0a980bb813a02ee56a80bb84e602ee28780bb800202ee3ef80bb912202ee05780bb838e02ee56880bb884202ee18d80bb81c602ee15a80bb8d2a02ee15c80bb95d602ee13580bb84f602ee14680bb813602ee57280bb8b6602ee0c9819c815f01d4057c575015f0924057c0e31239027603a809d86360276000809d9122027605d809d8a1e02762f1809d90f20276449809d815e027604e80f784c203de12d80f781ee05fe210817f8fbe05fe139817f952e05fe1b1817f869a05fe3ee817f85d6250207bc07501ef054c07bcad901ef25e407bc3e501ef202c29f409d817602762b7809d95d6027604e80f784b203de2d980f7883e2b9204ec153013b09cc04ec06f013b143c04ec001013b1f7c04ec891013b0c6c04ec0bb013b178c04ecaeb013b134c04ec4c9013b038404ecad9013b21e404ec0af013b224c04ec7e5013b1aec04ec4c3013b08a404ec09d01ef0cc456b40e180ea03860a980e19002038621980e18126038658580e1921e1bf204ec001013b01bc04ecaeb013b132404ec4d3013b02ec04ec56f013b224404ec7df013b143c04ec273013b038404ec09d0a09038605780e18636038628780e18176038643c80e18002038644980e18986038635d80e1845203862b780e195b2038628280e182a6038603a80e18002038603780e195d6038626e80e195c2038628780e1817603862f180e18ade03863f280e18fb6038644880e189c2038657280e18326038622080e18886038620f80e18806038621b80e1869a038657180e18b66038617c80e19432038616680e18cba038631b80e1950203864f080e18d8e03860d881b8817701bc05dc0bb01c3) (ReplayFast.packedGroup 6 0x6ce0e4888082e305c40d9c0010367197c0d9c3b1013905c60008171831205c6442817188b605c20bbc07902ef2b440bbc00102ef197c0bbc3b102ef18540bbcb2902ef1f9c0bbc39b02ef19340bbc09d02ef2b840bbc18902ef0f04324409d82ee109203cc0e500f3000403cc65f00f32ca403cc1c700f307dc03cc67f00f32bbc03cc50f00f318ac03ccad700f3218403cc6c500f32b6401bc5ef006f0a2c5b04001883e00065948001800200de13a80378fbe00de3f3803780de00de2878037806e01e64b9807990b201e65708079831201e63ee807995c601e603c809d813a06ce53c81b383660a160e3828581ca0a1617e82858d020a162ba828583ee0a161148285901a0a1605682858a7e0a163668170836706240d9c41f036723cc0d9cb290367153c0d9c4070367038c0d9c22903670ae40d9c28d0367072429f409d80f20276000809d8fce0276287809d80de027601b809d90b202760c4809d883e02763ee809d95c6027625d809d84ea02764b9809d95c20276479809d965202760d9809d95a202762a7809d880e0276453809d81c6027619c809d8c1202763fe809d85720276244809d87920276042809c836701e40d9c00103671f7c0d9c7e70367143c0d9c06f036700dc0d9c859036709d40d9cb290367071c0d9c0e503670bf40d9c575036707dc0d9c229036720340d9c2f3036724cc29f4079965201e635f8079800201e63bc8079839601e603780798fce01e601b807990b201e60c48079883e01e63ee807995c601e613a80798a1e01e64b9807995c201e6594807984b201e603c81b38a9e06ce28e81b383660a1633c828581d60a1642082858d0e0a1203cc25900f3000403cc77900f3072c03cc06f00f31f9c03cc03700f3216403cc18900f301c403cc41f00f3039403cc2fd00f318dc03cc1f700f3202403cc2c51081000630a8001883e0006594800187160006000807990ba01e642b8079806e01e63098079863601e61988079866601e635f80798dde01e6577807984b201e62248079934601e62ec80798afe01e62c0807995c601e603c849d8896127656b849d8f32127637c849d824e1276096849d8ebe12763b2849d927612760e5849d93fa1276334849d8e861276404849d8e6e12760fb849d95a21276501849d8136127624e864795c2191e1cf86478ee2191e49286479062191e45481ce82ef2ca40bbc177006d118e2318af08c672bb4319c8dd0c67236c319c4370b3915d659485758aea18ce0fb8633851a298a316c2750c5b09cc212462b96521632314cb290c5318ac314c62915d918ae594862b90f62b92314c50f0c5317ac314c8b10c5316ec45546279692189e07b862793f2188e2a78ae28c432bbc310c5bf13d9187e0088288861f394c187cdc7061f2b64187c471061f1d2c187c551061f0e1c187c097061f344c187cd33061f0f74187c6fb061f2b7c187cd99061f1dd4187c763061f21c4187c7f5061f0e9c187ce4d061f1f7c187cd3b061f1f6c187c7e5061f2b84187c779061f1d14187c731061f33d4187c949061f1564187c375061f1dac187cadd061f1ba4187c381061f1af4187c30f0c3f168c30fce3b0c3f368430fca550c3f102c30fc8bb1c7913f61dd84fc886b10d457641599a1605663a7815982b214f230ec2750c3b062430ec88f105d17f656c85fd844617f230dcadb0c371f7c212417795b605de575817796f205de564817795da05de42b817795de05de57281778cbe05de0b881778d7e05de2c6817782ee186e4cd861b95ae186e362861b925e173e4cb8aec82bb178c0dc40f382ba03ca0a9c5cf02a5184e56281528c132a040a9428982ba0a2218ec15d063918160ae87d6839307240a944f589ea054a1bac15d06e9180652181528bef29ec0a945f592fe054a2f4c97502a5179634681528bc325b40a944cb82ba132a03ac075115d176e0a985db82ba1a722e8c15d0c65173648381528b9719440a94095812a054a01bc03702a517060ae870683a7074c0a940b180ea02c22d3c1530b4f057434845978ede054a2c9c1530b2705745a2458982a616260ae87928b0701d44e8453d82ba14f21b9c15d06e515860ae86648ab30574593438782ba0e1a2a8c15d16710f5e0ae83d686e305741b8454f9432054a292ca8d02a5146e34f81528a2b25f40a944fb93ce054a274c07510d105860b0815289c701d44ff44d19272054a1fac15d07e912ae2558152898b01d449844c380ea282225dca2d02a505360a68152897327240a944a991d2054a252c99102a5120e03a897888e3253c0a9408d811a054a228c07509c5113e477815280db0574036436982ba0da21c4c15d07110fde0ae83f687e705741f943df82ba0f7a189c15d0625078603a81e0868f0d1c0a9416782ce054a1f2c3e502a5111e32d8152829305240a9443d8b9e054a21cc5cd02a5108603a861c881717dc0a944078bc2054a1dec52502a50eb603a85588757263c0a943a580ea1c0a1cfc4c502a50e5e03a86fe86ff26340a9436396e2054a1a7c67102a50d263358152868b1aac0a943418de2054a19cc6f302a50cce38a815286631c440a9431b8e26054a18bc69702a50c46352815285d71b4c0a942df8d92054a161c6e502a50ad6373815284d71bb40a942298dc6054a111c6d902a507fe367815283af01d432341bd80ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabe1c382af8c0a0abe69982af95be0abe6c982af8eaa0abe1fd82af8efe0abe01482af87fa0abe3b182af8e8e0abe57d82af9c9a0abe3e982af88860abe73f82af95c60abe56a82af8e3a0abe13a82af90c20abe3f582af8a220abe20f82af9dea0abe19982af86620abe7b382af894a0abe58982af8fce0abe36b82af95a20abe4b982af8ab20abe57082af855e0b3e50882cf83ba0b3e12c82cf9eae0b3e59282cf8b6e0b3e68582cf89920b3e26982cf8b120b3e09d82cf9b1e0b3e3a782cf8b260b3e56e82cf8dea0b3e52c82cf85fa0b3e51382cf83960b3e49182cf859e0d76164835d8866213217ec58905fb34ec17ec31705fb0d1417ec3bd05fb226c17ec5db05fb3d5c17ec5b705fb107417ec4c905fb134c17ec4d90bf90abe43082af95aa0abe3f582af8f0a0abe3bc82af8eb60abe3c082af897e0abe38d82af855e0bf611482fd8f3a0bf616782fd8592217a087c189021f2b94087c071021f107c087c69b021f01bc087c001021f01f4087cad7021f2b54087c71d021f1fac087c511021f1294087cad1021f0bcc087c779021f043c31b42f394ea103a087c10f05e72b5c179c86105e70004179cad505e71fac179ca1105e7210c179c0f905e70bcc17ec2f905fb15ac20742f3800a0bce08c82f3877a2d5a03ec51100fb01c403ecae500fb107c03ec18900fb000403ec07d05e71294179cad105e726ec0e342ed95ca0bb620f82ed83120bb600082ed943a0bb631b82ed894a2b4203ec07d05db09d4176c07105db0624176c00105db1f9c176c1c905db2b94176c41f05db2b54176cae305db1444176c97305db2b84176c54f05db26ec0e3c41f038f18dc0e3c4b10fe101f6038807d853201f6288807d95ca01f620f807d831201f6037807d800201f656a807d879601f632f807d933601f6433807d95de01f6191807d85da01f60e5807d87d201f63a1807d95a201f631b807d805a01f650e807d8d3601f6247807d80fa071e0e382f3849e0bce05688aa85db2b94176c00105db01bc176c3cb05db266c176c65f05db219c176c32305db2bbc176c07105db107c176c18905db0bcc176c56b05db1104176c40905db2b94176c41f05db16e4176c4e105db197c176c18905db0004176cad505db13cc176c6af05f90a66288829980e20a665728299883e0a660c4829980de0a6600082998fbe0a663e6829981be0a6632f829985da0a66571829994020a66505829985320d762a4835d89ee0d764cd835d95de0d76191835d95ae0d76179835d8ad6163217ec4d305fb1e7c17ec79905fb2b8417ec2c105fb21b453142f395aa0bce48d82f38fe20bce07182f3878a1c6a14ccae50533107c14cc4b1053326ec14cc29905e72b5c179c91b05e71fc4179c0e305e7272c179c12905e71c6c179c4d103e90a6656c82998e520a6627882998bd60a6633982998a0e0a66577829994ea0a660c5829985320bce10d89b485db1f7c176c07105db2b94176c41f05db0624176c06f05db110c176c81505db15ac176cb5905db19cc176c9bb05db038c176c7291685073e29881cf8a5e073e56b81cf89a6073e45581cf916e073e05681cf887a073e08081cf81f6073e56881cf8e4227e2016c637005b19d4016c7f1005b00b40e742b9887e04aa0a1ca1d0287050c21f429789920a5e26980e0850712a4141428d86ba12d2056c0a9015b02b41df428b90b20a2e42481d6850b1eec142c2ed050b084c4da4283958212d20fbc7cf03ef276c0fbc84703ef2b640fbc5bf144507260c481c98c7a1f720e3c18d038f21ec0e3c56b124d06ce57781b388c22a1a0bbcad902ef09cc0bbc27502ef21840bbc17710ad01f6572807d883e01f6139807d84ea01f6212807d879601f61a1807d89ee01f634d807d933601f62ca807d891e01f656b807d80fa06ce2a981b38cf606ce2b5887a80fb2b5c03ec0cb00f905de56a817795b205de0cc8177845227ea0b8caf7022d05be430816f8cce05be56b816f8a8621ea09ec13d10a505ae139816b84ea05ae19f816b89ee062a08acaef022b14ec08ac59f0ae503ae41680eb8b0203ae49e841881cb2bbc072c00101cb2b54072cad701cb1604072c95501cb25ec072c3e901cb2b84072c93d01cb0394075c56901d70b0453a40e595de039656b80e58b0203961f480e589de03962da80e58b66039627080e589a6039645580e5882e039652780e5852e039617c80e58b7a039608c842880032b94000c00115d9027656e8a0e80f309d42af4037917200de461840a80032ca4000c001006f01e401bc037013b09d404ec7df013b221404ec50f013b267c0b7403780f200de0e58037800200de32f8037876200de20f8037965200de01b809d81ca0276075809d95a202763a1809d813a045633c8115822a05ae0c4816b8cfe05ae08b816b8c8205ae307816b95de05ae21b816b8a8205ae202844a806f01e401bc1cb006f000401bc65f006f107c01bc03702d72b5c0b5c17102d72b640b5c86702d7266c0b5c16b02ef0fa40bbc8ab02ef0a0c0fb4171850207da01bc079006f072c01bc001006f197c01bcb29006f218401bc86f006f1b1401bcad9006f07dc01bc50f006d01e603c817182ee05c60b881b384ea06ce3ef81b38a1e06ce4b981b395c206ce00081b3965206ce4d181b38b9e06ce57181b395ae06ce2a781b38c52) (ReplayFast.packedGroup 6 0x56610d8147915615ca076c00101db2b54076c56f01db10f4076cad101db15a4076c08b01db2b94076c06f01db0f2c076c65f01db0344076408b80d2022e572808b80de022e13a808b867e022e27b808b8e52022e278808b95b2022e577808b96c2022e0d6808b8116051e2b481478862051e2be80ec821f1ca433940698a1e01a6038806995ca01a620f8069831201a6000806995aa01a6034810f821e051e31b814781a6051e03e814793be2b42087cad7021f0624077406995ae01a60c4806980d203be57280ef883e03be2588aae80d30724034cae300d301c4034cae500d3107c034c18900d318dc034c00100d32b54034c12900d301a4077c54f15c101f6572807d883e01f60c4807d800201f656a807d8c6e01f64e5807d95a201f621e807d8e8601f6539807d873601f63cc807d84ea01f60e4807d92e601f6571807d8a9e2b82018cae50063107c018c18900630004018cad500632054018c4b1006326ec018cae300631fc4018c6370063272c018c0ef15a100be038802f95ca00be20f802f831200be000802f95aa00be288802f853200be03e802f896200be4dd802f805e00c656b8031923600c63f8803181a600c631b8031939600c6094803195a200c6018810f8ad2043e40a810f95c6043e077810f8ad2043e20f810f89b616ba018cad100630004018cad50063277c018cad100632b64018c41f00630004018cad500631414018c815006317ac018cae300631714018c03101df153c077c43d01df1d0c077cae101df29cc077c39b01df1e64077c27512e500c656b803195b200c6268803183aa00c60e58031937200c62c380318b1600c6219803185fe00c60778031867e0a42017c07d005f2b64017c511005f2b94017c06f005f00bc018c27500630cfc018c729006313c4018c673006317ac018c16b006315a4018c2130063086c4da402f80e200be62f802f8a2200be572802f883e00be0c4802f80fa00be56c802f937600be258802f938600be2d5802f8aa200be36b802f99fa00be037802f9bfe00be6e4802f800200be6c2802f853200be69d802f91fa00be022802f9b2e00be3d8802f9a6200be360802f9b2600be3ae802f8ee600be3bf802f9dea00be7b3802f95aa00be087802f8a0a00be40a802f835a00be2f5802f95c600be73f802f8f8200be394802f8b8a00be3f3802f9e6e00be4b9802f95c200be729802f8a9e00be340802f842600be17b802f92c600be455802f98ee00be23e802f857e00be074802f9dca00be302802f899600be696802f8eda00be57a802f95f600be6c7802f8fea00be13e802f828e00be0e6802f896a00be285802f805e00c60188159804e056624b8159923605661e881599a1605666cf815985120566189815987be0566036815982b20abe1f882af86c20abe37482af86de0abe73c82af9cea0abe3d182af87460abe3df8f568217042c021427d919616da087c07d021f2b64087c299021f1444087cae5021f01bc087c001021f15bc087c569021f10f4087c7ed021f2b44087c681021f10c4087c359021f043c13ec7e704fb227413ec7290629043e000810f95aa043e038810f8532043e03e810f821e09f63f7827d95b209f62b4827d8a2209f62b7827d887a09f6568827d8d0209f6218827d86b209f6109827d8dae09f6037827d9bfe09f66e4827d9b0a09f669d827d91fa09f6022827d9b2e09f662f827d95ca09f620f827d831209f64dd827d896209f64e1827d8b5609f62a8827d8f6209f6698827d8d8209f66c9827d8eba09f63b9827d8efe09f6014827d8eea09f63b1827d9dea09f67b3827d9e6e09f64b9827d951e09f636f827d899209f6469827d95c209f6729827d95c609f673f827d891209f615f827d8ae609f6438827d82fa09f6296827d95de09f63e0827d838e09f671d827d90de09f6278827d9b3e09f63ed827d850a09f65ac827d8f2209f63e5827d924609f6685827d8ff609f6164827d8d1609f635d827d9eae09f613e82af8f7e0abe1cf82af8f920abe16582af8b4e0abe451889a850b3724142c001050b3614142cad9050b23f4142c045050b365c142c5ab050b1544142c7b1050b34c4142c6c1050b364c142c75d050b1dcc142c77f050b392c142ce61050b1d54142c76d050b2bec142ce47050b3974142ce79050b1e8c142c6d7050b3bd4142cae5050b0ccc142cad5050b0d14142c201050b17d4142c625050b342c142c0e9050b0dc4142c375050b1564142c7c9050b164c142c28f050b1d44142cadd050b0dbc142c3e70b31043e56c810f8ad2043e288810f8002043e56a810f8ade043e21e810f95a2043e340810f8862043e1ac810f95ca043e20f810f94ea043e54d810f9246043e571810f93fa043e264810f857e043e0bd863080fb0a6403ec51100fb01bc03ec00100fb2b5403ec07d021f2b5c087c7eb021f2184087c71d021f09d4087c10f050b0abc142c569050b2d5c142cae9050b1774142ca75050b0d14142c229050b2b44142c681050b072c142c2b1050b10b4142c779050b216c142c85f050b070c142ca9305090abe03782af9bfe0abe03e82af9b3e0abe00082af9b0a0abe14c82af9a760abe23882af8e960abe2a882af95ae0abe3d882af95660abe6cb82af8eb20abe03882af98be0abe57282af821e0abe21b82af88820abe4e182af81d2)) (q (ReplayFast.packedGroup 6 0x14e56c80538cae014e4cd805395de014e1f48053828e014e0568053849e014e04980538116014e053805380d2014e02980738ab601ce0398087887e021e041808795a2021e1888087851610e2034c53100d1014e26e805395c2014e07d80538202014e0298087810e02ae0448622814f2bbc053c52f014f2cfc2af408b8156174a034c1e304c9014e07d80538202014e26e805395c2014e313843e805f2b5c017c65f005f0924017c251005f1eec017c219005f0834017c213005f258c017c9ef005f22ac017c073005f0afc017c0bf005d00de0378037805600de50680378a1e00de42c80378cbe00de30d80378c5a00de4fb803794ae00de362803795b200de57780378e8200de2838037814e0452016c06f005b00ac016c001005b2b54016ca0d005b143c016c859005b197c016c62d005b00b401bc311006f2b4401bc1cd006f2c2c01bc1b5006f00dc029cad900a7195c029c99b00a72bbc029c3e9028d00de0378037805600de50680378a1e00de42c80378cbe00de21280378c3600de316803782b200de4f580378d0200de554803795de00de0a88037899200de10c8037841a00de52b803795ca00de15f803795ae00de1da8037878e00de0bd802f887e22da016c1cb005b01bc016c02b005b0004016cad5005b2834016c50f005b18b4016c819005b00b4017c4d3005f0734017c55b005f2b44017c5e3005f130c017c8e715c500b6000802d95aa00b60e5802d8e3600b6259802d89ae00b640c802d80de00b6015802d941a00b6287802d90b200b632f802d884a00b630d802d8c5a00b6016802f95b200be32b802f933600be577802f87d200be12e802f8146051a016c65f005b0004016cad5005b103c016c5e3005b17ac016c161005b0a5c016c6c5005b09e4016c2bf005b2624218402b8a1e00ae034802b95ca00ae20f802b831200ae037802b800200ae56a802b811600ae34d802b891e00ae087802b84ea00ae3ef802b8fce00ae4b9802b839200ae1e3802b95c200ae571802b8a9e00ae015802d95b200b6558802d896200b64dd802d94ba00b6339802d8d0200b6218802d886a00b610c802d841a00b6109802d899200b615f802d875200b6256802d82fa00b6345802d885600b6234802d81ea00b602a802d801a014a015c00100572b54015c071005701bc015c0690057022c015c10f00571f9c015c1c900572b8c015c27500572b94015c97300572b84015c54f00571f7c015c02f0057107c015c18900571fac015c2f30057072c015c02b005b05ac016c249005b26ec016402b800200ae56a802b80de00ae034802b811600ae087802b8fce00ae3f5802b85e600ae3bc802b80e200ae0e4802b95c600ae13a802b95ca00ae4b9802b95c200ae2a7802b910a00ae0c4802b883e00ae247802b891200ae017802b805600de114803782ce00de40880378a7e00de2f28037853e00de1de80378c6e00de52f80378d6e2112015c00100572b54015c06f005701a4015c08b0057043c015c7e700571fac015c2f300571de4015c78f00571e34015c07100570724015cae3005709d4015cae5005725cc015cae10057153c015c7db00572214015c1890057107c015c48f00571224015c69b005700bc015c33300571fdc015c59d00570464015c435005721fc015c199005700ac01bc2b5006f0b0c01bc923006f1ff401bc03701bf228c06fc9e101bf0f9406fc26101bf266414d408b80e2022e034808b805e022e572808b883e022e037808b8002022e0ca808b8886022e04580df81da037e17680df894a037e43080df8e3a037e56880df81be071e3f381c782d6071e0e381d595ca07564b981d595c2075657181d58002075656a81d58d0207562f581d59266075643f81d5833207560b181d5842e075616181d58452075615f81d59252075651381d584fa07563fe81d583960a320e3c001038f12940e3cad1038f21840e3cad5038f1fac0e3c569038f2d5c0e3ca75038f08a40e3c681038f1d144b5416b8fce05ae000816b894a05ae568816b90c205ae56a816b8fd605ae340816b85f605ae10e816b842605ae2f5816b92c605ae5ab816b94ea05ae244816b868a05ae114816b82ce05ae3bc816b90be05ae14f81c281db022c076cae501db110c076cae301db0654076c06901db00bc076c41f01db01bc076c00101db2b54076cad901db03b40b5c5eb02d71ca40b5c5c502d71f7c0b5c7e702d725cc0b5cae102d7153c0b5c68102d7084c0b5c96302d722ac0b5c48902d70afc0b5c27d02d7073414140ed95b203b604580ed80e203b657280ed886e03b622080ed938603b622180ed9cfe03b657180ed832a03b603480ed805e03b60c480ed80de03b66ff80ed98be03b67b380ed800203b656a80ed8ade03b62b480ed887a03b656880ed81da05ae577816b8f8205ae437816b89e205ae06f816b943605ae3ed816b9a7605ae340816b9e6e05ae4b9816b842605ae10d816b886205ae469816b915605ae570816b9ca605ae1ac816b857e05ae494816b82fa05ae0e3816b9c7605ae6cf816b850a05ae3fb816b96b205ae3f7816b8f9605ae491816b8d9605ae3fe816b85ae05ae470816b914623b2076c00101db15bc076c43d01db2b44076c56901db2b64076c08b01db01a4076c06f01db0564076c4f101d905663ef81598fce056634081598426) (ReplayFast.packedGroup 6 0x78e2a581e395b2078e10981e3831613e20d2c06f15d9038657580e180562bb202bcad503a900ee576803b80762b9201ec1d5007b038456a403b888600ee1db803b83aa00ee0c4803b8a2600ee1e0803b83e600ee568803b86a600ee048803b874200ee01d803d868600f60c9803d941a00f636f803d92ba00f64b8803d834a00f626a803d83c60bfa01dcad10077144c01dc3c10077024401dc35300770e8401dc41b00772bac01dcad10077024401dc05700770d4c01dc51300770f0401dc4dd00770e3401dc3790077007c01dc03b007b00f40fcc1cb03f32cd40fcc0e303f3135c0fcc1a503f314041dc41f3887a07ce2b781f38a2620520f1cb35137907560008aea838f1d9c0e3c983038f049c0e3c41f15d5070e23881c38e96070e2a881c3870e070e68981c38e9e070e6c781c38276070e2ac81c38542070e57c81c38982070e69d837483830cc40e0c86510ad06de2878504836712ac57041af92962b5a0cdcf37033710740cdc7190337182c480418795d6061e000818795aa061e188818793be061e4ea8ae482fb1374575417b95d605ee000817b95aa05ee0c4817b863605ee3f5817b887205ee568817b805605ee447817b866605ee575817b883e05ee12f817b84b605ee1a8817b8ade05ee2d9817b94e605ee319817b80c605ee4c1817b948205ee41a817b83f6113a0b5c19502d7110c0b5c4c315c504ee2d4813a82cf0d9417c415d80be19da0adc5bf0b39021e1b7808682b32c84572415785b210a209cc13915a905465768151886e05462e385ac82731d3409cc311103104b63b5812d938a1f2208dc6c5023717a442b411581d20dca087cb7f021f2314087c38b021f0c6c4ab408f8556023e154808f854a023e000808f95aa023e0f9808f9246023e071808f8402023e40e808f811e049a083cae5020f04a4083c18712ad04063ef810184ea040614b81018166040615f8101833e040618881018a4e2d4207fc00101ff2b5407fc7e701ff1f7c07fc27501ff223c07fcaed01ff143c07fc41f01ff03ec07fc68101ff09e407fcad101ff024c07fc31101ff057421e40fb843603ee10980fb915603ee15f80fb90a603ee31880fb82f6267207ac2fb0d0103b656a80ed8fd603b613a80ed8bfa03b605580ed8e3603b640d80ed82c203b60e580ed8e8a03b640380ed849e03b654e8a9481570d14055c3bd0157070c055ca5b01571e04055c783015702ac04d40198ebe00663b280199a16006636b80198b12006656a80198e76006679b80199dea00663e38019803203b657980ed81ea03b641580ed94c603b618b80ec81eb03d407dc68901f7089c07dc225109d03d610181fc80331f1c00ccae50033091c00cc1b70033070400ccae100330e5c00cc5250033137400cc9730033104c00cc0e300330c4400cc5650033090400cc5b7003308f400cc46f00332b4400cc019119503b63b380ed8eb603b636b80ed9cfe03b657180ed9a1603b66c280ed95aa03b653180ed903a03b61a280ed913603b62fa80ed81d203b62ac80ed962a03b66c780ed8e9e03b63b580ed95ba03b61f680ed8546036e15980db9636036a021cae500871e7c021c93d00871e84021c4e100872b84021c063008716dc021c3c10087104c021c38300870e14021c259008703fc021c19b008720f4021c3cd0087010c076c59b01db056c1b340df95aa037e39d80df95c6037e25b80df8f56037e3f580df944e037e1a280df8452037e42f80df8f8e037e3d280df8f52037e06d80df9082037e3d080df935a037e0e180df954a037e0d787f881b71b5406dc49f01b70acc06dc7fd01b707e441d40cd81d203362ac80cd8d1e03361ea80cd8d2603361d380cd8e1203361b780cd961a033673a80cd881a033648a80cd803601b2056c001015b2b54056c2fb015b058c43f40a79bfe029e6c280a795aa029e39d80a79a76029e3a280a79292029e02280a79b2e029e6cf80a78eb2029e68580a795ae029e36b80a78726029e69880a78d82029e6c980a7897a029e62f80a78b12029e57a80a79b1e029e3ab80a787f6029e3bf80a78052029e1fe80a78ec6029e2d580a78aa2029e67e80a79a26029e3a380a795f6029e72680a78fa6029e1a280a781c6029e57180a796fe029e56480a7918a029e2fd80a79e6e029e11480a7814e02b60e180ad877a02b63bd80ad8efa02b652d80ad940602b604d80ad8caa02ae13f80ab84f62782053cd0b014f2b5c053c6d7014f1624053cd9f014f2b8c053c5db014f1f24053c7bf014f1f04053caa3014f2ab4053caa7014f20fc053c8e10235021e73780879602021e0ab80879df2021e2c780878f92021e3df80878f82021e39f808788da1dda03fcad900ff2bbc03fc42100ff2d3c03fc1b30b2d01ce13a815880a7041c029c7f100a7190c029c41700a7113459140378cbe00de3f8803795ae00de3628037827201fa017c423019900b61888ad0805701c4015c06f005700ac016c62d005b186c016c50f005b2834016c037005b2b5c016c02d005f00bc029c56900a7134c029c4b500a7156c029c24900a7103c029c50700a70584029c11f00a7036c029cae500a7038c029c7f100a7107c029c48b025900be01b802f95ae00be016802f80de00be015802f800200be56a802f941a00be287802f90b200be32f802f8c3600be316802f805e))) (q (q (ReplayFast.packedGroup 6 0x17e4080c5ad020315bc080c56b0203015c080c13102032c5c213407f95da01fe037807f90ae01fe430807f821a2b5a00fc013003f2bb400fc50f003f13e400fcad9003f0dec00fc461003f116400fc06f003f075400fcaeb003f107c00fc07f003f2b5c00fc4a5003f218400fcad1003f215c00fc091003f190c00fc275003f273c00f407f95d601fe22c807f95da01fe0ea807f95aa01fe033807f809e01fe025807f80ca01fe2c6807f8ade01fe2b5807f887a01fe33d807f95a201fe06a807f80aa01fe048807f803e01fe15c807f8396114a03cc60b00f301e446240398a1e00e656c8039896200e6037803995aa00e60d6803989f200e62df80398ade00e62b480398fee00e60ca8039888600e60808039896600e65718039918a01fa01acae3006b24fc01ac73b006b0d3c17a401f95a2007e02a801f806a007e01c801f80ae0036006801f803e081e1ff82f880b7342c02dca4700b734cc02dcd8500b72b5402dc37300b70d5402dcd3b00b71fec02d4203832a02ca0fec55906a901ce2b4807283f72bac0fdc02b15d907e608281f99dce07e677281f9826207e6232864282b32b640acc13b02b322d40af406d95de01b6576806d8e8201b605d84f880833684020c0dd008316ac020c5510083291c020cab30083365c020c75900831dcc020c77f008334c4020c6c10083364c020c75500831db4020cafb00831fd4020c0e900830dd4020c76b00832b74020c6e9008339e4020c5d100831c24020c36f008339d4020c41500830fbc020c3e70083010403640cf8c6e153a063cae5018f033c063c0c702b30eec0acc44302b102762d5809d8aa2027667e809d9a260276699809d87ba02762c4809d87b602766cc809d9b2602763ae809d95ea02766c7809d8eae02761fd809d8efe0276725809d9cc202761d3809d83c602763a7809d95f602762c9809c83c716ac0f1c55103c733f40f1c58903c7344c0f1cd3303c71d1c0f1c3db1515076e71e81db86fa38ea0d2c779144d040e01481038b52040e1ed81039b26040e3ae810387fa040e57a81039b1e040e3ab855c8027004c575405991321672009c1a500272bbc009c00100272b54009caed00272b94009c01300b3062402cc31b00b30f4c02cc05902071654081c05702071104081c56b02071a6c081c5b3020717cc2ce40138026040e56b810383c6040e576810380de040e572810396f2040e0d2810395de040e42b81038cbe040e362810390c2040e20f81038206076e2be81db885e076e0ba863082072b64081caed02072bbc081c015020715a4081c4310207062c081c50f15610056576801595b2005657780158206056a009c1e300272bb4009cae500272de4009c1a500270004009cad50027076c009c013002b2bbc00ac581002b107c00ac10d002b081c31840138002004e56a801383c6004e5bc801395da004e037801383b6004e42b8013834a004e57780138b02004e5728013801e004e570801393ba004e08680138026005600a81f980c607e62e981f9906e1e6a0edc06703b7013c0edc04b03b701940edc18903b70c6c0edc3d303b710fc02c410d95de04362c0810d80de0436000810d95aa043620f810d90ae04364aa810d8b660436191810d8ade04362b5810d821a076e0ed81f9897a07e640d81f9905218e20f1c02b15d9069656481a580562bb202cc00f00b32b8402cc12900b318dc02cc0590e490526576814990662b92081c1ad0207062c081c2130ded016e3ef893e80af040c4ad403b8a1e00ee46b803b86d625c2007caeb001f1374007c03b001f2b8c007c057001f016c007c00f02932b940a4c31b029312f40a4c421029301c40a4c1d5029325ec0a4c9d5029315bc0a4c81b029327540a4caed029301bc0a4c56b0293078c0a4c7e702932b240a4c85702932bbc0a4c65f0293266c0a4c66d029326a40a4cad902932b5c0a4c1490c5d016e20d8ae4801f003c02dc05b034b04a40d2c127034b2b940d2c3c1095d05fe572817f88da2bba082cee7020b3b94082c45d15c903860bf80e191362bba06ecc4501bb0414623403798be00de73f803795c600de1eb803788aa0a22007cae5001f2bac007c0e1001f0624007c1a5001f2bb4007c1d5001f016c007c1e3001f1f9c007cac9001f215c007c8d9001f2bbc007c037001f076c007c99b001f15fc007c5f1001f2b64007c00f01bb03740fcc9d503f316740fcc4cf0315037657780dd80ae03762b780dd82a6037656880dd8a1e0342007cad9001f2bbc007c961001f2bac007c05b001f015c007c00f01bb062c06ec16b01bb10dc06ec4cf01bb08ac06ec43101bb2b4406ec64301bb0374429400f95b2003e2ce800f8ade003e2b4800f8ce6003e0a9800f8862003e11d800f8dee003e11f800f95a2003e511800f801e07e6475881a83b72bbc0edcaeb03b716cc0edc63103b718d40edc56f03b715ac0edc15303b70b640edcad103b710a40edc18d03b7076c33d403795de00de57580378c1e00de23f8037806e07e62d981f98c6207e631a81f9885e07ce2b582d8806f116401bc99b006f17cc01bc59d006f15bc01bc56b006f00dc0f9c15303e719ec0f9c12b03e7035456841e395d6078e26e81e392f6078e28781e38782078e42981e392e6078e2b281e38ad2078e13a81e391be078e46281e390ae078e57781e39336) (ReplayFast.packedGroup 6 0xfe01f807595b201d66e3807588e201d616f80758ec201d607480758ec601d62ac80759a2a01d6699807595be01d61ee80759b3201d66c980758eb201d63aa80758ee601d63b680758efe01d657d807590e201d63fa80759c9a01d603a810185f204062ec81018b7a04063fb810196a6040650b81018966040669d81018a8e040643e810182b204060ec8d0a80eb003c03ace5300eb2bb403ac06f00eb37fc03acda100eb075403acd8500eb00a403ac76100eb1d8c03acad700eb07bc03ac0dd00eb16ac03ac55100eb2ad403accfd00eb11c403ac0e900eb156403acd1500eb34cc03ac3dd00eb2b7c03acd9900eb1d6403ac77300eb1dfc03ac87100eb364c03ac75500eb1db403acafb00eb1fd403ac3a700eb108403ac2df00eb07fc03acae100eb172c03acef500eb019c03ac05100eb012c03ac06500eb0d5c03ac1db00eb01d4080c4e9020334ec080c34902030fd4080c01102030fdc172403f8a1e00fe27c803f94c200fe2458676806f075401bcad5006f003c01bcae1006f004c01bc00d006f0eec01bcae3006f153c01bc055006f39fc01bc70d006f11b401bc0dd006f2bb401bcf67006f01bc01bcdff006f143c01bcef5006f361401bc029006f394c01bc321006f019c01bc051006f013c01bc04b006f019401bc6d7006f00dc01fc4f9007f2b6401fcdc7007f11c401fc861007f129401fc74b007f215c01fc011007f154401fc7df007f00cc01fc7b1007f33f401fcd3b007f156401fc605007f2acc01fcd33007f2b7c01fcd97007f364c01fc775007f1d7401fc763007f1dcc01fc77f007f21c401fc03f0203038c080c4bd02030d14080c3170203317c080c3f702032bd4080cd8f02031d5c080c76d02032bec080cf5702031efc080cb0502032b74080c76b02031d3c080cd9f020310fc098403f83aa00fe6c2803f8a1e00fe27c803f95b200fe238803f8e9600fe2a8803f8f6200fe037803f90c200fe42b803f8fbe00fe69d803f956600fe6cb803f9a6600fe3ed803f95c200fe2e5803f88da00fe7b3803f9bfe00fe56a803f9ca600fe210803f944e00fe5ab803f85be00fe3c8803f9eae00fe468803f9a1600fe20e803f820600fe6cf858c807b111c413403783aa00de56a8037801e00de5708037801a00de1dd803795c600de2a7803780aa00de5768037832a00de21b8037888200de243803788fa00de245803780ae00de01f8037806e00f601e81018ade04065928d0a807f038c01fc4bd025d00f6033803d80a200f6032803d809600f60ea803d95aa00f6576803d82d600f6008803d87c200f62a8803d801a00f6245803d88fa00f6243803d832a00f6007803d95c200f6009803d877600f6571803d8a9e00f602a803d8b9600f673f803d88da00f67b3803d80de00f66ff803d9dea00f66c2803d9ca600f6190803d884200f6331803d9a7600f601b803d8ade00f67ab803d8e8200f620e803d95d600f62c6803d95b200f66e3803d9b3e00f6238803d944e00f616f803d80fe00f6019803d8e8a00f63ed803d91a203ca01bc50f006f27ec01bc0b3006f2b6401bc8df006f16fc0b8400d95d600360ea800d95aa0036576800d820200360b5800d95a2003602a800d886e0036220800d80ae0036386800d80260036287800d883e0036246800d801a00de6858037806e00f656b803d807a00fe25e803f82c200fe086803f807e04860e5812196b21632086c18d021b048408b403d801e00f6729803d95da00f6037803d9bfe00f6033803d80a200f6032803d809600f60ea803d95aa00f60b5803d802200f61f0803d8aa200f6523803d802600f621b803d888200f602b803d95a200f602a803d883e00f601e810d88e20436019810d870e0436689810d9a6604361ee810d95be04366cc810d9b0a0436014810d9b2604363ae810d87fa04363b1810d9b4204363aa810d87f604363bf810d90e2043656b810d83de0436236810d81ba04367b3810d9dea0436027810d98be043615c810d81c60436321810d8cc604360ed810d9a76043604e810d8f7e3d5a01bc013006f075401bcaed006f040401bc443006f10dc01bc441006f015c01bcad5006f05ac01bcad1006f015401bc41f006f00f401bc067006f014401bc065006f012c01bc011006f065401bcef5006f003c01bc321006f1b5c01b403d95aa00f601c803d81c600f625e812a806f075401bcd85006f0f8401bc551006f143c01bc48d006f342c01bca47006f33f401bcd13006f34cc01bc3dd006f365c01bc70d006f11b401bcf67006f01bc01bcdff006f00a401bcad5006f394c01bc471006f218401bcadf006f00cc01bc857006f364c01bc559006f09d401bc7df006f1d7401bc13b006f156c01bc55f006f1b7c01bcd3b006f0ff401bcd8f006f134c01bc03d006f1d8c01bc757006f152c01bcdc7006f0fec01bc76d006f2c7c01bc77f006f2bec01bc871006f3d5c01bc41d006f1efc01bc30f006f0b4c01b410195d6040620f8101891e04061bd810188c2040622c810183aa040656a8101801e04065708101803e040657181018a9e0406321810180aa040657681018a1e040627c810195b20406080810d84ea01fa080c01302032bb4080c50f020313e4080cad902030dec080c45902030754080cad50203156c080c55f02031614080c4d30203147c080c6030203)) (q (ReplayFast.packedGroup 6 0x4e025801380ca004e56b801380a2004e2b78013802600e621e803981c600e625e803995a200e602a82b880272bb4009c06f00270034009caef00272314009c2750027004c01ccaeb007300e4039cae300e72bfc039cad700e70144039c59f00e7013c039c06500e7012c039c06700e710fc039c50900e7110c039c3bb00e7143c039c1d500e72b54039c7f700e7277c039c4b300e72b44039c2db00e707940884051801a0146577805183f60146576805180de0146462805195d6014607f80518072014657180518886014620f8051802601461dd805189320146287805184ea014636f80518abe0146033805180a201ce03280738b3a01ce08c807389de01ce21a8073834601ce1e780738baa01ce2eb807386da01ce23a8073944a14e2020c01300832bb4020c06f00830034020caef00832314020c27500832bac020c03900832b8c020c50900832bfc020c44300830eec020c7df0083143c020c1d500832b54020c4a500832b44020c05500830444020c1b500831804020c9f100832d5c020c0ad0b3900e60fd803995da00e60378039801a00e65778039918a00e63ef803996fe00e6287803983aa00e600780398072010656c8041808201ce039807595ae01d6076850480e7004c039c1fb00e70034039caef00e70104039cb2500e7342c039c03900e7371c039cad900e70c84039c00f00e72bb4039c50f00e73d9c039c7c100e73d5c039c7bf00e700dc039cc5f00e70754039cad500e72b84039c54f00e70154039c06f00e72314039c7df00e734ec039caeb00e7107c039c7e500e71f6c039cdff00e73bd4039cd8500e73cdc039c06700e7013c039c04b00e70194039c43f00e707bc039c2b900e713bc039c5af00e707e4039c0e300e7039c039c0d500e70be4039c42100e710dc039c11900e71674039c37b00e7170c039c3bb00e71504039c8ab00e739fc039cf2d00e72c7c039c5830f91010601c804195b2010623880419b8e01061908041801e01060fd804195da01060098041801a010657780419ece01063e080419eae01063df8041806e010662f804183aa010656a804195c201062a7804180aa01060378041918a01063ef80419a7601065758041883e01065bf804181ba01066ff80419dea01066c280419e6e0106033804180a2010602780418096010603280418ade010621e80418fe601060088041807e010621f8041857201060fc804181c6010621080418fee01065ac804190a201063a280418f22010669280418e320106685804185121f2201fcad9007f2b5401fcad7007f1fac01fc9fb007f17f4055403983f600e65768039801a00e6577803980de00e6462803981fe2baa01bc1d5006f2bac01bc41f006f01bc01bc8c5006f00dc01cc0ff15b100de56a8037897a00de210803795c200de32980378fca00de3ed803795d600de2058037833a00de48f8037807a00de00f803789c216ba00fc421003f2b8400fc827003f200c00fc447003f228c228400d83f60036576800d80de00360ea800d95aa0036007800d95c20036190800d801a007e553801f918a007e575801f8fb6007e3f2801f803e00de57180378a9e00de01f803795b200de01b8039897a00e62108039881600e648f8039807a00e62c68038807b2b8401ec19d007b088c01ec1ff007b194c01ecad5007b15bc01ec03d08a500fe287803f80e61d0200fcaed003f0eec00fc443003d00de56c803798be00de0fd803783aa00de56a8037801a00de5758037883e00de576803780de00de462803796fe00de5518037801e00de570803780ce00de0278037809600de03280378a9e00de02a8037806e00fe071803f857200fe56b803f90ee00fe3f5803f844602aa01bcad9006f07ec01bcaed006f01bc01bc00d006f231401bc7df006f34ec01bc1d5006f2b5401bcaeb006f107c01bc7e5006f1f6c01bcaa7006f003c01bcae1006f108401bc2eb006f0b7c01bc4ed006f00dc01ccad7007306940ee4037801e00de729803795da00de03780379bfe00de6e3803783aa00de6c28037805200de06e80378b5600de2a8803795b200de238803781d200de1c38037812e00de55980379b2e00de3ba80378ec600de3ea80379eae00de575803788da00de00980378af600de7b380379dea00de56a80379e6e00de033803780a200de025803780ca00de0f780378b1a00de385803796ae00de3fb803793be00de68580379b4200de4288037802200de04e80379a4a00de3df803780822a12006c00d006f00fc7ab400d80260036576800d83aa003656a800d897a0036006803780722baa006c00d006f0eec01bcae3006f075401bcad5006f12f401bc421006f003c01bcae1006f067401bc223006f07fc01bc653006f00dc03acad700eb153c03ac05500eb172c03ac48900eb2bac03ac58d00eb01fc03ac45300eb15bc03ac7db007b1e3c01ec03d0a3500fe576803f9ece00fe009803f883a00fe01b803f95ae00fe0f7803f809e00fe032803f809600fe033803f887e00fe6d0803f83aa00fe56a803f801e00fe570803f801a00fe1dd803f95c600fe2a7803f80aa00fe2e5803f9cfe00fe236803f81ba00fe037803f9bfe00fe77a803f9b0a00fe014803f9ca600fe028803f98be00fe098803f8b5600fe071803f831a00fe073803f81aa00fe2a8803f884200fe55a803f99fa) (q (ReplayFast.packedGroup 6 0x154c064c4dd0193045c064c9ab01932b84064c9e9019318ec064cb490193020c064cacb0f3100560648015883e005600a80dd8c0e16ca06ccaed01b3065406cc2b501b329b42ce401581b20056064801588ce0056230801588d6005603b8015840a005656d80158002005656a8015883e0056270801595da005603f8015801a005613a80158a1e005613b801584d200562ab8015899200562a9801589ba00563ee80158e8200565788015802a037624780dd95c2037657180dd9692037622080dd8bce03762a780dd83a2037600d80dd8c86037604180dd81ba039642b80e582de03962dd80e5966a092a06ec9c301bb371c06ec00101bb107c06ecf6701bb0c6c06ec91b01bb2b5c06ec6d70025036606480d995da03662ff80d98a1e17aa067c553022d032603b80c9883e03262a9811680ef2bb403bcadb00ef09d403bc18900ef236403bc8c500ef215c03bc0770193150c30740ad8ad602b62b480ad8b3e055a03bc077015b09d4056cadb015b0624056c8c5015b2364056caed015b11fc056c0ad01932b64064c15b019316fc064c219019315ac064c59f030902b62a180ad95b602b613a80ad831202b642b80ad933602b646c80ad95da02b633380ad815a03262b580c98ad20b62056c47f015b06dc576407784ea01de56d8077831201de462807790ae01de46c807780ee02b657680ad801a02b613480ad8a8602b64f4860e80ff2bb403fc27500ff01fc056c8c5015b0624056cae5015b2bac056c41f015b143c4dd407f95ca01fe13a807f95b601fe03a807f81b201fe064807f95de01fe33d807f80fe02b646f80ad8c2202b657280ad886e02b606c80ad819202b633d80ad8a8e0dea03fcae500ff036403fc0c900ff2bbc03fc67b00ff10dc03fc69b00ff107c575407595b601d608f8075826a01d6515807590ae01d634d83d280e733d4039ccf300e7079c0f8406580a22bb202acaed00a32bac028c78300a31df4028c05100ab275c02ac2ad00ab2b8402ac05500cb2b5c032c06500e7015c3954067918a019e0c485c880cb2bac032cae100cb1cac032c56d00cb2b54032c3b300cb038c032c31100cb29d4032cad100cb208c032c5c900cb0e2c572405580a201565758055855a01564eb805595c201563c1805589c2015602a806588460196336806590a6019657780658ada019656a80658766019607180658622019656880658b9201960c48065918a01960c98ae480ab014402acaeb00ab275c02acae100ab138402ac05700ab108c2d7405195d60146270805180a2015602a806580ae0196032806795ae019e2c085b480cb1df4032c78300cb0144032c05500cb2bac032c06500cf2b6c033c31b00cf0004033c85700cf2b54033c82300cf12f438d405580a201563c180558efa01563c380558f160156270805580ca0156287805580aa019e4ea8ae480ab2bac02acadb00ab29d402ac05500cf2314033c85700cf208c072405583920152032caeb00cb1384032c2ef00cb143c032c27300cb15c4032cae700cb0c64032cad900cb2b5c032ca4d00cb24ac032ca330b690146577805180a201963c1806580ca019e56d806786362312032c4e100cb0bbc032cae500cb064c48440578ade015e2b6834680a32bbc028caeb00a31e0c028c77d00a31e1c028c78b00a31384028c05100af231402bcae500af062402bc41f00af1f7402bc5af00ab2b8c02ac34f00ab062402ac4d700ab29d402ac33900ab07d402ac2f500ab13d4570405189c20146177805192222b92027c6d7035d00360068ae48097394c025cd85009700a4025cdc700971d84025c76300972b64025c47100971d2c025c55100972ad4025cab30097365c025c75900971dcc025c77f009721c4025ccfd009700cc025c605009734cc025cadf0097364c025c75500971db4025cafb00971fd4025c3a700973934025c55900972b54025c13b0097363c025c74f00971dac025cadd00973924025cb0d00970e04025c7090097168c025c69300971d14025c3d500970b4c025cc5f0711010643180418fb6215a01cc0e30073190c01ccb570bb1004e386801388da004e729801380de004e6ff80138636004e62f80138b56004e2a880138f62004e67e801388e2004e07480138c0a004e699801387ba004e56f80139b32004e6c280138052004e6c980138eba004e1fe80138ec6004e3b980138efe004e438801387ee004e252801395a2004e19980138662004e0c480139dea004e56a801395d6004e7ab8013883e004e0e48013883a004e3df80138b2a004e4cc801395c6004e73f80139b3e004e3aa80138eda004e57d801385ca004e1f980138b82004e1ec80139a76004e6c780138e76004e3a78013944e004e3b58013868a004e18b8b10801f0754007c4a5001f2b44007cad5001f1fac007c889001f0c6c007c189001f2a9c007caa3001f1254007caeb001f2134007c229001f0b0c007c2b5001f107c007c1c9001f289c007ca2f001f1654007c999001f1d14250400d95d60036576800d801a003e18d800f8312003e287800f83aa003e56a800f801e004e5708013883e004e0e480138962004e4dd801395c6004e02b80ce801b07ec006caed001b01bc006c00d00272bbc009c8c500272bac009c0130073010401cc0ff15b1004e0ea801395aa004e5758013883e004e0338013809e) (ReplayFast.packedGroup 6 0x9d4003c001000f3614003c029000f2bb4003c015000f090c003c22f000f348c003c051000f17ac003c505000f24cc003c195000f015c003caef000f2314003c31b000f2b94003cc5f000f12c4003c815000f1204003c26f000f270c003cd0b000f16ac003c551000f291c003cab7000f34c4003cd97000f0064003cad7000f367c003c6d7000f1d64003c589000f0ff4003c3db000f1d8c003cd93000d006618d801983120066576801981de01f2003c001000f2b54003c73b000f2b8c003c9c3000f1f04003cf67000f00ac003caef000f3d5c003c7bf000f2b94003c41f000f0c6c003cc5f000f2b24003c333000f0cc4003c189000f2dfc003cd9f000f037c003c755000f2b64003cdc9000f1db4003c3fb000f1714003cafb000f1dfc003ce4d000f1f4c003c0070033010c00cc019010329dc3e740078056001e000800795aa001e0038081829e02062698081806a02061ad8081830e2b4202bcadb00af005402bc24300af014402bc5eb00af2bb402bc00100af2b5402bc27500af177c02bc05701032b5c040c11b01031f1443f405780a2015e572858c80a32b6c028c01500a308bc028caed00a30004028c07f00a309d4028c56f00a315ac028c13900a32b44028c05100af2b5c02bc06700af2bbc02bc58100af015c040cad9010316fc040c32501030614572406795b6019e46280678312019e18d806795ca019e3f88067883e18da02bc05100af2b5c02bc01500af2bb402bc07f00af09d402acadb00ab000402acad500ab15bc02ac13900ab2b4402ac56b00ab1cec02ac05700ab29d402ac7f100ab0f1402ac8d90c7d01462b7805195da014656d80518002014602a805195de01460288067886a019e2df817680a32b6c028c01500a32bb4028c26f00a30004028cad500a315bc028c13900a32b44028c22f00a309d4028c73b00a3015c028cb5300a312dc028ca7500a3038c028ca2300a32364028c8df00a32b94028c41f00a31114028c13f00a301443d0405595b6015600a80558002015656a80558ade015609c805595a20156576805584ea015646280558636015613780558392015657180558e7601565a9805581c6015619c805580ce01565708055927a015601a805580aa25ba03dcad700f72b5403dcad900f7178403dc7eb00f7296403dc76710810186576806193860186220840e802b2b6c00ac275002b000400acad5002b0054030caef00c32314030caed00c300ac030c1c900c32b8c030c26f00c309a4030c50f00c32b94030c41f00c30c6c030c18900c32dfc030c06100f72a2403dc4e700f716cc03dc07d00f722fc03dc4e100f7154c03dc0cf00f7096403dc11300f72b8403dc48f00f7043c03dc4af00f7027c03dc54f00f7110403dca1d00f7260c03dc4eb00f7048c03dc4a700f72b5c03dc3cd00f71d9c03dc0f900f7021403dc33d00f7248c03dc09b00f70cec03dc00900f71fac03dc33500f722ac03dcad900f7084c184406195b6018613a80618002018656a8061802a01865778061918a018657680618056018656480618392018673f806195c6018613780619a1601863e080619ece01867ab80618f7e0186134806184ee01865728061883e018618d806198be018679b80619dea01860c4806196fe018669d80619b0a0186014806180fe018600680619bfe01862b780618ad601862b48061811e018621e80619386018656880618b56018631b80618aa201863f88061948e018656b80619b3e018655980618dae01860f180619b2e018667e80618b12018657d80618eb20186689806195ea01861fe80619a6601866c780618ec6018636080618e9e01866c980618b2601863aa806195ba01861fd80618dd201863bf80618fea018672680619cf201863e980618f460186030807b8c6201ee4bd807b89c201ee264807b8aa601ee570807b9ca601ee222807b821e01ee0e5807b8e8a01ee4c1807b866e01ee3b3807b961e01ee2f0807b81061a62030cad100c318dc030c7f100c3367c030cc5f00c3270c030c5ab00c31544030ca4700c32acc030cd9700c31d64030cad700c31b5c030ccfd00c3344c030cd3300c31b04030cd9300c31d54030c3fb00c31dfc030c02900c30ff4030c76300c3078c030cafb00c33934030c7d300c31fd4030c58900c32bd4030cd8f00c31d3c030c59300c32b74030ce4900c31ba4030c25900c3044c030c8dd00c30be4030c4b900c3018403dc0e500f7020403dc0f900f7021403dce5300f72b6403dcdc900f720f403dc8fd00f71da403dc0cd00f71f2403dc8d300f7084c03dc1b50355005656d801595da005601580158002005656a801580fe005600a807b819201ee12c807b8afe01ee2be807b8b0201ee56b807b89ce01ee2b5807b8ad201ee2d0807b85f201ee03d80dd95b6037613a80dd91be037642b80dd9336037636280dd965a2b6203dc18900f70c6c03dc88900f7039403dcad900f716fc03dc43100f7037403dc4b300f70c0403dc07b0245037606e87f681cb2b5c072cb5701cb1fac06ec0d301bb03e404d40c987a618c200ac01515c901de4cd807790c201de1f4807795ae01de45580778c8a022a00acadb002b000400ac41f002b2bb400ac01500ef167c03bc56f00ef10f403bcad100ef01dc064c20501931384064c07f01930034064c275019309dc064c2690193))))) (q (q (q (ReplayFast.packedGroup 6 0x8e2878023800a008e11880238446008e54980238906008e0588023846a008e0718023897a008e48880238192008e006802380de008e4338023918a008e040802384f2008e254802395d6008e052802381f6008e4b180238962008e42a8023876a008e48d80238442008e1088aba80432bb4010c11b004308e4010c25700430e7c010c00500430624010ca6900430c6c010c02100473494011cd23004723f4011c22100470844011cad90047088c011c12300472b44011c0c9004719dc011c637004701740a1402195da008602b802183120086534802180de00866ff80218236008607280219b0a00860808021828200863a580218aa2008618d802198be0086084802181d200861c38021812e008655980219b2e008601480218226008669980218d8200866c980218eba00861fe80218ec6008677a802180a2008628780219cfe008643a80218472008612b8021873e0086118802181c2008600280219a5a008657a80219b1e00863ab802187f600863bf8021810a008608f802187f2008657d802187c6008656e80218ed600861f880219b9200861118021815e00866858021863a0086091802195a200861e880218cee0086011802180420922091c349024502be0ae80af815e049e568812386220e5a08fc141023f1d2c08fc551023f317c08fc109023f03a408fc005023f046408fc491023f057408fc54f15c103960ea80e595b603960728ae482372b5408dc1d502372b6c08dc2730237139457240cb8636032a02bc0570237046c08fcadb023f048c08fcad503a9046e02b811b8446046e56c811b861a046e1d78ae480af015c57241199a160dd2089cd1302273454089cd0b0227077c2ac40578226015e56a805783aa015e089805795aa015e56d8057869e015e11c805784ae015e1cf8057800a015e11880578326015e4a8805795b2015e02b8119837e04664078119905e04661a68119847a046618c8119857a0466577811995260a1a089c34f022708e4089c25702270e7c089c005022706f4089c39702270624089c0e3022712f4089c31102272b44089c15d02270324089c1270227018c089c0650227046c089c11915b1019639d80658fbe0192080c2390203095c080c39f02030014080cd3b02030d3c080c1130203047c080c7df0203138c080c123020306f4080c39702030624080c0e302030c44080cae502032b44080c15d02031cec080c0c90203049c080c06302030404275412395ca048611181218462048611c81218b9a04861a7812184ae04861cf812189c60486576812180de048656c812182460486148812195d6048620f8121824204ae577812b8c4204ae336812b8b7e04ae2c6812b82ca04ae49a830282432bac090c7df02432314090c2290241048e3ef8123864e048e42b81238452048e576812395d604862878121934e04865928030823f34ec08fc119023f2b6408dcadb0237254408dc19315c9046611c811984ae0466118811980ae04660c48a6882270464089cadb0227044c08dc189023709cc417411995aa0752089cad5022734ec089c34f022708e4089c25702270e7c089c2310227063c089c0570227038c089cad902270a04089c30d02270eb4089c2bd022708cc18441118d1e044636081119b2604463aa811187f604463a381118efe044657d81118fea044673b81118f4604461ba81118d5a04461ea811195ba044634981119c9211da03acaed00eb044403ac34b00eb1f7c03ac18300eb075403acad500eb215c03ac8c500eb218403acaef00eb2b5c03ac11300eb046403ac56f00eb207403ac07502370d3c08dcae30237146408dc43b0e1d04663ef811990ae04665758119933604662d98119883e2b9203ac11300eb0d2c03ac7df00eb060c03ac11100eb075403acad500eb215c03ac86100eb2b5c03ac8c500eb2bbc03ac56f00eb207403ac84900eb07dc03ac1bd00eb144403ac19500eb19cc03ac0750e1d044e1a5811383aa044e39d8ad482230d2c088caed02230754088cad502232b94088c7df02232bac088c41f02230444089cad102271d34089c311022704e4089cb59022729cc089c4e7022705f4089cae102272c94342411186960446572811183120446576811195d6044620f81118636044631b81118222044e56b81138a1e03ba088c1d502232b54088c73b02232b54088c7eb02232b94088c41f02231f7c088c4bf0223289c088c5ed022329cc088c201022304fc183410d84620436116810d95aa04361de881a82073b94081cee702070384081caa1020726540e940878f86021e77c80879e6e021e1b78087810e040e73781038af61002032c7a100cb0194183410180ca1e8207ccd131a65039e15380e78ff6039e57c80e787c6039e34786dc81cb0754072c27309c9037e14e81d681bb1ba406ec6bd01bb23041f140cf9b8e033e3b580cf95ba033e37480cf9c9a033e1f180cf8d7a033e46485a2819b2b5c066c7eb019b0ba425040cb897a1082064c41f15d501060208ada81372b5404dc73b0137206404dc34710d5023e048808f8776023e4e78248810b1f4c042c871010b2394725408184e6014203fc7d100ff042456b407d91f202c202bc34f016101460038aea80872b94021c46300872b94021c3b50087117c08b401595ca0056065801588821042003c07f000f2b6c003cdff000f) (ReplayFast.packedGroup 6 0xee01d805d80be2b9201dc1d500772b5401dc05d0077004401dc2390077095c01dc39f007700ec03ec07115dd017e576805f8022017e0178aea80bb2bb402ecae500bb023c02ec01100bb017402fc02f15d5014e575802f95b600be0ea802f95aa00be028802f847200be12b802f873e00be002802f846200be015802f883e00be04a802f95a200be029802f8c6e00be0c4802f815200be56c802f898a00be228802f80fa00be47f802f91ea00be071802f826200be017805f80c6017e02f80e595c203960728101959204063f38101957a04064ee810195de040642b81018f3604063a281018b1a040648b831e81cb088c072c44301cb08c4072c23901cb095c072c50d01cb0eec072c4e101cb2904072c37b01cb25dc072c47901cb2b3c072cacd01cb2a4c072c897107d02a604880a9805602a628c80a9902a02a60b980a98ad202a612a80a993ca035a04ac1d5012b2b5404ac239012b095c04ac39f012b0724261408f87622b9202ec05d011f2b54047c1d5011f2b6c047c2730695017611c805d84ae01761cf805d897a0176047805d8446017602e8095819602560c48095869a2b6a047c011004308e4010c25700430e7c010c021011f2bbc047c071011f2b6c047c273011f08e4047c257011f0e7c047c021011f2bbc047c34b00e3138c038c071011f0254047c34f011f2b24047cae5011f2bac047c08110e5008656c80218472008612b8021873e0086054802189c600860388021869e00861a4802195a20086572802182e6008628980218102023a008caed0023046c008c0210023004402bcaef00af2bac02bc03b00af015c072cad901cb16fc072c4bd01cb08c4072c23901cb02a4072c0cb01cb1734072c30501cb2b94072c29501cb0a4c072cb6101cb1fdc0ad40a9807623ea02bc4bd00af08e402bc25700af0e7c02bc22300af017402bc0cb00af062402bc34d15b500ee18c803b864a00ee56d803b95b200ee11180ca80230084008caef00232bac008caed0023046c008c05700230014008c231002308e4008c2570023004401dcad9007700ec054cad101530394054c31901532b6c054cae50153107c054c99901530624054c8d9015308d4054c0a904f102c645680b181ee2bc2054caeb01532bbc054c31901532b6c054c02b01530144054c03b01532b44054c58101530014054c64501532b94054c41f015302c4054c66d015318d4054c999015312cc054c7eb01532364054c2db01532de4054c179015302a4080c7e909fd0396072810184e60142072c01101cb2b64072c02101cb046c072caed01772bbc05dc00501771c3c05dcae501632bac058c03b01632b44058c005016308c4058c2390163095c058c41f01631634058c999016329d4058c1890163072c058c0b10177143c254401180420046577801195d600462c0801195da004600280118c8a004608d801180ae004619280118b7e004631080118852004600880bb869602ee57280bb883e02ee2c680bb8cda02ee31a80bb8ade02ee2b580bb82ea02ee21880bb8cf602ee0c280bb852602ee38780bb815e02ee57480bb85ba02ee18580bb831202ee56880bb958e02ee1768136815f2bac057caef015f1604057c005015f1914057c325015f2b94057c5bf015f10a4057c58d015f15ac057c67b015f0a4c057c2e3015f1884057c41f015f19b4057c175015f18d4057c431015f0614057c239015f095c057c39f015f08c4057c4c3015f2b44057c999015f02ec057ca6b015f2cd4057c2350341004657680118236004607280119b0a00460808011828200463a580118aa2004662f8011821200460748011870e004604b8011956600466cb80118052004608980119a66004636080119b2600463ae801187fa004647e80119a5a004657a80119b1e00463ab801187f600463c4801180420046577801195d600463108011864a00462c080118b7e00462148011818a004673f801190ea004612b801184620046070801180a20046138801184da0046133801180de00461d78011869a004668580118232004670080119de6004604c801187f200463bf801195f60046042801187c6004656e80118ed600461f880119b92004618e801180760042023c0e3008f06ec023c4fb008f093c023c4cd008d0176118805d8472120a010c02100bb2444572403b847200ee12b803b873e00ee11181228043008401dcaed00772b2401dc02b15d5008602b802195da008608d802181ca008608080218472008612b8021873e00865728021804200ee261803b95a200ee011803b95b200ee6e4803b8a1e00ee6c2803b828200ee3a5803b8aa200ee002803b819200ee040803b8d0200ee106803b843200ee02e803b815e00ee62f803b8076047e084811f81d2047e1c38096815f0204057c4bd015f06e4057c0b3015f024c057c56f015f142c544403b91fa00ee698803b810200ee01d80af9ca602be0a080af8e9602be2a880af84ae02be11880af81c202be62f80af821202be48880af832602be07480af9bfe02be46280af870e02be08980af814a02be52b80af9b4202be77a814480bb020402ec50f00bb29a402ec16900bb231402ec0a500bb01c402e40a581fe2baa02ec67700bb18dc02ec05d014b2874052c43f014b0ed4052c55f014b031424d40238472008e12b8023873e008e261802395a2)) (q (ReplayFast.packedGroup 6 0x17c029c11700a70ed4029c05315e1017e2a6811680bb014402ecaef00bb010402ec41f00bb163402ec56f00bb0cb402ec00700bb19b402ec05d00bf143c576405d801a0176000805d82a60176568805d93d2014e5a4868080a3145c577404195b601060c989528077143c01dc5bf0077014c01dc6810077141c01dc213028d00e656d8039808200e657080398b9600e640d8039903200e6210803988a200e64248039888e00e642b80398f1a2782017cdff005f01bc700402d84e60142010c54b09f9004608480118e4e2b5a002c011000b2b8c002caed000b2b94002c00500430624010c0c90fb9001657680058022001657180058042001601c800595b60016002802d805e00b6016803b884a00ee3f3803b80a200ee571803b95ca00ee221803b8a3200ee286803b877600ee1cc803b82da2aa201ccae500732bb401cc06f0073064c534402d812600b6048802d805a00ea002caed000b0044002cae3000b2bac002c1c9000b0044002cae3000b00e4002c05d000b2b94002c173000b2b64002caed000b2b24002caef000b2bac002c06f000b28e4002c00500bf215c02fc95500bf01dc02fc41f0cd9017656d805d84e60176417805d83262b9201cc03915c9012658f8049803a0a2201ccf370073008401cc01100732b8c01ccaed0073146401ccd3b007300bc01cce810073050401cc74b0073154401cc257007308c401cc0e10073110c01cc3bb007300e4024caeb00933d5c024c9d90093342c024c0c90093291c024cab300931bec024c91100930034024c06f00930004024cf6700932dfc024c081009337fc024cd8500933bd4024c48f00931264024caff00931424024c55f0093365c024c18900930264024c0790093225c024c8c500931484024c7c1009322ac024c07300931efc024cb1f009333f4024cd310093344c024c6c1009334b4024cd9300932bd4024c75d0093363c024c3fd00931d5c024c76300930fec024c77f00930214024c10900930644024c0a500932b64024cdc7009317f4024c22300932a4c024c76d009312cc024c7eb00932154024cafb00933684024c16300931fd4024c74f00930e9c024c76b00932b74024c6e900933924024ce7900931e8c024c04900bb317c02ec0e900bb156402ec68f00bb0f5402ec69300bb1c2402ec36f00bb2c3402ece7500bb1f2402ec79700bb3cbc02ec08700bb14dc1c7404995d601260628049813201260c4804995da01260378049805e012601080498022012657180498a3201260028049897a012608e8049807601260498049849e01260e580498146012626b804985c2012627780498172012623980a080732bbc01cc03900932b6c024c31911f500e65758039802200e65718039804200e60178039810200e6284803995de00e657680398a3200e61dd80398abe00e62a580398a6200e628f8039888600e627c803995b200e6456803995fe00e60008039801a00e606480398b0200e60028039891e00e60638039893200e62c280398bf200e633e80398b5a00e61ce80398ade00e62b58039887a00e60e780398fe200e617c8039957600e656880398072012602488128043008402ec05d00bf017c038cadb00e30144038c7df00e3236403a405f80ba017e0c98ae480bb2b9402ec0c900bb2bb402ec01100bb1f74571402180422baa01dc0df0371008656c80218076008602e802180422bb202ec02f00bb004402ecae300bb2b6c02ec7df00bb2bb402ecae500bb00ac02ec17300bb07b402ecae100bb143402ec0a900bb0e4402ec4e100bb179c568403b84e60142017cae5005f2b54017c1d51221008e07987c880230044572402180de0086186834a80230044010caed004300ec56d40118472004612b8011873e00460088021869e00860178021800a00860ea802195aa00860908021824600860de8021872e0086568802183120086071802182ba00860648021967a0192008caed00230174008cadb00230754008cad500230084008c50f00230204008caeb002325cc008cae10023153c008c05d00232b6c008caeb002300ac008c0210023143c008c4b100230014008cf5700230044011cf6700471074011c0670047223c011c1d500472b54011c08100471a04011c0c9004703ec011c02315b1015e26980578ad221ea010c05d00432b6c010c1d500432b54010c02100af014402bcaeb00af00ac02bcb7900af2b2402bc85700af015c02fc65f00bf02bc02fc0bb15b1008602e802195b6008618d8021831200860ea802195aa0086010805f8472017e12b805f873e017e287805f95d6017e015805f8c3a017e20f805f81de017e51b805f9462017e51a805f8c6e017e094805f95a2017e39b81b280bb00ec57640538a062cba01dc06f0077064c01dc273105d00860108aec805f138c017c1d515a9008601d802195b6008611c802184ae00861cf802183aa008656a8021804200be029802f95b200be192802f95de00be038802f805e2baa029c03b00a72b6c029c1d500a72b54029c22300a7032c029c02f15d5008601d802195b600860ea802195aa008601080538446014e0658052804300ec010cadb00430754010cad50043008402ec02f15d500ee576803b819200ee0c987dc80232b94008c01100770eec01dc03b00bb004402ecaed00bb2b9402ec44300bb0324391403b95b6) (ReplayFast.packedGroup 6 0x11c400fc74b003f154400fc001003f054c00fcad1003f2b8400fcd85003f2b5400fc02d003f003400fc073003f0bfc00fc9e3003f0dd400fc033003f03a400fc3d1003f164400fcc5f003f005c00fc4bd003f194c00fc7b5003f259c00fc55f003f13f400fc659003f122400fc01f15c501ce3a580738aa201ce58f8073803a01ce019837480d33d5c034cf6700d30104034c7c100d31efc034c00700d30624034c19300d32314034c7df00d334ec034cdff00d30644034c18100d32bb4034c02b00d33bd4034c00100d33614034c02900d32b54034c02d00d30034034c10900d30014034c41f00d325ec034c63100d316cc034c63500d32b84034ce5300d31384034c4df00d31324034cd0b00d3054c034c7e700d31f6c034c7e500d32b44034cf3700d30294034cad900d3371c034c47100d31fcc034c74b00d31544034ca4700d32acc034cd9700d31dd4034c76300d3014c034c0f700d301a4039cf2d00e7157c039c7c900e70eec039c3b500e71214039cae300e739fc039caf100e73b94039c20b00e7348c039c26500e7093c039cd3100e707ac039c09300e71b04039ccf500e7364c039ccfd00e71d74039cd1300e71dcc039cd2d00e71dfc039caf500e70214039cd8f00e71d5c039c76d00e72bec039c07100e72b74039c76b00e71d3c039c53d00e73684039c0e900e72c5c62f40719ca601c65708071866e01c61f1807193e601c63a28071914a01c6735807185be01c6194807191e206f2034c19300d337fc034cd8500d300a4034c47100d31d2c034c55100d3291c034cab300d3365c034c77500d31d8c034c19100d30604034cad500d31ed4034c1e700d32c7c034c01d00d333f4034cd3100d300cc034c6c100d30dd4034cd9300d31dac034c75d00d3132c034cadd00d31dcc034c3f900d31dfc034cafb00d30214034c7f500d31ba4034c3a700d339e4034c05f00d314dc034c0b700d33cbc034c3c300d31f24034c81b00d30434034c3170dc1017e0c8805f9576017e587805f8186017e29a805f9c76017e797884a80a73cdc029c00100a7054c029cad100a734ec029c19300a737fc029c19100a70604029cd8500a72b54029cf6700a73d5c029c1cb00a706d4029cb3500a72c2c029c45300a72064029c1c500a7278c029ca8300a70144029cc5f00a70d14029c0e100a7148c029c5290c3d01460168051801a01462af8051876a01461268051841e014610f8aba8083001c020c1890083064c020c8c500831f7c020c19100830604020c001008300b4020c41f00831604020c58d008319b4020c95f008318d4020c15300831f9c020cad100830104028c1b500a32cd4028c57700a3122c3db4041805a01060068041816201061058680800f107c003caef000f0144003c581000f1634003c66d000f1c2c003c95f000f0104003c00700a718d4029c56f00a71384029c00d00a70004029c15300a72b44029c05300bf060402fc19100bf01c402fc05f00d3072c034c07700d301e4034c06900e71514039c7e700e710bc039c38b00e707cc576406995de01a62c08069816201a60398069841601a203bc00100ef054c03bcad100ef003403bcaef00ef251c03bc8d900ef0cb403bcb7900ef02c403bc50f15d9017e028805f95de017e2c0805f883e017e385805f8082017e31a805f8b1a017e2b7805f8cda017e270805f8002017e029805f80e2017e69d805f9b0a017e014805f9eae017e386805f9ece017e3df805f95aa017e4bd805f9ca6017e570805f9a16017e6ff805f88da017e084805f800a017e229805f9032017e62f805f877a017e2d5805f935e017e2a8805f948e017e559805f9b2e017e02f80778fce01de03b807d864a01f656c807d9b8e01f6238807d897e01f63ba807d81d201f66d0807d8ec601f61c3807d822601f63ac807d8faa01f6699807d95be01f62b0807d8ee601f66c9807d95ea01f63bf807d8eaa01f66c7807d9c9601f63b6807d8e9e01f6730807d95f601f63b5807d9c8e01f656e807d9dea256203bc07700f3143c5764077883e01de57780778e1601de020807780be01de3f38077800201de2c680778ade01de40e807780a201de2c08077800e01de31a80778cda01de270807780a601de038807782a601de568807795aa01de006807792be01de456807780e601de4558077966a01de327807781ee01de0348aba80e72bbc039c15500e7131c039c4850aed017e577805f8082017e000805f8b1a017e2b7805f903a017e029805f95aa017e20f805f8e16017e336805f89c2017e2c0805f8c6a017e46c805f8f3e017e075805e80e32b54038c7df00e31cec038c8d900e31e7c038c81d00e320b402fc2c100bf0fa4576405395de014e02080538b1a014e2b780538002014e20f805382a6014e568805395aa014e336805389c2014e029805f8fbe017e04d805f8e7613aa029c05100a7001c029caef00a70104029c58d00a715bc029c00100a7107c029c15300a72b44029c05d00a72b54029c58100a718d4029c95f00a7014c02fcaed00bf0c8c02fc3e900bf15ac02fc50f00bf1fc402fcb3500bf034c02fc43300bf1fdc02fc70f15b101761e3805d811202f2029caef00a70cb4029c32f00a70104029c58d00a715bc029c00100a7107c029c15300a72b44029c00d00a70144029c00700a719b4029c05d00a7))) (q (q (ReplayFast.packedGroup 6 0x37fc01cc7df007334ec01cc8870073075401ccd8500732b5401cc7450073201401cc77900731e4401cc7190073216c01cccf50073342c01cc7c90073070c01cc559019d002e070800b8056002e0ea800b96f2002e3f9800b95c2002e3ed800b8fca002e79b800b9126002e6ff800b911e002e3ef800b9b0a002e56a800b9032002e4fd800b8842002e3a2800b8f22002e3c7800b85be002e38c800b9a16002e01c800b8f92002e32c800a80132b8c004c37f001300ac004c88f00132de4004c1d500132b54004c02d00132bb4004c50f00132b94004c97300132b84004c36300130eac004c4c500130914004c0e1001311c4004c74b00131544004c9af001301f4004ce5300133d5c004c0c900133d9c004c07f00133bd4004ce7f001301e4004cad100133cdc004c893001337fc004c7df001334ec004cd85001300a4004c57b001300ec004cdc700130204004c7eb00132b5c004cda10013001c004c66d0013015c004c70b00131d84004caa700132aac004caa300131384004cd0b00131d8c004ca470013007c004c7d500131dcc004c77f0013392c004ce610013021c004c819001300e4004c74500131de4004c6590013098c004c9490013013c004cc5f001320e4004c1e300130274004c0e90013248c004cafb00131efc004c11900130024047c7fb011f391c047c73f011f1dac047c8ab011f39dc047c6a9011f2b74047c01d011f1e8c047c377011f0da43d7408795da021e015808796f2021e2878087805a021e3ef808780f2021e56880878076021e443808784d6021e42a808782c61a02040c02b0103223c040c89301030754040c81b010309ac040c4950103001c2b3407d95da01f628785e280f3075403cc15300f315bc03cc07900fb0654207407995ca01e6015807996f201e60ea807995d601e6447807995aa01e618880798fbe01e60168079898601e60dc807995c601e6049887280ef2bb403bc18900ef1f7403bc0c915c901c657280719dea057a034cad700d32c1c403405f8c6e017e168820880a716ac029c55100a733f4029cd1300a72ad4029cd3100a70534029c10500a703a40fe402b95da00ae0158aea80932b94024caef00930034024c25300930924024c25100930224024c20d009327a4024c4290093045c024c61700930cac024c0bf1309011e2448047832a011e1a78047872a011e505894480830944020c2fb0bd500165768005883e0016020800580d200162c380058b160016002804790a6011e2b58047897200063a580018aa200060038001831200060c98001918a00065768001805600065bc8001805a00062ad8001890a000677280018ffe00065718001876a000620f800190a600062b18001829200065708001832200060c080018002011e56a80478212011e05280478a9e011e02380499a1601265238048808f0004023c153008f214c023c7df008f2b54023c02d008f1e44023c209008f114c023c819008f0764023c083008d01266e38049831201260c98049918a01263f280498fb60126000804982a6012657680498ad20126015804996f2012679b8049805a01260a480499eae01267b380498f8201263df80498fbe01265bf80499dea0126006804980a60126024805f8106017e127805f834e2c72024c193009337fc024cd85009300a4024cdc7009334ec024cab30093365c024c77500931d8c024c74b00931544024c01f00931dcc024c77f00930214024c18900932314024c19100930604024cad500931ed4024caf1009301cc024c53700931dac024cf2f00932b74024c7c90093017c024c04900e31e3c038c45318bd00160038005831200160c98005918a00165768005805600165bc80059e6e001603480058b0e00167ab80059ece001602080058f8200163df80058fbe001669d80059bfe001600080059b0a00160148005805a0016006800589be0016685800582a60016052800595a2001656c80059b8e001623880058e9600162a88005948e001655980059b2e00163ba80058ec6001600f80058ee600163bf8005810a001600280718f9201c654180719e5e01c67968071966a01c629b80718a6a01c607b8aba803f291c00fcab3003f365c00fc759003f1d7400fcda1003f364c00fc6d7003f1b0400fccfd01f100160c980059bfe0016003800583120016462800595da0016015800589be001605280059b8e0016002801f8212007e0c0801f8322007e3ef801f9a76007e5bc801f805a007e0a4801f80d2007e2c3801f89c2007e269801f9a16007e3ed801f8fca007e56c801f803e01c63b5807195ba01c623880718e9601c62a88071948e01c6000807182a601c656880719e6e01c67ab80719ece01c602080718f8201c63df807196fe01c677a8071801a01c603b807180be01c65a4868080bf2b6402fc47100bf1d2c02fc55100bf1fcc02fcdc700bf2b4402fce5300bf2b8402fcd3b00bf064c02fcdff00bf064402fc18100bf062402fcd8500bf2b5402fc7b500bf079c02fcb1f00bf007402fc1b500bf33f402fcd3100bf00cc02fc6c100bf364c02fc4cb00bf1db402fcafb00bf1ba402fc05f00e3082c038c24f00e327c4038c09300e32b8c038ce7f00e301c403ccee500f33b9c03cc10300f3265403cc10d00f30d1403cc1e10a2901de2cf8077805a01de57680778abe01de24581b6803f) (ReplayFast.packedGroup 6 0x604002cabb000b0014013c0b1004f020c013c60d004f014459a402595d6009657680258ad600962ca80258fe2015a010c07900432b44010c02d0043064402e401d80560076575801d81fe007656b801d80560076016801d96f20076576801d8a1e0076575801d92e60076004801d910e0076447801d8fbe00760ea801d95aa007656c801d8fd600762fe801d80160076571801d807e0076076801d815600762b7801d83720076249801d8b3a0076049801d83960076034801d90fe00763dc824e8017002c57540178056005e5bc801795da005e287801780f2005e56880178fbe005e0168017803a005e2c8801787a2005e00b802195d600860108025804e009615f802589a60096264802584161a02010c02b00432de4010c04d00430f1c010c3b500432bb4010c021004b2bbc012c1d5004b00b4012c50f004b2bac012c973004b00e4012cad9004b0094021c04300d72b8c035c07900d71644035cad100d70f44035c01700d7006c035c0c900d7221c035c88f00d71f7c035c00d00d72aec035caf100d70aec035c44100d710dc035c2f900d703f4035c05700d7100c035c0ed15ad015e015805783aa015e004805795d6015e57680578a1e015e4478057805a015e2b780578c1202ca026c025009b00ac026cb79009b00b4026caed009b143c026caeb009b01e4026c591009b2b44026c3d1009b005c026c01d009b0324026c00d009b156c026c55f009b045c026c057009b134c026c5291575010e1dd87d8804b010c012c02b004b2de4012c02d004b2bb4012c50f004b2bac012c079004b1644012cad1004b0f44012c017004b0074012c7df004b0094026c027009b0afc026c4d3009b1324026c20b0d01009e02b802780d6009e026802795da009e287802780f2009e56880278fbe009e0168027801a009e29580278a82009e2918027816a009e3da8027966a009e12780278ad2009e01384b480af00ac02bcb7900af2bb402bc50f00af00b402bc55b00af157c02bc5231155010e015804396f2010e57680438a1e010e0168043876a010e062855e804b00b4012caed004b2bac012c079004b1644012cad1004b0f44012c017004b006c012c0c9004b0034012cabb004b0174012caf1004b115c012c043004b027c012c2f9004b190c012c441004b0fac012c025026500e6015803981fe2baa010caeb004301e4010c01d004300ac010cb79004300b4010c0390043052c010c02100af2b8c02bc07900af006c02bc03900af00ac02bcb7900af00b402bcaed00af067c02bc05700fb143c03ec51f00fb157c03ec3c700fb16ec03ec7df00fb2b4403ec03b00fb25cc03ec8ad00fb221c03ec1d500fb01f4040c56f010315ac040c67b0103284c040c61901032b0c01f407d805601f6016807d96f201f6576807d8a1e01f628f807d8abe01f62dd807d83aa01f64b9807d8fbe01f603c807d95a201f601d807d95b201f6443807d911e01f6204807d8b1a01f623e807d95ae01f6076861680af2bb402bc59f00af15fc02bc40900af17644c3403980f200e600e8039803600e6015803996f200e6064803995da00e6287803995a200e60168039828e00e645580398ad200e60e680398b6e00e62ec8039896a00e62bf81668013002401ccaeb00171f7c005c02b00172de4005c02d001701e4005cad100170244005c87315c900265758009805600265bc800995da0026287800995ca0026064800980f2002656880098fbe002601680098012002e56c800b81f61a02004caed0013143c004c195001301e4004cad100131f7c004c02d00130024005c0f50ce500267ab800995c600267b380098012002e3e0800b8f7e002e577800b8056002e447800b83aa002e56a800b86c6002e1d5800b898a002e122800b80fa002e016800b96f2002e576800b8a1e002e572800b92e6002e570800b9dea002e1bf800b9cfe002e6e3800b801600e613580398072015e0cc8057897e015e52a805794b6015e54f80578ef2015e3c78057917a248a01cc02b007300b401ccb7900732b8c01ccaed0073143c01ccae5007325cc01cce5300732b8401cc88f0073075401ccad500730d8c01cc3ab0073131401cc9af0073224c01ccdff0073361401cc0290073371c01cc7df007334ec01cc47100731d2c01cc55100730dfc01cc07f007339fc01ccef5007301f401cc2450073002401ccaef00733d5c01ccf6700731f0401cc7bf0073002c01cc4bd0073317c01cc0e900730e1c01cc09700732acc01cc887007300fc01cc113007334cc01ccadf0073366401cc77500731d8c01cc7d50073364c01cc75d00731dcc01cc77f0073392c01cce6100730e9c01cc26b0073038c01cc0e100731fcc01cc0c9007301e401ccad100733cdc01cc00d0073368401cc75500731db401ccafb007300e402bc81d00af12cc02bc05701030fd4040c7c901032a0c040cf2f01033cb4040c71901032a7c040c533010314b4040c535010314dc040c9d701032294040c85501031ac4040cb3501030ca4040c24f010323dc040c08301030224040c81f01032aec040c063020d015e28780578192015e0168057801a015e69280579a46015e58f80578422015e0b180578442015e4b1805793aa015e2b180578c62015e05f80578ad2015e0f48057957629ba01cc0e1007300ac01ccb7900733cdc01cc8930073)) (q (ReplayFast.packedGroup 6 0x76571801d92e60076570801d8a9e007607d8680802f00ac00bc1d5002f2b5400bc0c9002f225400bc31b002f000400bc02d002f269c00bc6a3002f019400bc063002f2bb400bc077002f1d0400bc40f002f143c00bc031002f2b8c00bcaef002f065400bc973002f2b5c00bcae1002f00d400bc047021d002e56c800b95da002e004800b95de002e016800b83aa002e287800b8e82002e558800b8ade080a004c00100132314004c06f15d9001618d800583120016287800589be00164dd800581e218c2001c00100070754001cad5000700b4001cee500073b9c001c10500070024001c00b00072bb4001c06f00070014001cb5900072b94001c0c9000711b4001c46500072bbc001c8c500072bac001c003002f062400bc077002f052400bc351002f2b8c00bcae1002f0be400bc54f002f035409e400583960016576800583aa001656a80058e8a00163a180058e7600165688005802e00160028ad8802f2bb400bc50f002f3b9c00bcee5002f00b400bc00d002f092400bc253002f1a0400bc089002f083400bc46915c900162878005800a005e57280178016005e016801792e62baa002c06f000b0754002cad5000b0024002c105000b0004002c005002f2b9400bc46d002f2bbc00bcaeb002f000c00bc351002f096c00bc067002f27ec56b400388da000e57780038a1e000e77380039dca000e2588002801700ac005cac902fd00261a28009862e0382002c50f000b2b84002c02b000b01bc002c105000b3b9c002c001000b0754002cad5000b00b4002c005001301dc004c88900132b94004cae3001311b4004caef00132bac004caa500130024005c0410017040c005c35100170eac005c7530017019c005cad7001705ec06640098ade00262b580098a2a1892002c06f000b0004002c8c5000b2bbc002c46d15c900065728001802e00061f080018aa20006015800196f2000657680019ece000603c800195a200063f28001912600066ff80018fbe000669d800183aa00066c2800180520006016800180020016577800595d600160038005807600167ab800595ae00166cf800595b200166e380058dae00163d880058ec20016238800599fa001655980058ec6001601980059b2e001630280058ab200163ac80059a66001656f80058ee600166c980058efe00163aa8005810a00163b6800595f6001672680058fea001600280099a16002609d80099b1e00263a780098012002e622800b988e002e3598070801300ac004c893001337fc004cb7900131f7c004caed001301e4004cad100130004004caef001300b4004caeb001300ec004c0070013367c004c1d5001334ec004c01700132b5c004c6d700130014004cd0b00131c34004cf6700133d5c004c7bf00131074004c50f001325cc004c46d00133bd40254005805600165bc80058fbe0016576800580f200165688005800200165778005805a001657580058076001656c800583aa001656a8005800e001656b80058fd6001659280058f2229d2000caed0003143c000c07900032b44000c7df000300b4000caeb00030004002c0050013134c004c4c90013082c340400580020016015800596f200163ef8005805a001657680058a1e001603c800595a200162b18005816a1a02000c02b00032de4000caeb00030074000c0a500032b64000c471000300b4000caed0003143c000c97300032b84000c02100030324000c07900032b44000c7df0003002c000cae300030014000c0250003156c000c563000324a4000c9d5000318c4000c3b5000315bc000c5690003161c000c001001300e4004c009004f10fc013c2d5004f0b14013c2cd004f020c013c24f004f08540f440098012009e03c802795a2009e01580278fb6009e3f28027911e009e0ea802795aa009e06980278c6e009e01e83a4804b00ac012cb79004b2bac012c01d004b0294012cad9004b002c012cae3004b00b4012caed004b143c012c973004b2b84012c021004b0754012cad5004b0324012c009004b01e4012cad1004b223c012c4e1004b009c012c025006f050c01bc0d3006f18dc01bc3a5006f194c01bc037007f067401fc9e1007f06c4363403995da00e6287803980f200e656880398fbe00e60ea803995aa00e60168039839600e659a80398d0200e60778039835200e6069803989ae17aa013caed004f143c013c079004f2b44013c7df004f00b4013cb490d0100960c080258056009644980259bfe00965bc802595d6009600e8025814a00966e3802583aa00966c28025802e00961f080258aa2009656c802588e200960198025870e009604b802582260096699802595be00966c980258fbe009669d802589a6009626f80258ac2009657a80259b1e00963ab80258eda009657d80259a1600967ab80259ece009600280258f8200963df80258016009673f80258052009655980259b3200963ba80258ec600963ae80258ee600963bf8025810a009677a80258042009657680258a1e009603c80259e6e00960168025801a009655d8025961e00961da80258abe009606080258f6a009629a80259cd2009603980259e5e04b2002c02b000b2de4002caeb000b0074002c02d000b2bb4002c50f000b0084002c0c9000b01e4002cad1000b1f7c002c00d000b22b4002c58d000b19b4002c95f000b15bc002c025000b) (q (ReplayFast.packedGroup 6 0x46005801187160046430801195ae00460038aea801b00ac006caeb001b2bb4006c011001b15ac006c56f001b01bc006c00b001b0004006c1d5001b2b54006c02d001b0324006c153001b2b44006c00d002b218400ac7eb002b2d5c00aca4d002b2c5c00ac4bf002b215c00ac0e3002b062400ac339002b080400ac229002b0d0400ac595002b246c00ac017002b233c00aca55002b05cc00acae3002b1cd400ac9fd002b28dc00ac85f002b0b9c344400d80560036008800d8ade00360ea800d82a60036568800d95aa0036064800d95d60036576800d8ad60036564800d80160036000800d95ae003600680158b2a005653e80158636005625e801592aa005638787f6801b2bac006cad7001b1604006c56f001b0754006c153001b2b44006cad5001b0324006c569001b15ac006c06f001b0004006c02d001b003400ac189002b236400ac857002b0c8c00ac055002b19b400ac645002b02b400ac70f002b0b6400ac579002b022c00ac467002b29d400ac667002b02dc00ac4ad002b065c00ac6f7002b2aec00ac1cb14090046576801180de004600580118002004600880158312005642b801590c200562c68ad680231764008caed002301bc008c00b00230004008c1d500230324008c011002b11ec00ac861002b129400ac857002b2b4400ac31b002b03c42d94011802200562c68ad680230324008caed00231f74008caed00230324008c011002b110400ac015003b155402c401195da00463a080119b8e00462ec801180de0046000801180160046430801190ae004618d801183aa004656a801181920046252801195a200464cc80119b3e004623880118e9600462a880119a16004636b801199fa00466898011802200763f5801d8e3e007669d801d98be0076249801d93f6007615b801d9dea00764e1801d8b120076074801d95ea00762ac801d803a007e467801f8942007e00b801f84b2007e06a801f8b6e007e2aa81d0803b39fc00ecae3003b00ac00ecaed003b00bc00ec1d5003b361400ec471003b1d2c00ec551003b291c00ecd33003b2b7c00ecd93003b1d5400ec76d003b2bec00ecab3003b366400ec029003b007c00ec3fd003b1dcc00ec789003b1dfc00ec085003b2b2400ec70d003b3d9c00ecf57003b1efc00ec003003b0a9c00ec0e7003b1fec00ecaf90221005e0ea801795aa005e03180178ef6005e0978017821626b2008c1d500232b54008c0c900231764008c00100232bb4008c06f00230704008c0e3002312f4008c31100232b44008c58d00232b5c008c86100231fac008c5f70023215c008c0d900231674008c333002308a4008c3410023110c008c44100232954008c85b00232b8c008c8cf0023018c008c12f0023042c008c9ad00230b1c008c75b0023127c008c5e50023227406d400b8016004600880178e822b62005c00b002f005c00ec02b003b075400ecad5003b032400ec311003b2b4400ecad9003b00b400ecaef003b2b2400ecaeb003b2bb400ec0fb004100460058011802e0046015801183aa004656a801181920046188801195a2004656c8011805a0046008801d95de0076564801d95da0076575801d81f60082008c01d002300ac008c1d500233614008c02900233724008cad9002323f4008c00b0023005c008cd3b00230114008cd9700231dd4008cad500230324008c31100232b44008c4bd0023317c008c3450023038c008cef50023000c008c00100230094008cac9002305cc008caeb00233d5c008caed00233d9c008c70d00232b8c008ce7f0023125c008c56b00231efc008c02f00231654008cd0b002317d4008c011004f29f4013c763004f1d2c013c0e9004f2b5c013cd9f004f1544013c387004f0464013c6d7004f1814013c7b1004f1d64013c76b004f1564013cd33004f078c013c773004f2b74013c28f004f2bec013c77f004f0dbc013c7f5004f1ba4013ce49004f0214013ce75004f0e9c013ce79004f1694013c415004f0444013c35f004f1fec013c3bd004f233c013c357004f018c4e340258016009600b802583aa009656a802586220096568802595b20096016802595da009601d8aea804300b4350401d801600760ea801d95aa0076188801d95da007656c801d83120076004801d95de0076016801d95a200760ea801d8002007646c801d95aa0076575801d8a1e0076068806c802f075400bcad5002f002c00bc345002f1cec00bc017003b15bc00ec81d003b12cc00ecaed003b0074010c0c90043038c010caeb00430804010c13f00c9007656c801d80de0076000801d8012007642b801d95de007632f801d8b7e007606b801d860a0076382801d95c6007611b801d869e0076558801d93a600760de801d8882023200bcaed002f2b6400bc001002f01bc00bcaeb002f005c00ec009003b215c00ecaef003b197c00ec1ad003b056c00ec2370315005e575801783aa005e56a80178192005e005801781c6005e1008017827e0192005c02b0017002c00bc017003b2bac00ecac9003b2b6400ec189003b0f4c00ecaed003b2bbc00ec5bf003b075400ecad5003b00b400ec50f003b1d0400ec507003b2d6400ecb53003b277c00ec1cb003b2b4400ec433003b15f4024401795d6005e005801783aa005e56c8017802e007656a801d81920076016801d95da007603b801d8a1e) (ReplayFast.packedGroup 6 0x57280018006000600084e4800709cc001cadb00032b94000c02b00030754000cd85000300a4000cad5000300b4000cef50003002c000c47100031d2c000c5510003001c000caef00031f04000cb7f00032b24000c00900032bac000c14900033d5c000caed00033d9c000c31b00032b84000ce5300031efc000c02f0003143c000cc5f00030014000cdc700030004001c6a30007342c001ca4700070034001cad70007367c001c6d700071fac001c761000733f4001c5fd00071d8c001cd13000734cc001cadf00070f74001cd990007364c001c75900071d54001c77300071db4001c77f00072bec001c0850007000c007cadd001f1dac007c74f001f363c007c13b001f1564007c0e9001f0184007c07f001f0544007c17b0219000e01580039592000e004800380ee000e73f800395c6000e79b80038006003e0ea800f95aa003e00780118e3600461a28011862e0046114801181ba00460cc80118f92004654f8f2e801f00ac007cac9001f0024007c077001f39fc007cae3001f3cdc007c003001f0754007cad5001f1cc4007c745066d0036003800d95de0036575800d80120036000800d8d460036576800d8a1e0062000c0050003371c000c02b00030754000cad50003001c000caef00032b24000c009000301dc000cae3000300b4000c00b00032bac000c14900032b84000c54f00030c6c000cc5f0003107c000caed000300bc000c7c100033d9c000cf5700031efc000c18900032dfc000c47100031d2c000c55100033bd4000cd85000300a4000c07b000315ac000c109000329f4000c0e9000310dc000c3870003044c000c69b0003025c000cd3300032b7c000c3dd00033664000cd9300031dd4000c75d00031d8c000c77300031dfc000c08500030034000cda100030004007cd0b001f137c007c05f0b61000609280019cd2000623880018012000618d800198be00060748001805600060ea8001959200062b780018fe60006000800f95d6003e576800f8ad2003e56a800f80ee003e571800f805a003e0a4800f95c2003e2a7800f9cfe003e017800f9ca6003e0c4800f9e6e003e7b3800f9eae003e3a5800f8aa2003e001800f9b0a003e0078011888a004639d80118e8a004669d80118bf6008a007c125001f39a4007c02f001f00b4007c1d5001f1384007c9d7001f0afc007c04f001f2524007c05303350036002800d80560036003800d95de0036564800d80120036576800d83aa00362b7800d95aa003603b800d95c60036016800d80160036000800d95d600360a4800d95c200362a7800d863600360c4800d8bc20036563800d939a071a002c02b000b0754002cad5000b001c002caef000b2b24002c009000b01dc002cae3000b00b4002c00b000b0004002caeb000b0524002cae1000b153c002c41f000b2bb4002c50f000b2254002c189000b3d9c002cf57000b3bd4002c003000b12c4002c005001b26ec006c9c3001b019c006cad7001b1fac006c00d001f141c007c5eb001f274c007ca75001f029c5ab400d805a003617d800d85e2003603a8020800f0034003c0070b190036003800d805600360ea800d95aa0036006800f8192003e005800f88e2003e3a5800f8aa2003e77a800f8002003e6c2800f8052003e016800f95ae003e6cf800f8dae003e430800f8fd6003e3d8800f99fa003e576800f805e003e037800f8382003e42b800f9ece003e2ec800f8e82003e0c4800f8636003e199800f9b8e003e030800f98be003e3b0800f81d2003e3b1800f8c0a003e2ac800f9a66003e56f800f87ba003e6cc800f9b26003e3ac800f8eaa003e3b9800f8eda003e3bf800f95f6003e042800f9c9a003e3fa800f9eae003e008800f8332003e114800f8e3e003e69d800f8946003e592800f95c2003e685800f801e0562008caed0023001c008c02b002310d4008c59d00231104008cf5700230034008cf6700232a8c008c41d002300bc008c7410023371c008cd9f0023002c008c47100231d2c008c55100232b5c008c7b100231b5c008ccfd00230754008c5d900232184008c001002301bc008c85700230184008c31b0023317c008c0e900231814008cd3300230f74008cadf00233664008c75900231dcc008c77f00233614008cd9300231d54008c76d00232bec008c7f500233934008c02900231d84008c76300230214008c559002301dc008ce7f00232b8c008c33300230624008c1c100231294008c0c900233bd4008c003002300b4008c4a300232c94008cae10023394c008c0130023342c008c01b00231624008c15900230744008c2e5002334ec008c04700b5001e5768007801a001e2b780078016001e0ea8007800e004656b8011896e004669d801195aa004625f80118e8a004658b801198be00463f58011821a00460a9801195a200460088015958e005643080159b3e0056064801588e200563a580158aa2005677a80158006005600080159b0a00560168015805e005603780158fba005642b80159ece005657180159cfe005657580158ad600562b48015892e005601d80159eae005639380159292005668580159b8e005603d8015822a1072003c011000f0324003caed000f1654003caeb000f15bc003caed000f01bc003c1d5000f054c003cad1000f0004003c56b000f019c00340118312004600480118002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1100000100000000110002000000000100020000000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000100000000110002000000000100020000000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1100000100000000110002000000000100020000000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 113, 128, 169, 184, 188, 224, 248, 252] 0x1100000100000000110002000000000100020000000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
