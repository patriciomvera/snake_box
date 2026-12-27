import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf21d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdfdb836e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x111e1c436)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x6a054)) (.fork (leaf 0x15e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfb5ef25c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc4581300)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f65727a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2022043c871) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xeb5cf252)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11a804)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11f637270)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x10760740c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x123816)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13ae6e4da)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1288a0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11762744c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x12222408809)) (.fork (leaf 0x13625449883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x101dfc260)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xcbd9031e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13f8ce)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x12c8a8)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbcd722e2)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x126e46274)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xda19426845)) (.fork (leaf 0x1b22644b889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10d613266)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12589a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x140e7a284)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 29 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d42a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe2dbe37a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13a2544681d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x114e2226a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2402803004003004)) (.fork (leaf 0x16224447889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfedf625e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13365f27c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x102145) (leaf 0x12b826)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xb7d68236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12363f272)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10a60d418)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x124818)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13de74282)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021e434859) (leaf 0x14d693524))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe7dc8250)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc6b8d3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11b62f26e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x131832)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x122814)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf75e725a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc0d7a2f2)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13c848)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10fe18268)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdd5b324a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 4 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ea1d439865) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10b13d) (leaf 0xe0dba372)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x13a26c4681d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2026a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfc5f13e0)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc658523e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13165b27a)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xed5d3254)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb5d64234)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12163b272)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd55a3246)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13be704de)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe6dc6250)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba354668c5)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13783e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1a62cc49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x102dfe3fa)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xcdd94242)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13766727e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023c460881)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x107147) (leaf 0xf55e3258)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128e4a276)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x20238440861)) (.fork (leaf 0x1722844c889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10e615266)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x141e7c4f6)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe3dc037e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13683c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11620c05803)) (.fork (leaf 0x1a224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xffdf83ee)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc9d8c240)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13466127c)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x110a1f)) (.fork (leaf 0x19226444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb9d6c236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x125643274)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x110197) (leaf 0x1518f2))) (.fork (.fork (leaf 0x101153) (leaf 0x1338b6)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd8daa248)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13f677282)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x104a07) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe95cb252)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1388c0)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x105e04406)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd1d9c244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x139e6c280)) (leaf 0x1181e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x5b036)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf95eb25a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc2d7e23c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762744d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x110e1a432)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdedb624c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144e82502)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 3 (by decide))⟩,(bitC h 48 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc32855) (leaf 0x146685508))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xe05b9370)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1422744d895) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1358ba)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x72064)) (.fork (leaf 0x15e27c4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf025c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x11f80e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13065927a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12a8a4)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb4d62234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x139842)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb615429843) (leaf 0x108e0a264)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13b66f4dc)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe65c5250)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1be2844f89b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15222414809)) (.fork (leaf 0x13625c49883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1025fd3f8)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x121892)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x136e6627e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023fc60881)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x104147) (leaf 0xf45e1258)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbdd742e6)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xde19c27847)) (.fork (leaf 0x1722644a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10de14266)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdbdb024a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x14167b4f4)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 15 4 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe35bf37c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11562326a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224446889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xff5f725e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120810)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x133e6027c)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x19224444809) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x10c145) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xb8d6a236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x13a8c4)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ae0e41a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd7da8248)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13e675282)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x129822)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb0d5a2b2)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11c63126e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x105603262)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd0d9a244)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140850)) (leaf 0x3c43a8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4e01c)) (.fork (leaf 0x19a2744888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf85e925a)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11e80c)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023f44087d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x110619430)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12681c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286)) (leaf 0x1ee3d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [122, 123, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ea1d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe25bd24e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11462126a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2102202402803004)) (.fork (leaf 0x12223c46889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12f82e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758723e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13e8cc)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee5d53a8)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb6d66234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12263d272)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150870))) (.fork (.fork (leaf 0xe615429843) (leaf 0x109e0c416)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd5da4346)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1418d2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe75c7250)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8d3)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xced96242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x137e6827e)) (leaf 0x2023846f8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x5)) (.fork (leaf 0x15a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12d82a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbfd782ee)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x129e4c276)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xde1ac33863)) (.fork (leaf 0x1b22e44c889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x134838)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdcdb224a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x14267d4f8)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe45c1380)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x116e2626c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14620c11803)) (.fork (leaf 0x1a22c448889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x130830)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xcad8e240)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x134e6227c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf25dd256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbbd702de)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x125e44274)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x10ce12266)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd9dac248)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x142854)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 26 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca12422843) (leaf 0xea5cd252)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb2d5e2ba)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11e635270)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xba16c0e81b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x106e06262)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13a66d4d8)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x6604c)) (.fork (leaf 0x19a2b44680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12e8ac)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc357f2fc)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12de54278)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdf5b736c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683504)) (leaf 0x1ea3cc718b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63dc798e3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685286))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe05b924c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544e895)) (.fork (leaf 0x10f19b) (leaf 0x185703604))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13583a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x6d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xc4d82302)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12fe5827a)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x20220430841) (leaf 0x14785e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb4561234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11fe38270)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x106151) (leaf 0x1328b4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x123896)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x10716d) (leaf 0x13b66f280)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe5dc4250)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x117e2826c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1322240c809)) (.fork (leaf 0x16625449883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x121812)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13666527e)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623c45883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x101147) (leaf 0xf3de0258)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbd5732e4)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13b846)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xea1942a845)) (.fork (leaf 0x1422644a889) (leaf 0x152874))) (.fork (.fork (leaf 0xba15422815) (leaf 0x10d613424)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xdb5af24a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b284)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe35bf24e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2744a81d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114e22442)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfedf63ea)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc8589310)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13365f4bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x103145) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb8569236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13a844)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10ae0e264)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x124898)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13de744e6)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e434839) (leaf 0x14685c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe7dc838e)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738e3)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11be3026e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744c895) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x122894)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1386694d0)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x87)) (.fork (leaf 0x15a2744888d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf7de825a)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xc157b2f4)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c8c8)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023e440879)) (.fork (leaf 0x13e2744d88b) (leaf 0x154878))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x110619268)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdd5b3364)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc69873)) (.fork (leaf 0xea1cc2a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12789e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2744d81d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x79072)) (.fork (leaf 0x11018f) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfcdf225c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc6d8623e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e84c)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xeddd4254)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb6565234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121e3c272)) (leaf 0x1ae34c61853)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x109e0c264)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd5da4246)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x141852)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 97, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe6dc638a)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee39c6b8c7)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1378be)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x13a2340e80d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1035ff260)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xce595242)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1376674cc)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x20238460881)) (.fork (leaf 0x15a2444688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf5de4258)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12964b276)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22844c889) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10e615428)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdc5b1360)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x14267d284)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe45c124e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1368bc)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x12620c09803)) (.fork (leaf 0x16228448889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1005f93f0)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xca58d240)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1346614c0)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1922a444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf1ddc256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba56d236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xea19431845) (leaf 0x125643484)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xee1cc1b833)) (.fork (leaf 0x13225c4a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x108153) (leaf 0x10c611266)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13f6774ec)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe9dcc252)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb255d2b8)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11de34270)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2744a815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe214427811) (leaf 0x106605262)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd1d9c336)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d280)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x5d03a)) (.fork (leaf 0x15a2744680d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12e82c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc357f23c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12d653278)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762744d81b) (leaf 0x15587a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11161b268)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdf5b724c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683286)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc59873)) (.fork (leaf 0xea1cc32835) (leaf 0x144858))) (.fork (.fork (leaf 0x10213d) (leaf 0xe0dba24c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4f897)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11361f26a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x73066)) (.fork (leaf 0x13e23c4580f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f88e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xecdd2254)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb5563234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1398c2)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10960b264)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd4da2246)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13be70280)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe65c5388)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc5d8b3)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x118e2a26c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19222424809)) (.fork (leaf 0x16625c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x102dfe260)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xcd593242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x136e664ca)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023e460881)) (.fork (leaf 0x1962ac45883) (leaf 0x159eac556))) (.fork (.fork (leaf 0x105147) (leaf 0xf4de2258)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x11d80a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x128649276)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba16c2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10de14426)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdbdb035e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x141e7c284)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14968b514))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe3dc024e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1622bc568ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b3))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x115623444)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde14427847) (leaf 0xff5f73ec)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x120890)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133e604be)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x10ea1b)) (.fork (leaf 0x15226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf0dda256)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xb956b236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd219431845) (leaf 0x124e42274)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xea1cc1a833)) (.fork (leaf 0x10d197) (leaf 0x151872))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x133836)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd85a9248)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13ee76282)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x102a03) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1298a2)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb155b2b4)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x138840)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc214427811) (leaf 0x105e04262)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd159b244)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1408d0)) (leaf 0x10d1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x5602c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf8dea25a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11e88c)) (leaf 0x1171a5)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12c651278)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x110e1a268)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12689c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82286)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 48 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d432835) (leaf 0x148689510))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe2dbe24e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114621440)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x610a212422843084)) (.fork (leaf 0x14224447889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfe5f525e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758730c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x132e5e27c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x11b806)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x122e3e272)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10a60d264)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xd65a5348)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13d673282)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d46a875)) (.fork (leaf 0x106a0b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe75c738c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x103e003fe)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xcf597242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e684ce)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x85)) (.fork (leaf 0x19a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12d8aa)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xc05792f0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a64d276)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xee1cc33863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1348b8)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb2362)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x142e7e284)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [126, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x1458da))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x128820)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11762726c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18620c21803)) (.fork (leaf 0x340580a012223846010) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1308b0)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcb58f240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x134e624c2)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x13623445883) (leaf 0x149862))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12c828)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbc5712e0)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x126645274)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20230440841)) (.fork (leaf 0x1722644b889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10ce12422)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x1428d4)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xeadce252)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb355f2bc)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11ee36270)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10e195) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x107607262)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd2d9e33a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13ae6e280)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x6704e)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc3d802fe)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x13d84a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d88b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x111e1c268)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdfdb824c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x145e84286)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bae7458a3e9dd33a2c51e4ee79d1628ea772ce8b14713b8e7568a309dc33a644ed4edf9d32276276ece9913ad3b6e74c89d49db33a944dc4e9f9d3e26a276bce9f134d3a86750899a9d2b3a844cc4dd79316375c74a897c9dab375c4bc4ed390de15c2768c87309a93b3e43784bc9d9b21cc2444ecb90e20982764c87100f53b1e18888829d8b092c4424ec3904e12e43214ec1879a0f5c4438ebf8afe177a75ec5e30ade171275dcb630dfe2d9275ccb451cea2d1a75bc879043e16243274eb590fa0a2c6a582909d6721dc2e288f90b853ac64d889b31d2312ec03788809d1728d47398a369d1b29445298e9b8b16163443c812b110d3a5e5368a6f1d2716ac43b4e8f94be39ec5304e9d89f602d443d4eab9442287c4fa88c513ed3abe06e8a0a9d5b3ab450d8a0b1d463ab47538e9914363abc4e589db13da3ab474c8ea514363abc50e8a03140a27d44fb89e913b23aac4e44ea393be230c4f04eaf9416270445b89c29d5b3ab47578e9913ba3a9c4e78ea3137e3a7c4d78e9d1d1e3a4c74b8e9b1d1a3a2c6918d21127d3a2e745894c9d1b3a344ad4e9b9d36259274bce9712e53a4e74989829d1f3a3c4c94e9d9d3a2682757ce991d4e3a9474f8ea113e227cc4ef89e113b6272c4e689c1137626a44cd8eaf1d2a3a444bd897d12ee25ac6ec89689d5f262c06f89849d5b3a647538ea5140e28244fa89f71d5227b44ed89cd1d5726e44d888b313653aa64fb89f513be22fc4f04dd79bae259c73789689baf3a444b54e9993a239e44e94ea79d4a3a8c4de4ea59d4a3a9c74c8e951d2226344c7898712f625f44bb896b1bae25a2753cea113393a9674f89aa9d473a8c7508e9d133d3a8e74f89ac9d43265473b89969d3f268c73889a49d3b3a3c74c89909d1f3a4c74789809d273a5c74989709d2f3a6c74b89629d373a6c74e8d211a3e24f274ece8b12953a6e74689589d333a3c74a897e9d1f3a4c747896e9d273a5c74989609d2f3a5c74c8d1f1a3a24ea74cce8b12913a5e74689569d2b3a3c748896c9d1f3a4c747895e9d273a4c74a8d1d1a3624e274ace8b128d3a4e74689549d233a3c4ae8e911d26346468b89349d273a2c4a14e919d1a2542747ce8f1d22346c68c89369d233a2c4a24e8f92a63a36438894e9d1721b44a04e89801223dc0054e87801223d40054e85801223cc0054e83801223c40054e81801223a40054e7f8012237c0054e7d800a229c0034e7b800a22940034e79800a228c0034e77800a22840034e758002227c0014e73800222740014e718002226c0014e6f800222640014e6d90e621bc4494e6b90e221b44484e6990de21cc4474e6790da21c44464e65801621ac0044e63801621a40044e618016219c0044e5f801621940044e5d90c2002a72dc85f0015396642d800a9caf1fc40054e558f5e002a729c7ad001539463d5800a9c9f1c4c0034e4d8e22001a725c70f000d392638680069c8f1c2c0034e458e12001a721c707000d390638280069c7f1c0c0034e3d8e02001a71dc6eb000538e637480029c6f1b9c0014e358dca000a719c6e3000538c636f800a9c5f16840034e2d8b3e001a715c59d000d38a62cd80069c4f16640034e258b2e001a711c595000d38862c980069c3f16440034e1d8b1e001a70dc567000538662b280029c2f158c0014e158ac2000a709c55f0005384627680069c1f13ac0034e0d89d2001a705c4e7000d382627280069c0f138c0034e0589c2001a701c4df000d380626e80069bff136c0034dfd8952000a6fdc4a7000537e625280029bef128c0014df58942000a6f9c49d000d37c624d80069bdf12640034ded892e001a6f5c495000d37a624980069bcf12440034de5891e001a6f1c48d000d378623380029bbf11940014ddd88c6000a6edc4610005376622f80029baf11740014dd5800e116c0024dd3800e11640024dd1800e115c0024dcf800e11540024dcd800e114c0024dcb800e11440024dc98006113c0004dc7800611340004dc58006112c0004dc3800611240004dc18006111c0004dbf800611140004dbd8012110c0054dbb801211040054db9887600226dbc433001136d621880089b670f840044db187be00226d7c333001136b619880089b570cbc0044da9865a00226d3c27b0009369613c80049b4709dc0024da184ea00126cfc2730009367613880049b3709bc0024d9984da00126cbc26b0009365611c80009b2708dc0004d91846a00026c7c2330001363611880009b1708b40044d89845600226c3c13f0009361609e80049b0704ec0024d81827200126bfc137000935f609a80049af704cc0024d79826200126bbc12f000935d609680049ae704440004d71821e00026b7c10d000135b604880049ad7023c0024d69811a00126b3c08b0009359604480049ac7021c0024d61810a00126afc0830009357604080049ab701840004d5980be00026abc05d0001355602d80009aa701640004d5180ae00026a7c0550009353602980049a9701440024d49809e00126a3c04d0009351601580009a8700a40004d41804e000269fc025000134f60028023000d34ee0028021000d34e6002801f000d34de002801d000d34d6002801b000d34ce0028019000d34c60008017000534be0008015000534b60008013000534ae0008011000534a6000800f0005349e000800d0005) (ReplayFast.packedGroup 6 0x3f140758875006221f47c18d4310ee3d047c48e77203140b65518ab6a0572bb40e38aeea0531bd473650278dfe3d9280cce47107e3fa481289071bfe40643ba5025907e1dbc37f8f64a04720fc3a490218df6407e3ba89070edd407643f83231105406e43d85a70d4940667eb8e6ca02f22241a583cd1f1540563188f5f038e062c205840d20271da44404e399c72222a807c8870b0a385c8078fe69c2b1fbc7f14df79bee38547344e399c720cfc4424e3991160fcc1fc82c7110220bc3b44f6f867e3dba719c87d1c6638e4391501190f21b4c265861d1f49403e3f78fe31109403643a8e0d1c12145a805c1e910f540261d188949f9f21e443b8fab1f9e19527bacf75110d3f8e7f18888a00721dc2e785d10b813f8e1d588eb075d3f4e44483cd1fa53b061ea8ec09eeb20fc37c8f750f9616147cd4f8b87562222803cccd1d06333a7bac887107e1be47a78775099a3dd479b87d49e831ac435e8f4110f623640f44f759c0a3dd27c7cc9919361f843f18e6c9f0f08840764fc590ee00c443e8d491a96350c69f8d411cde3f147ae887f1eca3da414e88870fde1bfc7c38f9511163e3c6a08d3f1a923f147fe8d43200e350c43b803110fa3e1c44487e9075a3e544458f130fce1f947e28d4b1a7e3d947b488870dfe21fc14e87ef1f16350401788751f0600cc73b8fd91c0e15242a58fe30f961f542bf8e6d1c9e400a803c8b51fb53e3e43c90011f1d3e1e7c38d411a86401c6a08d3f1a923f147fe8d4b1ed2221c7b28f8b005e21d4018887d1f0621dc0198e770d62169c7ec8e251c8e400c4458d3f1a963f147b488871eba350444182f505aa14bc79e5007916a3f6a7cbc6b11f2d401673686f50ed1400e6a086ff1eba220c17a8ff911021d1c41f876ea0031b4c36b80e69fff0ce44424ffd916a039a7fdc819124e207a7fcc88305f2239c17a4f8b9a8200bc018887d1f8a21dc6a480331a8634fc7c588b51f0d3e567ca88889f0f3d747e28d4b1a6e34cc69f8d2b1a4e3e1a7c7c879110e16244208fa51f1e1f2a7fbcbd917dd3b266288e8118a53f966778fe49f0f3e1c7644ff58436039a7f9cf270edd3fc632b88789fdf0cfc1fa4fed9f963eac7ef4f879f0e01fc1ee82689fd721fc1ea829c9fd31d3c7c84fe79fae3f747ef4fb19f6233e27f2cfb119ed3f067e088809e9716942c28f4a9fc720e441988969f870ce47e14fe18da61b2c36d8f5910f13f7e3e888869fbb21f47248e4d0e413f6e43d81eb11aa3db27ecc8750d6213d428d4fd790fa38f471f87209fab09344424fd3866e0eaa712c8770b8238942df4fcb9f9621da7e8c8870f9a24cc3e84e479c16391a7e7ce2b1c4e16f2723ce471cd93eae7d588769f4b3e9443c4f799ef221d27e6c4f109553f2e7168e290b793f2617b88829ef33de47ce8f971f11391e43e8e471c961c827e3c40b07ed3f1643f832311053f0e44584251edd3e8e4248fa29f830b9c47182e89c8f382c7234fbf90ee178c2b585c69f7b169c3608fbb8bca177a7dcc5e50bd2225a7dbcc99072e326a7dacce3082e33927d9c5e50dc13ec66798e8519e93ebe2c487ca9f5b1b4c7d24f8b9f1621d27d5ce1d1c3e16f27d4c6210c3e39a27d3cf3710293e964208fa38b1219327cdc74d1f353e8634f89270d493e7e30e861b1cd13e267c488749f3b21d435884f50a313d6643d81791ed93e2e7c18f8b0d623d627cdc7491cd13e6643c8657124a193a7cbc87b0d7a05bc0f44f958fd2221419f83ac9f27175c48b85d89f230bd44414f8f8c3a3cda7c6ce6d0dea1c827c5c87b10ea07ac07386bd1f13146448585169f0f3d947b48ecb9d963e1637f88869f071e947c0c2f911053d0643d86bd1e813dfe43b85bf122e16f27adcf5b10f13df641a883b112d3dee1b788e306e13dbe44581671edd3de6441879d0f4a220416382f69c8f391c7364f778ee624c43b64f759c9e39b27b9caed03962bba7aac7e91eaa22127b8c1eb10f53ca679488809edf101c1fc4f6d83ce21ea7b5c8790c2e21043264f6990fe3d94472829c9ecf21fc3f7829c9ecb0a8443f4f638c2e222a7b0ce8508693d7e08d88849ebb01e426988789eb7185c7a64f59910621d407382f909ea1e9428c4f5790f2134c7644f55866e0ec27a9c88506d60dcc6c083931cd53d4643b84770bce171a7a7c76b1c821dc27a6c879108619327a5ce730c2215b42b44f4982520e027a3c5f90bfe3c9a7a2c87b03f205bc0f64f438b0a175a7a0c16103e13cfe37d876a9e7b1dcc49587709e7720fc39e876a9e7316947904f378f621ecc7344f35907e222a799c51d10e93cc621283f29e5f10a442788789e4f1de47934f2d91060c3c17b8f2b85a20b4c7334f299e1e1d94793c77d1cd93c9629088749e47176c78f888706960f441d94f218b0a1ecc2b44f1f8bc224542ed4f1d884a109c3294f1b81e203cc7354f199062209c1fc4f178e761cfc7344f1590f206f446581b89e270d144424f11861e21d2787c8810ec2391c3b24f0d85920b147334f0b859e0b347334f0987ae0eca783c2a7055a39aa782cd151a493ae675c8b509e073ae45a74f019d722d3277fceb916953bf675c8b489d1f3a3c5354efb9d1e29a277cce8f14cd3bde7478a649deb3a3c5314e8d9d1a2972779ce8d14b53bc67468a589ddf3a3452b4eed9d1a2952745ce8b1481)) (q (ReplayFast.packedGroup 6 0x15345058a0f13f6426c4ef8e9d13c13a8e07c88749d3f02a444150d1a1a23a7c5058ea321de4344876909b13fa278c76d90871d623b5c74a90971daa25d44558976a1df434443a89f713f643b484d4ea393ea27ec751909aa1db277c04e89e0a1d7058410b81f29a83301c6a08c08a1d321ec34e891b0d41439e44588410c2e419a872c0b1015a399a871c3151f0143863018f269fb321d423c8fd8a1bf2a742f58a9ea1bb0d0c73350db9d1210fa86cc875013603dc0694ebf8bc63afa70fcf1f1c3e179c73650d78f161e4444b50d58762222284bd09713113a7e74f8a129f6b3ed467450d39f6a339a868ce9f14293ac675889b4a10f421c4e250cf8e4a21f2866c18d11920642865cbb5055e2eda840ce7105924202864caed0cbe2bba863cc070efe3022862c8831e1a0c2c17e50c38d96120c2f050c196563aa459450bf95f62bf45768aef15c2237456c50bd8c9a21e285dc88305ea22f417f50b9851e21f285bc25b071542d6365869aa1671aac34e50b187ae21fa857c87d052222a414750ad9e560ff2855c879037642341c48d61208942a605981f2a14f2214124841506d542963bd8777112d3cc639e87411e62222a851c87501b222a406a50a19036427e39e8880a13b21e40df81ba9dc7220c181831d05fd3abe43c84d11e993aa6367821f10f53a660c0817f1ccd3a9e2c485d69d4b3d7c80a4ead85da1dfc4404edf853e21fa770c885067e0ef41b54e8b870a221a746ce6f08d13a3e43c85810cb619427d6cfad10f1375e5da82bf176d426684c8dd71d1e3a347758a4f1d163b8476f8ead1d4a3a9c74c8a31143e28cc4ef8ea91d5e27844ef8a21143e26c44d980bb0a0a21d2757c9b9139a3abc4ef8a1f01b62702757c9db139227644f78a031d5e285a76fcedf13d23b8c75589fe9dc33b8c7558ee1140628647568a329baf3a5c53c509994f62a2a750ce9714ed3bae7758ea11d3e286484c8ee114093a865178e9f1426282c5168a21118e287a74fd099140227fc754909b9dba279284ccedd1dbe27aa76ecedd2132426c74f8ea1212e375a84dceb1136d426684389c6a12f26147f38986a12b2cdc73f8b38a1272dc473e8b72a123220c6218327188941864428cb91c6632ea7dac8851f6a33948308ce29f6b3ed44454ed99a0a3a1c683508f9a1a3a246874ee19dbe27bc77090871d4e272a76fcedf211e3ac476c508fa10e2722758c9b11d6221d403689b29d7721fc5b28b631d76097c443508d836a21e2845c8790b121b1c32a508995da0774577508793823d744e15085943e2884841c5590aa639b27b5c8790b121b1c7b5508180ce018a83fc46d0a3141f673c8e6aa0f711cc2e350798afe177283bc79b0f2a225a7a0c87506220c247a08f32a0eb32641ce8c9aa0e713cc2368468a0e313c42798e68a0df32641cc8c9aa0db176c70f8df31cd941ae4409069125e1d9a834c75f1101387e2eb8e1f0bb5419e4458815125e2072832c1bd10f1418e44483cd076541862048884a0bf170443b505d861e21f282dc0450535416616a8882a0af151c7365055910602cc19182f8a0a7058c0b28e66a0a321f41488eb5110a0dcc1b58da51b0239aa827c88301660be2826c6b510ed412e28f8874a09310440e2818ca08f0594031504587260e547355043813e028c733504186a60d44733503f90fe0a7c45782a2a07b1cc439c8e6c9af3221c6bc8d87070d40ee783828ca0731d844405037880a0cfc1fe5035836a06e46bc9033838639aa818c87b0d4614e434e4fb38f1e1e4c7364e398be6225a80ac18b1162063a719c3bf111137de1d688889fcf012c43f4f139e260eb2807ce6d1cfa3c6a7f0caed039a2bba817cbdd0ea22f7a812c55b0aba225a7f6c4af0a313f2e30085ff112d3eae2c28e689a7f21ec3588d3e9f6b338c6728fb5105222027bcc6650cc2225a7b3c589110d407643d86c90c2e1a827e2c6b10d3935063c387831cd934fe43d85a709ea1b2c7d04f998fae1f7444b500d90ea40347cc8dff1c02145a6a5c877006221f401788751a92352c0198e771a8634fc6a08e6f1f8a40740758f6711163e547cb887f1eca3da414e88870fde1bfc7bc8fab1f9638947f687cd0b4e2214812887b080e05bc8174f7990ea21f47c1887711163e5c7bc8f75110e3e547bf8fe11c8e39b48078fe71d36162443c81671bee21e443e8f831fba221c748888b1c661bbc3918721202a38ec397872d11121f544418429036e06d471c8d89106e211c44b85491f6537de73484af1ff222027f3cfdd110e222c7f38df710fa3f9c3778e3b0e4537de3e68e691bee13c4257901b110205bc2059025205f0fe4214884d10f140961aa88889eeb21d425a8ff911013d0625a88809ecf34fc80e8d4b1ed240746a58d3f110e3d9c73788871e82350469f8d491f8a407407590111e6e21e42c488411a961f2c37f8f64a0330a7443f4f419a8234fc80e802f10ea00c443e8d43006621dc6a58f4110fe3d947b4829d110e1fbc37f90190afe3f447e587e911120eb4789883f0f95406680e8d4b1a7e3d947b488870dfe21fc14e87ef005e00cc6a08d491f8a03ac43a803110fa3e0c6a188771e823e2473b8e6f20321fa444483ad1e26221c7f4883f0faa3dd47058dff20493dd67368f751c9e241c8125019a03a352c69f8f69110e00bc0198d411a92) (ReplayFast.packedGroup 6 0x2f4a75dcebb23922ef275dd0c11d762e9a860d0c11dfe3be477e8b5aa18343045c94effa38a3bfc8e38b20a38b470c8e28b0aa38747048e18af4a38346f48e08adea37b46f48df8ac8a37b3b948de8ab89dcb3bb47728aa49ddb3a5c7768a929d2f3bd474b8a82a167051443d8149216621da914ce6f008a00b27aacf551111489e43d85b30d9613fc34d52258dba15da911c85909b1488642c848aa43f215c2b9521d90ae12fa90dc229041148661ee83c2a42f10bc1334fb5885e01f276cc43904c9418621b82509dbb10dc1034ee99dd23b72843cee9141e421c8308a269deb3ba477a8ed91421401e8038fb4a3bf477c7da51e3a00e478a90ad1df23c5484e64b8ca8a4233254654520f992e329a906cc95194d482e6368c82a41331b46405207985e3a52902cc051835480e6018c1aa403301460c51ff980630628fecbd917e147ee5ed8beea3f32ec45e351f797662f1a8facbb3179147ce7738b9c9d732c5475c51f1962e3ae28f7caeb15fd47b65748afea3d72bac58051e9957e2b4a775cac115a9426684c8aae9dbb283c77a4ee99dd23b744f34ee993c627f2782ccfd1e093bce67d8f049df733f46804ea199f634028f3d1e7153142668f3909915353bde77b8a84a3cf479c7508efb1de63ba47758a4ca3cf3bdc54451e59dee2a1a782ccff1e093ec66788fb09f6b33847da51e399be3ed2869ccdd21a5478666d90d2a00f32dc80351df996a401a84bccb3212d477665890969dab32bc76a51db995a3b528eccc732123475c6314e9598823a5276bcc3f1dad3b2661e8ec92122312a764cec918b1475e8ea91d7186e424462351d79d9231528eacc2123a7302c8e8cbf5239f2f848e6cbcf23972ee48e4cba31d7743045c74ee796c23b9a777cb5f1ddd3bc65ae8ef0a1272d6477c50c19dfa43048498b571d762d9a849d09316e943065bf8b809d732c9c75c4f03964a3c0a780cb231e01425658f8efe9dfb471c77e9095163a43045965095a12a2cea8e3cb07238b2bc48e1cadb23832b148dfcab5237b2a84772ca8f1ddb3a5c53f4ef5944a421a74bd0611d2e3bd47768a4714463b9274bce9714e141865068ed993c627e276dc9771db5423e4ba8eda9e0b3c148478ed91a15423e8478d129e0b3c148308ed91a1141868478d10a00f401c66590611981401e8038cd4a12f425c6649061197d425e8038cd29dab3b54663906119793b568038cd09d2b3a548488c4e9d2b3b2462e4ed79dae42446264ed79d92316a758ceb121223122758cec918ad3b9e7738eb11d762dba758d09316f93b9e5bf8b889ddf3bbc7738ebb16d93b9e8498b7a9ddf2dfc5c34ef19de23bbc75d8b6a9ddf424c5bc4ef196fe2e1277ccef91de23aec5b44ef1a1262dda77ccb7f17053ae675c8ef921822cd277cd09516853c0e7818ef921822cca77cd09516813c067808ef921822cc277cd095167d3bfe77f8ef921822cba77cd09516793bde77b8ef91dd2292c7784ef79d2e29d2843d0871dee3bbc7738a48a10f3a5c5394edb9db6421c7588ed71d2a3b5484b51bb88f6434443a51b9868a22128dbccc3216233128dacc351d8e30ca8d9c32b10fd3dd67ba8f889c731dec3bb8e391e4d42862038419082a428281ad03510f1411e7388077208d46c67398143024a044a8d7ce71095a12aa83cc5e320f146b6738806500c541ee43b85e720f546ae738809500ee018a8d4c0b302ee085c0a581f2a0e739bc8394fed90ea13dc7f64fcd9ce23f327a4c83f110e210c4228f4910f13af675e88769d6f085c75b4f219ce63c8279cce731e71469e1e98e89064210fa8d2c8750a36240c79251a390f6402c46681eca3430fe44454ffd9ffa03aa7bdcf7b11093d2e3d98f4a9f433e8443d519f9cf2024a8cec3f91115466e1fd888aa3330e0444351978caa21e28cac65110f1464e3298878a323193c43c518f9cfe1b828c6c5c710ed462e1728880a31339d437651878f9a221a8c2c7d5110d460e3e78886a3033a14428517f9cfa1c528bec7cb110d45ee3e988869d0f3a1c21e517981aa21d28bbc2ff110545d617e8882a2e70bec44151718a3221d28b7c51710e945b628d8874a2d71a8443d51698d3a21ea8b3ce7909dd45963b38880a2c71d8c4404ed19eba3b428b0ce750475457e3b28880a2bb39dc24f515b8e5621f28acc72910f9455e1b58884a2ab39cc089515385ce22028a8c2eb11013a067408334a29f39ec2d1514d9ce2018a8a5c0d110e945260698874a28f035c43a5145851621f28a1ce6f0059450673e827ca27f0dcc442513d86d2221289dc36f110944e61b68884a26f0dc444251358706221a899c38b110d44c61c48886a25f0e1c443512d9cf60502741ce8307c544ae1d68888a2530ec44445127875e2222892ce730ad1448e0db8878a24339fc117511f837621e288ec29110f9446e1d98888a233170c43b51178b7a21da88ac5c510ed444e390887ca22316fc43b510f8e4621f2886ce8710b9442e393887ca2130a8c43f5107853621fa882c8191115440e7448862a203205444550ff8d4621ea87ec81f111543ee40d888aa1f3205c44550f787ea222a87ac1ed10f543ce0f7887aa1e339c425550ed8d4a21ea877c69f10f5426e34d887a9d473a2421f50d1807221f423e88769dd33ba48688a291442287c75190d114523aac50f8a211456))) (q (q (ReplayFast.packedGroup 6 0x46d46188e94a71b4b3c634538ba59e31aa9c4c4f709f239a29c3c87501360c1c8bc4fd59d8a3f54440538588560f2c19282251d454e0e0939154a16b42d443d5381910239a49ba86f320714dfe0a5814d1ccd4df68158afaa6f719b43358e6ca6f3184c30a86c7110e162491b8e6924c237747535377a2c624a48af53758e861d147345373813603a29b8c88907aa051c7c5536f95da076c577536d84be1dd29b5c88b0c2e210c88053698c2e21e29b3c4c90edd4d9643c88410b12465a9b1ca210a9a287a80ec87b0c2e21ec80e86c912321a6a9b0c6cb0bc14d7e43d8145042a43ca9aec6b922214d6e43d8217013243d29accedb211e3bb486f902ca6af44ac4769126a28f0aa41558894a29321d48a488b1228d3a3623f846b1d194d5643d90ef21fe13fc7d45353974221fc5e18bc526a3432c5d48b8b17294d3e5df8bc121962e2c8e6534da36e324c984921323c647749a3cfb123c23f949a3534ba322247485e51a3814e07e48d152cb8d6201ac43a5099882a222c16381671fdd4d168478a7b268a4262967c88918be46e4630508f94863d7c52251b7a36e222276dc8771db646ec84752c9a5924b3c44051b5986a30cc9a491b5259621f29a4d32310e94d1e6818f04a68b3bdc8f35287a50e22029a1c3cd07694d0681e8f68a67f437c53e533d879a466299dc03d1a96450a99cca2101f2287a721ce4322f54cde6ec8e68a66b1ce47b452a9a552220a999c90122d94a4643c84c525214cc62a4854b112d4cbe4408ec5097240e2996c90320253f362658fcca65721ec0a2821b1fb54ca671988849c8b090c99350cfa19e3914887532784b64582992ce4b1c7e1dba991d3230f4a0c6443e53238f4622028aecfcb22b9390e721917ca6430ffc1fe531f8bc615f42f052bfa57e456a98ec83f25e94c6e2688658a6330ad47355317884a0ff298ac8770bc615bc75e931391fa4632988c3b711294ac643d821525614c3e2f18e6ca61b210c268876aa617324c909929d2613328c6528fb7190a3232983c4131d0d421e576866715dd3aae86f8aa69dd33ba47559086a60b05740849120a607423c8688edaa6032efc97fcb9517514bf654e85fd153d4bee2b786b91d854be68bc8d4922954bd6793901f1e7a1be497a52f79e4e407a97ac4c71cd94bce2bf917b1c5a177a745c8871d16239489852f18efa131c3b852ef98f23232976c6691cd94bae4408ec510da093a974c06903a24332973cea11de54b06753858925814b9654e85f7153d4b8e3d38896a5c32b0c56552df9e3603aa96ecaed0cd22bba7d9cc071f66302296dce051bfe457a708ce111c12457a710d1931c4242f2705d0131c1640e296cc16b02da399a96bc075233d4b565ef8be6a5a72a742f88a9ea5a3221c6438fb7241a3244651929ca59f2d4c7ea8b54a59b20fc2168886a59730cc91c8c34a5932d4c7628b54a5370e4494d52c783fa07dc44a52c58ad64492961c84309a23abc7109192a583379c2ef52bf91fa4562934c8790cb649a295ecf1b01dd4aee8928e68a573057c74152b78436038a6f4cbff182937ce6f98de90bc14ad660a8c2aa56721ec10d92b1828a3db2957c3cd22354ab612e9160a5573c9c3b84f59842e3d62954c30b1f914a9e8888ded22294a96488905ea54731f4950cc9119454a7e19190ba9d5b3ab4735529da42a47747d891e11d423f94779529b871e225294cc65d1cd94a369468886a52f16942d48e68a52b2b2c570524ba4962222885d0cf1252442a949c4b121e149f644483cf24f94a4632e9192a51f11c4734528d871e0f24898528b9106029c1859172a51321e42be865b232d388e7178e23232d37be8878def22b540164408f291e4e12dc80252879e4e39b437a9164a50b102c87b527ba4f62222941c4cd21e14a061e383b4a4ff21d43ce847910ea12e435c9170a4fb22240a28f8aa4f705141ea8f8aa4f30f1c1db911aa4ef21ec0fb820b21e949d643c858909a2212485e52658d624992939c419110949c674d917c9e8302cc10b80e29e233c4418785451e8149be355901aa4db02840528e66a4d739a49308e8ca4d316048cb52678d5649962d386a6a4c742c4893516ba13624648b552618b6616c4734525f8b6a44aa92ec4732349496e10a81f2a4b316bc2d68e68a4af11c47465255867a0cec733525390ea12d42a28f32a4a3051443b86ab1d2643b2927c3bd2495493626091ae9f8b051443b8e931f893a467488874a47b029491e524ba256233c88d50dd86824372924c20f04462252923c6c30d523e82922c23f22c1490e3648878a48305f40bd8e66a47f3c4c1de8884a47b00d40a39142a47713f4878523986361e7c44052379c6a38ec8be4ec59d8a1bdc43e523590f6169c35590fea4670ef4444833720c548c6398922f855e21f2916c3bd22513b5664e8ed4a45731d464751bf98ea3222758cc6518723ac28e3cc0d18453bf65f18bfc9df32f8c5fb4eff97762f428e4d0c1174947365c88ba4a1272e445d55095a12a424a8e7caf3161147465798b0ea3a746f456e51d5958e2b728ebcac715c53b967728ab6a3972a0454b4e979d2e2a428ecca811521424684891d91915424684891cb23ae319a848d09118ed472e8e58eb123aa30ea8e5d1cb23a630928e5d1cb23a2303a8e5d1cb239e2fe28e5d1cb239a2f928e5cebb2396) (ReplayFast.packedGroup 6 0x39b437c8774a8fb121c883547b861a2252a3cc87b03f2029c8055475a8ea21d2a3bc6d31d4d51d625a8545209551ce43d80b3265551c657681d715dd3b9e364909aa3d751b47f151efa3de47ac5768aef15ca2b6446e8ad69c0f45b470391709de307e40b781f2a7172ed45db90cb0e6e21f2855d0ab110d481e903938a9d2b3a549c552099d2a4822780cf011de1482e8f38aaca7174e2c90552c9a71631fa764cec9181a30a2777ceef25923b9c5cf546f9dde2e6a9c6ceef17313b26764938c9daf30b476b546da1622222a35c84f085a21e2a34c87704061af443a53c59ed24f12a33cf2b11054fd61af836327e9519643d81f925b243d2979d2f3110d496e0fc80a7028a496a722c2c51c894f4639e93d0a7b74f6c444536984364da2981c87b0d964c0a961d2c310f149be937887aa8c7182c258923aa48f491c43d522da45a2222927d24f11113e1685883b2a0e71214839506f9932326c8378f84a76f0e9c9db50f3a1e621ea9bbd3771101442e885887ca2d745ac43d5233a4662222767ce911d9d3aae75591cba3ca472aa30c07501d1517e754821726974d2c43c545d842e21e2a2dc83f21f9516641390faa8af210c87d5455869a0d3c73354538c1a43e2820c88b208243daa28d04122c1513e363861724c951361de912aa64f0d34993544b98563b5aa24c73f099a3cf2a23c1fb03ea2252a22c0b31105510e39e88430ee1510623c91bb228950fe8678e6ca87b1cf4445543b9c8639b2a1cd147223950de02280eaa86b37c46f285e0a86715e496253d1904e181c9e85431868e0d24733542f86460c028a6c0b7229950b610b80b3064603a274ec0ab015e399a74fce9f1d3a21d2a15c0e9115a03aaa14d2072411509ea068eb111295056a0a90c71101509607488af01d935766ae8d610319508e43a8069214550861e39018a83f3044a0ed38d184e3b22a0dc87b1a7634cc87791691d52248c81a807510f13fd60248ff49ad3359c6b6818c9ac7358c6b4818ca1c321d479988f920954c3e2f3930ea5fb2a7454f92fd21c1506630a86131cd1505e7168e6ca5af34ec69c8d3320664b5aa0acc0705de3022a09ca2101fa287a826c87b209a5046877892322d14ad695a8ed6a81f3edc7c788869d632ed47588bb6a81b2edc5da82b910fd3ac615e887ea38f471c758540b90f6169c36390fea8133a9c4435407971a1c645c5540590f6426c48690fea80703e42a98874a80321e4264866927ff464c4899194a7fb221c1ca81231d154fee10b80e8a7f34a6c083810b20894fde5e682cb1795368e6d18e6aa7eb41146b2c1891aca063a9f9c87915ae43249f8cae115ed4d7643b847926b94b3e43a89f7259d4a8e9c592a29ee7328c8ee4fe19fc23dcc44a52d79e364b5a819c1c120654fbe163840b07f946668cc8d9b22614fb62f1857d0bbd4fae445842502ce46827d1cfa310f14fa643c84cf0c3a3d32988c3bb262142fe57e90bf15ae2b82879d0f311763db2821ce672086450a9f3d08725ba39b27c2c39b112941ce2d49072a013326464d907520114dee576937b15dd3b6e76d8f84a7433cdc9d053e58efe3d8281dc87d077a40ea9dbc397074a221c73587e1276d4f8e6158c911dae4f869c58c7ca7bf033c0668188a7bb12d473653db87aa48b29ecc887079e46629ebc887079e44c29eac0e3117203929e9cf5d0edd4f464218820a30b42c41e68887107e46129e1cd9d056e39aa6dfcdc31b7e4f0c43d53cf8d9242f29e6c0491fd54f2e4439185122a460a9e4c03f1ff94b6e44092db235d4f1e35684b922e13a460368e90a78b221c80c8f6521621bfc8be53c38d5649648b453c18c1a209c410503ba07621f2762c6f31d8a3b8443e53bf9e364ef601f80eaa77700dc8a453b9822e06229dbce771cd94ed67ae8f6aa76721f4442824920a1462637d9188a24721e488f88b522454ec608b9156a75f3a4c89453ad857622529d5c20303114da643d8ea904424da48b553a98df61bf489953a7806e39aa9cfd39f10f54e9607a9120a74711b47d453a1907e20829cfc6c724694e760738d5f01c5392e441830b05963f228add15b1bde392c7365281876e4a0282bc54520ad4e6e43e8249077a45126bfc1891afe06329ccc0f501ee22529cbc115023e45529cac3bd1109499e36592669fdf222c2028feea12322141de90a69f4f222c4208fa69db7097c43f52cfa6723bd2772c407262d3a5e4418f0d25514c2e205918aa65b22049969162a36f22148db930aa60713d4876508fa11e2a3443a930313ee3a5c816933f1dc94b468db92d0a53b46dc94e51dfa36e477a8dad1b5259e3b6c964908f2121481e8da92069d634b3c8da8eb09dab46dc76a51dba36e476a764d1b51d91479684791e4a12b4b2484a50c1a11e4b2476d90c117553bc69648ef0a387423c76d91c3161d3bbe9648eeea3e74b248f94ef7a11e3bda8f3d08f23cd472676d908f259247228e9d08f1db6474a8e0d08f1db6470275dcedb211e4b2475d8bd0a7273b6c8478e96a38b423c76d91c4a7233b6c84791c316114e3e8478edb1dc93bb68478edb1dd93bd68478edb1de93ba68478edb1dd146f68478edb237a2b8a8f4d34523d13bae9a28eeaa42b46dc90a5007a36e401a8f1d1b723c5425e8db9096a3bb46dc8ee520ba59e482a904d2cf24113b5e8da8ed69d2b)) (q (ReplayFast.packedGroup 6 0x393601b82929c7f38fc72693caaa4f1014124833f227d393e561902b15964fc2720ce411c9e4f2a9afc169124e4d7aa8fc8870df24f2c727901ea133220c1918f7b81363e02755c8830646026c8ba551791120cfc9274ed1a03e3b443b75069a0b23e4290ec76f1eba038a8d8c1172361386643f83d5220d4b3e99191769deb548c77a92ceaa47277c74f89e0a9e72b3457094f29c7b38f472493ca9bf722246fd95232796393c43e946d1c32487483493cb1c9e45cc43a8883014e22043cf8fc920b2545a834c62f20d14a8e7268bb71c9e30245c5927b10ee29ec54692a321be3aac8ec944b205a2aec60a8acd17fe2b845f58af717ae2c4c5e1950d1dc74e345d6517391021e748b9521d90fa548c9e58e4f1bf651b470c8885067e21ec306860f2a2e416420390f6a2e712e4834551791021dd499690132366220c43a879f01363e0270cd3cb110a393c44182c71bfa204c306877510f646cc0598f909bfb101419f8fef11b6466a6fdd5232796393c6e98887110a21f4a36840711120cfc6fd8dfd1b82372470c8e432162545c43f4dfd9ba61f844428407067e21dc43e8e4f1bf637f40b487d70fba45cc90e8e75110a0cfc20381691dc6204c3a58fee9dc71dd48d9888310fe0b1c81b8ee31f2245dc20e842321ca045c7bd521d91021cec90e51739cd245cc44288132132220a8b9d01f0ede1dd432491b31da2488c31386230c4a220c163917310ea13e444185b3236621f423886b11f2245dc05993231f423f748b686c10d9a1f9ca8f5525a7323ff2784d3291e11545e19f816911060b1c9f79099083a108c7718fa92a2e21ec10581f5016643d2a8fce55112d45ce441830b013645ca6fdc169243a204c82c90f6a43b1dbc324921c9ef722147bd913926220b8c6c54dfd9bfa37ec3b7521da03e1dbc9bb932d1bf63b44767cecf243a135aa91c6f9110d5476304860b1cd151b6443946d0df24f2a9b1c11903153bd677a8ee926c6282aa36c88710f21624721887f28da22247278e491c9a2214441951d0c2e21ec7f1814d0646548c1de911b21ba02dc7fc8f811f223b1ca8f552391060c8c444861710f63f8c43b814d10fa548c44183231ff2185c059887aaa472204a9080b7014e437443a911b08f21e749949112aa4322047c08f910f3e547e3a79012aa3b2224441888711160cfc7c5951d1116374c6e78dd50c32101c87b82c711024164a3f9013265a46cc43a809b21c5547643d814d02963cac203817121ed546e44483bd067e446a7efcfdf125645eaa8cc143028e3caaa8bc889067e4c4488d551591060c741838f80a4eb21e43699274aa27222c1a593ea9a9335246a690b8a8f70c14a3d551190f61ab4874550f90f6183487454919e022bdc5865151a83a31e2a83d5072201359e8c58d6722a13c0e44084b92a113c068f38f009d73479c8f78ae71d722bec8f98b1123f23c0c7fb938d23fe2eb4a148bc3241a2f5ca48929ca12b479c84a550da3ce3c0a8f8d1e723e1542e8f38eb8a393479c8e44ebba3ce3aeaa84c881104e40e2a83c92121f9541686e83bd0769540e96491b718e231e2a80c0b10086450aa7fc1a303324332951ccab18e24a8aa7ec8750f3a11e48b854fb9116209c39e9104a9f30f547f151fb972a2ebca7b91f517ae47ec5f591ff17fe50a460a920d28964a8e951929ca9ef2ebc9a954f5910a04641ca9136a5c32bec85f90c925c14ac6445861710aa20f487d4e339c66455c8dcd1b911114d7e43d935f11764ac2a79d02b15ed53c66378c78a9df169c43b5417a54e505c88a54ed990a0dd464354e9a3ce32148eb8af7161a3c045ca8ba9177e2f545f38bfb182250749648c91242647548e79095239a3bfc77c91c718f63234a7454eb8da6162432c54e9994a47748038fb125ce3f9486991db29cf328463891bea9cb326464d87e329554c665da8bb71bae4c62a71cd311a563cac44154e18bc2177c7f390b1220d537e75493e8a9bb4634a6dc8fd222953666e78dd3250d531679094c52249535e35486b3112d5356a618ea4a98f531c44054d39cfa39b2a68c887267a0f346bd9132a99f03040639144a99b3c9ca3f84c91e79532e4428ee1077a53266c0913ea98f4f7479452d780d24b5aa3bc48528ed4cf699e8886a98b221c74d933ca7b3221c09493d8a98707140df8894a98301d4a1254bf898646baa5ec8790382048c8914edf90fe44244578edea9772ed481e8bb6a97315bc32d85e3229d52de43f83db0092441a929c87501e2508aa3ac87528ea23e492954b58dea1e248b254b388ea45baa58c54f0aaa3e3aa57c323008a450c06080e6a3cf2c6ca348b18a417482c8f394ad1529479e8f38aaaa95b2a7454f88d1151952ae64c93b719354aa616392a8a95337c473654a7a8da3e2aa52c0a71ff1362e0c48d8b0315528e0c488d3030d528685883cd22f5490e75481f31fb60584921549f86020c4c1838894a93b21f41de824122894abe1a592ae9edf3dbc445549b89fa13fc734549990fe01241919106a92f12bc8784d5d8ed624b43b64d639ac635a66b48d5d233d52560a281f2a9273a64a189154a9232fac6518bff19223054a2593e0a91f457c9bb948d9d8e21f27accf5910f5522e43c88410c0e49a494c9196a91313d435354878e923cfaa42d0c71821520e8d98f80a9033b6c883547f9e4e) (q (ReplayFast.packedGroup 6 0x39ec98c5605a1922b62afed5fd212941f664c8c9b1f1e0e9c1d2907cac073a54a7456018442038aaffd2c9192157f6aeb91ceabf72e3443e887f1742432cad14deb9bd645c2afcc7e3276d57de5d495e8abeb083496c81f2a70f4e1c44a55f3aa8240ac57b55f182124fe284ec879041e42728dbcc1517ce512c5fd8e95283e46daaf7cb112a1957b6553955cabd7530c0c655e9977e5582af3d1d9205957960b981751ccd578e9c68f01254557863c994e4abbf56dc64d55dd82de2c0aaedd02d15995766ae092a2abaf40b48ea4fe5976a2edc9c58733112d434e8698fe4abab2e5c5d455d3a3aa54aaae8cbfb2b9f2efcae6d56117cd572e5da82b5176d4d3e9a79560ab934b04a1d55c7aad639f49f35541959a2b5c9f98ae12a8157165fd941eab8752445ca55c1961a3c02adfd02d159a2b82aded44b241a4f846488ca323ba4d1aaddc10311294c1e2098894a87321f4a1c947b260d50e6a1c887cab734c04ab051c5a38a4252a1dd2f328754a8690693e125424a72adbc3a5074e39aaadac4fd249956ce10980e6ab63131c79e5229806a48a2875c09903f243aa9d8c885080e4ec2ad7c82d1056225aaccd5991e5556b67349463899a518aad5c6cb216a247c87751c9a3923aec77f95a9a1962e2aad3d287120a4012743c3131d0d569620e84012339568e8e68efeab431bcc8c4559f89064bd2acec77d26ed566e43e830f228956660228ffd0186450aa29c88b104e514aacbcf1b1ff956567c08ff9291d37f644582c71bf9564e48985daa8bb21ec6fd860728ba3db2ac8cdf122dd563e43d86172815551e08a9546ab1b3f2c2fd8e6cab1720cc87e5589842e02cc7b65531aa624c3aac3c4730a8e4692aacc1c5037e21f4a3d9558ab0b186c892c583224944fe89f8884ab073afc73684831c3d560637c901ea56721ec05992b2aaff415c8d253678efa4d9aabec615292d55ee71f917e9fbf221c2bf87e31fbd4a4e7ae9292aaf302cc7ac557790ee179c239905eaaeb1f848bf4deb9bd63ccaab9d5711ff23c0a980cba110fe21f45c690cb2601525e2679496aae34c8c7c0556f899a3572973d00721a64b9a9a7cba110fe2e5c5d4934ea2071ea4881556d837e41927e6c4af1f9955ae576946d15dd552e6f28df10bb54a1644582c7250944b6091912ca2774694a94913b2a963ccaaabc79d270154eea9d9176a64310749904d4b9a96555aab4d1c91dfd559e6f2916eaacb1f6c3ef8896aac74b04736508f943e504c6a48e6aa5cf3ec47f292e6a9e313444248d5ca9cf321464694e6a3c347847f252d191160ffc20e919ca3f749cc8ab553fa4e6455a951d2a32a7e47eaa81d53f2a0546dea9f92c9236e4b44a7854e9aa7e4a8ca744eb9a54654fc75c5533aa7e46da9a6d53f2699548ea919533211d4d66a99952326b146d6a9f92d0a53b54fc94e51e7aa66548c95191e723693bfe9518efea18354cca9191e72181470ea919533238547f695191fc9fef4a8c7fb51c9aa4654cc8e451d3aa4654cc8e951c1aa4654cc8e05393aa464e4a8e2d5232a6647129c8d5232a664e429c7d5232a664e3a776d5231dd93ba6a918ee8a05b54cc81651bdaa66548c8de51e9aa6647a29a2d533268a2afc56a4fb1aa7e3ec27f2d53f1fc955869518bd4aabf54cc55e555daa662aeaaadd2a317ad556688e8eb51b4a40caaabc03b2285466e445919b11b643daaaad1711d3e3e42aa9c3231f2155467e488c122ed553e19180b31f2138be443857f1c5e3f7aa1cd47b28714a6632d9298aa9b01d4072554ba6464512aa4c21101f65182aa3c11d22a955168728f909d7754cc951952317423aea9a3d53f23c64d1aaa1d02b15ad5476a8e926eaa832be456191d49b47074c44a51d1a3a23c026d3cda71b0e39aa6b5cd6b1a9a368a6c1cd83032154fea9f888719d6212c676553f99d651ac67652a391062f2c9518bcb0e822f32951c88105962f32a9ecae7217d3bae822939d063e0c9494d53cda79a21fa89dcf3311f63c92763c8831d3e0c8c7fc546d83b6075c735517391021bd48b95533956237ec559537d90f22b64572937c9bf705c443d861902d221e27f7c88b058e3fba7bdc87f110638f47bd888b1bf62224442833f2a6651b40b48ec705aa101c87b4ec79c8238f4996901310ea3b1c84c4f7baa66220439e8f7aa27f44fc464913aa7ef00fc07f80e4aa6f40cc8664f7b910638f4720953320264cb443a83151102221c6e98dcf1baa51fc8d98f7aaa7348e443e5527991a30448a855339112221c37c93cb1c7a54cc44595271bf554ce44195331182220ca9995392a6e38f471f88870df2374c6e793cb18e222145f993f7183e2edc7208c0928da05a45588ced1f1e32148bb90bb061227d45c58dfb1dea335c8f2920b157a3bac87e873d0e922f7ca9e860d0c2e3ea45618ad91cde40ac5678ae510fe2e848f68afb23e232ac8f991f91fee47fca14920d253a328c64893e1289630545ff8beb17ae2f0c5d6938d2a1a2c4458180b721ba4a8aa9ec8832a6602cc43d553b85324472a9cc927016621eaa9bc8830e9e0b1c87e8927016621eaa99c8870df23904a99874f0eea46cc7fc55358d964d52a99c8831f220c8c43f55318b92172c721552fa7c23242a93c7e1110a0ef4a93552d862e3932a95d1cf212940ee43e8e6b006e40eaa94d1bb10ed) (ReplayFast.packedGroup 6 0x40cab77ca7b2da95bb607b8e80add732ac8ee56e99db23b2ab73d54511053f2e7e5905eadcb0f54441832329323e446c680ad2d9546568c89195124621e294fd29f11055b8e203833f09ea1ac48cd90f710f21b24b705467828e050ca3356e1adbe3a4c7c556df9bf605bc87656dda8323b9a6b1c0691ac55b6e65592a32b82393c53d96d4abc75b54567937d1c9e578ab6cd06105b15b5e6cb8d9d207d4fc656593f12b815b568e590df2bd95b26b648882ada73cdc8c456c181325b02b68cd971b3a0a92a60c0f129815b3e4438121072a3a2ab62c1c12d894b162bd92c49dbf365c6ce8edead9b3a4c7c556cb87aa4dc4b638f8aac7f051c0a18e6721ca58fab64d6c9067e2212b64c3d51f16050ca8c83231f2243946c69498aa8b0c8caa2550584825414b63c1431ccd5b1608c9014a47b011c91e56c390f252649e68edb1b2e1cc49b38e6d1cf63c6ca1580e71eba3aa471056c1828a086c77856bf867e446ab5ec3bb076e0d9ca619014ad77183435596b6a1f343ec49990f8ad7303c4a3056b7a2d2243c87f56b595ee5432a69c66729a651b2b32caed211255ac6d18d6d27323694b325645a3fe557cb2256379442287c07f94132c6e56eab24c87910925922b59c87508ea151c8b653c790ea13e49e356b181fe39aab51cef52d455abe9cc8895042603bab56c4d12325580eaaf8bff182a580ab55d2d9292942c68588888ad532f0caad56a7aa564324b3056a5acc2474c864952aad47472caf6517b90f2221c2c492c1217a465c701917aad434c6473c94baa1b30c1c86c569f860e4a6ab4ec40702de43da711ce23298d5a6e98c92e9284d57de43f8ba1219657da8fec4b523f959ae786966aad333c9c2fa90a49c471bd49964e439116181ca7d517ba2f6390c7118e6cad2f3bfc8e6952b2d2b4f9c73b956aa2b7438c8ad4f038f3a3c0a782c8530d5e43fa743c4131d0d3ec67d88f04ad273d749ea5691a4e6209c8cd567d90f21b1c302967ca7df059c9f755bbab762882b02d1d12c0a470aacec4b72b39589643c84c90efa58948c9515b9c16456c809568f8efa12b49bb568d98223b5ab45d0872109580ea259602a85f026ca1756178d96585ab44d46f17595a1e7f38f1eac0f581ca5d568584224482b3ec8790afa196cb3e52bba4c24aea7f8c9091fe1587625a961cad0728848128a1ead0340f48894ef3974221fc5cb966317522e2c86595e89d433a84779567f90f6181436390eca2a33054a259150a8f751ec5c5567d9fe2242494453f3a7e65702b3dc5ed0bde225ab3cd5f32b814f1e43a879d08de4f1ab3bc4b70992459a7e3d28511de3f1ab3ac6ad260559ce77491d8ace32f0caaf566f97e63be2b36c2c72cd70c24aa84fc7858e3f1a8dbcbad1786556c8ff8ba92abe57a45ff91b6acd32e2cb31534b9eba4d2aaf9cac31596475caf9566798023052b32c3071d01598e8499561174247329f5c339080e4faab30cac3238254acaa19390acbf24148b2565d9a7601d481a565b9ba2372ca63557d89ee55f26d1caed15de42246d15527aa4e327ab2cc4830bb547f67368f2722cd52be05294aea92734c469694929ddf21ec0b79478a96b22043ca94b4a3e347c4777550baa163bba8f9d1f123e53beea8591f29f633ec477d4ea19f623a82aadd55b23f9595eaad8becaabf556c5f5520ba416557aa86cb132a195576554955ca70f4e1c43a55219ff25482791d3291e4544ee89d8874ac3f587c4414ee79dce21eaaa9ce9f2aa5591eb238882a5534aa444155abab5621eaa4bc73f292d561eac38874a8bb1834a2e55a5ab4a222aa6ccdd529b14abe9578888a94b529444154f9a9f22222b2ac3231105496e0b0925aa12b46e43da4da7a8d20812b1dd63b110548a604b9228aaa3554444154338b4a50ca722c33b1c893b367f38ecc9da73d7c76955cdab9a55026b6cd6d1b4d53cea799540a2a34f846089150a39f473c84a5653873e0e8478d56519b363c6aad9d3992b662252b27d39926e5593643c8615099e1b1c7d155e396222c34a8695e2a79303cc9e4564b8c7a18ec9bb56498b0e4f3a8d5c06523554e1e0ee81d327324e1ab23c2c706163f22841c87522de536484155d99c9e5762b22cbff2b795596ab28c9aa79f21e426893ceac87101c87b5641982a2fcc5ff516184ae4582b1fc07701c558f603b80eea08f019c823550399b2540a9c8d391212958ee1879098ac732eb45e1563787420e7c73555dfabbe3262b1ac52d0da214a48528f3cab7b50a460a95bcaa9b03f4aa6534b90f22124363934aac671b1c30286a69ac342346b0911eac632bdc8e852b598024ad2ae6d5cd29e5540e6008c1528963a54a81941d182258be5f98bfaac5b3d7479e562b9ebe0622780c6f122c9470e8e18f00a15305e410b90a8a78f4f1c43a5431880e50c487b562997d22fcc5fd562786163c347e456259c124ddab11c4c722cd588664d8f8f0f7a4d9ab0fc17f1e5642ea881c6d9220558763be9164ac3740b48eb561981923ff28e7d1d32056473ab0bc4850bad4b9e8ee91db25cd585643c884909a21b4c9a5c589269555865e09560ac273aa487f55ab89ea56aaae6d60515ed4c0698095ccac23288407f8a1ea2a34544a99560fa4e6101481c560da732039a773d49b1dcd56ee50f81012b75582e413888aac1337c46f285d8ac0f))))) (q (q (q (ReplayFast.packedGroup 6 0x238486583d51dae0514893534791060884024834304820c8c872963f01c601dc86e914305024f3276bd02b13ea3bd48f2920b15862b3c5728afb268a47b444590c717e6335c5818f892bde2e348f8938d23ee5bbc7fb8e4f23fe57045ca94f72abe2ffc60a92091dad484eb6c8885264a484c1ea96c92da221d444296d911c2222c7d68d3ea427220c110804904820c8cb1f93da9daf3b5c6088bfb2bee2f9a76bced727c232449098ca3268e32ac8ee52e39932326ca0787db25c64bc27d6c145076948f6b7e905ea5733b6c6ae5505a71245a29afd6d113ea3bd4b6c93252d92222c39e83d5124e220c60f8cab14f65b5444282490482493c7f1923317ba46e41ab8145110e321464c8c71107e4414a7d935f2bb327d477a91e524162b445618acb15ce42fc9a291ef160657bc8f88875218e2fcc66b888b1f125c345c686c9271a2b64aec535f80920884191963eada35b6499296c911161cf41ea96d1107e4d7ca2c8885048a2384120950523720d0c1ad835706ba419c6fd96c5202a070c8198f07257248f2a82d6d9249e221291ec3d51bf640548198041247a01940c48201110637ecb6281c31e0e071480c831d06424cd291ece67247a220a9afc88b107e0f549af8883061e48f4442824511c2493ca8291b906860d6c1ab835d014253ec7d68f811f920c846ad8d511b165b1480a81890386071481982011e0e4ae444a56d1910e5b4419b8884ada35b6444288e107aa446ab59c4f5183e27dc77a96b2adeb070c80a556d841e55b2886c79b22193a2e4438e8b213a4a6a7c4c87508f21e74358873d1fb23e24b86852d0a521d5479e4fcb8eee3c9c23b8fcaa8b3222c3069458aba35074ae88c10ad6740ac56191e524162b3c5728afb2bde4e344438fb7190e47a48f68efb195629ecb6a8d919c9e5704adecb9529ee2ebcaaf91f517fe556c90295bcadcb0e441c783952536530c924818700d24c169828e6aac8b3fdcb2256d9adb24c94b6483d511065b946c896b300920884191963f1fc62212b72c88310fa5b6443a879d0d6211e4b64888b0e7a3f541ea96fd2226389419196e5279a0b7cb7a56b390fa21d423c879d0d62222c39e8fd909ea5acc2a4854b110a0cdc443883f1fc60514b8686d10a5a14a497a8f3d1c4a1dec3f387e5112d4436429882522195b6699296c911161cf41ea88832db2220c99296c911161cf41ea804904424a7c84c832301365b446c782df25d6418416c82d700ee35446ad80ef1e36031c73d94952c9246e4442833706b60d744438189107e1834a7d564990fa1e7c445873d1faa5bf488d888506ce0d940c486ab0c1a209cb2f96b72a4211dc42988550ef61ddc7e556d98092088494f83232da24f546c782df25d601dcb6c4fad91060c74a8a90bb1b1e49b299ac895298607fc0c64ed98856088c8d3515b9b02061aab9c887025244ba992d6c9111621e44218617264a53ec8dc95732d9221e4992888b1086185ca7d91b907aa1cf44138f8b0286446c994927b11061b2496193cf24a25c3470d8885293621d49278e3b0646456aab9d573249e2212ab9c88306465b2444588791086185c39e94fb23723f5443e957310fa0f54441832300925b447c5814322364ca49b88fd501364a7c8718e971b1e4bacb6582531aae3b64a1593351e36444c73d84772cbd55ce43a927f1d3e55ca992c879264a3eb2b61d61301c55b66b6c82d6a66b026c1ea832300925b44a4c8ecb266a5b0a7d6c3d511060c8c02496d11f5a2214120924f066e0d0c1ad835d21ca55147c08fe3061e09fc18681452d8e0a946a88d5b1db93eb61ea888306460124b6896c9110a3eb46c8834306b60d7487295452c923fe47c08fe325d60514b6382551aa2356c90d81891b1636e46d34fadad92222c39e8843110a21f444183231faa0f54b7e8fad2c9221d435884790f3a5bcc7129113279a3b6cb804edd9d9606246c582631dba369ab24c3d511060c8c02496d111161cf494f809b2132363c16f92eb20c20b6416b80651aae356ca158f1b2daf031c6bf4fad86ca446a992c88507aa5b2444588791fc60514364970d10ea185c2689325066e3eb4443532587aa5bf444293252d92222c43c88430c2e1b2426891932586220c39e911b24f60d841b38365064642ec6c796cb00ca356c0c593ab1f425b5c9e78e9b2c92384c89792a725ed5b5ea4d8e35203e5b5c7938e7728d94bde76d92f6a64b221443c86c911065b2444583d51fc605140a1970d10ea4c94120830f24da0c8c7c05325ad92222c43c86c9110a0f547f181452e1a21d40a386172586220c421873d1faa21f499291b9066e43744438e7123125924734949b1d1a495c191947ca64b0f547f181432d92222c43c88430c2e1b2426891932586220c39e911b06ce0d9419183d52dfa220c7ea90bb1b1e49b4b6590e300ca356c95f8def03164c94976547d9e4e51f4b87cedb203d5c3635884f51f415c2e39a9112a2b7220c7ea90bb1b1e0b7c936915aae1339ac783970780820a92b82d1650c7e404ab81ce931fc55c069b3903cadff3a4ca7c56fda652446ab2fd0051e4e597a928c6050d924942ad6cf172b595b1e0a396c6adf74ca48945151acae2f9c8fa955b24022ffc5fd942922a14afe95f887cadf307640ea8e6aadef17ec85256f5ac3a40f2b79c32300920f5488356f181e6) (ReplayFast.packedGroup 6 0x19cc4fb8ac326b257cc8ea95c1172a53dc5d7955f23ea2ffc7fb9205182a50a4a2593e12a6631e4a0e8c1117f62f9cb31952b210e4dbc6d194ab044e4a8c9ea8c851eba1f1c7ad5541aa8227dc9ac94f32b822e54a7b8baf2abe47d45ff8ff7240a3054a14944b27c254cc63c941d18222fec5f396632b662b0c98a8fcb200a4ddc32092a6a2a31ecc3d8949b2d9a1b2c7d05625ae2258944455693ae22222c9b896e107aa3e2c0a189272e2622149278b8b10fa446c1dd83b718e220fc53d8ef724164d148638f0d17ba2fcc93d8b0328fa5b343a78cab183e21544298cd729f644145618823159e47bc77d969301365c4444589272dc21d3c1ea93712e26221441f910529f649cc93a8049064608849e694991b32364cb6590531aae5b1495e569394160124191809b21324ce47468ee92a2a5b545658ae7217e57bc9c6969307aa0c8c02482212c7e364ca4c5693ad261ac435489f71fca4d648fb95f31fee57048ff8b95285253dcaaf8bff182a512c9f0953318f250746088bfb17ce57a45d08ba8ad2729ec5058ee92daa2b2c56b8ae110f23bdc9058acf15ce42fcaf7938d26724d148f78efb218e2fccaa0969313ee2bdc9ac95c122a256ce43c8ad72d26574aaa0c47901923894a158fcb27a55a4e8438da31f96089cb49876eac4b249c93a5151972a598ca7b8baf22a15c4eb88888b07aa3e2c53d8ef724164d149b896e10286431c7868bdd17e649ec581911b28fa5b343a78cab183e249c42a885319ae221c643971314160124191809b21324ce47749515061e0c4cb6a887d17162b448f78efb2c4a200c3fc8885076e3edc638954101360c8c024888707aa56caaa0c87915ae2b9497095ef271a4a8cae0954126b227dc35880c901ce3aa47d08a7b1dee482c9a28ee92daa2b448f78efb218e307c43c8ad715ca4b84af7938d25465704aa0935913ee141c23c95951f9e3f2ab12d099013654549b883d51f16050c7868bdd17e649ec581911b1956307c442830f17160c4c04d83230092321c4438a7b07aa0edc7db908d2b673b6411095b32c7e0e446c99572a11b3bdc905934514163ba4b6a8ad123de3bec99c90c719ae222c43c8ad71086390c5728ac325c22b2caf78c7115c24e3495195c12be62bdc9ac8da313ee089c06480e6ae275c4c9278884ae275c4444583d51f164dc4b7081431e1a51f4493885510a6335cb89908d10061fe44429625013631c41ea911b076e221c76c83bb1f6e2e2c6438f8b14f63bdc9059345218e2f745f9927b16065b346558c1f2a2a3f84b8583b7110e3b641dd812907aa5b3492886c91f4251a402483232dca4f5c20f81b32d5d5c2e56c91ed1df6578c3658fa0ac4b21f49b883d51f16050c7868a7b24f65b343a78cab10f24f3c92886c91c362b0c96196252e161bcc37a90951cda1edc23b921f1da646da912d095244a3b4ab72c39306be0d8cb7251b78bce4462b85cb8b16063bdc9059345159e47bc77d83d52d9a491c43e90c717ba2fcc3a78c1f10f22b5c9e786c915ca3a6cb8692c32c4a0c8c4fb94bb1dea5b5456592e115c257bc9c691f72e1649b46c9912f174238648848da5236e0104ab595c2ae1721f48719521214a3c9c23b970aa11b5c44445927b07aa5b34b8992471f1629ec9b896e102863c345ee8b030e9e221484688871f6e2e2c43e8c871dee482c9a290c717e6222c6558c1f124e21544298cd70d621aac4fb8ac31dea2b3c63896d523de2b2c77d8ae7217e578caf78843271a44144118fe523ee3fdc8ff9429236a4f84a258c1517fe557c5e18ba1175942363658fa0ae275c4444596e107aa51f4b66892710aa214c343867d10fa221c1ea888b0e9e14ec29994991db6364cb89930d0ed65b2c094822100ee51ac6ad908cae2721e496188431f96407ab70d6e106463e4405880ad21ba2212aecc88b104621d4b8686c910f24b8caec4f9d90ea1d743ad830928823e72b70d29f10ea554c35883d52d9a51f4442924f10fa53f423c879d096a389482f91a51be239b437a968106464f32918c827200944c620f9130a2ff535c8c652ad90f20884b1f4fcb8ef63f2ab88d711255a0d441a983ef2a894ab6191932507aa5b34a3e8f8b02865464b73929f2aa23e4495688751d3e1ac49918885249e21f423c91a51c0e389482f8df11cda3c9c7ee86f522fe48c49e65711ae220cfc4425711ae220b4416996caa86321249b3571187aa0c8c7c880b1015a3a7c94f88852e2221d435894310d8e5b82b88c879080e466a912d2250f7151f6994911a9d1b3b6ca4c5189ad023faa97bd4fd08f212d4709ce252b033c9cac08e6cabc72b6443c8ef724161ac435589f715863bd4af1570190f250649e7557f90ea13d43588e252afd5bce27a89f6aaff21d4358957e9b4f34fc4fb4d9197162c0caf7938d19565bbc6c84db99116183441390f8a43740cc6b18e6aad635534b58568190fa3894b40564986ce0d9480a54959cde3ea2830c83f20cd46c60b191b0ada301a48cf535f9116439c3d987b124f6526c80e55058d625412a44c6b129114c961ea93252d935c0c44254579116185ca2b5347a066042ca615213a02a062c74894fcadb306a40cf9014a64b4c94b6c888524264d1c99296c926be222c39e92132372514c9b58ad92da2221419b8887107e43f4638835719323214b6c824917ba)) (q (ReplayFast.packedGroup 6 0x3abc30b887910ea13fc7d48e752d8e37ec8d551ad883e4c4297cc879110e04a476c887507aa433497c81c5060e4c4488d52f9910e433497c81c32066411412c912e9d5f05145818e930286051c27a84fd09fe3a7ca3388852dc24c94b5b94691d5e2fcc86391ad28ce222c27a88751d5e1cf4b70888526be515c9398e1907aa46cc9868edb2ae64f64b6c836322353866024853b261a3b6c70c51ada0c246b47868bdd110e2b6466b9233171631c4b594e4d872a3c1c7269044a35b221c0948ed9028e21d41ea93272d8e414c03291ad219a064c0cd90ab25f20c1c1898e8aa0c3222c79b90609d5f5b840a28e932d6e1aa4359890f28ce222c43c873d26d6515c9618eaf1086208c70d8ee71c6e407c98687771e4e1ea429a8525112e11dc39a915c9aa32fcc86395bca3ef21e444591b3261a4dac7578e371c363b9ab7fd3232aa1519e441888529f2221419f946706465bfc203804923ee21d43588d511bf65b841ea81452a32554c87b941121de4da443c963f1cea3ea423696fd0b9a417aa33c883110a53e48fb8885067e5bfc20388750d6213d46a88dfb2dc20f540a381450286519ca0890ad2dc621e479784251026221caa0958710ea5bf497b5541aa2e21f2846c0e71d723c6a94ec117202947de44294f91106546494f52bd9e3639ac0389424ad87532c78354c9a992455ab68c0f501ee3c6c08c915722720e849884d7ba75a40526dad3d52856084c07b80f31e3604648ab91391b6a4c4275cceb9279936166c28d7b02b536d61d08db71b6a0e7c78d96d11cd54ade95b96c2ac2704640eb81869aa322141ea8d511fc53fd60248ff52c26039a86dc3210846436a83ad0191d7336648834f3b9d1a3cea9dbc25907193546b708d50ad273b6c88352b99eba4ae26b4c0691ad1354644195191aa24a7c43a522581c6441c6ab8d932d8d3b7604b91429aa35464aa98fc4aa8b220c7959544a9131b2430b9488ab1b4bc43b88f4f0ef61ddcac690a4a547059c56b55d99fee47fab87cf5f031535661dc82ab215d5b263f594d6ae2334b469883532d954eb681982b7298542265768aef211255ac0e982b727594436359910cae2749b47e456e1adc2220a956cedb207d3bceaf48ef32b96375cab5952aad9b108c1948ea2adc35b84b668d9523724ab4b8989f51dea5c44445874f1956307c493885510a60f5441f888518e25b2488294fb29f20cdc1a18147028a5b1c6428f0d14f635646ab8bdd2daa5c3c445883f10ea1ac427a92472b0e5762b87c0490646055407156cda55a5c4c43a86b12e22222cb70874f124e2154429932507aa5b34a3e927b22363e2c0a1883f110a493c1dd887d08f238948888fcb1ebe5c3c02483231d1a1dbc7ae92a31b265b2c8728d5b1aa2038c7548edd1f421ecc3d893889dbb222c41f910529f649cc89c837b1b363b72951c3230092441a956d71310ea1ac44fa971111165b843a78cab183e249c42a8853264a0f544438c87110a5bfca7c83372466051c0a2814328fa21f45c58a7b1e1a2c0c23c879d17ba2fcc71291111f963d7cb878a0b00920c8c95692a30ff2385c9bb901309721bcc91252a39dea479490593452daa2b448f78efb218e3edc66b910529f649cc561913918e22b2c57390bf2bde4e3495195c12be64d645108a1f282603fc822570f90ea21f43ce84792e1a3f64abf852d0a523f5c7bb52ad9e92210c6c992acae275c4444596e10e9e32ac60f892707aa5c4c8dc8d952e1e5a4cb7097131b2a46e4b88888b0e9e32ac60f892719ae2214a7c83370686051c0a296c7190a49b47868b0314f6356c6a8951517e62f7477b90c7107e482c63894fb220a4d145619273159e47bc93a902b276e5c4444589272dc25c4cb49888523720d0ca7c8147107e53ec3a7910524e63654b638d5b19ae307c65596ff066e051453d8f0d17ba31c493a96c5218e2fcc93695151aa2355c5818c850d922e84b8689f71d72326483a83592db206240c58201032e469ca614eb99d722e2c18790989d732b0c77a96d5159640ac77b920b159e4d1475c95cb00920c8c11092bca76f2b645728afb2bde47c46d38e4f2b824edca3792a31716432c8fb8ff723fe50a4906929d194632449f0944b182a2ffcaaf8bc317422eb2b87c0490646026c84c8ff92a2a0c3c1898bdd17165c3c4438c85110a53e447581452d8e2fcc5818a7b1aae356c6a8883f27aa03aca7d91050442084c113814f01e203cc0639273201235fc0c4908d1cd60d641598e82ae1f0cdc44253b79932326c1ac83a50fc606246c5818b0402070c8199009276e0104190877d2e1e38626d3d6d51b4e3bd2b49c8872e260cdc4425713ae22222cb70874f07aa5b34a3e927b22364dc47c58b0302863c34b898885249e0edc1dd887d17165a4caa0971111165c4cb4996e107aa3e2c0a1927b22a25894179926d1b26055c70c5625adc25c4c442962528d21aac110832300924dc470c93cd1b263664b6590531aae354407796f12199550602483230136426474690e32a2a5504110963f1b265262aa0ca7b1dee482c9a28a0b1dd25b5456891ef1df64ce444587f918e2221441f90c717ba2fcc6558c1f10aa214c66b887915ae4d9c57292e12bde4e34aa08a0b1dd25b5443c8ef724162b4456b8ae525c257bc9c6934523de3bec99c888b1956307c66b86b10d56) (q (ReplayFast.packedGroup 6 0x5b6e43a96e12adb1b2c932501d910e4cec0948ed9110a4354b7094671116496c80e83371d0e55b46fd96db259a3a2c18391b107aa3d2412d926d24923e02b6dc885110e0cdc1ea96db22525b6ca33888b2ada37ec92488851d0e4cec8158ac323d24354b70925b203a2b648f68b03110e0cdc39e8ed923623edc6438cd7264a0f5499483bd076e2e2c53d8efb1dee307c9058acf15ca2becaf7938d18e25c1c1db8dfb110e0cdc1ea93271b2655cc1c9835f06c635ec8845707a4da5c1c76d901f1b4e393cae08cab1aa22f7481787570ea6431487e8e6f008e450c7d491bb1c755c1e443957307260d7c1b1901520664eb4b8356dba8ce222cab68dfb2492221474390d52dc24cec92d901d110e0cdc39e81291db246c499283d5028e5b6c89f8391253636f418393f922ea221c9938d93296d45d69368e6722ea01946ab95e307260e3c9d68dab056e467c82255e39d021dfcaf1804102a635b483255e3a03e3b6c15256dba67640ac86a96e128ce222c92d901d15b22b0c53d8ef724162b3c5728afb23d247b458195ef23e23a4c92381472492221444383370e7a431c5f991b11f6e321c66b9329077a21f45c58cab221a4e3460f90bb1e1a2f7463896db2bc63bd47d089f70da2150c29f84792b1a417aab6d0d52dc24cec92d86cb22d549264428e8721aa5b84a33888b2676496c80e8887066e04a476c83d523660c749248dfb1d1651ac20f929b2ae63b6c14a82591aba3d74ab6889526223a0c0af90331e2a053c8945249a676496c86a96e10d9645aa94dc38f07260e5494d94c3249207fc97493049d0f0eec1008e86a6772214443833721aa519c44596e110f249ec80e50d5a8ce222c44296e1264a0f5474f90d523720d0419b88eb110e439c43c933b21aa519c4428337110e222c1ea853b0a663cea99dc049064608849ce80e32c7e1cf441f807721fa4374939933b1d7239ac6c2c1191b0a44f2b7acc9919360d64b7a95f8a1ab435474f8eaf00923d341ea90511d1a519c445873d064608840718f5d107e1dbc7fe88852dc24ca41de887d1b6a0f54b7094671d5e222c74f80491e9a1cf4828883f064608840718f5d1d1a1dbc9948885077a52645c58ac323d2282c77491e524162b3c8f78a7b2daa2b2c57390bf23e60eec1db8c1f18e2431c9ce8bf31ffa46c466b93252672496c9e48b032bbe57bc9c696d1190a32acb3c86170c422b6472795c12b7a2f743ab90c5226243f2b3ccb8b15863ba48f2920b159e29ecb6a8acb15ce42fcaf7938d23d247bc8f98cd720ce43ec8d5875713ee2f749ac96792b7936d643a86b109ee13e48d584790f3a418487e868d0eaa1d5c7129082a1ab0f5488d51319cde3cdab68ced904b24e6420796d0a0a30c8c0248221273a3ff444283d5110e3b64094905104b658fc0ad85a70bd644c486a5051910e55cc1528d4d208944c699483bd076e0eec43e913110ea1ac423c905ea263221c9e49399208a44c27a6cf4d28ce222c82896e110f2439c93d8b0315863abc5058ee923ca482c5678ad715ca221453d96d525c257bc3d987b1271227dc43a933926b257ccae0946f23d247bc8f88c711082185c1918e9f19ae2fcc86390a11b6a3214912942b099e49641de8b8b183e32ac024929f1ff2364c5ee96cb2b7a01946ab8d5b19324adc1b193aaa44b0f54a4c4f4d87aa446aa15cf6b111536d6a33888b10f22104b708617110a428487387b30f624e2443a832300923a7c99287c71b6a09641bd913902323c6c073942b1d523d747a64db587aa5262828ceaf10f20f54828888529f23a7c8a383d5110e0c8ca4c825b04b25b1ca3388792dc2515c9398049110a4c941ea929f1aae36d4912505190ea446ca33888b0c2e2214b709329077a46ac4219066a35721f43ce847923561bcc71d51ab89ee1ac492c93891c2e444271dce3b221d35666ac8da29b6b089c6da5147a8ce1cf44454eaf9d5e53e44424d5985624222757c4f510ea13f427f946711162214b7093251d5e21f41de830f215e3ad41538d591bf6185c30f8fa910f24dd473a90332d8e019486681ff0402533c8a38f37107e408c87e877f24e646ac8284d599d5e21f499284f510ea22141de830f1ab23a4c0a284fd09fe3a7ca3396e12d6e51a48fb9061110e3b6489f83911c9a508c0829438a3ef5b840a28e93110a3abc43e83bd264a13d443a830f1d6a42bc153956b16062b0c4fb8ef523ca482c5678a7b2daa2b2c57390bf2bde2e349c691e923de47c40a18147183e243c74f946719ae222c43c8ad726be2b844438c870e7a2bdc7db91f72b8243146388bdd195635428d5c073233d451e43c82a9110e3b640949147083e3a2a757cac309ea27dc77a91e524162b3c53d96d515962b9c85f91e923de051458195ef23e23a4c0a18147183e21d427e84ff1d3e519c66b888b110a5b847578dfb0c2e187c33b8fa910f22b649ba8e750de6393cb638bf32b82431ca3791ab1e1a355c5ee92f91e6e20fc81196d318e232ac87e8ba10efa1de49398bad2d8a47d49a98ff72abe47fc5ff9429182a512c9f0934d18f25074608815102aa4c3c5fd906517ce070c98c95e917522e545c594070e2e417a97cd46711163ea473a96c71aae21d430b887900ca37ec44288871db204a4ab692f9040221e4443812907aa545488d91ad1d1546ae27a94671116) (ReplayFast.packedGroup 6 0x451ca2b4f899f12220a86ac119072a44e27c4c5a71f125b84a33888b21aa4da444293251dd621d43588ed91dd621d4358946711163e2419196e121aa4da4024888507aa53f423c879d096a4694828883f1d1a462487e911a9db321f476c96e128ce21d435888871f1a21e41ea8e8d111620fc44283bd0e7a0c8c9b48049264a4f3475c82ad1f5a46e41a0834321fa419c872913b2a9a039c0718e6b0ab23d7473d8ff29f5b21d435893691f5a44fc8d891691f425534adb85d50ba63f42aa6c8750d624e74aa690e5234a39d49d14ed990fa0ef419183d5066e3eb489f941122d20e3c1c9839510f237ec76c81292ab23a2c78a80752e1143f6445873d23720d041a190fd21ca1d5490e4f8da1ce50448dc927aa3134ca41de8e2520be37c473686f5231141463ce84790d620c8cb708049110a0f54443833720a24ca41de8e2520be4d046f88f8ca0a33eb4a08887920a246c4872825b296d3bae7c483232dc2519c44590d526d2012444293250136039c9ce8eeb107e566c7c496e128ce222c86a9369064601249ea8eeb107e1cf41ea809b110a4c94846964507aa5b84a33888b1f1243549b4832300924f547ae8eeb0e7a20fc746876f110a0ef4a4c83b711d61df404d80e701e603dc9ce8e87264a42349e68eb91cf6046481e82c10586485c7da927b1eae5b447658d9321753d5e43c8f570c2e41340328d5521420622b22c1192c8a21e403b81c1223646e41a090dd20ce43f4b1f94af1bf649cc0c7559b90fa0ef4857959b299e3c1c05e81192c8a21e40e090cd030e37ec850564591161cf48739457237254fa775c88500925b84a33888b26d20c8c04d80e701e603d4743932507aa221c19b8eeb20a221e430b8843214244e408c908ca493103c7b04f89a8ce222c7c496e1249259148dc90e710f240ac561934d13ea3bd48f2920b159e2b645728afb23d247bc92c8b8d23e64c9444290d510ea1ac4ac388eb1e2221f419b8c8519ae2fcc863873d107e31c487e8f9d17ba449c3478cab160657bcb77938d1c9e5704ade5127a64a4d34442964511d6496443e91b928ce222c39e96e1249220fc87e8f9d17ba31c486590d510ea1ac4ac38f1121ce21e456c8337190a0f548938ed69f135b8492494672c8a46e4445883f20cd4966b70924928ce59148dc934d110a23ac86a88750d620f54a7e8875095e222c39e883f21fa1d5481192591f12449e0a291269e2321f483e940f1e223ad2b22d467269a21d4445888507aa5914a33888b2dc24354924934d10ea20fc39e86b12b0e53f423c84b5234a56042a4927b0b4e389487787e50fce58d2b22c87d077a3eb469f534da492519c445883f28ce222cb70934d2372419c3108dfb2492439c43c925b160640ac56191e915b247b44428337190a435466b8bf3218e1cf487e8c71183e49cc4128823174232ac53d8ef71b4e482c568937d1c9e57bcae096450e7a37ec3ab9023292a0d0c1a0926d21ba431484091b32c5959165ee96450e7a5bd4971877d248e408c92c52e3adea372c97887a925c559168f8946f175a47d49a99644a69b0f5488d94672492222c41f946711164d34310929b110a0ef45c596e124924d7c43c925b160640ac56c8ac314f63bdc9058acf15ca2becaf7938d23d247b477d9327190a43541ea873d183e32ac6a88c9919360d7c1b183a50fc640548198e7700823c9ca4092f49aa3369c72795c10d962e845d691f518e2222c39e90c717e6335c5ca93531aa22ea4aad8bdd23fe1054a1496c5241a48547d891e123ba328c64893e1289630545ff96572bd2572c6eb921b28d23e842d792591e6e408c3ab90fca903407c8d99480a69b519cb70924926be21e492d90d50d9645aaadecc1f2b794a6eb7090d528ce49249af887924b637ec365916aa64f519c92496e1264a22149af887924b64c9c0948ed91d0e0f5494d85a72dc2519c924935f10f2496c993888b269a32ac69f8c1f28ce4924b7090c717e6221453d83bd17160edc9af88791db2496c58191b11d0e435466b932507aa27dcb6a8bdd06163914035926d0d9643bca349179219a412412c9346a09301ac20a830b209245e486696e5266a36bc6d69141268d4a6e89f837b071e0e4c1bc839125360c7488391092252054c9d6911ea69b4d7c1108878adcb5b949fa831d0082441ab6acc7110f240ac56c8ac31dee482c5678ae515f657bc9c691e923da3bec5d08bad23ea3fdc8ff942902523bd4b6a8e4f2b822e549a98ba92abe2ffc60a944b27c24d3463c941d18222fec5f395e9176a572c9d6911f06fe526299dd6c524354c9eb7090d51bf61b2c8b55249910a0f54443833724924c9ca33888b21aa4cec80e96db0c2e37ec43a86b1110a221c19b812907aa53f47489573259a46649eb928d213a36441c88ed907760d7c1b1931103160c7481993ad00823da26c8cfad1a7d55ce9248885110e0cdc1ea9129110a221c19b933b28ce222c86a901d2db65b8460f88750d6253f474883d524925bec23c902b158627d477a91e524162b3c30b8ad915ca2bec6fd91e923de1cf48638bf31db23edc6438cd7077a0edc1dd8b8b18e247ccab98edb203e1de43ac957f17ba1a3c6c85573910e55cc1c9835f06c6062c81994c3275a5c1a993d22d10f95c1e020831d0549492680e94671116051469f88749d170e3caac8377223d)))) (q (q (ReplayFast.packedGroup 6 0x2f9ab6ad7031811375e939840721f1572e1de9342a5071d34941548190f2185c9e74d518166220ab7dc8770b5a5beaa2dcf3728b54c9e23c9110a2c308f48b056238a8a1df4b11535fa8d6210c8ce529b9ba6373c6ea88492b01491e39e87412c855bde7a396f6a89b513444452e3880e4ee29c1c11727055bd67498f8aac5b00fc15f9018a103220c191874f253e21d48cc954f10f6202c40990e90d6221da88bc919222d431644383c5071e3b62a4ace0b20261e347364e03a32e380c85e563591120514a7c4eb59ebe3dfa84fcdd31b9637449398407082a531c84f888a9daf029c05c927eab7b4b64a3c524fa1ba493a893c87524fe1ae425c890b2d615afe44483bd2d7d3e762f384810bb941766e78dcb10ee4c3cabb905f10ea11dc82e4f118906179c78f50db84320f4c86d52598e7a392c4405677a5323c9cb3b8e6ca69b222ca358849233a05e443c54cf82ce40528d1c16f2345594eb299398a143350473b8eac9ee33aa43638f70a353220c8d48e969aab21e4424917aa09b5b8443b545b907e516c4909100acdf59bc6094ecba9625592b68c6c720353d5ea3588491ede21e2a54d1a51c0e52a27dac889242f5b8443b564591120d3c7c5508d9102404c7029028ab370b1ca1754b7844201240ad5529aa523c927b0c1c5073e3d8290ecef52bcd4d669ac8876a9eb2214a7a88e121a9590eb21888aa8d751ac4258886a28b523c7ea9144ae1322046e58dd11e4e1cf48b152dda0564b7443c4e8b89ea12d43ce854508f21ac429151fd9ba6372c6e891fcaab30cfc442526b9cd2121493553a3a41629ec77b4ff391021d0416b554da6520f02ae6ce9f0a013f2e7e58876ad57029cb555605ac0a40b27facdc11fe955feabf88769c4722043ce8e22acbf597c44055f583ea57d2772c1671dc93bae1a58eeaa71f4e3cae65501ad8e54027a4d38f1e914ebe9d788889de73bcc43f51aba35621daa82d50510f55c46b888888a1ab4354442556d89ea55b2b86d70d10f559d6b3a887a9f8f3f1c445561dac3a2202b47d68f11015676ace88809e0b3c1443d4f039e062202b2dcdd32cb5568639d95a0a92734a4a4953ffa7fe21e27fdcffb11153c862d88f209fe321e47f89196aa873aa4aa1510d8fce44328d8c34323615a4e8d99692a823504443d54d38cd2534ab5bd6b710f54fae9f5888aaafb1cfcabe54638e7e518a756cead180d516ea2d888aacdb59b4441513b9d3605442ee514ba1a2452a7d6d1091a8e441a75cc3bd22354cc63f587ed26614f36a1a8e6ca387470c4454f8d9cf6350287ecf5f20f546269bf8f8aa1f343e44454e8d907e1dd2af5d4692bd5579644595e5250954d6a9a887aa0a351a435890f4ad9f0c8cb674ed9910e44cc465912e9dd710949f74ead9812505475655f197424722a4cd49910fd4fe69fc95f1020a4112892c583224a16dc2ef549987aa5262b7dc8770ada4d72b55c1f92d553aae1858eaaaddf5bbc43b522f91120ef419f924aa8a35144733566bacd6220a78acf5d1e2940f66e58dcd207a48ba7bbd3292255462e8d28f2522da3a449a4918aaa9f553c44156bb9d2644aaaf3ca8d10ee29ec86f95e69c5b38b47148eb2a55b4ab43b757038f021e1444b551ba162546ab45d6a52d1654aa7c3c87f079a096c8835147910e451c7354d7590f240cc73590151aea448a790c61f1e4148d643d860d24694f5e8df8ed49e935734ae052cdadc221fa6afc2b12985352698c81c9284d4ade36086cd21493fd62c292baa5c32b2c9be8ae725c1466674f8f90a75f5b8443b548d8f3e5232b67ce6721ca01149ce512d9cd640cc8964d539aa6355c7c855cd9dea479454a95ed159a46f4ae6902ca4cf21dc2d39314a85f0c2ca1753699116101c19c90f6a45b16d47c54e059bfe38149bb5605a38258129c8cad927215596ab28c98ac0301dcb0050b3a3720cfc8825501aa02399aa29ca0b26724e4a992c8750f3a3fb27aac3cf1ea946be70091aea9b721d425a96b0a2ff21dc7dc85a722fe535ca6d517f90ee169c7dc917ea6930c549a44f89a1be21daaa1cf5d0a7e038a9cdc87d06124e6a8e1c61722015c4eb898882a6b721ec0fc816126b559864fb887514164ce4b3055d3958621e456c902b2ba540b677a91e5152a57b48ec902d2be62b0c8e091c32a864742a33d37f21d54aae71092aaadc35b84a33888b1f124c948dc873d28a54c96a33888b1f125b84992873d1b714c96a33888b1f12183444296e107aa4c94859922d264a221ca33888b1f122214b7083d524fe4da4a338f892dc2222c992860d24cd4da602493692caa1cf4a2c946b2d9e4ebc04d8882a45b48b443e53af910e4e7407380f31e36451e822825922654c96443946711163e2430686ab110a5b8499283d51d3e451c43a84f50972220c0248323275e451c43a84f511060c8c74f94671f122214b7083d523314ebeb58887d077a4ebc7fa92b71a92357c822913ead6321d43ce847922dd466602488871116209c39e945728b221e4a35812904423ff4b6791992d61451e74f88871f121aaca33888b110a5b841ea914710f204a439e9459259a3d24b67919927ae3b6c12d8f8707aa519c4458f892dc2221493d97032d753e1e02482211e3653047fe8f87208a46cc7ae80771cee3ddcb638f272df6169c75e5147a8ce222c7c488272dc2) (ReplayFast.packedGroup 6 0x4fd4adb87ff27954e0e6fc888910fe0cfc94f94e32c7621f474f9647110221dc37a86f307e2420441f8e151f2a4e0c444833f10fe220c74f9647110258ec43e929f07ce0c8c8408fd5107e3d7c89c9119111221fc19f8fd5253e58ec43e8e9f2c8e22041f388830dea359443b930f1bf23d7484c83130de654541f8832325023e2c7ca8df707a64cdc7af8ea5227236dc9888d892c9d4e0e79093371cd24c3c73794311c0a551443c87ff022e45549c192709b371dbc7b5877f0efa4f246b295f32d8a519c96b950d263239ac58196e529ca4e34ae08ff72c722e548ff955f175250a45ff95e9182a2f9ca258bfb27c23044907941d18f2324c9848d9b1ebe3c849c49661239a3bfc77c91c72456327c84b90071d42434c65591da9b3721fc89c9157299e36c46cd8da529860f4c81f5451910621fc84c83132a2a4a7c1f5833f1ad651446dd93b1076e530a7e0c881104e56746b24dbb90fe4a7c1f39451022e533a6b5c225234d514643f929f07e20f9cb62888321320c4ca8a94e307d60c8caa29451008a0f4c1e38ffd1eca594c9cc8d6b1b75446673c94311c0a21e43ff93c92b6e41149e5533790ee169c790933722314b2e0b396c4a8a321fc883804528a159460759651220d514673394e328a15c0e35986a9214a5c0c440830b058e4b2c7e050318d823992b24c883061e3e029c8d6a727215b9e2c390bcadaf3c6c05f96d69a5f220c1698d2d1a5e5b9c43f56eda58a3c4479356018092580296fd3752781464e6c390149c1337fc7049192a77f075c6e78e7d277e534a740d30f29c1521677e9484a7af4f5c86953ab9ebe3a4431c93aa9d135b8444050d9ae0e07ca751c42b1d45535e69d8d3303f240cc0348161219940f6a648e6aa4bf492c88d925f21624b02810c73b20414f0e6a88e9f1f41359643b930f0b4e1aac98a8e6d08ee3d448d6d05f1ebe4ca48ab4e1986ca0edc04d8323067e38641b283bb076e4ca443e959b11020c8c04d90e310ee0cfc91291ad06ca0d9c43e88810646026c8718fd5079a51a435593ab031e359474891650efa1dec3bb877f27860edc994887d06463f5473b847722263b7c81e87351cd65be4a6b81cf21b23a2405e80cb1d024c4286cc6b129ae436443a8e891d0e22529e1d2871cf65b2c9e1887926be1b1c98f857d23223b7c7f3853d1eba4b7a8d6d1ad265221dcb769329110221dc7ea96d32c9240c43be87790efe3c9c9878e7b2d96445470e93c310f2185c3638ff0a0630d941b3809b06463f548b290131d2220043fd818903be43fc818958f1d5221e4a60938527925b14b5e8e6b0562501a8d6d1a128d6109420d842127325bb443c86c706ca0d9c43e888121c621dc7ea96d32c9246b479391651d22362ca8a93109c3321ec0a5814d215a3cac20d8421293e08340fb90f4a35b21e4b65931f0afa3f9c8c88f5d09a203aab76c5e708ee417a9e1d64906ca0c8c9c281c32d7a4f0c18396eca80f0c1c6cf96ecada7499cb2f52f990ee11c423b8881221a563c30b86c710aa1fec8769039202637d47e595cd263e140c9108ecca87321f443b86b12c3a11e4b409018acdf2f7c77e966ea65721ec04c932a9c9b21d423c8e06a1b351a435890d910e935366a38d4d1ff947de3a7888aa31346244445561aac22e848e64e5f86520f647514e6190f63b1c35691689cc7096c9bf4fcd8c3a3f32732ce651cc6398472f85e529ae463a88bd1172231412e79b888aa203210c7cf9100a6674ccc825552da8d21aac87a4f53910a09241de833729923d4c783952c9ab74e24a274de19bc2377478f56cb8cce071c43c535397424d4aa15c88b0e7a5162912c2d50e7a43da898c35306a24392b3ccba110fe47d48fc95a927194d4ea379352a17f4d3c5f35353975a4d4a6dac5410a86175a7a6c0f3007e03ba757c2b31abd44f653d913ca347468c43d513d91063bdc444913d10ed5ab642196acad57086cb55513d8d6251cc9744f3b861e426291dc62124754c1643f9499064601246cc8feaa5d32a3486f8dbc9d074b84af751d5a1d62b5a8e8cf0f1c224c3a727cac32dde393c8e895e723a9563690e91d4a59b178c9668f1e9f1b3e347565523941621d499c9522adab5b546035065910e09641c98ed8ae270c2cb894d6d880e0ce48ce51f5a3ea2e845d6519f8b065c02951cafb25462b926d5c1a1034e038aaf1c88907aa3e2a8eccef523b147ee8b28fd523f5587e44183232c3d5b6ea3596daa2eb21248944dbd952a57b271dc32310fd46eeaf7816f1605450e441954f05a25512817d0b12de935ee3a7954e9d573aac44157078416086444a549d90fa0c3ca4e52498b4e21dab4fc3132d3d36ee6dd94c32491364643d86cb203555e6abc887aa13b2b9457d528dac22571aa5cc57d297155ce5c6828517154126561902b238956c679395b11cd948165d0946f175a47d49a98ff72abe2ffc9029429241a3054a2593e11922328c8ee90071d42434c8ed8c9f191a31e4a0e8c1120922feab6dce9b03624f3a993d32710ed558e44390b107aa461c37c92612ac5407644483cd1f15447e7af818ea25339b494c914189921962710c8790d9213447104dada18e4b5298dc6c9263536be1e98daeac4712d4b114daf88463a8ab72c87f17424c648fc563990fe2e8498c9638a0932e548245347a3a640ac8e85049abee)) (q (ReplayFast.packedGroup 6 0x15fca50947ca58b389423c96bf10f934be442887f11123a7c69784ff121e591c44092171b364b147d488771e224b32962c88910fe34bc74f96471102485c92c84fd09fe3cdc487883f258a42c41e692f320461de43be90b12b0621da979d2f329363d0c29a959ea58b21dc444833f10fe34bc4418e9f2c8e220490b925909fa13fc79b890f107e3c44966949b1ce64b14b7692f5203e46ccb4990bb1e5635147c54d9b8b4e21da966c90f107e408c79392cd0a6214d4a434d2f9a5e22246cd883f1d3e3f049df8e791b96374443f88832c8e4a7c840963b21325454191888107d60f9c1f8887d26920c4c9e4877d1ad6597c8b296c51d2237fc735876f1db6514476f8d9f078e3d8499a53bf9f82366c444887f1d3e4efc4419647210258ec84c888110fa4d2490b8ff510fe58ec5c58a0b1dd24794905934511123a7cb238881242e2a34b778ad123de4df48f990c7110642649a4887d253e0fc4a7183e717ba420460f8ad91b364ce45d08d2f17e613dc6fa89f72a46542483594f318e221dc56196c525fa1dfca86902b28ce4b5cb3c938d1c9e2c0ca7296072c723fdcae9955f23fe4d3c8e68bff28522f9c77f8c1517f63be4a258c11238e4f847648c7b2456483c6499309193e425c8038ea121a63b5453d91e69feb3fd43ff87b11e6e404c9308ddf1bb2376c43b8779257e443c886930f1cae4adc78f4ff59d3e20fc69788891f823fd443f963b1716282c77491e524164d14b238881242e5bbc56891ef277e4df48f990c7110642649a4887d17ba0c8c8408c1f15b2366c5d08bf322b24f047af8e9f107e34bc4448fc11fea21fcb1d8b8b14163ba48f2920b268a0cfcb238881242e5bbc56891ef23e6220c94f83eb1ad6431c84c934910fa0fc4a7183e717ba54548408c1f1b362fcc6e188772bce169c88694f32a1a59e47fb91ff1d9e4dfc58195c126a6557c5ff8c1528963a5470c86ab25be5c1495496d32a1221543438f090fca18c473290a49c33282c77496ef10fe579c5668cab11064a7c1f58d6b21320c4cb1d8b8b07ce591c5ee8c1f17422b0ca678e1920563524a744ecf90ee0c4c19f92811f2a4aa4a6a53c19d3e20fc4448fc11fea21fc441929f07d635ac19f96471102485c84c8313269258ec1f883e72a2a42046cd92611cd2377c6ec8ddb221e21dcb7e85bb078e3c7ca6a8687278145668ac8dc30df632ac43b95e70b4e2b34a79950d2cf24e347fb8bad23fe3b3c43f88770b4e3a7cb238881242e220c19193c92c7621f494f83f107ce0fac8408ea90ce21a1cb5c93c11aea386473e93cb261e4c4ca0b4ecf9d9e3f9c7fe80f10192581cae68bc30a06557c9108bff1d9a30547a8944b0cfe1aac74a8b031586386481594e89d9f169c4408f1f259a179c79392872cbe3b442838ecea2b30cfc74f96471102485c4418323279242649a4963b253e0fc4a7183e707d642049308e691cde377c6ec8ddb1cce443c8ac93291e1241b475486872d724f049d88d74a0db175c8368e9b1cfa40cc89153b1822e4ec46d091369ccb552c7324d49838a070c6a44ff590fe220c94f83eb1ad6426418983f129c60f9c19195151b8a3724739861f1fea1614aa28877008a3d2c7fe93c529aa0accb6b53bf90ee3f046cd88891a5e3a7c9df887f079a0cfcb1d887d2dfa591c44092171106426484085a7255238629dfc889067e21fc74f93bf242e5c449b88e9711014efe44493bf216221fc19f8f090fda1fac7e08d9b1a5e5afc43e833f22360edc1dd85a710fe3a7c4419647253e420484c951511020fac1f394e307e24d246b591891b763a4428397030ff6209caf5958eae07404c3bc9703261e4be482f4dbba07241ac3fd97032b1d3866441887f21320c4c94f83f129c60f9c9c283232a2a58ec9578fd3076e3864a618dbb299e096408b96d72a8a365e0228ffca5534d242d386ab262a4174b2f53bf8b4e1b1c2c486171b3621fc41f8e9f277e222443f8e9f242e4aa444053bfab923a9c40487ff101e376c9d08df51106591c84c934920713f0641f88790c2e422c7b58f5d09921b1c2c48d9b11120cfc43f8e9f1106591c94f90812c760c8c44083e729c60fc443e9099242e3f04b1d887d11060c8cb2390e3213237546e78e7d2cbe5b5c07593bf008a405408b95449f833f0419f8881242e0c8c43b85a7261e53842ef8d97216247ac975911b04a63864b744fc190ee169c9878fc10bc253842ef8fe7216203ac80c8d992dad366e444833f10fe34bc74f8fd51106591c94f90812c760c8c44083e710fa1bd490b88770b4e366c76d8fc128a221e47b585890d8e13247404d9b90fe58ec5c58a0b1dd24794905934511120cfc4418e9f2c8e220490b8d2f1faa4a7ca71887d07ce21dc9748ad123de579c566953d23e6437c53d8a8d18e2426418986f50de6431ca8a83f117ba0c8c8408c1f17422fcc41f8d9b11120cfc43f88831d3e591c44092171faa4a7cb1d887d07ce21dc2d3909906261bd437983f107d60c8c840883f1eba4e0c6fc8f5f227236dc88c88809b6f4c3c6b2887f06463d7c752913922ae361c6db8db1075259447f38f1f1d52469cb274df99bf2222443f833f253e538c1f3887711063a7cb2388812c7621f41f88323107e3c847348e6f1bbe3764aa28d712272455c99483a9266e3dfc885930f28d21aacb168e791c0a) (q (ReplayFast.packedGroup 6 0x21daae9c18126fd58e69a48f809ca339443b74e4f972e424ab5bc805100e5ada8adcea921e93ebe4208faeacdf21ec306926ea90b5214b375135910e44d4477912e9b0f361c8ad52fdab461e1cb035699ad3221eaa84c3cd223552eea5d887d219621fa98cd31910fd4206840955a9d2f028474b552387ce42ea6facef525d229f292ac8851cce495408b90a69feb437cb3995d6a6c707049b151f5951a47d27b0cf892bad3b7e60a8bff28a3557c840cba117514efe19193c8a15f21f415390ae9f8342c488d54ad8d96169cac14eb9866e0f3475c555da622446aaf6c0b1286d4cfeaed933f2395371e6e28dc70c425412983c40f260d3bd677a95ed2aba52b48ec539f8c0a4e7ab76cd2f2a1d567eb0d94912b8251ee81595f2ac0729ec774521d869a096c99e52f3910e0f3476c4da79dd2369c50551238092175ab4cc6b1203559ee3bd967b2d31585e2d99616a2fb0dfc883507fa7121ac483f52cd9abe0aec81953adabde59e26afcd5f2759435e86b930ea58b35ac9be505b90fe416c7334e2991065b1ca8c80ad1f214d4e8ec95d6abcf0b449bf95789d3337ec9208e992bcd57ce56b95d6abcf21ec85ec8790d8e42f2b77c87b1a5e185c84d54f390f22b648158ae12d69555eaab88809dd33ba4af6955d295a59ca8fad035152a55749748a7d2ce55a8e43b8a7b21be5a8a741d1e91d0546168eb8d6b23de4df48c25563879a558aaafcbc52abd595e5e29656aab72f14aad546fa8de47d2a1cd46f175d4e369c691f4ad874e345d7550d95f25432ae0caf92b814e8e9d18acea75f4e8c5685345a7464d12905d20b159d35ae9058ad0a3af482c9a25359a6b2475a8e5d35915993bd677a91caa3cb3bd48f24ee99dd2472a9a3d3292162446a8d4c09923515726ae48886a71f4e3c9a34d559aaa221a783c27f1e0d4406880888aa8b7516c4455713ae26220aa4ad49511015476a8e887aa4d7526c9355605a71e58126dfcdbf10f535b66b6888aa69b20fc9a64ee586723b92a5fc73f297d411e0569046aa0f541c4454fcd8e8a3f32999d33310e9532638f871d222157e678c90049b7f13e46df56f3ade6282a6b0ca951f1257b2741d1ef1d054616af7950a9d073a0ca85513b90f22b6481591eca06b3ba48f253d390fe3cee79d88829e1321e456c902b213950ee43c8ad721924272762c4d1109253aa857c245215d445e88b88769ce734ec69e8d3728d621248a35065910e0cdc83253a1a4e6101c7fd4e2dadc221daa50cd4d1cd545e60b3933aa72347049c850478592411aa9cc8750f3a52a2a6ed4dd10ed428e43a90a32a7245e2b00c3232c0134be697887eaacf378cab34d2f9a5e169c43b4d2f9a5e21d4441832309ee13e4486883f1d3e2214a508ec71fd23e04aa983ef07d60f9ca7183f105a638b47f3803f00920114aa293a11ce639a479b88771102045c37d934911123b14b0e943b1d521b1c7848e7d0ef24f4c81a4f09911221dc736930f20ba4ca47848f77223644dc89d91851ac257e2a1dd3dd1e3e46249bf94930bce42c41e68e9b28754e86697887509f213dc441955329c638b402295451ce639a40248fe707ce3a7c1918f8126923b1c4408fe9110a596c43b8889022e3b149968779261e3c7c341868727413c1e7838283299138b6697887509ea220c1918e9f1c5a3ff4aa983e707de3e049a48ec711023fa4486883f111235ac071939d1eba21dc81593af0efa58742a9876f1faa536c76d887d2d863d929d7c83f1a5e21d427b84f91d8e2204444890d110613d4191888529423a7c7f48f812aa60fbca7182d31c5a3ff49d7943917e627d477a8c1f079a35ac9ce94e529e632148f2920b268a2a34b778ad123de32ac863934917ba3cdc505887714f6579c86f8479159a420ca9e84b90a0a2b0caf98a212c0a4704a86935323e259e4aad955f23fe2ffc60a944b1d2a483463893e11922328c8ee90071d42434c8ed8c9f191a31e4a0e8c1117f62f9c9a7952b20922c0c56c86891c5153ce8f2920b268a22049d796ef15a247bc4448cab218e2f7479b887d171a51349bf95e716062b3477d953d2bde53cc36392c4a9e7321456c94f32b8231c49024d6b911234bc43a890d110613d4191888529423b1c74f8fe91f02554c1f78e2d1ffa22049d79439078e0f3485889f51dea479490593452dde2b448f783eb1ad632ac6d483f1269213dc27c8f37183e2fcc41f8ea90422085c58192c515b24df4af791f127ba596c9668e690df645f474d912325e60f1c1e68ef52dde2204863934917ba52ec5d0938109722b0c8158acb243a580c0e2947aa5e721f418694c2ac074e348fa8ff723fe2eb45e19602a59b3d0c2c285df1bce50ea9eec8010ff65012a1cd349110221d488d96bf10ee4ca443e905d287211e437a93dd21054b1644093af11124d2430b94050ff6214c42a965b1c525afca3e887d20ba3f2c7114e2d9a5e21d4441955305a6538c1f78e9f06463e049a48ec711023fa4a50888509ee13e479b890d107e21e430b8e2d1d5222249d78f6b099238a488d96bf23124ca443e940520ba50e43fd86f5298d38b6697887511063a7c27a832301c63d747b54e298b1242c41e695c8a94322244428d2f10ea13dc27c8f37121a20fc19f94a11c523c8473486fb0afe38b49948f09255e45f2a50c33f0afe3cdca508877258a) (ReplayFast.packedGroup 6 0x546cb5d94771e6e5722b5ccfb92d72225aabac8870df238fcaba57218fd65722ac5c8232b155c7e64392a0a15756e47b952d5990a221c6039415218e4b54855517d86fa45f27e1cfc3111546d656195a32dd234cc98c956b23695c76b38955f2dd234ccab59490a4ab350c92a571b850e0a248ab5353951a4d4aac6c9f52b195c667128e22ae2f27d453d91d8ae2b2b0c4fa958d1de546d6a098ebaab8757a45108a1f2826154cb034f7398e222144408bdd2d122f9c9018bfb285249c4a2596e32a5e507c9088c071812505470287931ee63a82b45cac313ea4764aeb968b10e9487eb088ebaa12b37e49c8550d958627d46fa8acb15c2479490592e12b1a5432b57cf8923894946424888b28624164912919b1bf6380ab85d6a92ce24a82a3dd6b528f654327f0d40329b54d4e43b8a7b21be4d4a77fd3931dfe3bf2af0cefd2bc14f8e6f48bfb27c53cce43a8f8f1d96559425a87971e6559160a59644abc3431ca99503fa40631c44428bfb24e240fcb5e8c0718125054af0503fa89631c4900941f241240fa953d085272156cea198e68a9cf3214638888517e6431c90194e69c473c9c711520f98e222145f990c723fe37a45fd94292896507c907528dac224e42b45d68b1b9e4a327adcea920a13bfeafe95a29f1b58446fc8f8ca9cf3be4a14941f238e484463c94e71dfd5ace43a95651d961e648b6503f98e2221463c903f261247748f096b31d41421e9018bdf29ee5af45f38de92bd234cc7c65533a402507ca14920ea51b2b0ca95928d272153de5f9920317f649c4b5e4df5a3ca37d29d3c88b10864e9aa7dc88b108653ea9bed3af26f94e9e39e90faa7c74f8c70e4ea386423a8a9ecd1e11d4138769088e1d242a326464d8ea1074e4f648f04d8bace2362a839d07313ed589eb138882a847512ca97915da402507ca148c7924223234652915ca2cf3a448b35149a292508c9d356f194f63bd26b0cd612589527e18e949eac4b4b347504ec99df23b22b71cc712dc55bde43b96f70fca42929dfc09b277d4f6685093d8a2a315b4a6e52f7a402599cb5e50ab98e222145fd9271289642aca978c792422507c7028c091d421e1c7b9d2cd29ca3dca8aece0522b955065fd92eb2b9d3cbe53d8ee8adc731e485552a1a3fe37a4a1492a0a2bb45747504e1da4223872b7bc8771f9615bcb7b94dca41f31e49648da5261248549074e379c6e4ec443f515da3ba4b3271bc88311020c2c84c887e9c37478475050ab98e222146d2930923ba4b3475096b3a00e5b6690893e11f6e32129ecd41f23ba31e4984530d98f236926c5d1ff280f37a4b5ed42928964834a978e1da42a328c907cea123ba4782764cc111d9146fe8df8ca0a5934b24907503fa592324a9f0d3e1241d36969f08c92a4e3300460b520397fe480a8f6cbff182d475e8eb91eca68b4d148f651e9a3d247b28f7d1d723dd36269a291eea42b335c90a51e399ae478a8f0ccd723c1381666c9214ac5b33648f152cd99b24782878ce9121e15576aae8888a5bf4b7c441567b8eee59ea74bcd2d1d2d5b46b68887a9bc73ba46f15703ae062202985d30b11013abe75792ccab13562443d5509aa1222226e3cdc710f53ebe7d78886ab970cdcae551bda39646f2922c2c52489370e6e18874a43b48744435357a6ae222275cceb911114e7e9cf887aa6b3472c9ac52639d26498ab44d68910fd472e77a91caa66f3e247a45675acea27dab27c5eb20bd49a643c884924d159460b79368a34306ac0d091a09b633fdc90056d59a8217e4b6a5119acd22f9aa58d2eb1f193b2e7658551296136de7ea9138a2774d1489d4f619ec254aa6fcca210ab2287a9c1d1d91cad53d620394f49d03488428195cc9b332bbcb658aecadd334f469d9318a5d7372c6e694ba9a6734cc69a9318a3d7576c9f9816f16054be65c596692126595a934d2692a863a3aaf5c4852b595776aee952aa54735ac95191baa543512c66c92a0ae0712c439f93769b771bcc9c44da1911620fca7d53b19c5a2222836ce031cd9505eb0d941ca62755845f34d759bca39b2934c879109249a2b5cc7e520bd53a6306888a9caf2b6472b88789a93576ca7956d397be59c2b35cd312cd54aa6af49656a463220439e9230a5bf49b4b2351699d3e35448b44e518df63944a4356ff9106554cb7f56d5adaa3502b44d6892abd516e5ca9450adff5bfc8b84de39f12576a6f3cde71bc6417a72bd5db1cad476eaed961aa307192c8c156d58bf65b526f2cde523b55146a1c94509f373e6ca2d4edf972a512ca1c8edea3b7378c79250d3a1a632ac8ed507f9aa22c0ab2ec8791a6659726e1cdc11b8641fa99fca8d23ea4e4c99f54a18e7a2082861c5e721854e769ce94a0abfb21e456c902b2bf95bb6b76887a9b3b367489c4e199d7e4d1c71254b1a962503c2ab95649d9f59cc9e0c6cb1415557eb3893512abd4fc681593f0a2b31fac2ef4e5795c250768159490a90b5214a0e4dd9abee59a2832c887079a41929dacffd276a03aa6efcf112b014c2e035930aa46348c444050f99a5e43e290dcd3b1a7234cca3486ab0d62486c43a5261a8762b0c97056c3972a5b0a8f3d0692b29448e7f391229dab06ac0d980e2a22f21dc9878e6d08ee445a915cd511d3e406a851ce910a2a428a933d26710ed3bfe98492e6a4cf1aac93351cd8bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482c6fa92e123de55a45c591f3110a220443b873d110e20fc43e8eff25ee21fc44183230166470c58295ef271a3fdc60f8c8517e640fab8acb952e294e2e58296892e2e567a812cbe7207d470e443858910ea11e43ce85a70d623fec88691c30d8e208c42a869922e2381c8d28e912b9238543f581e503c6077c81290cd01d23d740ce8f6aa5ef2f744fa91e51586482c6fa92e123de55a45c591f3159653cc9c68ff715b22b8443c902b1416307c53d93532c62516c44090c7240221dc86f8a8d17e637a465590489dff27d48f28ac3241637d497091ef2ad22e2c8f9887710ea21f44408a0b110e20fc39e90c7190a437c5ee887f15962a3443d8b030b4e1ac47fd910d2bde208c9c68ff7174232ac7718c1f1dfe1624ac786c710aa4bdc4fa88752d1259c4acf938b27894bde90092f717ce5c8463888851a664bac83e96412d795c86af48ba9172a567c9c98a21143e5a0c2a99720a5ef431c63888852402599c97b94292896326464d952f0fc638745f98bfaa78b5a0c9c94eff93ea4794561920b1bea4b84af78ba11dc647bc8f9938d1fee21fc5658a8d10f22b648158ae129225c745ca8eff2e2a2f9a77fcc712402599c904888513ea21d4a2592f72a5e326464d87e1074e1f8cb5090851dfe3872931c887252e498ca0bc6fb1f5d412656c8879190a221c5ee888118e227d48248874aad3282c443883f11021cf48638c8510ee437c5ee8c71158627d46fa8acb23ca482c9708a8d183e55a45828e832bde505c9e28cab14f647645f9959f28de3fdc8ff8ba1212a5a2473b8de92c425af29e2c887282e16244fa91e51586482c6fa92e12ad22c14af78e831106222443f8323183e282c41f8881218e321443b90df17ba2b2c54693c52cf23fdc655909597422f744408c71110a27d443a8a7b17e647648ff959f2d1237a481f96bd17ce41f484a934ea82f27d48f28ac3241637d49709569160a57bc7418c1f11023214443887721be2f745658a8d10f25c5ca0b95fd28de2fcc5cb8ff728a232ac81f95f717cd55a6441888910fe55a482a8305061a4d2460f8885077a221c41f88810e7a21dc43a85a7212646e43d887b322364e248588f130b121b1cabe93ed24be513c79387f9265a596c72494c69e2727d48f28ac3241637d497091ef10ee437c5658a8d110e21fc53d91d92c36222444283bd2372446c1e983c71b465ad48f88f1303be079443a87b30f624e24655888117e61ac439e90c7190a2f74638887915b2530c9a990cd2c623a446e194fd1bd6438479b8fa9171a46bca0792049c933924ab150939102221c41f873d1ff62094411887f110a222443b956917e621d435885a711060c8c60f90cb1416431c64290df17ba31c456189f51bea2b2c8f2920b25c247bc5468a7b23b2586ca3d91f1212616248e18cab10aa1a645d09679278a3fdc8ff925d2d7a37a4b4496712c0a3b8c5108a1f171a15742ad84792d71424e4fa91e51586482c6fa92e123de21dc86f8a8d14f64764565961b28f647c44408bf3183e282c8638c85110e2f74638887510f22b6481593532c6251bc7fb91ff19562e84b448de92091497643a8ecb24ba41f2824d03f2d7a2f9c64c8c9b269e1f843f19085209155a643a887710f61ac4444887f1416221c41f8881218e32145ee8883183e0c8cab485890c2e55f465596d109f23cdc9e28a7b13ea4794561920b1bea2c0c74192e12bde59e47fb8ba121be31c44428acb151a4764acf96892402424c63889f523ca482c6fa8b031d064b84af796791fee2e84b4492012852437c4428a8d10ea37346fc9391269e2f9c5f993e2a12741f4b5e8bf31bd155a65ee89f523ca2b0c9058df525c22c0caf78e8310f240ac5658ad915c25244a378ff710fe220c1918c1f10ea21dc43d86b10b4e432c4438881218e321463893532a562e5ca2895690f3a1e5c3d09571171a4f0c84986cd0d8257a4ab28be719564bdaab4c8872ad216142bf8c71183e2f744fa91e51586482c6fa92e1160657bc741887920562b2c56c8ae1292251bc7fb8881218e4d4ca958b9728a229ec43b887b10fe432c505873d190a437c5468cab2be2487c5c68dbb1f1e42fc97b4dbb90ea1ac4440961d1b76393290fd0932b9e31c4b33944b2a5e4804a148b031416221497b8e1d20fa487c77e55f1995631c45ee89f523ca2b0c9058df525c22c0caf78e8310f240ac5658ad915c25244a378ff71102431c9a9952b172e5144900942914f621d486f888510fe2a346fc90c12bd22f9cb33944b2a5e3874af88efcaad32c0c43c902b158627d46fa8acb15b22b84a4891e524164b84af78bdd26a654ac5cb945114f63a0ca378ff7183e21d443b887b0d62169c4448885077a220439e90c7190a221c638956923721ec43d9911b19564e248588fa11f7a1b34b14934f17ce4bdca078f33104a596aab4cc71183e27d48f28ac3241637d49708b032bde3a0c43c902b15962b64570949128de3fdc5cb9451240250a443f8883064622245058887107e3214442934f17ce599ca25952f2ad232ac97b93c520f958a643a86b10b4e11cc7ce8fed1e6d55a65d0887920562b6460f8b0310fe432c64290df18e222145618a8d13ea21d46e68df92ad258a46558e1ca78b00fc15693c4ae2b2e845d49714a827326464d94132c2256dab5dc33f0da6221c2c48841077a) (ReplayFast.packedGroup 6 0x4c06443887510ee4c24ac687b1107e220439e93010da63f3479b929728ee121478887bf263e3c9c80f530190ee221c43a93091a7e563441f88810e7a21e40b09301269e21d444387b10f6641c43ce947508f22c1483f85a70d621b2c992926b1eb63cdcac085e31bc14d3e60f88771102221c5ee8ac313ea47949058df525c2437c5468a7b23b22b2cb0d947b23de47c443c902b15b24d4cb18946f1fee32ac642951f172e51445f9903f269e2f9a980cac313ea47949058df525c221dc86f8a8d110e29ec8ec8acb2c3651ec5ee887920562b649a99631171a516c8f791f128de3fdc6558881190a307c5f99301207d563644288772612222443a958d22f634faac6c88510ee221c984958d24c6220441f858910ea3f3491b95a10e7a3f645828cab14f64cc2ad0c6d31e2221d4440879d2b4221d448584f311021e747e686d31a7e1cf47888f8f2c46536c84f961d0cd251a43798f9f1cd249d4ac28161223d5686a3a8f8ea46f221c74992971c2a48dcad05331983e2f744fa91e51586482c6fa8e8310ee4b84af796791fee22048638ba11596437c54691d92b3e5a249008c8518e25af45f98de8a4c722249848875110256347e686d309a2221c2c48877110a21f41de926326625aeca8d877d096a15147d78f930bbe51dc37d8f9f1cd2561489285b91e4a14d4a215331910221dc984958d111221fc43a8fcd110a21f41de926319561b4c4438f1117ba27d48f28ac3241637d497091ef171a47cc5d090cb23f23fdc8638c8521be31c45658a8d183e4cc4358948909ea185c5f9885510a629ec76291ff23b2586ca3d8ee32ce237a4b5e8f8f0cc63cca998cc1f19562f744fa91e51586482c6fa92e123de2e348f9888710ee2e8443f887d219647e47fb8881190a437c5658a8d160a57bc53d91d92716567cadc8be717e640faa8fc87920562b6456189f526a654aaac6c8851112563443b8875261245ec69f4f5b90ea561c7ad8f10ab1b32ac43c902b158627d46fa8acb15b22b8444088770e7a221c41f93092b1a3f64582949123ca482c97094f317ba437c54697172bfa2e5ca2891ef23e251bc7fb8c85183e37645f38bf3207d3f6643a879d110e169c88686cb1d163fec7ec951f2b06208c998558d97ba27d48f28ac3241637d497091ef159653cc8f88b8d271a3fdc56c8ae110f240ac60f958d2c62516c6558887110232145ee8bf3260240fa984d309288a220c82495690ffe21d4b8a88872e32162443b930910fe20443d8816f1112221419f883f1c32553c23c88810e7a538c169918926fe42c4abc8f6d1eee3e5c7548fcf27d23e4c71192971bcd5c56984887f2ad24124444887d247e052c0a69142ae334c24a2293092ad2412443b888910fe220c0b7887510f2085c8288885067e5c640a5814d22855c663ff88810e7a48fcabc8f7710fa169cabb84792e3155a643b8889209222148bd9308aaf703f4a30517b82de0cfc443883f11021cf443f887511064154aa780b32692538c169937f294e45ec43a88830166553ca7182d326fe3e5c82a9349110e20fc2d38d2f2af60cfc441954f29c60b4c9bf944caaf721f423c94fd1c9a3e5482f905d1c4a4c3c72386f90dea55ea8bdd5791eda21e475485891f5e4fa437d92972b9245ec400965aaaf73f74abd530997ba27d48f28ac3241637d49708b032bde3a0c565887b10ea21dc35885a7110e41246978fa10d8e2b64570887920565244a378ff70d821b344428881218e32146388c1f17e647fca149309171a11e488696b3241a2e84b448de9289654bc651956910f240ac56c8ac326a654aaab4d34f2ad14c266388c1f17ba27d48f28ac3241637d49708b032bde3a0c565887b10ea21dc35885a7110e41246978fa10d8e2b64570887920565244a378ff71102431c4428bf323fe50a436086cd190a516c6f4944b2a5e48449848479221a5acc65197152ad14c265818ac313ea37d4565887b10ea21dc35885a7110e41246978fa10d8e2b645708879205652445ca8bf317ba21f49848bfb2bee2f9a984ccab110a31c46428c1f1102431c43d887510ee1ac42d38887209234bc7d086c710f22fcc4fa91e51586482c6fa92e1160657bc5ee8acb15b22b84815949128b637a4a25952f283e31e49848c8d1d0651bc7fb91ff2852484450590df151a539c9738c9f1932326c3f087e3210a4e4cafe95faaad32f9c5fd941f18f2323464f8cab25cd4126443904917ba27d48f28ac3241637d497091ef2ad22e2c8f9887721be2a3497b887d14f64764565961b28f64e347fb8cab190a3864582959f28b6307c86f8bdd110221fc56189f51bea2b2c5468bf3207e570c5f34e198b121ecc3d891b910ea11e4440873d0b4e1ac49c486c7234a513ca1a87f91c32388a824cac313ea47949058df525c221dc86f8a8d141655a45c58a7b23b22b2cb0d947b17ba21e48158ad926a658c4a2d91ef23e64e347fb8cab183e2204863920110ee437c5468bf31bd24122ae1cb0517422e2c43e8a0b13ea21d4b8b8a7b2b3e2e549a78ba92b864e4297bccab151a2b0c4fa8df5159621fc5ee887721be221c97b8ba111062214440873d107e55a443e8eff064602cc8e191e524164b8458295ef17164e2c8f791f3271a3fdc60f90c7190a4f145f38b05141627d4b8b8a7b2b3e4254946934ea78b2f744fa91e51586)) (q (ReplayFast.packedGroup 6 0x2f9c6f48bfb2896507c65596e2a30f3f5c7ee9186a95339b4a5486911c054a9e4fa91e51586482c6fa92e1160657bc7418877190a437c5058ee517ba22046388acb151a307c53d91d92b3e51bc7fb92a710f22b5cb458b9717e651448638de9289654bc6ec888110fe22144448ee510ee21ec2d392a710f21b1c8638ac313ea37d45658b0321be2a3453d91d92b3e479490592e12bde2f745058ad72d162e5ca288bf3110e1624741946f1fee220c1918c1f190a222c19f840718e20ef465596bf24be4a848588f8f20fa448c92882ad204d3766b348be717f632ac8ae52a797ba27d48f28ac3241637d49708b032bde3a0c565887721be2a3453d91d92b3e51bc7fb8c1f190a221c5058ee5110231c443a8bf3218e47fc9538ee51116220c4448885067e101c8cd82d11ede22040b38bf317ba27d48f28ac3241637d49708b032bde3a0c565887721be2a3453d91d92b3e51bc7fb887f0646307c43a887b0d62169c64288871bb21b1c2c4819f19565afc85891231daa3a7c8728ba1022e3dcc90995b89bb3307c5ee89f523ca2b0c9058df525c22c0caf78e83159621dc86f8a8d14f64764acf946f1fee220477290c717e647fcafe8b9728a232ac6ec9502a54f2e2c5ca945b1956540c9508be71932326cb3487e30fc24a9a6eccdd917cd3b9643b887f110a222477293012b1e0cdc1e6888310ea34fcaa794e305a64622772c87f110a222443b93012b1e0cdc1e6887511063b94919887d2dfa4f74aa794e305a64622772c87f11060c8c4448875110a21dc980958f066e0f3443c81671dca1094a5e94e305a645a443f888524664c028b4c87d2dfa46248b453dd88f2220439e887b0b4e1ac43638e252aee4f747114d4d829605348a1516988f221e40b388810e7a21ec2d386b11c4a55dc7938e230ff61fdc9ee88011d5243a48b4965d1a5e451c01f8d4d2a864ab2ac7c88310ea21dcac78d3f17ba27d48f28ac3241637d497091ef21be2a3443f888511124c249808a7b23b22b2cb0d947b23e2385c5c5938d1fee0f3419b887d2dfa11e4440879d1f6e307c655901d2dea370c582959f172a516c9078ba117ce2ea477995e926a62b5c19180b302c2085c8288f751c4a52eaac7c88910fe4c041e68885066e5bd480e8cab17ba27d48f28ac3241637d497091ef10ee437c546930914f64764565961b28f647c470b8b8b271a3fdcb7e8fb71102307cac78ba11b864e2c90795c317cd563e440873d218e307c444887f26020f3444283372dea32ac5058bdd13ea4794561920b1bea4b848f7887721be2a3443a930914f64764565961b28f647c470b8b8b271a3fdc43e96fd08f23edc638887b16061ac4886959f2aee389482f958f172a516c71185e90bca21544118fe52d064704b53966917ce599ca258ba12b4657826e1c8810e7a21d443e84790f3a1ac40f281df2aee3ad47128e231e4e49cc0c48e9120d653f46e186f30d3246ac8804e1790fe22149199300a613220c98489f523ca2b0c9058df525c247bc56594f323e22b645708879205622244429301066e3edc43f83cd10ee2f7470b816126a658c4a378ff72a722e2cb7e945b223232acb7a8c1f1102431c5f98de923fe1cf443a887d08f21e7463896bd190e20fc3d887b320e251d47ad5119a61221d4440887f10f24c0439e887711120f3444283372a7221f4b7e8e1702c2085c05990512dea55dc23c8e251c461fe441288230ffa417c2f48cab141640ac56189f51bea2b2c56c8ae126a658c45c58b9523ca482c97094f317ba516c8f791f128de3fdc53d8fb721be2a3460f920f22322f9c5829669235649948e286cd2d0554e6442887f24664c0270bc885066e0f34440887510f6169c358873d1c2e48cc4424e1790fa1e7423c96fd264a4c9c82f95771c4a46ac70b95391c9a53f47698fd70dea391c2ba932d24461fd47685309910621e4442930917e622048638bdd158627d46fa8acb23ca482c97094f323de47c48158ad915c24c049a9963128de3fdc8ff8c871f6e31c460f8e131716516c6f48cab2d79384e43f930124662212984cbdd158627d46fa8acb23ca482c97094f323de47c443c902b15b22b84442887f2602222443a887726124d4cb18946f1fee2a3453d91d9066e3edc1e690df1102307c39e883f1c2611e4b7e8cab1d725bd45c5945b172a483c5f396692bfa2c143588e8b1c4a55dcac04e13910a21fc980923310f93d6e43a80b3042e3d6c8288e12a61321e44449301270a21fc440873d141627d48f28ac3241637d497091ef159653cc8f88ad915c240ac44283371f6e0f3443b90df17ba2a3443a8c1f26120584059821720aa29ec9a990512c6220fca378ff72ada11e4b7e8eb522322c149d0971b171632ac7e9911b28b62e5490781df07760edc5f3818f2cd20714ac6556d910a21fc980923310f95636add91c4a2332f7456189f51bea2b2c8f2920b25c253cc8f791f110f240ac56c8ae126a658c4a378ff7110a4c047db888110fe54ac5cb945119563ae488c920ea613307c43c930110fe22044fa91e51586482c6fa92e123de2b2ca7991f115b22b8481588851f6e2f74581949128de3fdc655923317164d4ca2d8b952a5659a45f3920ea603220c44288892602221c984958d102249d443a88771a7e21fc404956d02de101c8dc954f2b120fac0a5814d2159) (q (ReplayFast.packedGroup 6 0xc8ca7c80ad016252640a18e932d8e4374a3e8f0d21da38946c6905f17e64b3c35f918b1be23934b598d412976362a7e2cfc529f15c466d6887b10fe58d44425411910a36b49178877110e21fc6d6888510ea504444284071b5a5c4443f8dad2c6a2212a08d4111b5a21fcb1a8884a82321ec69786b128223a4ca7c571190122034405887710ea21f423c8887108221fc43d8d2f0d62222444183d5067e5264191971129f25bd49b88edb1c525bf47958e2520be43b46c692cf23165bfc7268df11c8e39b43b78fdd2305424690591eea23b21f41de8245054e44729cdce9120d555d67f385e0a01b3f9c70f4fa78fc65a826e2cdc50c363e9aa11cfc3110536b66d68882a5ab2fec96a966728453b969bf8fe2a05f4d1c817905f1dca40349875417a82e39a271ece411c7a55d2775c5a71d263f6a8d6d1ad29b93b969a385cb20bd36b643f8dad1dca3f0e05983231ff136b6772888510fe21d46d68fc3110621fc43d88891b5a366c43a8ee51d8e21dc3588fa10d8e21e477589f523ca2b0c9058df525c22c0caf78e8315962a3443a887f11123b946d68a7b23b221dc86f959f28de21ec7638885066e366c3588fa10d8e57f45cb943921020f3469f8879208e4e6cb7e957708f238946a08eb521224be4900966917164e148158ad9141639147db841518e2307c90f942902c62fcc6f4944b27c232ac88d921507760edc75091e123ba328c6d28c79283e2fec5f38be917be3aec90981c52b753f0e441887b1f8621e43638ec71f8e37ecb4c8876a7372214722887d2736572c1de92549b5b21d44448ee510fe36b4441888510f63b1c6fe8fef10f237ec363969910ed36b644188751b5a34fc43b4dad9dca36b4163887f111221ec442833f1b36221c43a8ec7082a0c8c43b94410d6221f47d08479259e3aa436395551c0e45b443c8e9102ce4fbca3595052a62463482f8f5f2652455c0c582472066066c9fb55058f661ec440488112a0936b643a8dad1a7e21da90fc32321ca3fe26d6c88311123b9443f8885064636b41a0834321ca3fe26d6c87f1dca21d4444887b1d8e27d48f28ac3241637d49708b032bde21dc56585a70d623e843638ad915c221e48159491110e4d4ca958b971d0651bca1c90811956510443e8b8b2cd211e497c8a7b0d821b3486f8c8518e222145468c1f17e636b464c8c9b2d661f8c1d3910d0fce5a848508bdf2aee487a6d6d2032d7a53dc6d68de8a88321d443d8ec70b4e1ac47d086c710f2411c7548887110a105412483bd0612424489f911b28823d7c08b90b1231a17249d994c91c9a4c3c3f086f91fa14ece1848885049244749d98297248a5b3a772c889110a21fc772888b067e42ac1e692a72ca2543444152a7958627d46fa8acb110a3b948558fc315ae2b8495388790da63edc444887f079a222c19f8bdd110231c48f2920b25c221d443d8b031b3613d474195ef10ee4d4c35895c12dbe51bc9b48bf31fee41648638cab246621f45c5847928b65bf4abf8c1f25365c7a855d2a711122214772888b067e101c5ee888118e221fc56189f51bea2b2c8f2920b25c22a344438c85215605bc43b90f721be491c9a68ec1160a3a0caf78a7b23b2567ca378ff7233a2e2ca2d951f110613442c486d310ea21f43ce8cab218e2fcc445950d21623e4c24195830b4a41c4a3a8f8f183e4a82a8fcc711dca222444290ab17e622048638bdd13ea4794561920b1bea4b8443f888b254e221c43b8407067e05bc87b9247269a3b0458295ef1d062b2c86f8a8d14f64764acf946f1fee46745c5945b1bd22e546558c8510f2547cb348be717f65a34a97915d2bce3072838c5351e7e41c2ac1c5890da63e4c241929b27da560ca66853528e9467644288891dca222c8558407067e05bc8ce90f69d830cfc43a8d9b0d963c448ce887d1d1656042f18ec12a1a220a8cec33f289a052c0a68f2b110542ae44392a711122214772888b067e101c440887f10ea21ec6cd84f50d9642ac43e88770d623c4423c8e8b2dbe590c8ce905928d656042f18ec12dfa38928c3cdfb02ce4f3a855c9f523ca2b0c9058df525c22c0caf78e83254e21ec365887509ea22244428ee511160cfc6cd8c85110e101c5ee888115962a3443b90df0d623c44b6f9643233a2fcc82c946b19565afc8588ebf14f656048ec8e8b174259e4acf8c1f1fee42aaa86c2d305a24622953cee511164a9c442950d11120cfcb28887f079a220c16982d1231154364428ee5254e3f0c43c887716062f744fa91e51586482c6fa92e123de282c56b950d23e2461c5c5938d1fee2b2c57090df110231c45468c1f17e6431c8ff942914f64d4cb4595c1172e59a4a2d8be71bd22feca25941f19565b8a8c3c885254e48cc43f4f97822e3caaaf3c2d32bcd4a9e9538889110a3b94445833f080e221c9a68881218e05bc87b8bf310ee437c5058bdd18e221fc56189f51bea2b2c8f2920b25c247bc54688751106307c82a80b305a60b449a4937f1c2a3e5c8c38885067e51328c3c87d171611e47ca91f31d6a461c445833f1106101c0b790f705a60b449bf928101660c8c82a919d25a2085c86d90a9288e36a407480e7035a0114a499142a30f21e456b858915c254349c68ff723fe50a48c3945110f216242d386c725823afca5485dea8a32c1453d93532d1657045cb966928b6) (ReplayFast.packedGroup 6 0x53647b692992cee3ca47008f1d1e313db64408f270f3a12e49438e6d1eda4892abcc88310fe21ec444957902960534795954eaaf355e443f8889110a0cfc959887b2846543444052b3a56621f443b9091111221ec44188851fde220476b8f591a9a21fa959c889110a220c7f78881256621fa798c8810672109479895f8a5432f745d08b8b10fa2e54a2d92a0a4e349c443f515190ee21d4356888122e612e43ce93c7104e5ac49c08df122a143fe43c84c90cba4ffa8b9c8810f3a48c2894c8490b121b1c894569191023c9c3ce84b9250e39b416a969122e53db69399172a4e3424443e887524e212e43ce8f6d0d5a4f1c87f873d104e183443b847924fe3fb487c8887110a222419c83cd1d8e5bf4b7d9556a1ff21f493890911eda21d487f879d09722e2c4fa91e510ee29ec93f91271dea3a7c5058883183e35ac442832323de53cc43b8883064621d4442927f1d3e1ab43ce84b92d621a5434488892c6a0cfc7f78d4d20d2529c7bb926729b2552cb7d8dbb1cd953ce5818efb111232acb708fef27d641a45468bdd17e6536493390df273e476484295db15b24df4a798e57239e4b527b6c88310f643fcabc8d4d111143fe43a887d24e2424443c90ff0e7a209c3038f6d10ee49fc87c888727a246ac99492ae9edb21e484890ff24e24f448dc88852a1b21e443e909110ee21d493f8e9f0d7212e4b58887b0e7a1e744418323111258d47fc954f1a9a5364a8690171eda42c44438ea90b125824a4550ff910a21e443a887d24e21e7484884b9110622247f792b30d5a18146cd86c72c6643fcaa982d51a9a536443b84791f2a417cb7d8dbb261d4ace56b89f523ca424443c90c923ae2e2c5828efb10f622144418fef17ba307c638887510fa1e7425c8bf3218e21dc53d86b908f2449c77a8a0b1ad64984959954f1a9a57bc54682d51f2a4e3486f91d929b23dfc7fb8de30ade47fc9f9908528522e54a2d96a51bd259a4a258be717f6507c65596e2a4e3220c44082c724e221d4440909106460b1c942860d23314a164409285111149c6aa7887aaa230f1c1db911aa333553c8cc9510a5ab4e345ca945b2cd23fdc96a562fac5e49c2b4bd6a12d2d44c65f99202a50b0c8c94291311ff14bb6b6592ecadbf2154881551790f2185c93a4dadadc229f27bcc7eb1ef15c5eb8b9473151941fe561947326a53bae53d8f892391537e94b94df1dd5388e71188809cff402473f9564ab0f21d427a86b12b0d509e1a0944c9e8f3d1c85256f99a665be4a1354b7822e05ac8aa56adad5a21e2a99cc712a662212b27c877079e04a42d3964f296d5a0e19f919a9d0b3ea483055bbab763a14b415091a12221ec83f8dad10fe21dcb708888a12322146d6963510fd41fe6d6888920fe050c43f8883212222044428e45243d41fe442909110fe222419b901ca25b34f42f5912ca76f41149db8e6aab3f2b0c53d8ef515963bb4acf52d598e2480ca148c8525a9567e5618f892b3d52c669994b0a5ab2f9c96a5091a12221ec43f8dad10ee41fcb708888a0ff22146d6887f20fe545c445909110ea21ec27a88770d625b7c44095171ee62212b6fc87b02ce21e436488892dbe0f5419f96f49ee722247f78882a12322146d6963510fd545e43a951710ee34fc83f551790fe36b4b1a8884a0ff41fc44588851b5a545c84852a1975232144438ba110fe31c444292a11ee6326464d95e9074e3e9a848c9f523ca2b0c8488b8b110a36b443f907f1116220c785963516063bec43e8323080e282c6428887174231c49058875111232aca7c93b107aa0cfca4c947d1d26051ca8c888117be21dc53d95e52aa64b3c6c686b108f23ba4726916d235a38949708bf3297637c4af791f91a823e3c60f8ee32e153c2e43f88851b5a58d443d507f911236b483f88791e16578c44291b1077a21fc110804910ee5b844408249082a4f6c0a3888306460c24b1f93051e1a3fac1a08d67055a40f29edc88510fe36b483f88791e16578c43b96e11102105412491b107aa0ef4110804927b60d046c2888306464c14872939d1fd536166c28884abc751cc4414f0b90ee3c2c7498ba1171641fc4fa91e51586482c7848a0b14f63ba456594f31dc642448f9938d15b22b8443a95e30d6221f423c93711b5a21e4110902b10fe01244428889195646c47168145028e22045ef8b03082a3fdca48971d172a2ea444183232c7e3c341a0824317e646b48778881190a221c638888510ea21544298ec7183e462c6f88ecb210d43be76385cd21dd3c2e6d6887f29f22212af1c87f10f636b4b1a8884a6e341fc43c888510fa36b49b895e310fd4dc643a88770d6211e40b38885080e36b443f804911120f5419f91b12dc24dc44408f0b206e108cb2a94f91d26492c7f592cf2aaa5bf46d983bb1abe3a44b879326abc721ec4448145067e578a83fc87f1b5a221443b907f2e22220c92788892dc25044440524f815a02c49278888ae2321fc6d6887b2c6a221283fd07f10ee5c446d6887f11125b84440888306463fe2a08c88306463fe283fcba1171627d48f28ac32416282c53d8ee925c221fc83f95ef1dc642448f9938d10ea21dcb8886171d3e221443e94111b5a31c444496e111022f7c20a8ff71f8a21fc43b88892dc22f7c44083d51956354474f88750d62185c23c8c85110e21544298883183e)))) (q (q (ReplayFast.packedGroup 6 0x12e475e95771e513c0e43a88770d72209c39e879d262a40147819576a74f222c4138607274d45168a291629e0750ec43a871b1e05435e2f285e921ad49f61a6927ca87721fc4fa91e514f63bd46b591ef10ea21f4a1d909110ee49fc74f912714161ae423c84b90f3a49c45c591512dc622246558883183e5b84763832317e6554c5468bdd20d2431c16883f121be499c8ec8c7129b2420c6f190852a7a47cc8dd938d1fee47fca1491d31b2e4902b71d15124e205bc43d51d3a3b23bd443c8ad723d643248e98b9528b637a4a2596e3283e2fec5f395dd2cc5454643e943b2122454493894fb02c221eaa7dd091111621f443c888929f6220c191922aa9f7220c43a887d2122222c9388dfb10f250eca7d91b91bfa210c87f88270e7a21ec43b86b924fe11e425c879d1f863c3c81c930f0de648f444385891e9640bc9f984cf252e505c6ed85dca7e7222c9388dfb10f250ec84894fb237237f443e887510ee11e435c887b108643fc25c873d104e1e747e18f0f261e48f44438c8513ea29ec77a91e51ad6498458295ef1716449c5058a8d23b2378c9f98bdd28b6307c5ca943923de47cc9c6908121be32ac56b8e8f210a5a94b348bf3204937f693d887aaa1f2a3475d543b911250ec4408885080a0cfc43e887510ee11e4848950f10f61ab49388dfb1d8e220c16390e92da221e40bd8dfd0646487cb7f8e45100a202440592cf048612cc7208d64aa1f50ec0b79270a877220c43a9091287621ec3568b03183e31c4442888b17be22049388dfb171621f44fa91e51d8e543c42a8853195655e443c8ad910ee29ecb51847924de34fc86f92c5230a1b0450595ef271a3fdc7228887190a5acc6e38a8d23b2395c5ca945b226253dcb5e8be72cc6473c7c68bf31bd139167228fd31ae6487aabcc87b0d5a3b1cb688876a8773f0c4405271911221fc938888b28764244441887d2af20c8c915c6c70c1a21d4356887724ce11e42d3922b1ff23e447c188810e9e209c25c93c72dc24c949bb8f0f2d62555c7078583279955e6a1d909124e221f4abc915190ea1ab4445887724ce11e493f85a7264a3a7ca089150aaf32f7c4fa91e511060c8c440957916065a8c8c28b8b258a57bc9c68ff710ee437c53d887524e250ec442909110fa11e4b1f88871b8e2a348ec8e5728b644c45ca888b1e9632146558d3f1416169c56c88790c1a1ab46388c1f1b7e215442994111d8e48ac36096b329ee5af45f39669239e3e345f98de89b8f222c43b85a70c1a1ab41ea9411015a02c491590dd0b9a51f482f4dbf911636fc6e38f9aac7f21d443e9271111650ec848888306462204abc8cab17be27d48f28b032d4646145c592c52bde4e347fb88771a7e282c2d390df08f229ec56c88790c1a1ab44428c1f079a3edc19b8e45270a58fc54691d91cae2e54a2d8e6110aa214ca84947d07760edc82f95770bd25b545f98de9289654cc5fd8be72cd256ec8e74e619cc221d2b1fc87706460884024963f1eaa593aabcc88301663fe2b8bcedb20b550eea1d9090adf35ba4b7c54179e6e505aa1dc87f160a2e2c4fa91e52d4635ac8f78efb110621ec444887721be29eca1d97172bde4e3443a887d18e211e435c8cab2af246e460f888524e2222cb1a8a8d01660c8cac494231af6085c7498bf311022f7478193150972431c41391272d623fdc37a91ff2b3a282cabd930f210a3d24a55923d280d50ee43f8b05171627d48f296a31ad647bc77d943b2bde4e34938888b10f2181c42190ff15ae21d443e8c7110ee437c23c86b914f621ec65595792372307c4429635151a4764aed93f3172a50e484094231af622045ee8f03218e449ca2d86f514164804987923d110e32145f98de9207e5af45f3940f2cc637e4b52523d911240741e68e93247955e6abc887eae2f27d48f28d6b2a7a5c5caed55799106221443d9271111621f443a957910ee1ae4b1a958901660c8ca118d7b1d263e0c4409315246212e441396b12aee15542ab95950fce1f947be96f72a0e397472d954aaaf321ec938888b10f2181ca7d94231101501ea2d8c85280d49c693890912af2499c43e531b8c0a196c2c0931aa4e3220c43f957924e23fbc43e90911112221419f88750d5a3db4b3b9173058e101498b9171264655427b6cfef2af2424443a86ad10f23db41638ec71b361b1caa78fa0a2e321d443e96771b361ab48b988051012202c8b884b31c8239b423a93331be21904a6e517190ea45c423c88769c83366c443885310aa21d435686f91c824f2c746941127861b047cc8e5510ee11e4999517390ea22048b984b90f3a37aab3bc87509ee3b1c34991509fdf21fc43e9091110a22247f788812cee27d48f292712af222244428fef1102485c6fa8d6b23de21f484894b327d6221c6cd8bf310ea1e7425c8bdd0d5a2e2c343869909ea554ca1a8c1f1606282c16a8ad926fa3beca6c95ef210a4e3499f8ff715c245bc43a8881097221f43ce94d9218e4deca488cab254159de93f8876a2df21d423a956722de37c478f54b3911222147f7887f1edb21e443e9091110250d493f8876a86b55e44448881242e366c36390910c0a21d443e879d09721ab4aa982d529b250d4abc888910ea554c16a8885067e366c36390910c0a21f435683cd1eda51f4abb5435910e1624894943529653db644084b90f3a) (ReplayFast.packedGroup 6 0x5a926eac8430c0e13446ea4df7911221fc4438df7110e4a644424df79116353480b529990fe220c1918889079a591405392331fc60cdc43e8e93029a5bf4952942f21c648c2989c7891f7147568ea8e32a56b2c14a4892b51c65527e444887f10f22214a4f833f11065444989817925a2436c053929905a60b449bf8df70776545486c5299911221e4442949f067e05e49899642a1b34b1c86c5313a62621dc2d3949f11062224053887f25322224a4f8f2d247a221294cc87d24ce4a64aac832321c648c49528d4d1eed377e2d386cb1bbd4a6644180a72c8d3cb60a6814b1106029c796549fa93e220c43f93131116183443c80a71d7a21dc2d3832325321cf46dc8f3b28464154345869910fa48e49338da12b2a48c42f38f1f1fce12047a092931e6d4a6643f88830646029c7fc8880ab2b222c41385a70d963c443069463107e368479b84851e3e178c79392f52b0246cc25b9594a93f4c4c43f8887293e21dc35585a71116220c44492990e7a209c1e688791d46029c4428fd324660cdc0ef887d22365bf4ace9267221a0eec9528e6d1e4e401437a93772a424d243ca914b214646cc82f93f90bd217949798f7d26d94a6643f88871102527e4418889014e0f34b228e972c4e34ac7728884a643222c44490db02f2029cb41833f2642100ca88949f11295446a888888a47b48f4444542f9e1a50bab52d6a5256b4d6c56b514b9d2214448a5520197ba59c444092012b9e455c86392b49feb21dc53d8ff4a7074bfc4fb9382acb3179cb2c4fb389924642a0ecad910f238cca0e5313a6b621e2b57d6af262555065ee945b25fe47b65ee88811bd247b4aa08fb2a54b21dc23b85e7254a46daac9d6732be54ff69fe9146a36f46dc43b515ba51207e48ad507ba0f622227cec5e71f3a1204ac94dd59baa37446e686d3253141ee1e68f8aa36f11dc8db552da4ce026410b81791eb254b474993149f771b147dd4e4382de402a860d38d218138ce8fa8a8d10ee29ec86f96732b7d455ea1493d8a65f2fec74e52fbab9e50a497d4e9da3da3a72b33d0c72ccd53ee64288871f1e3ecca7d4ebd9d7a21faa2cd63511094beea258bfb283e48aa75ed635110948ae915930d190a3edc70d54fb9bd253eaa13c875110212e4444915111065174445883f0e7a209c442942710ee3a4c35c887f20aa3af49a492fb1102220ca2e888b104e21dc44294271d261cf443a86b910fe3af482a93492cb612e47879459265e02cc8a8883f02c2085c87a9157030a060c7198e42a2af307c63888892876220c442945d1102509c5f990c717ba222c4138e931e062e344fa8a8d1b1229ec8ec8df52de221dc86f95db23e635249c695d92852085c0b088750e7a21fc82a93492cb64cbc75c8c850d7202cc1de9151107e2c1487a8e57030a060ca2d91571bd242cca25862d27b241ec7c752fb90f2162430392fb21663ca49a38deca8b321d435c888b104e1cf48a8883f09723feca2c902f23721a649a38d74a8bb2224a1d8885077a0cfc8958d4d10fd3af6441887520aa4d2475e4e9dad1a3a72860d5d928b64302a13c88928765134a13945ca05f1a2ca2c545d911622248a8943b247e51746d0523d867e513282bc88110ea415ca94923cac4b4b24b12523d9e4e451274ed20927b354bc9f093d8a84f509c1a18e9c9ec338f47b054fba41a53eaa13c889284e50ea7d8cff717f637a4a14941f2d1a37f69868dfca9f74854a2594fb1d41386e96493d9aa7a56449ec4dfd9bfa386c6428fb7110948aeaff9211242a48ac7d85039aa7a478270dd2c91c3537f6aff9211242a3a84915d1e12dd631c497754fb9b2e4782b31d52b1c9d386e90a953d1c3557767c495f2a393282c8e450c19bd24302920d44b1b2f54bca9e4d89ade236228e9d3a31b1146ee9d78d88ade35bc49d7512dac064eba69cc1191a7234d4822912cabe7476ca0e95f32b8138f6b748d332ad5449e6f4962f218e449a6f6d5671bda1772780c8810ef23c0270fcad910f240ac8eb4d75a2a23afc6ba8e1e9fbf3f7c71e8e6c9c9f393c9895201a18e48028fdc8811e523c9c8fd4de397424bfa841cfb7190a4bbab71c5352dc53b1e83c88ff1d7d5b8e2988f3c9fff3ffc78c5151910e50ec442923310fd59ee79385f32cf549c6727931317f5449e5ef95cea5334a64736857d0cb14306a258e95241a38148608ea0ac4b54f4b2b9624a4ff4bbcb755163993e425a8bbd1db28f551d6a3a8323291a45da99bd1e51e5e35ac8f791cb23e657bc9c68ff7266e516a860d52f2a7a4b329c8d60527222e5c860512d9a6a34e48964dc5911637046e24ea387b208647514e979106349c74b51e3994a478ab16cca52c59401e6529006add73294b755097994a425aac8cca323c5595e651962caa7b328cb75520398f63232a1ccb97287138166558e04a42b32ac90a51df9956477ab54d6a924053fde7fb9202a3ff5aa48ff555baab647fa900d55b2401472e8e5953cabb7576ca9e5561aac2595a81dd56117d1452e8a588749b6f49cc6db55759d520564aba51c9a39221fa894c6052251505ea0b88869dcb3b944444e859d0a222a8a2d3772289487e90f8882a23b447481d531b90924c6a7e1cfc311055a0eb41888a9eaf20fc7ab558bab16222ab22d645111159ae695966a9bdb37b4ac852fb8c0e196c97d4ebd9102)) (q (ReplayFast.packedGroup 6 0x415e6e98dcb1ba22204441905705aa51d29cac889272a50ea7efd635110248bc43b942710f6169c43a84b911061ae48a88fdf10f259fc3638e9f064655c4ab388752c6a2204a1d88892856220c91791511fbe0c8ca13887b10ee169c35c88792cfe3a7cab890690d8e21242c4967d2c9a12e48948f27110a3c048b28e492d7d3f7eb1a8881245e21dca13887b0b4e21d425c88830d7245441918fdf1d3e1a1cab8956710ea58d4440922f284e21ec7ef84f5141650ac441943b11122fcc5ee83231d3e55c483491511a5e1a1cb3592af190a27d48f28a7b1dea35ac54691d910ee437caed91ef160657bc8f885a70972431c60f90cb1f1e221419f8f851d7e39b4b488f271e5239f45c6916524e64e347ea95d92996423c7a48dd4aacf179cab38f1e9fbf58d44408bdd245e509ca15887b2cd64abc64289f523ca29ec77a8d6b151a476443b90df2bb647bc58195ef23e2169c43a84b9218e307c35c915129fa59fc5c68ad91cae4e34a2d8db11fbe58d444090c7245e509c58189f523ca29ec77a8d6b151a476443b90df2bb657bc8f791f110ea12e435c94fd171a4e345ee887b0b4e59fc72b945b1b6250acb3592af190a307c8a895871a7e3e3c638942917e641e27efca0b1fbe179c6fc84732aee37946f591cf234a31c472c8f1f0f2e393c2aa94290d9a5594b338bf323bd3f7eb1a8881218e48bca138b0313ea479453d8ef51ad62a348ec887721be576caf791ef23e221d425c86b929fa2e349c68bdd10f6169cb3f8e5728b636c4a1588892cd64abc6428c1f22a23e3c4428c71067e50a47c2920d243e20fc3fd8809101659bc4298fdf2a6244fc7ea932d1e4e4adc2bf856f0fb238bc8a751dfa41a477a90fcc1f1c0a3a84966953d2a5e512c5f98de8acd722249ca943aa45f50aca1d922f110958d6a15966d287550ae442942b10f658d47e19426a8572214a15943b11120ef4b35921f068651346b890a6a857222c30688750d5a2fcc8a8883f28762204a158da128b22154429888518e21ecc3d88c1f1f6a48cc50594ef2712509c642967f284e2c0c4fa8df5151a4df4af791e5230a2b6443c8881218e2f74445915110ea21dc53d8f032cea437c5c6946f28b657646f49429289637f4a97941f24222fec90a8e4f1d42473c8f08a211d9654f2a2cc88b10ea2204a2c86ad0c1a3ed4a7794272605516643d9459284d477ea259526a1b354bc86c5527aa5e54f45fd952723bd59d643b8a7b1dee4ba443d85a721be2a34581941d1cae282cb3a91d8a10754f484196eaaddf21ec3638d9b2ddd36be1128dae9e630f3419f8f312dfa4a929e4d3c9193641f4aef87bb201937565d08ebcaac32e84b4450d3a412434aad4d2a92b5255829a8d1ff26a2556ab66c3d32d993fd65468ff4a637595c977931aa2eb1b2c3028589253645d272fc2251cbd4c6e8b1931aa82f21f479d887e9d7b516c75e500d9b9e372c07894c11ffa3aa48064ebda5fe37a4ae7944b17f63af283ccde920f149a6b468bf317f53af6a0f8ebca1a74834b4690d29d7b3a54aff92c91d7941e6a25920d21a754bc75ece051d7952e6aff94b8a07350a481c51dfa3be434a9f0d52f27c24366a0f94b9aa7a4bbc8ef8c9f21a7434c7505039a41a512c90a952f20723a8275ed53d26374b3475054eda61a5b647028ea1259a54f4b758c9929da4bba9d2c20d27495756aea949f9c9e56a4ae7569daa82512a8a1d0b122453a3e71189f6a5334a644418877110a3a3c44591431106222443b8e8f1116221419f814d02963cacb4e5143a47a21f49338eee9d1f222443f8e8f029a052c8a1949f0c0e21fc441931b06464a6475e94b921b222240538e93029a052ca1788811b4207e43dd93ed20f23aa43638fe721ea36ac9344e8f9d7a43647a5949f0c0e21fc4418323253222142f188490b12029c70a8fd321d63a3c93484cf1fce505c2d485dca6374a64a4f90d9110a220c444887f014e585498d8dd5111605bc19f90db24ee5444968932105a60b449bf8e432a2a4b1a94cc87f11060c8c94c888b014e566c4409069293e43644248ebd10ee22146a68e15247a21f487190a92e06181436385a721fe4b04ad3570391064a644458d4d1ddd42a694c888b110a2224441887f067e35347f183d32a22029c0bc90a925a254549634d4d90fe4a644458d4d11115a76b4e888aa53321fc44183231112029ca4f90d90b1221dc7a5888525325c0c70a8df7067e566c91e887d1f76169c2d48f59282e40449f48ea91ee243cca57961e9bef222443f888511065c0c43b92990646029c92c949f0c0e436442485891bee209c6d090b30f6248fc43e94231f76169c94b84cf28be3f6a6fbc87f1f862202b81c885253221fc44183231112029c92c949f0c0e43644248e93029a052ca178881104e42cc7dd887d1e7621fa7ddc881104e3af486c88771e96527c2c48883014e438c91892a50fce1f949a38fbb1f3a4b04a0b86d5214a5c0a86cc88910fe221c86c8bf31d7a37dc9698883111221fc44383cd2c8a321ca4f90c9014e2a3430388431baa282c99c91f5225a22149198fe3066e3edc43b8a7b10fa2e2c749814d2dfa52e42b7967326ba499ca1783972bb627dc58292b511022f74af7933728b6431cb528e4f17f63a74a96915b2ba60fb485b4e9d98e23a7286cc88b1a9a405ab52cb052672) (q (ReplayFast.packedGroup 6 0x523c3be93e51e4e4c3caae821101de3d7491d938110f620043ff87f70ff642d4a19853b29364ea43b55381a702187ca19857922b214dc9b0548f910221eca47906b10021ffc3fb87fb0de642d480f949b1db65312b5bc18d266a51a406393e51ffa5adcb8b901ea19f433c7fe52afa55e21fab6fc83f0fda5b7a6f9d4331e724eac794511d90fa0c3c88e51599012204485a5179a532535c822532790ee1ac49935525ab4a549294ec16325394eee07993ba9dd7573c997540b83f2502a71ed2ff1ec14cbe5f990c7265d48a6203887721be2b0c5818b8b14f648a4ad1940b2dd234cc71e8eeb22f22b5a86bc77921ae4564852510f8bce178ca6653bd81e64ef2764c88117ba431c76451a3ab36468c4404d79910e0f341a594d1022a35e41f29014ad935b24a564f2f94163cba839ca8d1dee36f4af9959323b241cc5054e89a1be21daa21c4d11e4e510aa39c88328e63f0c744530b98e248ac4424d9f9b3e4c2a867d0751e3549ae30b884321f5402e74985a720153d865618f60a33f516cb388e3d2c61444e87191129f930b547e44dc990f237248cf528fa51e49aa885c7770f4e3cf2a41c30f29053e5626894830ee148a62039673158621e456c95fd259646d27b0d5cf1ec2575291ed23b1cd14b0e43c86172585468e90b91a2aadf3cdc3df956ea39b473478f4f459d521b2c7a24fb3838e4bb443c4ef19de2424271dd52b2ba93bc67788e3b21754ee62c48e02ad9721e42be96cb232d3bc616882d31de24dfc4444d4ba8d621244218d6d110d586677b8dbd1586282cb3991db2c6240b4aeb89f72c322b5a777cf2b1a8a441aa7ad4f51109403e7ae84c9201e4dca778cef1202e21fa778c87f1e760c8c8758879110e02cc778821b1dde352c75482c705a60b54168887d21c64ee4443888906a6529c96085a710ed4ee69dc88851c2a366c9f68876a77321e444388490b1222146948879253205bc0fc8407022e4ee480a8e9129b24a1c9768fb29a9702cc778821b21d621e47548eef058e220416982d11e5639bc6a5923d110e1624424887f064601149148877208621f42d390d11f2a438c88590cf221e22146f986f31c2a50649f6906ca47b405c43f4d4b9e5639bc94c8ac301663bc410d91d3274643ac56b88791d523bbc1638bdd110205bc6a58889110a101c91e8fe310ee0cfc9af8a7b171642c42d391d5058e220416982d505a2029c0fc88892312519cb60937f216221e4777924309a2169cb2c93ed1e4e1dc443f8db5202e3d9a8eacef714164ba48bb8ff523aa4b848f893791fa621fa9bcc879218e2fcc4438c8526f21624b2692c11c063554ae3940f1e6e58c46388c1f218159b62f394d29f133c6c01f93b49bc7564c6f14d839afa360a844c883058e4a7ab6dd6db225d502ea34940a9c6f38dca1553b9a5b24ee47334d599ab20acc84455939dd22a3486f9592a817502c43b55bdab7a21ea905d20b25c23e246de563595863e24a3d5177958640d490591f525c22a3443b8a7b21be59cc8bb51d7a3ae47bc8648ac32415554e5c58b0323763bec9d788851f6e31c497095ef271a5764a14920d242a3a848f0953d2a5e512c6f4945b2be629ecb194f49adc22a32b86cdf52e1a47d2938cb8b24e1567e99c8a0b2b3e3d2471b8a8cac674764b39970d93ee5c3450551939d521b1c87a4d819b02464a9cfd299273d4246a1590909c6f4a6471b887aa8bb50ac8485643867e590ab41c4072d0550ee79b8ffaa85721fca15943b28ba21eaa1dd42b110621d4444943b2c66554c1689635110a0cfc6cd966d11024134a1395ab06463a7c83495711f020ef425c86ad10ee4e7c43c91e51ba2372c73c965b2c3a47ec9398fd51e0e51346b89545008a350c7fe8fe1217147966388c1f285658d4444888517e659b45ee8881218e27d4441943b209a37d48f29427160621dc9cf918521be2a34b788a7b23b2576c6a48e5728de5764a148ad910f221d46cd95ab064658cc74f8f81061a41a4ab88a0b22a21ab4b769577171a5afaabbc889110a0cfc43a888109721ab4a1d9267050e53649438d652aee1c6cb0756bf9112220ca1d9233190a5afc1e383231b5e307c4fa945b1bd2512ca76952f1c9e5b648e7921f2c6e3262b19c88928562214a1d9233190a59b4440904d284e2c0c4fa8df5151a58d443a86ad1b3658cc9be95ef23ca461456c88792b56282c8a896ed17e631c425c90c717ba307c43b8a7b283a53f486f946f171a5764a2d94291bd2512ca9794ed2db2393c90f9413239d59b6a15966d28754c6ea97931aac6b21d443b86b9285650ec4449151110658d444084b9245e509c43d8fdf1ba2372c73c8dd30efa44a443c8323272a221419f923d210a3a7caa984f51f0241a4ab891e705a258748fd92731faa35c47839545008a350c7fe90b928065ac2842d43b2856222444296bf18e221dcb1a8881245e509c43d8fdf272a27d48f28a7b1dea35ac54691d921be576c8f78b032bde47c46e591511ba2374c8948e5728de2b6443c8875210a1df425c90c717ba307c35c94fd171a516c6d894292606282c8e78e4f2cce512ca7687fb2e123b0c7ea8f5f1dc20f9c405948f2a7553b6a1d96bf183e53b4a0f8bf317f54c0e43d85a710ea220425c86b928564c0cb11862920ad3b0e440877d10ea12e4a15880b101a3b0c8a28e0d2a51) (ReplayFast.packedGroup 6 0x13f434c869120c13eae39e883f0d96169cb708f11255e3eac848929929ae5b7c39e883f2dc2169c3658e7b1d8e178c8588f1f2ade220c88e910d206155beb7085a71d8e39ec848929929ae20fcab78883223a512439e883f255e169c763956f1ff6209441186cb0bc63c7c3f5857f2dbe435c3bb87550d5245fc2b58e27231e149ca43923ca8934084a248fa92b653eae7938ddf20423ea47d5924d2876214c74250318b4e3b1c3f5857f1fce1b2c3d3852b2d26407c86b877b2062389c8bf4fab8e7a20fc2d386cb263a3c9c6ef91b32042407c7d48edb249a3eaca70543badbe1cf441f92af0bc617942f48e39263a377c81087a71f52225c92688232875495e88690911aa25b842d386cb255e121427f92571bc2220c2f185e50bd24c7441f8f272dbe1e9c8d98ddf203e225ca5290e310463fec70887bd2301454eae78ba125fd3e2669b8d3501363e22957d2af111157165f990c72b894ae643f8323220e4ae40755149861e4522878d0f1030d4abea2e887f255e4cac8a988812dc221da8a9c87f2b36220a6cfcd9f22a54abe957887b1de2220a957d2af1de2220ab77cf5f1e714abe95788790d8e185c442833f2122210cb7788871e621fec405888310ee169c43f83cd246651f443e93e125124a948449005269242629f0cba110ee2a3495788790d8e169cb77888710fe29ecb198b032e1a4ebc93095ef237647c4442923317164e3486f8fb7190e2fcc561966725fe307c441909118e24abc56b809b282222045ee90c72ac257647b08de927c13cc643b887f2dde221c442833f1e620ef48314f31adde321c6388c1f17e6424495788791b363cc474f887f2c8e22048638bdd0d8e185ca0289f71bea2b5c9cf8ac3252a2e845818a8d2de24984af78b8b1dc65c746f4944b2a5e22144438fb71b1247c4b3c95d92852483486f83cd067e4ce494f83eb14f64d4cb19966725fe3d845fd941f25de458c64f90071d424f5c8e38ef92452366496191c8a45329ec99c8b8b13ee2c0c914952b2cc24dbca38853b228e510a914d2292b46282c975853b2885451e73b9146addf4abc43c96ef255e21e436386171a5e210c2c48e032c9a422c848885510a61fec404880b1106026c43f963b1b364a7cb23832310fa3e841f883e71102438ca348e3110ee435cb3791e720263a449d586f50de6063495d930f1f6612042f057139a5234acb8953e197f649a4a1493e0a55f220c84892af10fa58ec43f52afa1224abc8d1887eadef530c86652afa122026c95796f710fd4abeb238880adef431cb7b8ac323a64e8c60f888521222fcc04d816718e24abc44394e310f634bc5818c85253e3cec6cd959b2a2a0fac5c5909917ba3bec6d788010ff65bbc85a909b1e124efc75495ef2cba4e34aef95d910ee29eca1490df241a43a26d7d6f71586474ca718b031df60c8c6d790912b362f7443d88851b36431c9d1840725962fcc743816718e24abc4438c85294237346e892d31f1e21dc53d85e31b4e4b84af7938d2bb250a49068ba12cce516c97f8de9289652e4a0f8bfb2b9e3ac498c94d524365372a50cc71218e4244acd8bdd110a2fccb7b8ac3151a474ca718b031df64e8c43d94a10c2e3c24af7938d2bb250a456c8811255e221c41f8f7b101a026c19190e31b5e0fac6cd873d1d0e101c81581671a5e321443b8a7b221a437ca0d8da7252a5244a2d8de9289654bc9088f450cde1ac4b1995232bfa5b7c6ef8e4f25e22fec3d3941f1cfe52e27a2c87721be29ec5ee90c70e7a2a34442840702ce42445818fa11e8a548c9ef90fd298d599e6d38a8d160621ecac995f314161b2cb1950e9951a2b0c442840702ce2c0c43d90e9216a506c3588a0b2cc2564c727945b2a46599c93454a1adee2b0c54691d329c62c0c77d909101360c8c871959b17ba0fac43d88851b36431c9d18bf302ce31c495788871a5e321443b8a7b21be369c97095ef271a5764a1494a11b22202463890c717ba2fcc5618a8d23a62c0c77d93a321be369c97095ef271a5764a14887b0e7a22142038167107e4244a34921b0d6219ccb1995f328b637a4a25952f2422548c6ef8f111c165a3c6f98f290de639a47488e6f1f2e06226c8d6d11b22406c50593bf1d5259ccac9965d2bfa516caef8e4f1bd248349349526a94331c486390912b362f744428bf315862a348e994e316063bec9d192af110e21ec43b90df14f6369c97095ef271a5764a1483231b36026c8159339107e34bc64290e92dde528485a86b115b24f2450589f72cc238cc7fa8ebb241a564c9c894391c9e467c77e91ed24d24362a91d09118e222149df96612bbe393ca9356f7a122026c957888729c621ec697860d10fe366cacd832324b22204871882710ee499c355926f221a40147a886cd0d821904b7b91e6a9c73bc444152afa55e220aa0dc87b2436506a798c87b0c2e1b1c84d52af910a21fc778887b28ba566c924929f1e7642641f8887d26924abc9338f30a55f4abc1db887f079a517484c8313253e0b4c1f894e30646548c04d95151de221ecacd8881249249642128e5f29864a7480a954506c60114b5b887f28ba4a7ca7183232a46026ca8a84251cbe426418992af076e530c94e9545008a39bc1f8901506c63bc443d834b2b36220490b92491e7621f41e688772dfa53548db934924b23a4405f94d91ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x54d6263910a9f531cf42d386cb1f52121478f85e91e6e249ca9a86a90d66585c7638f11255e4c7441f91031e4e1e9c80f88970f86562a79bc8891aa321fc4428d5111064abc84895152dc23cdc5c5887d0b4e4e4c39e925b1bae31c460f8bf3107e431c83391b906463fe485d8f8117ba385479b887d1b96495c7b5816125ba4abc8489339110a3544441939324b620fc83391b906463fe45ee8f3717164a6456196e1151a474c9d18a7b1dee4ba497091f30e7a49e43d987b1218e2fcca8a85a718e23a1c60f8e8914164f2410b91772ce64e348ed95d92bae1df49c287c529864d9c78a876eabaf32148ab944b1bd2575ca2d4f6b90f213247b54e159c2a53947d584850d9658aaa72d29929ae5394b0381612d8a40ac5618a8d23a64e8c53d8ef725d24b848f992790b4e3a1c6a881f91d124abc5058f89267245dc99d91a7271a39f49878e6d29aa3c7c5d08fe71dc6586486792ff079a32149004e15a5322b0c54691d3274629ec77b92e925c247cc3d987b10b4e31c474492af10f249d43638a0b1f1238545d0933922ee52ec77191f923fe59c4a148de928964c2ca0f8bfb2b9e4bfc8168d5b13ed495e39e92571f55575eb18902d2bae27dc6ad8ad8a9ab179c2d392990cea1b1ca6e905d10f25bf40b083d329a9469e2d38e87253207e42f18e151d5219d436394dd10f23d7c0b094d5202a06248d380bf033650b2b15d1cd1bbd3cde8488883061e415443f525b90fe220c848925b061e415292dd0c7107e2fcc30b92af21224a64561888310f2496c9d18f0920562b648f486850d1e18846fd8c71183e221439e939303f22e2c8f9887f17423cdc95790911106185c43c925b10fa22146a8887f2a2a2e8494c8ac3151a4e8c784902b15b247a45c591f3218e20fc5f986850cf61a3c6388e87183e1cf49c98e892c5649cc207841527422f748dc927914f65c1c77b92e9252a5ad49c695d9285258342f385e32d5e495c7118bfb141627dca0f9339271e5a74985560d88e23c7c82f8fe7090a5bf41e983232c1958ae95790911106185c43c925b10fa2e8443f929915864e8c784902b15b247a45c591f3218e2fcc44294d70d0a19ec3478dfb18e2307c39e8d5127265b14b7293192c56179c2f1925714163fd471991772c623b8c97f8fc326a255045ee92faac57220c92d929903f23c7c7f38485042e0c8c84c80e729ba02fcb154f379f563cdc50593bf27423f0c191929f1fea38cc8bb933b17ba3854b18938d1dc65ba497f93512a824beab57cbdd21224a64815873d15863a242f385e324ae388c50589f726724e3c97f96aea72721fcab7c88311121a5c34596e1212255bc7d583232a9e3e249c98e1511094e4e4419091111255bc7d5909926923cec43e83231f123544a08873d0d161a644298855124e4e4c2f385e9110a548493988230fe63ee471c81f9253239f43c494b51d221be43b7963503f24a64441868b124e21e49b2946d030e063408c81e1201d38e671c8e6d297e3cf49dc55219106354439e956f2822424479d887d21324d249c985e70646214c42a95210d32249c95792db1e6e20fc7fd55219cda1bd4a90949526254ee69dc88789e7b07e494c81611e7a05840fc92991eba37fc9fd906b017e1bcc0c496ef1cd13cf679e8e511caa39a479c8f5f1d4a06247d99166ac6b0584a9b539391125b84546909125322b0c9d1956f1f56282c8fa92e11106426419193391aa21a5c3458e891e3e3f9c9da80c913ee4e4c8ed9635110a20fc34586971112220c84883231aa23c7c7f393b501e242649a48f3b10fa3e24a0881f925321cf4340885310aa31c4b028337079a3f4c82294dd28fa07940f18f5f1f964f549cd8f5d0f8a1dbab02cc852122220c1918f891aa21a5c3458f1f1fce4ed407895df1e762e2c54692991586474c9d18a0b23ea4b848f9938d213203244fb941117ba4ce460f8e89255e431c53d902d28b636c48ab944b17e637a2ab7c8892dc22a34848929915864e8c8e981f91106354439e8c1f0d2e1a2c74492af17e6431c4428c711e7621f45c58471174255bc505933906465044aa7909923ea438c7c48bdd25c247cc70a96050d161a5c44496e11106424495788851aa21cf441f8f3b10fa55bc191954f1f1238545c592991586474c9d18a0b23ea4b848f9941117ba438c99c8ba108e231c48638bf303f2307c4298855124e179c2f285e91c7241f4a3f8e791dca32147f2907d151a2b0c8e993a323ea4b848f98bdd218e20fc5f98e89255e1fe4794965b14f645dc7488e0913ee4e34771816126b2470481695d92a6e467c97f96e91dd53f967fd88231fca47e4aec9157289637a4b3891771dc551fe7938b8b25322b0c8e993a323ea4b848f9888310fa22248718471218e20fc5f9873d183e4abca3f8e6d29761bd48fc95212bb2208c3fc94291bc23ee47299113265245dc771967129f60cdca844de190fa3c7c6f08fe7257e4d0471f56059e3e3f9c24093b520fa3c9c07880c91dca27dc642939323b658d49c695d922ae512caa08a7b2c093b9641f88890d020cdc1e68fd3208a51f40f28eb527361fe43e2908d0edd4e6e9578ffb274236dc9cd81889c2b35444448e7b1d7e178c2bf90b11c2a3c7ca7081e31fce364c7729075257955be345869711121cf484896e11e7621f478892569f572214a8b92af1f56) (ReplayFast.packedGroup 6 0x3bdc97490df1112496c9c986c7151a431c5ee8bf329c2178c2f485e71e8e48c456196c3217a3bdc97491bb1ad64b848f988890d8e53842f190df218e2fcc79b8b032cce57bca2d8ba1220e59e47d892ff2246573c3e49431297542f6643955303c642f48bc921d1e9942f67b19091279242f4a40900f211a49cc86a56c39dee4ba48dd8d6b25c247cc44486c729c2179c86f8c71110a431c5f98887190a3cdc58196672bde516cb618ba11f5a59e46f4935120fa40e29f6ca8d1dee4ba48dd8d6b21be22243638881218e4f245ee8bf321620f349f688871e6e16249608b031d9e448c91894cd1df6576c5618db52bde599c9da8ba12cf2516c06492ff1f625984a4f53a790ee29ec6fe8b8b151a0b1444082d1274e2b0c8e993a31dee4ba497091f321be537c3638d9b1ec631c48638bdd17e639d478a8ba11dce2e8453d88891dee4ba486f82d129be0b1444093a71e2a515c9398ac326d637f45c5887d0d8e36546cd8323151a363c86a83cd1f0e5bf47f3931f2d423a848d5944e9d433a848ed4ee7910e3cdc6e28b031dce5014b3395ef2cc2307cb4496791c9e3ec2750c7c11d4d476e6438bf3058a2f7444090c723a64e8c97091f323f257644428fb705a231c44fb91d923b651ec77196711bd2482490692151d424784a9e952f183e512a6fecf3b2121537e582887b25322b0c54693a329be27dc6fa92e12bde42449ad8ad7252a3a0c1628881218e0b445ee8bf31b1e3654b62888920fe29ecae091d928de57646fe8bf3058a2f7444090c7160a21ec94c8ac3151a4e8ca6f89f71bea4b84af78e8321224d6c56b9295110a222483f95c128de29ec8ec8c7105a23ae45c5945b17424bfc7b08c1f1f6137f64438c851742221484888891d0e54440fc832318e22f7444096891bfa0c3c1de9253277644fc88d95df07a64cbcb328e3a9bfb2fcc44090c71bd2482494c8bdd10fa2e2c97f8f6117f64cbcb468c99193637f43f087e3074a0e9cb4b8ec8a9bf424443d935b160a31c444282c517ba220416894df110e321c7db8eb910ee29ec5f990c717164a6456191d31df64e8c77b92e925c257bc9c695d915ae4a545d08ee32e3a37a490493d9183e512aa6fc58921224d6c1688e752d8a21dca6f8889160a21ec94c8ac3274621dc53d8ef725d24b84af7909126b62b5c94a8e83058a2204b6283232ae231c44428bdd17e60b446c78d931b2a3c5474391d124e6434475985130a1e21ec0fc9299160a22048638bdd17e6178c2f38f27183e3cec84c906b10fa2e2c06686f5250e4e349f384c923fa52445d092ed28b64bfc0c381192d42573c7d84eb3960a21ec94c8ac3151a4e8c43b8a7b1dee4ba497095ef1d061624a7086d31416564ca37967321224d6c56b8c71110a431c7598f5f2a7e0ef45c5945b1bc62e847b08c1f1f613ace84888851d664ca49a396fd2a2244fc2ee83d31fce594c80050d190ee4344162888105a24744939887b110a424474385892d8a0c8cab8935b15ae07e494c8b0518e2431c9e48bdd17e6363c6c98d951e2a463488785e30bce3c9c60f8f3b2132545443e8b8b019a3f049948eb5227206240c38d871bf649d4a00930f0df21bd43b79681201e44247b28ea922853f0694c8ac3274621dc53d8ef725d24b84af78e83271a3f04a9f8db51d6a282cb7e95931fea54441e9945b1b46598c7d850d1a122221486884792939463682f918d26523d7ca9f51d190f622148488e8710ee162416288812d8a0c8cab8935b15ae2c1416893c91b1e364c6ca8e751e2a4744b2d929915864e8c43b8a7b1dee4ba497095ef1d06162484881f918e2220486393c917ba2fcc28586b70a261aec787915f261e1ddca7086d323261b545058dfb214a5594ac98ff5220a525c3f5946f209617747ce95d91db24f9c5d08c852a565a24aea932ea3a3474478a82c52d8a0c8c44290911d0e21dc2c48d8f1b26365423691330bc6179c7118f3b10f947467cf91052096133ca4b84af27fe14248e89133a122221482f94e126524d1c89f85dd1fce544488d900107a6594aa04c3cd28113b667f38f86a2f3221c8bc8ed8adb75b6c899521d835e06cc90e56c581364242b15ca7b2b253eae8f08ea0a9cb05cc7954f1585aa47da9b3d1b31f014b361879098a85721ec9bf9478a5334a64a155417a82e50aa8f0d1e1255e4b32b21d2af2c853b3e767888aab6b222c31095b49f533ea44454f379e6e222aab7d56f1115599eb33888aabaf1cf4445526ba4d6222aa92d2af2a494c6e957931aadbf5b7c44553c99086222ab41d2af2d055c36b86888aa1a74abc8694ebda55e3af2aa9d553111558b6957962c9c0b4abc7025657a55e595aa8bd5171115537ea6f888aad5b5ab444552dd8e7a222a8d0d2af234148c6918888aa76b4ed44455557aaae222a6b6d2af1ad95206a40888aa5074a0c4455259a4b2222a790cf2111153dae39e888aa21b443444553eba55e4faa968d2af25a1544e9579512a3374abc8cd4f6fa55e3dba820d2af2081513ea27888aa6eb4dd44455355a6aa222a835d06b111534fe69f888aa047408c4454fa59f4a222a7a5cf4b11153e7e7cf888a9f433e8444552578f62222a70ac8231115375e39e888aa4b7214c445539390aa222a881c92711154c763d9888aac87590c4455633ab9e57129e9d3d310f93b3e43d8ecf2c65)) (q (ReplayFast.packedGroup 6 0x2f746cf90c717e62b5c9aa8b031f2a1de4b4a909d2bde21dc53d8ef725d24a545d094911dc6557c6f48ef11606474c77d938d2bb2307ca258e951b2d39ce1e6834b2df93706ae88ac327465b9478a8ef110f6370443c84d1190e21fc1e6834b245a566c6cf8ad726aa2c0ca2e93ff1ce60c3c9a48b8b183e4f3c6e79695213a57bc6f7887b1b8221e42688e210a76526c71a8d5c9c43431c5ee8bf316062a3456191d31df64e34aec92eb10f221ec71083cd069648b436390ed10ee29ec89e95dd17425a726f7d6fd10fa4d54778887b1cee37bca3686f3110a526c2038877236e51a49478f5f21e14f3e778887b279e3a6c43c84d127fe3884b728f1510fe0f341a58d9f0d8e4d54a2e8f272556407c956853b1db65a4c6a3946929a24cf4a368e6b07ca0fa46b14e73a1325172b4ed69d240d5b9643f929f28b9566eacd887e9b3f2204acd887eaba321fcae8887f1de221ecb708876aba3566c44055dd958629ec43d88790d8e2c0caee95d12de65a644fb535590fe22142039354a6973ff49a580eaa6ab221419f93551de221ec6cd945d1cfa21dc6cf96e5253e0c8c78a82d305a239cca2e909906264a7c78a832310ee367cb728885067e4d54778887b1b3639f483296cd1a6e1b1c98f8ea710923c7c85894a7261e179c83a8d450efa13248948f2b255a3abc94e4d37910a3bc4581935510ee29ec77b92e92376517479d8b8b1df6566c5ee8bf310f634dc69d95df183e34f475696e926fa57bc9c695d91d32499c5618ba12a264fc475e4e9998e2307ca2e8bf31a6e34f4756959b17ba3bc4581935510ee29ec77b92e923763cec5c58efb26fa57bc9c695d92852367cb7296e91d322214832959b17ba517479d8b8b10ee367c857935514f63bdc97490df17e63bc443d8d9b151a307c73e8d3d160642848c88ef725d2437c5468b0310f61b2c78f930f17423a2c9c15191941659cc72b8ba125fd3a66986944b1bd259c45d08ee29ce721e43638e731de221ec43c86c705a239f4a2e8ea70b12212478f90b1294e4c3c2f390751a8a13247958e991ae24642739c887079a09641c98e73226a3a6ca70930f0efa1324956905b1ade367275ecc851d79367e6cf945cadcb21dc7f396e526aa3bc443d86cb1fce366ca2e8e7d01360c8c2a0906920ea42c41e688871d8e56c2b72cba126aa2a3443b8a7b1dee4ba48dd8d6b21be51745f98d371a762214aef8c71183e34f475696e91de22c0c5058f3b0646566cb398b8b20ea2f74aed8efb079a57bcb728c851dc65764b3894291bd24834a25952f2a7a595a8c8d19110f158aeb158876ab633c44ad85355a8ba367c778887b10fe5b8443b4e859d0a1b2c2d38f3726aa1aa435996df287a3cd491384851f523c7c3f585e31e8e377c80f95350f7e562c44b53d5808a4f52b01c5a72c064f04b8650af90fa0ef485750a59716393a82cc8892dc24244441929f01360c8c82c96392463505c88692670d564e4cb0585a711123cd491890b3254a3d443f293470c6619049bb90a5256e3992986cc71110a4c34b6c90831c0938f656195f31c795706ae092ff1dc62fcc8cf8f611bd25714a258e1aa8d351a4b688876accf437cb335335830e235c0c85641a18e59026d8d45b1b6147fe5f991fead375034758969b11624cd2734c8791cd25064b73517da2fa35b28c8c6c70b1237442649129232219a480a5235a18e36c2b19cbdd2c6540b6744902ca27b3bd489e89f69c374c3470d551da53221ec365949b2a394e4e94c887b27261b3491a5207a5fe573c5fd941f240e57fc9088c7124fe3812b54d44b240e365a954d2a9224d47fe8ff96a9218e5b4a84bcde92852512c6cb51bf877a446a6cbcc71110a221c6438fb71b2d3b3e43b8a7b0b4e3b3a9f8c87915b24fc2b79d1d92de659caae8ca7b1dea4764aee50a1ad424284ae855c98b1257226cfc88100d6102c163830b1b3d55f68ec957d13ed3eae77c91c72405367644283931b394c6e637931aa407480c7d58c71237e425a920d4292481365e9068d969d2f517474b945d058e102cb899040a48348349204d979b2e3812920d2411c094abe69682c7081605cc82051a983f246a270dce1b255e5892b3ad2991c6e59d27d5cfab2c5a478ab2bcfab2cae5642702cfab1c0a48526b2cd65282d45268a488749f933f24a1e4f539ea64242b2fd65f282d40168029416a4f349e44444dc19b8237227f4d0691fd2222a7ffcfff2c1548c69189416aa3b4a64a8e4f199e32582a9d2c1f927495b3611296ccab37566ca2e52a5a54a505aa0ece37283948d694c9235111559fe94c967eab3b5674a0b4f05a5323c14445564bac96505aad2c167255e56928a6c16d22994c5698a9416a4df4a64937549fa93e21faaead5d510fd499e9339416a9af4a64a6b51d7a3ae387a82cd05923ed5346a6896db07ca0fa46c053ada5c23a0c9d64d959b2a364c43f927b1b2621fc1628881276221ea6c9c87f151a42446388885058a220486382d117ba2fcc6c98d952d8a3c5419194df1b361b1c6fe887d1716438c60f909910ee437c53d8ef725d24fb47c5911b2dfa4e9c74d85890afa44bc4438c871b1e4a640fc81e51f5a4fd26c7d55315864a9491853a79b2a0b44a6f93a71e2a5b141628c7121220c8c4428d9b1bfa21f45c5888121c6307c84c8d931b1e21dc53d93ed1f16) (q (ReplayFast.packedGroup 6 0x169c7a784d12c2a430c8c39195110a0cfc20392472c864a6c88596c525da405475281171e5639bcb8090211e7e1df43bd87a929064c3cb6494dd10f93d3e7a7833f11093d3e43f945d1e9e21e443f95d11b3e5b944438ef110f62b5c505903523ae2c0c546912d23ea4984af791f10646517404d933921be3214acd8bdd218e2fcc363935514f6539460f963b17164e34aec8e330cee3e8a719cd9f218e566c5ee8bf315ae282c81a91d71de22c0cae88a8d225a47d493095ef23e221fca2e94e52c762e2c9c695d92132307c53d96731c660c8c04d96391fd221ec2d390df2dca221cb2688790b121b1c5d08ee32e3a37a4a258e952006178c2f38f271d023f9c6ed8ecd2442140cae680c90a0e03ac8b28f5d0de639a2740cea7268e43fc71e95c52619400e78f85df1bb64d1c82e90031d9a11e47404f4f9e7621f2a72d4e514f6367c43f945d10f25744b7288871de221ec7a78ad7141640d48eb8b03151a44b48fa92612bde47c486f8589190a566c5ee90c717e61b1c9aa8c1f2c7642645c5938d2bb259fc35586b122d6431c5f98ad7141640d48eb8ef1160644b493095ef23e25174b1d8b8b271a576460f8a7b0646026c99c90df10f621e436386791f4545ae56189f72cc245ac7fa95931c9e516c9718bfb2b8a37a48ca968d2bfe3a5490892032ad6471c69a8ef9174246d2b3fcd9f218e566c5ee8bf315ae282c81a91d71de22c0cae88a8d225a47d493095ef23e221fca2e963b17164e34aec9099183e539453d88792dca221c43d8f4f0b4e437c2c48c850d8e4d54b3f901b15863fd4ac9945b1bd2512c74a92e3232a55ac6998ba1240d55ae561945d2672282c64290c717e63bc4581956b28da54ac72795c52bfe484490191c71df23aec4fb80cd019e433444252e3a18e2fcc7788b03151a282c89691f524c257bca2d8de915ae40d48eb91f1271a5764a258e9515860c8ca2e9339190a21e47ae864715de54ac72795c52bfe484490191c71df23aec4fb80cd0192033caf68f2b25c622127d1c6ab0d623e8c56195dd13ee59847ae945b1c9e4ef46f492692b8a55ac74a95ff1d7648447d554e594f621e443f95d11b3e5b944438ef110f63d3c56b8a0b206a475c5818a8d225a47d493095ef23e20c8ca2e809b2672437c2c48c852b362f748638bf30d8e4d546fd88d729ca3e8c7f8969928d249bc7ae89f72cc22b0caee93bd2bda51bcab5946d1e365584aec93911bd2527c9348e95275e02fc60f93351b0e571408c8c9925924c6a9d7d09928b93d3e94f945cadcb5b941a5887f079a21dc43c8f4f0b123bc443d922d1b3e57443638f15275e4a6c778887b230e430c1918db5239a22147f3917c9b6b56c4ac08db50f9250c29d7c87f275e5174b1d8b8b2132307c6cf8fc910f25b14191963914f657445468a0b2ce62b5c7198f1506960f34b7e8f4f0b123bc443d922d2b361b1c9aa94f11bf63e8c7f88f5d277a57b4a3680c71e3602fc73d90ff266a046444253af90fe5174b1d8c1f1b3e3f24b6283232c7229ecae88a8d141659cc56b8e331e2a0d2c1e696fd1e9e3bc443d922d2b3653948638bdd17e62b5c53d8ef723ae2c0c546887721be36f49d792612bde47c45c5938d2bb221ec43c86c717423b8cb8e8de928963a549b38fe7239a43fc71e95c526194d9e8be8884a9e3431c5ee8bf315ae29ec77b91d716062a3443b90df1b7a4ebc93095ef23e24e34aec887b245a2e84771971d1bd2512c74a94f110f229ec77b8a8d10ee437c6de8bdd10f61b1c56b8b031fce473487f8e3d2b8a4c32a78d17d11095b9643f929f28b93f2643b887d1e9e21fc1e68ef110f60d2c9168d9f2ba221e4363945d1f925b9478a96c52536520cad894f10f923b1a7e4d45d10fa0c3c778887b1e9e21fc1e6834b245a367cae888790d8e4d5404d8fc926ce21f41a594f4a6cf3c6c9b392b9221e5a1a7a7c87f1e9e2b5c6e08a0b1de25744546887f1b3e517404d83231fd20f3443d834b245a566c5ee8bf310f21b1c9aa88771c66446c9568e7b24ce15f498f85e31e362b0ca708fe71db603ac80c8f5d050a1dbc60f9694a55b21fc1e6834b223621dcb7e8a7b1b3e3704191945d013658e456b8a0b206a475c7788b032ba22a3489691f524c257bc8f88fe9190e21ec916959b17ba431c5f9935521fe2b0c7fa959328de57649568e772ad654acab08de9110a31c49198fb724e2434a7a7c87d2c76517273bce77007e4ef47938e6d1eba3d3cb49876ea6cf0c3c9b352ada18e2f745f98b03225a4984af78ad7206a475c8f8946f2bb229ecb39887721be3fa443c877d09924ab45d095731c7a55045fd968d1d2a365a87fc8790c0a4a9487f95a69b8321fc778887b2b36367c43c86c709a25b9478a8dc1282e1814b3e92911ce64ffc31a86330c6e4ddc3bc91169b8321fc80b8d9f218e566c5ee8bf31de22c0cae88a8d1586474ca2e887b10f25b946e08dfb259a2e2c77d935515ae29ec77b920b2bde4e34aec887725d24a547ca8c1f05e221f478a84d1190e0f341a5922d0d8e5a543b8901f255a2e8476d96931a8e3b8c7778fe72ad65c746bc931f292237a4b50955fa896481ab4ad0c71606474c5c58efb14f63bdc90595ef271a576443c87792d2a5244a2d8de928963a546cb4f9590fe5b94a2e8ef110f24b345c595d115864e8cb628f152b36) (ReplayFast.packedGroup 6 0x4296b418c1f1e7642947d85059ad064162adad6832b693cd6b418f349aa35a0c6a8888a9ed75a0c7b55393ad064e4a79bd6831e6d37d6b418fb09b5b5a0c6a8888aaccf5a0cb33531dad064c72767d6831d9d575eb4195d6a4d75a0c93556dfad065b7a9e4d6832791554eb419552a2af5a0c8ab522bad0648aaa7dd68329f5545eb419516ad5b5a0cb564dc5ad06371296ed68325b93686b418da0a76b5a0c9da5557ad06555a941d68325054966b4192589fe75a0c7f94ffbad063fea790d6831e414436b41910ca0c35a0c8304db9ad0636e2782d6831e094ac6b4192b0a6eb5a0c9ba50e7ad06439a833d68320cd34feb418d3ea0475a0c8114fa5ad063e927a5d6831e953e7eb418f9e9f435a0c7d05257ad06495a825d68320953856b418e14ac175a0cb054dd7ad06375a7b1d6831ec550f6b41943ca4b75a0c92d5103ad06440a87dd68321f553a6a749683ad06220a81dc88117ba516cb205633ac662202893cbf3224d543e43b96e12c5556fe5c595bf2a1e40ea77acef51b5a37d2776d33914163bb4a298f4914f9449e89394b11bd13fdeb8e8ff69edf4ba453d8ef6adcb47d46d68ee8a86f025ca1b55bf9716393c5ef96e110fd5a0eb418888a1934324a4890df2b7d5a0e43f9683110e5b942128f6f11095a0e44284072d060b1c4408f1510ee38b47c58e932dca3bc443d945d26aa505c93386ab1b96597cb4182c711025174a469098acbf4014b2f907d120a20b441586f50de64efc94386cb2a6a56c43d48fb929ba3c7c2b695eaa0fb22146e5907d1c5a3bc443d935524ce505c19f8c712d060b1c44090c717ba3c545468a7b1dee21dc86f8dbd27d6307c5f98b0328ba4014b2f89051faa1bd46db928723f63b848948e7926522e2c6b09185208a57bc642938d2bb250a49068e052a7a54bca258de928b65074b3a92af1415372e778887b10ee4d543559417110a0cfcb4182c711023c549f58e2d1f163a4ca2e8dcb1b9e4a942f38f511aca4ca43f287e72dfa4d1c7ea913724f20f4ca56809b21320c8c9a483132e0a594c95b934b1fce3c8a9aac88527d65b949aa945d299e3dbc819819503363a5e04d83231e995a0eb72968311094fae44293eb282e5b940b38e9711023e2c6b88f5f1d264d54778887b28ba0cfc7ab9683248e04641688f2b10ee499c9368d450d5653747a885e90bca565cac092f52b3a54d43d495aeab2f0c8cacb53ebadca059c74b8881218e2f747c58d711c5a2a345f98ef11606517456193a3110a0cfc2038f6f27d63a1cb4192d12596108c64282d11e5621dc53d969b24da351486f8ef71b7a3a0c97095ef240e3bdc7168a8d21be36f456196e502ce4d547788b0328ba4fc48d081b321320c8cb6b80eea40f51bcaec83232c922e2c60f8881218e2fcc5ee945b1bd2512c5d09206aafb3bdc6de8b0310f64fc4abe95f29c5b5b94778887b1c5a22040b38e969f173e2c443901710fd3e2e7c5833f11093e2e43f8f8b2a4a3e2c80b912b25be5b947888f8b233645d480b8c8522564b7c43b83d5151a3bc443d84f513ee5bc46c48df509fe1b2c60f8e9f216222048638bdd17e62c0c86f85a7110a0ef45c58a7b1df65bccaed95ef28de36c4a2d8de928963b1c14c8ba1176a481a763c8811d8e596479394171fd258e4b2f96e30de63d0ca8e4f1182ce3c428bad6e502ce3e2c80b912b25be54948ba91b31e223e2ca928f7725be2204778887b110a366c7ab9247254a499c97a51759f160f548cd8ef110f6549427a89f71bea3a7c5468f77202e44ac96f888116063fa47888d9b10ee29ec952926721be5bcc8ba8e56a337466cacc919b0646517404d96e5277e3e2c1e983c726aa569494f90992a2a0c4caa35525a8ba5b949df935520665694acc832301360f4c1e3929f2132545418988952a4a4e64aa481ff042201148908e6b1e5635f46bb9154ab330c8ca2e809b2dca05ec94f95992131551e44a95252a92011473595471e55466e7c5901722564b7c8cd8f111de221ec365919b1eee4b7c4408d9b10ee4a9493386ab24de3c9c30491150c1221dc35594171e3218aca358f7f204256b288ac62d11024a947938877282e3dfc88a84710bca17a4a8e8f172042401441b884720ed3c464408bdd190a42c41ea8885151a2b0c9d18ef110f61b2c8638bf32dca2c0ca2e8d9b077a3d5c923840710fa2e2c43b8a7b2596437c7888ebf1dee5a846de958125c23a2c5d093ad2bde307c4fb8ee32bb24764b3895f31bd2557a957c60910ee1aac93394171102026c19196391fd24014b2f862b0de63dfcad6c4712b59466e0b396e4a5bf5b9416392df06a2102c8cd52dfa5be34a495752dfa5be5172b72c8792dca367c6fd8d4b1109367e60f8d9f218e566c5ee8bf31de22c0cae88a8d245a2b0c43f88792dca212453d8ef7241657bc9d1887725d23a0caee946f2bb2221c4428c71246650a45c58edf1b2d48b643f88792dca2124443834b1de221ec1e6922d28d6566c5ee8d9f218e57445468bf30d8e2b5c581945d21921814b3e8c1f268a585485d8f152d8a39ccb24963917163bec43b8a7b254a437c9378ef72de640149748fff254647ac638938d28b636c484b5615864621fa7a7d22d2dfa0c8c87fc8790c0a1b1c43b926f1d3e59f4a0b8fe92c7243fab72c87710f25b9444385891b3e5744778887b28ba)))) (q (q (ReplayFast.packedGroup 6 0x22241918ef5013207e443c8d27029a01148a68f712086030c93a4d7f80ca35fa695c889212234ac79d887e9a57424469591611dea220ca0696ab24fa4caaa06d40d10fd49f677a927d110e36b443b50dd9cce365486e540da81a2212837d0911dea026443c8c1f2a2a553c82a8d9506265904a32944b041a08748379156a81b424477a8883064645846958877253207e443c93c9281a3d8c79b86c70b4e553c82a88871b2a0cdc1e692d92dfa43ecab786811cce407482e80651aa6078c8668e972d96534c9ff96ad201d5036a0690911dea220c6958d31285e2f7458292991d0e2e848b0887715864e8c5c5809915ae0d0419b9465190a3dbc106821d17e64a5493093ad18e2431caf795d91dc65c74b209091183e5454a25900922ad50368488b0522c2431c5f98ba11dea220c6958877110a43ecab7942f17ba026494c8ac3274607e456b940d1bf63dbc87a929524c24eb4af795d91d6d50368488b0522c2431c5f98ba11dea220c6958877110a43ecab7942f17ba4a647438ac327462e2c04c81f910f22b5ca068d9525b251948c98f6f252a49849d695ef2bb23b8cb8e9641183e54547d28ef5041a221410e900922c22b5c94c8ac3252a2e8454693a324c257bc771971d2c82431c5f993ad2bb231c49048a7b10f213445058ff52ce657027d2cfa52d515036aa78ef49d6f42446388ef5253221dc442956f285e2f745c58ee32e3a5904904821d041a026453d81f91bf621e48638e87151a2b0c56b8c1f2a2a553c8048d951cce01948668eb709a2282c7fa96732b813ade8488ef5043a08344428e8710f24f2493c96a9112a077475b556f829634c47e988872d0655ba87dd0911dea22144418e8721f637ec04c81f910f23d8c87a820d043a503469891611a5621dc43f942f21222e2c53d8ef725d221e47b18b051bf63bd404c81f921ea2f7443f92991586474c9d1926123e657bc9c68bf315ae4a545d08ee31fee31c4b8e964124120c8c10e9479201622147438c1f2a2a553ca258d9526fe0194866963315de3564322803f2cda55d2b19cb0518e222145c5949125fe58cc9154d5990fe3564a108da2a81b424494c81f9281a3ac4b7493192df24c1c78d8d68a1f7424477a92991586474c5c593a322c234ac441887714f63bdc974926123e631c4442887d0132392c0fc8879279243ec8339273237257d4749814b183e2fcc86395bd08e221fc5d096270646553c82a8bdd2c72365496c937f232601946ab90cd03125b2ca008f5f2d4247e4aec9429287e377474496fd268e5022744d09118e245848638bdd17e63bd494c8ac3151a474c5c593a314f63bdc974926123e621f4b5091f92bb250a456b9295110a02647258e8910f24f248db91111e4e39b4943940f0a2639f47eb89f71e36407c8ec9353284a51ecae081e3160950fe43e847114f62e2ca1f909117ba2fcc77a929915864e8c77b92e924c202647258e8910f25bf49a38f9d2d064fb27cec3cd1f3a2c14a7d95ef20e6516aa1fd1b7287d56f68488ef50296307c43c93c91c9643ec939929910ee221404c81f92b7a365478692d926fe2f748c98e7100ca355c86681892d9650047af90912976418444390c717e63a4c43c93c920ce46e477a92991586474c5c593a314f63bdc974926123e62b5c94a887d013221fc5d08323079a47e4b7e95d9236e48ccb2096711dc657bcb5a8b052b8e078c7a655bd9dea553c43f55f590f23bd444195f51b2a553c43f55f5a1223bd404c8879110607e47b893c922c2419c8dc8e4b21f649cc94c88851d0e34ac43b92d92bea56f40f9900b043a4d0c99483b7296e424477a821d22c23cdc96c8c1f10f24f2472590fb24e64a645618a8d23a62e2c9d18a7b1dee4ba493091f315ae4a54442887d03f23a246968065251606248668f5f218e4c9c4fb938723b24d4c577947b2c624e3476e54b79cce52dc08b8e9b202a465c0ee9311060e415443f5343a1223bd443b95bd1e6e221c43c93c920ce46e49a1887e9dbb2fcc5ee903b2bb25aa2695d0911a563bd40a6887f008a3b7406190989a57424477a814d1a56349c04c81f910f221fc441914d06463dc493a88871fa62212a0ad44b1d2a2fec638930d1bea5054a0f5275a12249d47d28f5d286d45368488dfb1ec650aa8b0c8811dea508c43f50dda1ba4584733528ba12201ac7868e67251603848a64d31a12234b4698816b2855392e4418e4b2bae2202725cef52122029c7254ef590ee21ec77a8881111221fcb708a8d2d32282cb7291d710f23d8c5818ad72bba3b3c86451d7910a424477a888115ae5a64505903523ae2c0c444887b10fe5b946b592612bde47c4a378bdd17425a2491a8c1f18e250a479d8b8b2dc242cc86f8a8d1d9e38f4b17944b2b8a4c32859c88110f2220c1918f631bae416443c8f631102582c9e490b30b4e220c44383cd2dfa43fa919d04b2d51545eae2930c9deb4244441887f06164262b4cd09111065a6404d941110fd5a6643f88791102431c5f9888517ba5a644fb887b11121b2460f888327925b8477a8a8d21be169ca8b8887190e48cc19b83cd2aa63d3c561569990f621e43648f6309ea5a628ffcbf323fe4aa4920541fa83e521460392fd1811519ea3390909f6321dc86f8ac316063b3cafe502d94f640b27d0c87b0d62169c7d04e85ad063a12b01d6832c05) (ReplayFast.packedGroup 6 0x220c848832301363fe2875d0911106026c875888106463fe2875cc1f2122220c44490eb1606282c81a94c113ee3cbc6b591ef01364ce443b8a7b2dc2472c54695ef21be47c4acf946f1bae50448818f3b17ba22146388b8b20b2516cb3092351c9e50a4b17944b2a2d375e4418ef52122307c44490eb1606282ca6089f7267240d47978d6b14f6472caf791ef23e221dcb7090df2b3e51bc546902b1bae2f74755904700d60b741708f6b17e6301c96b8db9158659846389439272242444428f3511123d8ca0586c70b12592494e9140a7232b649c893bf2ab650a29dfcef51106424460f93bf11122214aef90eb1606282ca6089f7267240d47978d6b239657bca1c8c711d560b848f791f128de5b8486f8a8d272256a4893944b2a2e56fc8658f5323fd375e8488c1f111243ac5818a0b298227dc99c90351e5e35ac53d91cb2bde47bc8f888772dc2437cacf946f151a31c46eb96612ac248d4a1496412896545c5d095d4a3ff32148ff4dd79bae36e289dd46f22755306444909111060c8c04d8ff91dea424444194c10646026c4408fa109ee13e428485070a1621dc2d38ee925ba3d2c9c48fbf1e4216147af90991e76375c06480cf10fa3ff4a51957524e6179c71153899dea220c84894c11f4222d419193891cea3aa482995ed01924262754cef52122220ca608fa109ee13e428382211d52221443b888125ba555c9c493751e963ba42869363235239e4b0e86f32239555e84892732aae4f4a7a5cf4b1102505cb059556a5bb4244a608ea9110a3e8443b850b0a1a141c4408887079a0cdc96e91f50b4e2204a0b94e92c164c54782939322be51f47e551f59dea220444288871f6e321c50594c1044247d454691bb225a085c43b90df1d9e576c58195ef23e22f746388ac32c5651bc8d84ee9a122033484c4fa19dea530475482171f4221daa60c8851106424477a809b29824efcaef8a0b206a21dc53d8ee91ad647bca128887190a22248758b0321be580454696732bb657bc8f892592822220292cc883212231c443b85a714f60c8c04d8ff91e762f7443e8b8b24b24e3456192412cce516a8d8d5612481580677a909111060c8c04d960100925b848d88ffd1102031475582c52a0150968488ef51106026ca60942521223bd444188770d624efc2d38e6b1112424485780cd213142be44190911dea42bc83292591a7a4efca7f80cf213153fe77a8337079a53fc9db819b034a4332735ce6b1a72222482f83cd066e51f282fd05f08f24f4c8484f83a1223bd40fc816121994966441909110ee0c8c04d8e3729d2504492c8f8311025a0c9185425a122220c04d942501924262a51d4a31de944eea2d9241983e48d4b2092409e6f2f746a88a8d15864e8c7848f37160657bc89d950b2c064fc4a37930d28b648d47d88c1f17ba393cb17944b1d2a545e60f9516a61b424479d8b8aa353307c6a88ac327463c2444090b1160657bc89d950b2c064fc4a378bdd17e6431caec8c71285246a4ab0964128964c34ae28ba12ba946a65468fb0a1633cdc43b4d51a122220cb2488810136504443f5649910a21fc77a8883212259246a8887b11120f341e383d3287a42c48d485892792366c75392c10bbe57247f3925728ee026c19190991ff254546d593b5291a0c4c05f80c72dee582c80285e310ed5bdeb7b8ef4ac9321fc8d48d512c9250f443d8e9321ce496c8858876ac93220c60f90911dea354443d8889218e2fcc63891a9151a3d8c5818a0b01360c8c8fa912d282259247c08bdd10fa2e2c43b8a7b21be4164561917717424eb4a87968925fe42946fa96612b9e033406496072dd20684a30510ba87a13448858f631d8a5b7c94d93c91bbe3de4a56529d9dea424444181c7253a0c8c86696130342069c9b993d521ba3c6ab74c883183e424477a91bb01360c8c444964917163bec7c08a0b225a4efc8638ac325c257bc9c6887714f6543c86f945b174242946fa92ff2cc2573c06796e92a6d439e43d8f6321ce489c6e292572db93a4e7498fe2a353354443f93b110f5354644490eba1223bd49ad90eb10ee05346a891a9110151de9e4947709a256047cf8e2b29d53bd65f98c7121223bd4695888310f2222443f954f1b2a349c96c942311023ceca39887717ba2b5c94c8ac328e247a45c593a3213a47cc53d8ef725d24a54b5a9679218e576482a8dad285635fc9398ba11dc62c14b8e8e67292221f460f8e7b1c9642946fa952b2b9e41fc9758e8ea0ab42445d08ef51112220c43f8f3b17164a64695947115ae2b0c43c954f1b2a51cc9d1909d28462204693887714f63bdc97492952d6a3b8c96c9055060e2f7404c81f9110e321ca2a80651afe360c9d2946521223bd469588891a4e220c43c887f2a9e3654a2a8d7f24e60f3404c81f91e76508c440887725b2402c8c99055291a21f473d8e4b27923d8c8868ffb256249ac8dc86812dfa41747e58f29202638248145465960a5194b8e821d20de31bc19b9511260d349e848888310f23bd4444887f2a9e365482a831328460c8c79d8d271a5205340228ff3229a0b6c44392191fa64d5c7b48db32a9951cea3988769ccf2b5c77a9299158621dc53d8ef725d24a54a488ba125fd5156a2a8e6702d6052c9cb4d7fa1224a640fc816d1afd41ee44483cd20f6398c89753a5a122073c9d2514da122)) (q (ReplayFast.packedGroup 4 0x26c1878b8b25e6096c8e982172c7a519a979d09111063bd4183803f01e6221c19b9385079a3a1c19192f3218a0a94b4f94c31a9e5a12827d04f1a7e474c8a48b8aa3a7307c8e993a31dee4ba497091f31102431c58196672bde4e32a1ece37110250f444490350d96366c43b96e11e6e56d43be90231d09366e6cd88812762496c81a96df0d963cd471b943d1ff638dc44093b1206a1b2c92b8dd11e6e21da92bd091183e40d492b931d293638dc561888127622a348e98f3b171642c45818efb274621f4881925b0d963cd4863943d17ba2fcc5d0967b209656d49418d511e6e52ecac084af1e1229f48fc92e513ee57bc8ec95d92afa454cafe945b207650527fdcffb1c2a407c97895350a823c7c7dc8876a03f220479b8876acf75b7c3658f35287a121478f967b203e1efc3e196169c6f2204a1e90351c6e4a64a7494630d96582c6dc96df1b42496c2d984ff090a43b48e68f1f2cf6592ab05d09111062214191809b2c16221a9c6d38d1db9582e4418889066e49241e688812c1650f4a3e9639254a499c8024da1a0963682a60d6e110ed40d643b8ef52122282c81a94c113ee3cbc6b588892396220477690eb110e437caed96e1151a22147db8c7117ba321c81591ef26723cec5c591f314f646f4b5a913b292240b494c8b02a397) (q (ReplayFast.packedGroup 2 0x3bd4848935b2122220c191809b1ff2220c8488ef5110a2224743809b206a220471b8ac3287a221c1e6938524920cdca6091bf2a2a49e45c5887714f6530c8e981f929ae3e0c832806527fa4114465907aa0cb3bd48488883110a22248328323013634d4079904f2122220c77a803f01e6221c44288890646) (ReplayFast.packedGroup 0 0x10fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x41004804000000080000000000004000000004004000020100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x41004804000000080000000000004000000004004000020100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41004804000000080000000000004000000004004000020100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 74, 86, 122, 175, 206, 215, 218, 228, 234] 0x41004804000000080000000000004000000004004000020100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
