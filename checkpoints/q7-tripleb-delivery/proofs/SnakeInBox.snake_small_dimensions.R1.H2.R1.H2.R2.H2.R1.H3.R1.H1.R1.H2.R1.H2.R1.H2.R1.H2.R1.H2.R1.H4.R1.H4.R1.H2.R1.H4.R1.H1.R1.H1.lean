import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742a81d) (leaf 0x133836))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x20230440841)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61b435863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xba56d236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5)) (.fork (leaf 0x18624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235464859)) (.fork (leaf 0xea1b432863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x149862))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128820)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xde13c1780f)) (.fork (leaf 0x11018f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e440879)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21dc39857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x15a29416825)) (.fork (leaf 0x16a25449815) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x105603262)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb215c2a853)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d432835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61ec35863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5b036)) (.fork (leaf 0x13623445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d82a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1a432825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe75c738c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x102dfe260)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xd619431823) (leaf 0x114621440))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e43b869) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfcdf23e2)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21a432829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb6565234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2022043c871) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10960b264)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xa213c2684b)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1101df)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x4e01c)) (.fork (leaf 0x15226444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf45e1258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xca18c22825) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c678cb)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe65c5388)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c436869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021842c851) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be33c4f88f)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21b42682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb4561234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2022043f879) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xecdd2254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61cc31853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2644b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106e06262)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea35469855)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0xda1ac32863)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1d42a835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x79072)) (.fork (leaf 0x19623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf85e925a)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1298a2)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x122894)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e00260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0xe61ac31823) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17e2ec5b8b3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc024e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc8589310)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4780f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfedf625e)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1d21e434865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb8569236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x12622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf05d9256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685286))) (.fork (.fork (leaf 0xa212423809) (leaf 0x124898)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0xba1542681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1942a845)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d439855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12581a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61bc35863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbc5712e0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7)) (.fork (leaf 0x13224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12c8a8)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1ca1b432863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c668cb)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021c437869) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x12223c46889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc4087f)) (leaf 0x17e27c4d88f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b924c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2344580d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef25c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb355f2bc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12a824)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd2d9e33a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x105e04406)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc2d853)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x6a054)) (.fork (leaf 0x13623c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf75e725a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728e3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe7dc838e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1a625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1035ff260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe35bf24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758730c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x19222424809)) (.fork (leaf 0x19e27c4888f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f8ae)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a432849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11b806)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x20220438861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12b826)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd65a5348)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x109e0c264)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xc217c2d84f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xde1ac2784b)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5602c)) (.fork (leaf 0x1922a444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf55e3258)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ca19431825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be3646b897)) (.fork (leaf 0xe61ac32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee35c5b897)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12789e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c71863)) (.fork (leaf 0xda1942682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f88e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x18620c21803)) (.fork (leaf 0x10e18d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfc5f13e0)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb5563234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2022043e879) (leaf 0x14c868))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeddd4254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1e61cc29833) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd4da2246)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1328b4)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x110619430))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xf61cc35863)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x610a212422843084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ca1b432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe9dcc252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc31833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x131832)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b899)) (.fork (leaf 0xd219431845) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba354668c5)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe45c124e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120890)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xff5f725e)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf15db256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21d439865) (leaf 0x144858))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc1c837)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ae0e264)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xfa1742a84d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba15426845)) (leaf 0x1b22e44c889))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d439865) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61b43584b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbbd702de)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x85)) (.fork (leaf 0x18628c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646a859)) (.fork (leaf 0xda19431845) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1288a0)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021c43786d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x7a0d40e815)) (.fork (leaf 0x11718f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f44087d)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21dc39837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb824c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc357f2fc)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xfadee25c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb2d5e2ba)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeb5cf252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xea1941a825)) (.fork (leaf 0x1aa25449815) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x105e04262)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69853)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc2b853)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21d42a835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6704e)) (.fork (leaf 0x15623445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12d8aa)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ca1b434865) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe7dc8250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61d439863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe3fa)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac568ab)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e638c69873)) (.fork (leaf 0x1021e43b839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe2dbe37a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758723e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x19e2444788b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12f82e)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21c434865) (leaf 0x126645274))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb6d66234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110a1f)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10960b414)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c698c3)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe16c2784b)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1181df)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4f01e)) (.fork (leaf 0x19226444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf4de2258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca19431845) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe6dc6250)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c428831) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10210418821) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x17e2dc4f897)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c6786f)) (.fork (leaf 0xee1cc2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12781e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x151872))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfbdf03de)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb4d62234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2022043f871) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615429843) (leaf 0xed5d3254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd45a1246)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x107607262)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x110619268))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xea1cc32863)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0xea1942a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda19422825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe95cb252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142854))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x103e003fe)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0xda1a432863) (leaf 0x13683c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe3dc037e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xda1341680d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf63ea)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc778df)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf0dda256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd7da8248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf61cc1d833)) (leaf 0x110197)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10a60d418)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xbe15c27847)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc32855) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x87)) (.fork (leaf 0x15224444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf3de0258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xea19431825) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac668cb)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe65c5250)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021c437851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcbd9031e)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1541a815)) (.fork (leaf 0x14224447889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3345688d)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1dc39857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe05b9370)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b43282d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11a804)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12a8a4)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x106605262)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xbe16c2b81f) (leaf 0x134838))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20238440861)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1d432835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x73066)) (.fork (leaf 0x15623c45883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf7de825a)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xd219422825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214427811) (leaf 0x129822)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc31833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122814)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16626c49883) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1035ff3fc)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe61ac31843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe35bf37c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da39471865)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a432829) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb7d68236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12b8a6)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x124818)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x109e0c416)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c2884f)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdc5b124a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61ac3184b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5702e)) (.fork (leaf 0x11e23445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1a432845) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe75c7250)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61dc3a873) (leaf 0x141852))) (.fork (.fork (leaf 0x9611421803) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1a22c448889) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd619431843) (leaf 0x11462126a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1be36c4f89b)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe25bd24e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc658523e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x10f18d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfcdf225c)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a432849) (leaf 0x125643274))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb5d64234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043e871) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d5254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x108e0a264)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3746a855)) (.fork (leaf 0xbe15c2781f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023c440871)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ca19422825) (leaf 0x139842))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3d877) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea5cd252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1318b2)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1a432863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3985b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe45c1380)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10d18f) (leaf 0x153876))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb9d6c236)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x14624c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf1ddc256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21d439855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd8daa248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2ec1f83b)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d945be4fc19eca2dea7dfcf6516f13d5e7ab8b629f7b3d5c5b04fbb9eae2d7a7dccf5716b93ede7ab8b5a9f6b3d8c5804fb39ec62bfa7d8cf6315f93ebe7b18afa9f5b3dbc56f4f699ed22b3a7d5cf6915993dae7b58ac09ebf3dac55f4f7595623dd47af8aa29f533dd454f4fa793061d1a7d2c9870bf13e8e4c385bc9f43260c2d54f9f90ae292442d4f9d8eae23227cdc98b013a3e6620f81109f2f201c7cac87310a93e4e30787009f230de47984f8f8c7e19044d24e579cae3cc27c6cf3b0bbe1ff42ec4f8b822a262a7c4cc7718f23e1e3ac82f513253e1662f8f3f18c13e0e36b86d90db61b7479b8f818fce1fac4d24f7f838a263a710c98b0222388408b4f7d924a263c02b89929ef73cec3fd8813132a3de603f80769eb722cc45a8f329eab17dc05089909eaf2d5c79e8b589ecb2dd45bb8f61931e05844c88661132d3d765b289e116cd3d665c88b931ecf06544c74f7397063d145c24f6d9656041c5964f779eee2cf45958b2d1eda3ddc7b88f63167a3dcc5788b0116263ddc59f8b1b16493db658289d7160d3dce5968b2b15ce27345744f779eee3dcc7b18b031ee22bd47b68ae51ed22b547b38f591eba3d847b28f571eaa37dc6fa8a649eab3d545394f579eae2a027b2cf6515153d867b08a989ebb3d745544f599eb22ae27b3cf67158d3dce7b18f711ede3da47b58b1716322c145838b0115e22bcc5738ae915c22b3c5608f731ebe3d6c5508aa3153a2a4476b8a8e9ee72ac45558aad021a3dca7bbcb1b16513dd67ba8a8d1e722a3a7bacf5b15213dce310898a9ec72bdc7a18af89ee33dbc7b68ae29edf3dbc7b88f631ebe3d6c5598ab5155a2a845518a9d15223b545474f719ed62b0a7b7cf6915a13db67b68f6b1ece2b127b6cf6915a53dae55d8f4115793da65648f3b15953d9e7ac8f63156d3d667ae8f59154d3d767b08f5d152d3d867b28f6115113d967b28f671bea37cc5314f679eaa29c27b2cf5714fd3d8e7ac8f5f15493d667ae8f5915293d767b08f5d150d3d867b08f631be637c45304f639eaa29ba7b0cf5714f93d7e7ac8f5b15253d667ae8f5915093d767ae8f5f1be237bc52f4f5f9eaa29b27aecf5714f53d6e7ac8a831eb63d746f68deb14b53d767aa8a689eb73d5c53b4f599eb23d6c6f78ded14b93d6e7aa8a6a9eb329e47abc98514e93d564c08a669ea70024512800a9ea30024511800a9e9f0024510800a9e9b002450f800a9e97002450b800a9e930024500800a9e8f00144da80069e8b00144d980069e8700144d880069e8300144d780069e7f00044d680029e7b00044d580029e7700044d480029e7300044d380029e6f261c4c189a09e6b26144c0899e9e67260c4c3899c9e6326044c2899a9e5f002c4bf80089e5b25ec0054f2b92f2002a794c97500153c9e497800a9e4b24b40054f239122002a790c88f00153c7e446800a9e3b1d9c0034f1b8eca001a78cc763000d3c5e3b080069e2b1d7c0034f138eba001a788c75b000d3c3e39780029e1b1cb40014f0b8e56000a784c72700153c1e392800a9e0b19a40034f038cce001a780c665000d3bfe33180069dfb19240014efb8c06001a77cc601000d3bde2ff80069deb17f40034ef38bae000a778c5d500053bbe2e980029ddb173c0034eeb8b9a001a774c5cb000d3b9e2e480069dcb171c0034ee38b8a001a770c59b00053b7e2cc80029dbb165c0014edb8b2a000a76cc59300053b5e2c880029dab163c0014ed3800e16340024ed1800e162c0024ecf800e16240024ecd800e161c0024ecb800e16140024ec98006160c0004ec7800616040004ec5800615fc0004ec3800615f40004ec1800615ec0004ebf800615e40004ebd801215dc0054ebb801215d40054eb9801215cc0054eb7801215c40054eb5801215bc0054eb3801215b40054eb1801215ac0054eaf801215a40054ead8aca0022755c56300113aa62b080089d4f157c0044ea58ab60022751c53900113a8629b80089d3f14d40044e9d8a66002274dc53100113a6626580089d2f13240044e95898e0022749c4c500113a4626180089d1f10a40044e8d86120012745c30700093a2618280049d0f0c0c0024e8586020012741c2ff00093a0617e80049cff0bec0024e7d85f2001273dc2f7000939e616a80009cef0b4c0004e7585a20002739c2cf000139c616580089cdf0b240044e6d82ea0012735c173000939a60b880049ccf05bc0024e6582da0012731c16b000939860b480049cbf059c0024e5d82ca001272dc163000939660a280009caf050c0004e5582820002729c13f0001394609e80009c9f04ec0004e4d82720002725c1370001392605a80049c8f02cc0024e4581620012721c0af0009390605680049c7f02ac0024e3d8152001271dc0a7000938e605280049c6f028c0024e3580ea0002719c073000138c603780049c5f01b40024e2d80d60012715c069000938a603380049c4f01940024e2580c60012711c0610009388602f80049c3f01740024e1d805e000270dc02d0001386601580009c2f00a40004e15804e0002709c025000138460028023000d383e0028021000d3836002801f000d382e002801d000d3826002801b000d381e0028019000d381600080170005380e0008015000538060008013000537fe0008011000537f6000800f000537ee000800d0005) (ReplayFast.packedGroup 6 0x2d045738ae9020a186c4c54f6d96022bbc57f8b15164a3db459c4fb39f662c3c58d8b229f6b2c6c7da8b2516763ddc5aa4f5d9eb22e728b2cbb1175e45945cf8f5d174145967de8b6f1f8a3f347b5cf5917353ef67de8f6b1ed22cec8b28fb5164d3dae5a88f69166a2cac5968b4f1686276c5a04f69a2ca2c6c59151699f622c2a8b2cfb11f662c427d8cfb122ca45a47b48f6b22ce3dd28b4d15715b945968a48aeca2cf459c8b2898b155616e455651679326263c556805b1555459655591011559458e6298f4918a945866418f471909457e6478789192145768ae898b1a561094694515d9a5241cc695515b9b1a245c6c75055a0aa36e42858db6a0ab41544cc4fad9bb23d446ed51599bc23d4c6f14fb59f662c547da91491ee22bc27d9cfb322b2455c7d65159a2922bba8abcad71312022c56c4f899f12265a8aac23f1321454e8158f330ef621528a8c98f03ae012c801514f982e09a460c514d933241048a5d02b126945265738f5515d1451e0408076a28b266449d893d101e41028a1c98f038a39740e451419e863cd289fc42f05c211b289ec99912921a7c49d513b85e60c6c16b51398e7a1e9a89bc6db0db23fba897cf3f062a44ba89ac7df134944ce4c987c10f9616d48948f370fb62692898c5df0bc226244ca850707f60b841c651298fb244a2897c2df05ad44b64828a4b120144ae6b684731add44a63ee8f36a24f26444c585eb0c663be436750eb932243ac892c0951e69448e4cc8935149e24ea7c8c3751f2144861248990a23f38dc71d8224a23b13d44cc511b9332258445389349cff0ecc73f83b8a233262c4928f7d1f32264a88bc89f11423cca88ac6871319444e029833ca22307dc0fc8f30a21f251c44b893ca21b271c114510b931a05440e981aca21309340a8822aa20f144c1288226a20b07e403b51038efa1e0c799510180b2263a87fc4a1085e118a87ec0c3018e3cc287dc439086e3cc287cc49b0946268a87bc99306860d1c4df9073131543d63f287ef1e6d43ce4ca874310c61fec4a390eea1e30a2414989ff0e0143be4118994a1db141c21684faa1d708fc1228e5f21d3093c79a50e7811203e2872cd6d11ba35ba871c841108a3cda870c8ff115a265a86fc90f0ee6240286ec225138608a286dc2bb21b305ec804505d86ca417286bc86d10f22692829c52b20a54356408861510a9434e349868f1349434634886971349433e4c7899320f212ec82b833d038a39f4866ce5d1e6940ae408902aa1971dc479950c7901e431a864cdbf0a5e3702863c77110ad43164088856a0ab36dc6dc9055129a2652861cfef1e6e1ccc3d250c18ee622cc48050bf93ca072a85ec6eb1349412e492904aa177237c47189a4a17300cc4c450b7915622a479950b58682264a859cbcd17c542c660b8253183142be43d885ea15b17ac36750a1932e197c85050ab945218ea854c1191315429e41389949e1f3c2c787879ea14b11e44d150a39322265c4b1865d0d921b442f78f052143265c4b18ff1213f233451f88d0a13b262c15d811aa137194432550999b423d346d1509793ee0a2284ac42d09f1424e67e83c719fd42466b68d6f11d223ac79b508f93160b0c08d508d8236262a845c36509e542261b284f4a10f262c4e481149eab027c7aa898aa10b336467450839a6a3d2c69b50779b8641da840c50909e541fe4c582bb022941f63698990a0f710b42785079932612ec1a0504fa09e373283bd04f1b95416682c8994a0eb235c46a89a4a0e722142108992a0e3257c4ad89a4a0df1dd43cf506d89f227d4277506b919e265a834c28b13e60a1a833c9630cba2322832c6d90da5418e4af871d12f93c0e4c686871e061a12830c99711962964467505f8ce6241282ec50709e5416e4c7900320ae13044cb89150eea40fa82cc391140a0e4a82bc98f0976400a82acdb70a3a36e2829c1fb09f5414641e89a4a09f371c7a78dc8a09b1dc440787330e61412e48a876d207d412635c86b71e65411e7f88934a08b1dd442c503d901a40f2821c65f132d410635a86b31e6540fe4538906a07b202c799503b839e263a81cc87b10b140de1008288a06b1f443e989a49f0f3e1c4cb503388ce2814234503193261f0c52187c0a05f2664403887310b940b64c886b112c61b22815c80f1e6540a63b68902a04f1dd44815025868a264a811c6b1133140867a7853aa03f0aec148501d89e6266280dc313061a3cc280cc99112ca1b2280bcf3d0d52193c3255015929624da809c989053201f407e50118cbe3cca807c29904020a32806cf3d0c9e19bc325500b83ea0a42804c29113f60a2a803c3c507823cd2802c92b200707244c75001928a24744bb4fff9ea624a44af897c9ffb26644a1895b1fe93fee387871113493fe63e28a3f0f913fde4a5894f07193fd649d89989fe72624044829901f93fc645788b11e653fbe3ea87cf1e6d3fb628384f09fd721ac43a89a49fd30e041c18f309fcf047c0908f349fcb14ac2774fe38fe61fdc7994fe186fa0dec7984fdf8f8e264a7eec36f06d63cc27edc07f01f13f661b983711e613e563f88f949faf0d2c1a68f349fab37a46fc4f859f0a31a27e9cf8518cd3f467c28c649f9f3e146314f739ee62e3a7e6cf7317193f2e7b98b8a9f933dcc5c44fc79ee62e1a7b2cf6517013f167b28b7e9f87)) (q (ReplayFast.packedGroup 6 0x3f245d54fd59ba63f52827cdc5209d41566da9054a51f36cc82a51b19b6246c2946cdaf236142666c59098a26b362484c4fb99b0e3ee28b3cd851f713f066c18fc0a2bb36047e04fc39a4e3f0a7c4cd251f11420e691908322ba34ba841d0831a75457e63a915e9f9731cc7e5519998e246628b1cc6f22c53e166228f849fa7310c7e94fd198823f427e7cc3f1f9d3ea66028f5f97de3eae5f0915797963ede5db8fbf9eb22e8a7e3cb4722913d668ad8f591f8e3efc5b48b451f6d3d667ac8b94a2b72cbc7d6cb0916393ebe54e8faea2b32a6c7d74fd59faa45647d68ddea2b345646f34fd59faa456c7d68ddca2b745646f25099a132367c8ad8d94a13342646d44fb99f7236748ad8d929f7342646d34fc19f82366c8ad8d909f8342646d24fc39f8645746994fc3a10634fa7c4cf8922ba34c27c4d0831a7945868b0915d1a5945868418d38a2bf457c8b08f89190145868b08c8ca2bf457c64c4fcb9f963f0c7c48c7e9f8745846454fcba2be325a8ccd1991f963e2463e4fcba2c232228ccd15f1929458e8b191991f1231ea8ccd161190d458e8af8c929f0b3e148b1919918a1458e8b18c5c9fa73f4c7e59199189d3f2e8b18c5a9fa33f447e5919918993f2e8b18c589f9f3f3c7e5919918953f2e8b18c569f933f247e58fbb16da3f0a7e4cf59173145268a48fc91f823ee45b551499eb22e5a7d7cfaf2292455c7d58f5f1f52459a894cf69131141ce8398425131544ce36b89930db61b7436c91330e9e3cdc2da87c5225244d2945cf3d031e057c0a35289852e055c11452879e7e1dec3a98730a50b3cec2ee85d8a5073cec2f185d8a5033cec03e8076a2773cfc89d5131870244c2884cf3b0172025c03b510d849a05448869108a12b26642839094a0bb26641b2850720ba27ec27c527fa0ba266284dcf3d2135441679d9104a21f443c4cc527d9e7601fc1b38076a09b3cfc82650639ea6418a7f2c99906fe3f9293dc2992015451e0678f3b01320d9c0ff91469f1b18543518f8ca4f30ef44e583b6a4ef215c517885ca4eb0a244f4828ca4e73a0c7458466a4e326340d489dd035549be4cc84f7142a13ca936c99909f227ec2795087a10e42a2935cf43016d49a627b8998a4cf13bc4cc526589f22662931c6d1132149863668990a4bf1b3c4c8525d8d9626427a4cf490e51496e345898ca4b30e344ca52579e7e1cc292ac8cb132d494e4698996a4a323344cb524f9e9e25ba926c8c9132d492e4688996a4931f044c952479ea21572922c0fd1311490e7a18604a48320944ca4fff90f23ffa91fcf3f05ad3e967aa8fa4a47b3d042e8523b9e96224a7fccff9132548e63e58992a46f3cf40a3523587162652919c38f132948c61c88994a45f0e544ca522d9e9610aa915c393132948a67a2866aa44f3cec03b522581ee2622911c1011311488607c8988a43f03ec4c4521d81fe262290dcf39006148660e5898ea42f3d1c18552159e8a05da909cf4d099948460e3898ea41f06bc4c6520d83522632905cf4100e148260d2898ca40f06ac4c65205835a2632901cf3d0c9548061218990a3ff09144c851fd848226428fdcf49059947e61238990a3ef0cfc4c951f58d1226328f9c685131947c67a88976a3df0d1c4c951ed867a264a8f5c93b133147a67a9897ca3cf24d44cc51e5927a26628f1c9391331478649b8998a3bf044c4c551dd8222262a8edc4f11331476631b898aa3af3cec2ec51d58c76262a8e9c6311315474631c898aa39f18d44c551699ea6159a7b4c0430b5226327ddcfbb1ed22d2c5a68b4316822c6c4c4812713162cac5988b1f22d246be5828613160d3da67b48b2b235e262458d8b1f22d22c140608b06a39b0ee480383c3077e078c0f389a2a397069c4c651c986360c8479851c79332258c3589122a38b034c0688f30a387263c0c7815f1efd470642a8a4510b546fe4c7815d03a640ea8dec98b0586014408851bb88623cc28dccf530a9e159a8dbc117131546d64c9833d06820bc47178f34a367241452388fea2cf459c5574f699ed22cd282ad0551b7946c682a8dbaa35f3da459b5157a2ae2b6a8a4d14915d546b64c8809d058645528d5c22713c608aa8d4cd97124e36628d3ccbd069e32fa8d2cf430bca211430251a3982e1b7c60c51a199fa20e467f519f90ee262a8cece211e69466e3c4831d10ad4666624916f188d465e6118c25182e306460589fd1805465665e87d7197d464e7aa809b23231b244c8518f9e7e0d8c89d518d897a264c49589969c9b39347258f7ea20344042dc898aa3172444896518987f610248158f9ea2733fbc89c8f36a30f03542ab8292a30b07344c75183928a250c4d25181906a20cc4d2517f931204044dc80fca2fb062414b828ea2f726442fa9018a2f312ec0bf8496a2ef1de48bac5a30f3d45ce33786751e6545c64b885aca2df0ae416089910e42262a8b6c29b051145ae14d82891eeb085c10a8f309edb17d4318506da0da26627b1c035034d3dc61a189929edf19dc33c8f329eef3ce42ce4fb39322197436c86cc9f6b1ff43fc8f329eaf262c7c589cb02353d961e183bf13453dce65e835f197d3d7642c8a4d10a945968b28f5d1ee63d947de8b731eae3ed47d98f771ede3dc47b18b5316822d545828b1b1eda2c145a08ad701b626227b6cadf15e63db45838b051686) (q (ReplayFast.packedGroup 6 0x3c1492553e5921e4f92a14c8fb23cd509e0c982bb20d1509648b87a0a8471e8478b879ea843434c91e53a3811e4e8aa0fcf1524995076290941b89fa13eaa0cc29b03120a2aa0bce6b1e6950564c8896327694ede9db87a6a8270d5479a54118932268a9cfc2b3273d3c167829262a81f359c95d9393281b35e46ae8d62a8171cd492b540981124f7aa03cbc703d22f22a02cc170dd23062a01c50f2041500628a9246a7ff3384856ccf11a0544de4c88fef226e42b29fec5ef23213ef658d8fbca7f702149814faf9ed248828acd1591ed23eba9fccc9f19614fde5e3868d17914fd64c6817b27d9389e9228e2724414fce4ca8085078a41629f8cbc703b62f229f7ccfd07ae33fa9f6c98d1e6a4c0c9f5c03b26c54e569ca8992a7d335446b153e78dda3cda9f2c915122e4f4c4c653e39eaa46429f0cbed17e94f7e0ab8222a7bb142427d53db8242262a9ecc2bb05154eee8b993baa7af22cc9e753d5982e1bb460c50e399fa438c67f53d382ae11a277fd25f1dfe46429e8c91512014f3e39b9256a79b0c7c18c8f30a79708241058f30a79307f40ff8f30a78f0a6c0bd828aa78b31ac1758c6ca7870b8479853c19a3a4bc468f53bf98d61d1463653bd853e0a544d153bb8c9a480a9dcc99320e6105c7fc85b513154e9e36b93a6a76f289c3d253b593221b649b453b38bbe3cca9d8c03b1e694ebe5a18b41025a04c479a53ada4063cca9d4d3a913154eae0f39212a7530aec8ee53a78dba26929d2ccf51a0d4e8e03c9226a7433cec798539f83260a1a9cec05526354e6e8b98900a73335549cbcd651aed4e563ab892524714e4e89a9167209e4a347e690771f754e4614d90daa71f1b6c79b538d857a268a9c5cbf518154e263d08a3d0f454e1e2ef91d6a70b24544c653838db617b492f53818b423dda9bfcf051e02498a9bec90f0e863ba63cf8ee90f4d4dee4cc82010a1a476a9bcc4a122f14dde2f891d6a6eb12c424b5373852a0aac8045371a35a3d84926533fa67e26429b7d2670a5626429b6c0c501923cc29b5c70726aa1c028c6d18d09764922900d20113ca47fa9b4c65d24c54cde1069336a6cf3d5404c91d2a6cb242c48353298a0e4ca29b1c98d241a277c9075361932a0b9c1e0922ea5cf3fbc37392e6a6bf04d409989a29ca344148888f311ca2088a9aec991049a0574890535b830a3cc29acc417017e0fda84fd09f132d4d5e1598292a6ab19c43368f32a6a7168c7bb5351806a439a9a7c8ad132d44161bc80c522094d360a58179246d4d2e4c8824f012a48029a4c9950bbe25648774ef59dea3be48ec509b8cda426a877c9950e8643ba832c9910cba41929a3cf371fde1d3c91c507590c2219483a53459132226c79953438e72495a9a0c7070ce61c0299fc5eb0db64cf683e8a3124bd4cee39b9286a64b226499253398a3a141c8f1533781964be299ac52b0a5e479a999c1dd03c6401a998c8d911b63cda997c5e725094cb64a491e0a65700fc9385121932247e44e79120a17f263c85f9002a65314748f053278ce6244448453258e764a1a8ddc42f2375439e4c482a321cd4c8e4cb896313214c8615782c513454c7e4ca930b2606021482c531d85ba48fa98dc035019205f490d531982a6481298bc701041a4c5638c8990a627266429592672623084c1088f30a61f2664284820523b54c36170923ea617074c0eb9006a613057c91b5307931a12b40ab9305a412279c8e5530383a6075c79a53018112496297fc673122a44b297ec43525f7141c27d52f985660a6c0bd8292a20b026c03e9104a31719cc8c552f7931a0a8c0a591caa5eb26644a3889d23c14bce30391d6a5e310244348994a5df0c8c1928f30a5db26247b4886710c64884975c08913294ba645188a51e654b9e81a86e11fdd4b963c38854a5c7341c684909319e2336c67050ef932a218c877500184ce08827a8c8651ea21c4480052e19312488c4e2921ea5bf02149224fc19ae23f0296ecd4f1ac145866a28d2122c14b6e6808d10a5b3337c67952d799be33ba96accc119a54b4e64e8caea2c732746594fcf9f9e458a968cc1b18594b3e60d8c30a59b455c60352cb97e2301a964cbf118193ede7db8be29eb33d645df52c7974a2efa962cf5917713eae5d28bb89f533d7c7d48c1c9ebf455c7af8c08a2af455c7d58bf2a2af3edc8ab8be4a5873cfc4c987530f961e343984fb79f7e3edc5e74fbf9eb23efc5dd4f799e7638047ec8f789eb33f1c7ac8ba6a58337f46fd8f3900a6406c01852bfa0e6221a95ecf3b018601fc1058076a1433b1476090a0a0ab1c8c2e14fad92e622228adc9730bf545264b985c09f7b3ef4598914922b62d227e3cfbd1f8e3eb45995099a1324152947d099251d44d689a928ea57735ac6be52b99ad235f295bcd6b1af54ad66b48d7aa567352c6ad52b19a963562957cd191f854ab667c8d0ca55733ec68552a999f2342a953ccd919d54a9665c8ccaa54732ec66552a19976333294fd15f194d3e1661b8f84a53b30e47c2529b982a309a94ccc13184d4a5e60a8c28a52b2fac5fe5165a2ca2f6a7d8d16517b13ef67de8fb116193ef65848b209fab37447ea4fbb9b9e3f527e2cdd11ba93f366e78dd4a5274a4c5e14f6ba5262f028b2d29322ca2f127e4cfc917514a4e9498f6b1f9a3f147dd8fbd16e14a4e7e48baca523) (ReplayFast.packedGroup 6 0x26241fd898901924d42acbc0cb2949565640288091e65564e40485f323ad56463079586a8231274a085197984a465c6008c0aab1f218c3fd9493218e3ccaac6c3650a5643b2ac5c28f13a60a1aac4c20d041e479aac3c80710ee4702ac2c9931ee2281c85a558385e60d8c98654918ff65242a02d40527aa3cdaac0c0cf2ae955fe34f9046a14b35b46b7912b214955f64c6829b2419454e8a98854aaf738ac7179224aaf355cc970557783e207cc4d155758132489aab9c0b901763cc2a9ec47b132e3cd4474953caae353546aa556f89763dfaab6c709123247c2ab5cf552ab14bae43192eb2ab555a686388570eee4122ab3d4d32aad559604490f2aac7280c91855618c2e1854799555f932a0b9caab555da3ba27448ef555b90ce218c91855598772281c1db5557932a48bc4e29232aaab265420280892461554e38c9190aaa3015c83c554f90ce215aa96c98f2a9654b2aa6cf552505552e4c9898f009e12ec85a8e3120ad55260458988aa8f216c7cf90f6aa8b1a944a5893eaa871ac44b1893eaa833d041e88f34aa7f053c111553d9e823cdaa9dc75524ad54e625d8992aa6f3e5c43991538f02454aa9ac8a32a5154ce4c79219137a4612a98c14b2a5f0a8c111552d80ae433aa95c14f08c554a63b89342aa4f0d6c4d15525922a2422a91ce291c3e4862a90c86710c64962a8fcf331fe21d54a8ec77124ad546e30c93db24455466725928b2645545e8b79262aa2b048c8fd55138c1e262aa88c89712c224fa9edc60f27b62622a87c74b209954360ac9206aa171c1c385920caa133e2c71c91dcaa0f185c8154e21a9fe388473f8f34aa0b264c8ca8cc2aa071e9c7748f1b1e6d4dde3049376aa03258c8f354ff9316047c04991b6a9fb488471f921ea83315640659418a6eb12649ba54fb86c2032c209943ca9f3107c04e83b2a9ef0ba47fb54f5a396398c90651cf9316473c51591d09ccb088c7328226a9e7048c09289a2a9e33a3479a54ef931a196448891f2a9db1dfc8b054eb813649f283dc9990a0e41ea880c05b2202264aa74ce451c7e0882a73c1872395411e4cc8963208d53961fd84090ed621727e3cfbd1f8e510459554e38c1619c4a70c5b726a553764ca94dd2469537e4ca80892952146ca6eca1124b13ea62869258a2c321ec3078854a55f219c83983e110b93f267a28f36a81f534ca3c9256a35346a4a0753c5a78a2ed44c7898d17424fc47e48bbd17a14e4e8d49392a7834f049575463a8c64f048b04fc1a3523f028aed1a922b9420e9e09082a5234f149484fcfa77e3f3a8ccd3bf233145669e291591f5230c27e5d3bf1f954a7e9df929e9ed74f147b554dba78a3f227acd159278a3d62949d3c525254b369e2915925993d7e9e291591ebd4b168ac93c5258953668ac93c51f5230b27dbd3c522b23eda7dfd3c522b23efa7e3d3c522b23f1a7ded3c522b23ef28abd3c522b2455c60652959f624a5289ad1a9226942668d49098a51f46a49474fb9a3523ee28b3d1a922cd4acea3192b2a563518c9584f89a7823e227e1d3c11a363f0aa6bd4631a8d5356a318d48a9a71d141758994a9a30ad493d54cf8c12204442a54cda39638a490254cb831a064479854c9851e276414854c78332066c79854c5a162308aa61c98d053606248e554c1a43a26dc92254bf8ea64f3aa5ec80110063ccaa5dc98b017e46daa5cd4ab296f3a1479a54b5a42227ac81d5307931a01041519306a96726541b094b1a00e4162a57c037244152b660b8267183152ae1e583d3134552a64ca80890a3648d2a53c9990d6225948f354a5853249d2a51c99507f641629ffc99519ba424c9ff54a183260acc147549f856a02f4146549da2b24f145da8fb6a9370a6c0c48290a9330a8c91054978f025256439885ea9271ddca48c86310ad523e2d8859f1eed5236041824f0455502628d9408a9171a7c3528991041e52261598290a90f469ca42ccb11936327aa41ccc3198a469c64d92d2a90346a46b3940d25764a3c8b39461a09e4a3483b9460a8ff497451a9190a8fb265c492924d0ea651f29fec7190d5e4ff2a3ed47928f73dbc47f54798ed21dbc7995477922a4e6aa3ac6db28e717ac93054718aae448aa37d009224551b606582990aae49d2a35c61325c151a6839887b23d9459625d84c10eea517e4878906a8cf02244c44fb1a78a3ec4a338bb328ca517c8b254679ed64592a32d3f1173d518e6a0934f1a854f165b2815916cd46a68d48996a2b345644c453bfa77e4f144ca53c1a7822622a30cdd71fa9517e7e49292a8bb18242f791d6a8b702f415d93c69e2f168c8bb8f170f4151664c480c7053600d49105457931a00d4250945582ae472aa29c0492172486aa28c1d9289f100420389a2a89b064c0ca8900a633074c98c501188160fda893c98b132217ac89391910b6e4042a25c86707f649da9c8c0bd272151269f993611e69511e4b188a7127d511683988770779510e399874d24ad51065a181271681507ea0f924aa87f014402a898b10f6264aa1ec3fb07ed50ee06680cb10ad50e64c594378c121834799500d9e6642dc32f900ca86b03c40749258a7074e0c4c8543380a650baa18c89d127d50be01a921a9dcb476477291d2a85b264c4cb88a7124a258c3a792531e3a48e2a15d0b9008e486a782c991132e229c4b189250cba)))) (q (q (ReplayFast.packedGroup 6 0x5b966b98d7521ca353496e553d9ada35bc475953c9ee732f465f8f73282547d6ab486b72ac1496e92d8a2723e95b8e382870d13495b867608ebf0c2e54dab6fcf471e6d45feaec917eadbb264415a91ff1cbe4552b6dd18124755b661268228adaf399c23556d5856a4552b69c2510496268ab68cf61202d4236048908cad9f1e1cb5d56cd8eea218c93b56cb8d521aac79956c9997a43d465f56c7931602f44c456c58cbe480ab61c77529215b0648b877512015afe30a8f6ead7b1a7ca2356bb8c1a59b27cac77f1f295ae64cc967723cd5ade28f850723d55ad64c8895d0dba4982b59cc3d2c9630ea949d293176a2ef2b58ccd1199e0da43ff8994aa7b35b4a9e8d6eac9f593cb57c993124a265a9d6d2e927595ab628f894724615aae4c982f1077a3a248124efd8c7a190c79b4ef39de63bf479956a98fae0d544c956a78a3e13448f556a581120a8c11196a393e20882b50c98d1ed20a8c907569f9c3e483a976c7a325da1e9aaa7c3fb2a9d5a764539646a62b45bc149906903ea4c52b4dc3f707fe0fe44d1569990c6219caad8e8524b13f6e4c48f3126da3f6aa19c18b28653de6ab98f78ad2f3d547c3882f083e0ecab4ac6070c163ccab49c1d903aa268ab48cf3521d2021caf2d5d92bb65794935568f920e28cc47f568d8ab2064c149568b9eea57ec91b568981960a6c84bd09705155a1e4b491e8a863258c34f894928615a1614b93c905115a0e39b8fb524ad55fe79f8ec71eea4f2c4cc957f13215a06b26902b10a94d5e0fa9356acff45bc159925eacfb340c68291a119da4b5ab3dc29921fa0a22828c83b20a159e60448222acef0da43fd8994aceb0a640658288ace735cc7dc567181aa509ab37c1df03ce401ab36c80710ee2152b35c51f233159a660b82631831599e4ca922b138e48bab32c519248d598e3c287872081598614489d5051d597e4a39198acbb26642849268a73724449cd529792a2493a94dd29b252e305c60c8c0f180627f4600565babf6141c936565986d20d848e0565790c61fec42f56558f0e24028afc2992567080414951999332478451d91e4a913064ca4454d5997a1fb465f51d19dd63b9c8e8519d93163e4420b8e7f23393f0e7e194d4a5633f0c9584fd19fa246627b5cf6b17a94a4e9498bd6a9ab535495953bfa9aa355a7e5cfcb277e457c65456539f963292b28cfcb19453e2668b8f88ac9f13044c7564d81ae184c4c5564b854e2622867c0d70c22262aa1cd561019a0a2c15d9438a68f4d1c4c953178d4e19cc3839316aa97552c86755cb9d8e572a7f1cec51fc5592676488b3281d591e4cc82032a0159168e48f312376560ab21c5590532032c0c99356ac831fecaa256059d8e5812b1fc0c713113e767ce8996a603265428d9300aaab147caaa55199ca6546298cd319131951d6a3a89909c27043c709810b25c150ce05d9432a93326242d185a529322632a5fc769297d4f5e3b993d6a773104c9dc53378aae4cda9b7c6a513321a9c34c936eac7b1a8c2ef92f2ac7726644a38897126d4cee3fc933aac7326241fd8ff29ef337ec7bc500d9d924032af6c0512bd94dde4049376aa6b203ca9a553d88fa54f2b1bc42f06c60b8489d54b5a96a263ab1ac69d0bb617a48eb53fda7fa2642b19c4b9057a46e2b18c6a10c9e19b490153258ff24c927d3d4d31f4d4b1e94892c6ac5f45bc38c9008ac5b262408f8ff2a5bf4b7c4c455f78d3a57daa3fd47f132158ae3c387851e6558a64b091e4ac4f1d0c487879eac4b252c8f1562392ca478ab10c6a523c1587e91f8f30ac3b26642aa91daac37251c4cc56199a2a3e22b0bd34f114e476ab0ac1912c27015490d561193321e1cb07cf5b23cd583644e894723c9582e3299202ac13155ca389607914e2662b02cec30fe61d54ae5560392d6265ab00c2012bff0a6411355fda01a3cca90ed21d13a64892afdc4332bf310d479852fda5f64bf42198f30a13b42744c555f78bbe564a84ec051213957d620d83f6abe70364913500d9d8a3b0434d900cabe3262c8db89bd21514f069e092b0abdf3da491155ed817605f4a1755eb806a488aaf4d0e5132d579eae495cf13454406880898ea11b262c8db89bf2119579671b8e3b044d45fe4c4808322fd578e44a8925264d420e68194d7a9ae344c841519b90c6466aaf0cbc721a22f22aefcbc703d62f22aeec98b00ae41fa900d2011321576e7218e49044d576671f8e45044d575e38c8700abab41cc8db55d39c1e38349d78988aba31dfc43d8854ab7356fc7cf88632b71573e65e9463197d573665687bd1955572e88b873b24ad572665f8cbd06b2571e8ca8992ab8b32f45078cbeab870d641ae89a2a8c71f5c1ae8992a5b74b6ca3155bf8ffe56faae0cf5d2b7f0d944ca55bd934612d40ec9002ab771e147b755b986ca2652865c777219556de8728d631a9a3542adac057131d49a64cc91db142649a2ab7c98f032655baad9c6170c2a42daad8c98b10f6474aad7c677115623faad6c76d122e241aad5c98d241e26ec90255a993160ad48db4f9d924a3e729c3c183030e3cc2a60d4c113113f8e7f19386ab4f3a2479a55a58446390411455a3932230048d18c0b183d568628d808904593f1e4c48b1b1f8d567e9308a2b24c54e668b394d52731567601d81d70361566e7ad878524ad43a612690e8ab33) (ReplayFast.packedGroup 6 0x60cac1ad55d131558864cc894b2c4160ce48a969d8eea2422c18c997133260c40fa969d132160c64c4848d0532122414496752cc2262cb2695d1132612ec4c757e3a2065f8ac17c99906da5d62bf2cec12fc960b63bf8908b0574d7487558298402591e0fa96471321609e0a79236b04b05648f956d5adaa2642c11c74d281560861bb83fd26b154963b69524b03f0acc4c8581d912a4c9ac0dd4f31ead606610186b1052e0a22c05d80b132d461e15d9186b02f3ee4a3054a183ea5282c0ad3ef1e6a604e67e83d119fd6046487876d1211520e6568993194232c4a4151e9910247a2aa0ccfd19fe4fbcaa090e2b01f1cec3a99256a21f14bc295910e9e2b3c5496a56739ac659cac06cc172f3a3062c05c96b1f3960267a18f36b00f055c8d757e9afd23cdac02c801288d600e3fa875527ad506e291941aafc342e4bf05801829a530abffc8e111ce2692bf2c9972fca3ccabfec15924094b564c98fdf145248e2a4ec2ab051544ee7f0913aadcb265c6ae8d632dc94a369469076a35f147c4a38462a35359bc4cb50c9a19246a2a40d0c929015e56bca91af29394e4e8649392ad635ac496a5159a35e5e548ac52a7ad624a9a842d6b121093d668d78f58a59b46bcbca92cc9ebf46bcbca8f5ea58b46bc96254d9a35e5e54a6c4fb7a35e5e547db4fbfa35e3efa7ded1af1f7942cebca90b2a2af5e548d79156a52b5e5494a4fb1af2a3ec45f58bfea09f43248275077a19241dabfdd6b119a95fe6bca8be8afef5e545f357f5ad62335aaf9c08f00f657cabf9d64f113a243c4848f6f131e12ec4cb94bf13255fc628f850923c15fbe15081d524095fb6453896123ca443c28f8462afd73dbc48457e993261d3c9a38a291fbd5f9e30e861f249142ae85591d8afcb42dc926c65f24995f8e4c9887f0b6e4922932c99909fa148493257e1808a486abefc99924ca27e48ed538f8db24e3abeec14d246d5f6e0ab850908c53a7e2318e9f08cd3a6e4cc84fd24ca3a6c2355461a1924a3ca3057d9914e265abebd0b118015f5628f97c929b95f4e6108bed25955bbebe496eeafa30d94b5c57cf922219cc48057cda00e2652be5c91723955f264a3808913294bd64cc87fb25e95f1e43d877f10b15f1612f89a2af8721bcb7153818b624e02be0cf691eed4b3e96796b2af7f263402097b8af7b229c8e357bb93322524b1057b9931a0534bdbc4ad23955ed60a796f0a4575c243fd922aaf67243c44e8900af63126c4c657af9d1a39b479a57ad8e321a649a057ab883a45a2bd4c45908ba4962bd0d7a52f415e9e7358e67241d5e964cc87fb2c495e8e0ab96f0af4326643fd91e30a3e055c111579f9956571465650c9a192265c6df896d1b8143268648990a32f30448cb5551aaa2264ab37c999114e47aa999d3332cde3d92994c5071332147c9948a5923c55e7613382631e695e6e100965caf3306044c75797829a4c22bcacbdd04062f7aa62c9911806303ca6257939332141c1b691daa4cf26641bb852b2ea72664ba99266af2311ac4f18466af1f43a48d5578d9c5a3cd2bc5c2f31e615d562959754af13155c8f25787aae23592bc2c77b0f023ccabc1c999085a49fe4cc852b24fd5e068039232aef71014bbd535b83164d6abbfd2d32efb4b447e752bd81360d9c95e577b807a0cb2bbcd2d725b55dde8748f35010e08aabbac3bb139e0ef2bb9c2b503120a6c05e855505255dbe0ab976eaee310b428493d2aedf0a8ca465743880a5d0abb6c559273d5dae0a99206aed32d0c5a086470c8a2692baec77f2eb95d9e799959524ad5d9629591acaec7053c9454fc79f8e46be5828b07235e035c4c556e997ee302cb7450898a564222bb0c8632ebf3ed493b575d90f61f32b6ac09d2da95d6eb288cb4aeb3141c216907b13f24992a8ec8052a394e66b0c9398a7a712849e957578ee61de47995755885a154c1bb93dcaea7286c88e57518d421a8c799574f885a5972853c99510c6429aba6c5f510615d2e0c99356ae93155cb3a57478cee480aba2d06b1482492aba1c99505d2537aa73c98d006a539a7e4c3d110823f22ba0cf6900821e92b9fc98902425c2ab9ed6b3183e30bab9dc4ed09ce0a22b9cc3631e615cde7348f34ae6b39548aa5733a86e5742b98c3b314220ed2805c297201544a689487a4ae4f5c9c8f3572fa7fe535ab96c1f529915cae0a684629fa34964721922ead675acc7e84fcfad663f3a7e9d6b31fa54a76b59929c9f0b5acc7c25729a9924024b235727946e47927e4cfc91e695c964c580bd024e46dab91c3632e430bbc91f571f880a2652b8ec8a72e37249448357199cba396c9025717819626228d4cd5d132e4efc6b291a9257635449c98d4d21ca35dab8ac2b3050d4fee917923105c64feab89c4ff0a0a5a4ab88c20105325982b87c505248d5c362aa939eae17262401d92e0ae130da43ff8994ae0f41cca2297032b4d5c168808f7eae070ef471e83b2ae030a5c9ab56ffa0563cf4b22501593321fec80a56fd9316015c9d456fb82ae0a5c9e4808104455be64cc880723cd5bde103837d01324a02b7ad1a119d94f86611919723464f82821c52b20862642b79c98b00ae3d5aa8bc28b212e545ab78c51b04455bbe28f894904455bb648b88b7269e118a9cfd4a113a64e7ab75cbc70d2a2f22b74d0b1183d5b9e431876b10b9)) (q (ReplayFast.packedGroup 6 0x14244c793072dda3dbc79d97990546218cab0986307e20fd41f5885f131657b4afd98832fb611944778e912f4e3da401d93890faa1eb4c5d89970d5e4a1489c8f4530a662e44b68e8130f162ee4c898b383f614ac84052858bd24a12c5cc98b27da3f9cc2f584b931614841d794f32be15e9e4c593632f4e06fc0de8f8b29e611d47f358b590c655847cf55f99f1e4cc2c1ccfab21653a964c689972c9e3a94bcc877530713a964c998a91312265cb278ea5065e0cccafc964f1d4a1e24284898d02ae5bb4b2789971312263415198a913263a940ab98b50a120ccc3c495af24e2218c1f8984b310557e63c4898d02ae14244c782a3316a218cafc837707e60c64c5c934f114e585c98798b2b1730ddc4c6927102ae14244c782a3120e626448b95fb22165334230820700fa441494096f730f2088c11689911eaa262c34c86df12da58bc92f58b7840a62ce1038f30b16b1e244c68035063e472c48b88633096241a752c993315226344c482a3132e593c752877510c6055c284898f097e270425a98ad2bf262d4209898d0eea60e44c781570cf2148450998b31e76031485b969b120e245cbf758b586ee62cc103807d220a5d4c11196bd132162ce28495fb31326194453930f1e6157e63ba85092b5e215c93b964d287256cc4c58f3f31325bdcafc58b19c763924aac4ea5931a2624c548993131e2704c5684b51d520a8c4cb964f0eea218c93895af307219e40ab8509315e620c9a788a7216e56ccbed8f3b10ae3a941bb83f530ca3cc41029855269a40744c88f61038614844b693fd131653ccb7958838cf21dd44839899122e138cafd94cd240a620c79d8f872d063dbac57d07307d62172c56d31b2bda262c3ba971190c649dac54d8a913122634b88817b131d5c46b8898072d9a262ac55cf6900821e7ac54c98d13120a8c2ab877510c649dca1d898b21b6263ac41c46308c21364c4158a78d3a5172a68c0bd29a155de67e8cff302a0f541e69576b14b0d2c90b58218eda6082c51c9f123f962864c881f702be46b2c4fd8591add48a632e88db0cae1b649144ea39d464852c4ed0b317ed58ee4cc88a7236619e4b1d92710ee64122b76d1b32dda240ac4dc7d528496266a2f8907312f245c231589583ea4a22c49d0b3259562461b0988fa00e44927e4ccfd19fe4fbc7e457bdaf7a2662b58d1b120ed5ca64c6817b052e593c2ab89d91332229c4b1972928e206f435986b502ae481448b9757120d5dfebbf96b0b11b32846584e938a3e252c11484611d265b4a7e4c8451f91622e66197fb19c1520ea4197fab11341c449f546fa992080ca37588793260bc41a59024b10b60347a39404afa72fdcbe958839cd661e2c39d5711b5a61cabe9cc012b46302cbe958819ac661fe6708d5130fb33c48415125877a0ee41789124b0f730bcb595879877a5c0ca78587785e60ecac3ac09d2db961ce6b298719aee459ca30586fa03e262ab35c2292cd64482c36c9992d964052c35c09d237942069a788a7210161a628b89a2b0cf07d4288825125116196179923ea4e32254a2f5851abf64f72a5dc917120d4e4e2848157095a57ec2315397a56a55c49cb9392b07323fc48190e1112a613648b97daa30f0a5c1009186b0b311ec23e8f34b0432254492945eacc32664afd965c9f2b55847ca58319312121c23f848b091a12244cb98312cc2263c25c84bb132660844cb898f0976264c431877f2cc212e425998311312121c23f848b0912593cc2e9859303a56ccc26984706ee41cc43d898b017e60e4158812329763d5c04c80512a5641b479883af247d60864c6985b10c61dfcb2797db112a1d0c48798110cee5584c23885720e621ec1bb898b30424d64af6879f07f20ffc7b4985124e226440de81bf309d618e307887b308d3d3e38187092a1626947a79692b0c3197cb055851931a5f6c93892f730a25a4c7f0852120d9617e04995f0ad2b5a5479985b71eed614644a9850b0bb229cc2c585b915252fac2cc6732a494cbe303932eb0af0ac47c5585584225e5ac29c9970cba23ac92a513ba2763cc2b5ec94b2d794b0601b92c0b0a3251caa1584f813a5572c26c8f9309756cc42b584990e61dfc42e552b8a1254aac23c8630eea217ac22c95712a62692c21c5f12c7961068d38c9ab07f0ffc923583da5a65ac2c1dc7372a75574606580bd2c9a57444c5583986ee105c74d969aafdb20fc92751f18e2247c2c03c2012ce95fce34d869d1e655986c1882012cc212344c4848930620a64b88828913165934ae889930976263ac1bc7411175598624689892e9260c64cb848708fe26644539831131a60cc1018989306226344cb8999114e5984b1082a3238e2644243847f091a593c35c86b7306e26644cb98312cc21adc35c88a7238e2644b108989131a0a8c243847f091a5d5cbf99791300e055cbb791e5299a4814bf6852f1cd63cd47408e8d3072183cb2b887b132612ec4c758399316105c04e83b4b06f218cb15927710ba215c4c590730c2e1be4ab08909306e2664243847f02ae5fb2c1bc09d121e5e44c0381572ede4794a6692050a5e39acb418f351f0e3a341da5833b0662662b30c98d090e11fcb308203306e07d44c85661931a262414d848d091245b4b3080cb2d9a262ac1bc99912c6601c8f15833b00e4782c18c9973062266445386732c9e) (q (ReplayFast.packedGroup 6 0x229c4cc8895115222ac9a7980730d22624752898d2c9e1a64c7f98d731e6262c05f841b30863f8c7b790b70536240c79c89171d363fa40bc814d240a3a7c0de98d2a5070a8cbed81570a12245cc6e8f3b0d5e17cc9418223040a4f34c568f311fd26192c6ecf6f2eae240a74dc98b08363a6cc6e58ff932e600c45389990aae61a27f1cebf1fc5610ec3487791fc65d5ac26c65f2aa53aa6103807d044563065a18b4131824ebac01d64f1d4a265cc03980323663aa44c6898f1e76264cc34984d13113f8e7f198431eaa17cc4c598ff1321600e4cc98033152446ac26c9c12c9e1dd4c6a984cb1ff106cc5e4ea98cee19e4c7757ffaffe35baaa9c9910bea554ab94c50923b562a635c8f6f236548fe176923eab133f9c7c5570182f65c027e7c17d02f23cc2a6cd4d91f9d5816b028f6eb1fb021c935589fb13e35b2a38c77f11fd5ace34c8700a3f3455471d91f8add3307c96758c3b1865ba28acd1592d65601e4cb8ea5131a263c0bd89890536601c159947105660a6c0bd9337272263f480454719332258445394712d9a3a444c59589203d601e4c68989131e265cb278991300e62a4b948ea8b153601cc548988b1fb262cb2698fab00f265c752899112d626344c4829b131e05ec9c8898b0bea601cc7e855701965534b1782032322197cc7f898b132e22a4a1b58ff8eea60eca1c58fd90c61dd493b58079d4a26344c4898f2722262c0bd98fb0aae601ac7dc86310ee216ac7cc7a5148e1e72c7bc5092bf6476aa38d6892992080ca38572d852e5cb29cac87327295f8e4c987572fc563d62839268b1e721dcc2358f18a0e3f64b0b53df8a124f7ac77d75730763ccac76d5fb2fb563ae85992c8b1d3218c3ba885cb1cf21dca1b885aa2bb459c8ae50ada15a3e22c72d73f200d481e90289b7240d4f169e297f6aff73314bfd5863921e19dc33c975730c5638e4cc8f5b2c4141de4c6829b03065efac61d8c3183d46c63ba889d28bd3d8e5a18b411ec64eba8aed09922ba413c8d88fc520ee3f52c70c40b1345637e23589df08c9636e4c5809d309e4404c6d58dd931602fc25f84b5138253cc83f58db93260ecc7108f871e8a3fbc7ef58d78956140cc6b58d985760a4ac6bc3ff0552491ac6ac4352bf64f3498d579782f25e5ac69d4f31f15634633b8f6f2eae4f3ac67d0b72365633699f93b51e6d632e2ab91e112962662c64ca2b1f65631e4b6896313320ddcba958c59e8a3dca756cead1315630e8d18c02a5a34b447e7557580fe55d28a0cd6d1ade424423e847b228163067a38efc9f5b3eb495f58bfaaba262ac27d84f13153c564cb874f1e2a494ac2ac17930a962f616191dcb0a7266410685572ea5557604e82c32ab944e623d846ab0e33594a4092bb1aa235348729870a50b4efc6b258bba74e21c489958799f0e61e2bc9d5fb2f254b46c4992d0b0c31a6cc3057a788ce286c23058839aca3e24ab8561f9f0e5cc2c1ccba1131a263c5da93f1307154164c6829b2f6d45b687e916cab8b5fecae29504aa9b032c8b64e939962591a728d7d32162307a932d69326c5606ec0d898ab0c7445c483586990c61dd442b566b90f650dcb2b583399fa33fc1e683d513455ede4c680412f6d5e6ebcd8998a61f0d847b283bc9e2b3c7478a51fd8076483ac26d45f309a241ac0fcc331fa54cae4c6957726566052ad3ce312b4d58ee5e897f6acbf266444e965ea07f140427d508b8a1a422ac53c5df314d3a964c6964f132e26241518ea51332229c81f963b238e58844c8815730b646ccad697990cf23dbc4c79205239641240de81b9037e4cd4bf8981f13e208848fe954901be039c7aa92f31ead607e8d691550446262c7aa954925e5591e66197faac772624b1d80cb132e3a944cc88a7131a0a8cb23898f02f6565cc0f8290ac773a94c548988b0970104abe503f932e3a944cc88a7207e471c4c889891326263c4e0984b220a104cb27963b260e12fc25a898d02ae46cc33c86772f3258841518775120e245c987959d22164814bf781bd037260cc19793cd07da07dcbba976f2cd65ebc981825130d160ce4cc9621238e26444c989c11ed260cc43189930826055c15183f107de618c9325833837206f44318413097e618c01a89930826055c4c889990546478499a98332fe2499423083e306ea491c8888e512ede59ac74990eb01ce5ebcaa6586988c20f24c34554d86a248b2c31c20320925dbcb41873726063e1c3d296a92049499699a97f12d5643a479a80830441612eb6696c313165934756c2c31f354c3e4c682a302ae472a754c999114e46ccb2397992cea45b4748d64d2d85607eb94981e9ec73d1477e56ed9332258c8209122a07f262475298a90196265c4cc88a72c8e2634151964f23665e641488775207e245c0ab9205037a263ac54c9971332229c4c682a32c9e5b34b6187751316593447f96472f32407c4c74ea59d4a26344cb89893152593c3b695af30b660840ab85092dda3dbc4c782a31e763d8c9a788a72fb63a44c5a837731663aa4987906d09563ab44c886af30964994ab0986307ca0fa41f9898b29e657c4aa694c0b097616c79d98b506ee1db4431956130c6217c4c59073017e57b4c25961e9ec726343b696ed2f326264ad68f632bf53aa6c548ea5132e616cb27876d2b5e62d429f8ea906ee2624c10898d02ae) (ReplayFast.packedGroup 6 0x477acd8c34b3361641e3fd9906b37b421495459bb92ce47a2cdcc15d1e6966debe1954ab36b43a41ab96d2aa4f50cc798514f982e30648a7980d04be0d5ca9359b3858a65c29c6c2ab2719467e02b919eb3630bc48f759af8586470acd6c78910c62172cd5d8b72e515d167b09744b353197cb1859a79316015c1619763306a025c8e459a593321a9480a4f278a5a5eaacced99d1e4e66044c459a393321a944a59954abcb43a4af28f349e4f3c9c4cc99a30ff65b32cd1d99d2c862622bb1c1f72ec5668679891112ec5667e4cc88a7238d667679389991322265c45391c6a7c745bc9f1562393321ac4b11599b8326156424b599983c23cd2b12c9990d4a58928bac77722e95836b068998b32f399c1105995b30e0882cc9c0f11cc95a2e0a4815b2d15664672991c8abef1854afb598f90ee183c8e057c3832e5f0acc6ce611cd654cacc5cf611efd66268b793b4b30f09941308f34b30b5194b1d58579316015ca31835930ad660e30b86152ac23ed4b159256b303262c02b82c332c94afe0f094b4a0ab415495f597f831e125acbed25d24c228e44c8597b840e4a02cbcc08324454d1630b861526893c9e2aa8f27085a5e6a73dce7b1d063dc2cbbc0551efd579604195e4abc71dfcaf159758a4e268acb9c1fb0a564072afcc8d511ae57e2cb8c5272f55474e880805723a565be73d8e8321ed65ae25291789edb1c647b64f279e4e65ac4c5596d9fe254eaac4c98b22865622cb5c98932c3155405e9960a11b262c08f908cb2d339ec74191f6b2cb262c20f984e9e4f3c9ccb25967809e0d34ac259658c1e1fecc344f279e4e2622be1c18f1e613c9e1bb97551322218c18e85530ff6534c48a87750196104c1fb83290f4e3c9c4cb596388260fda793c775122a19cc453954312122504793892332c619cc358860f0e32611cbe18f92b2c7262ccb0c1930576457acafc1dd03c63cd2caece8721d14ee63ea93b8b2b71db4bf5c90f112a5faacacc60f2f8d655e45794beb2ab478c52c91e0b2a7307c7e959518dd25b7cbce58cf9ede633a835d253146241aac26c99112d6613274fd6511d3d653e12d9214b29b1b7c99e594b8dfe23faca4c7f90ffa3dbc8705947ab4a3cd2ca2c6df1eaa4cf699e8990b233264c3b589910d326462ca1d3c92d1959be4cc86b112c659baca0c40f2d2564fe7048e071c164fb2752ccc72fe960c6c188ea4b27b536496691a32ef964ee0e995aab2731d0cbed592d931a0a5cc96584bb0962632c9bc5550ff62662c9ac7430f3d64ce76c879eb2630c64c32592f932632ac8ca983cb25b055c902537f9ee63d0cb64541f931a12840ab94c2ac13258cb0451a7932632b48d38e92a8ab0a8ca2a524ba496507c9bf8f36ad0b263414d818928ae5a127ead3c92cf55016a028f41301960fe28b983ea09f413c7ea592b8eea240ac94c60f31e5649e04990a8b24b3dd4c6c59239fe2550ac90c32307e63dd4b46591f87f240429f5c98d302a55dc9f55915931a64549a6591da6324fb2c8dc0352af9646643d8719267e4d1a857c60f215d4d1e4c98fef268e16d47fc59179a063e22c8ac14b03724812c89c20131b302f4c6c591186ca4deab96c2b32e5957d605f95f4ad130624b44590faca632d2c62d8c52d9144261099108b21b0aa4b874f239e46474ac85d8ab23956426516907ca68b4d14a948f32b20f251c7f15055a0aa222ac82c50d06ca414ac81d0f50f3964067ba829b0525610e4c580b9308562a634c938f0d853eb67d685ae9f77251caa14fcd9f9a3eeac56cc9f2b47568cc3d4efd96863bf45a058d9853605ecc6c58d39f7a3eaa74fccb51fd3331cbfc4e9b8a1a0224113535f96864d7c5a05883b10635da8c3c17b230d3f2e64d8fcaa2775bdc89d4fe3912e550ac21c099215139465f68bf525923942c01ccf71a0d4a9e20b809d2be147168e291bc9f97458cb2397fb232a32b496954d997da3d7cbbe97d729b15f1660b8c19229e5f129fdc995080a4feab45ce051c025a2ab7dce031bf65bea7bcce011c063de2b41c7711d925a0aacdcec31d8e566aba4c2012e914a7694e8fca9f0b3e147e5529fa53a4a7a7e2cf85253d413e8278fc49f9b413c7e657f5afea4a9ac77d7f519cd5fe6bfa8ce49ed73dacbfc5293a5265fe27e9cc351fa55fde5e997f6b00f265c4b6852f132159ae3b5966aae0f21dcb835793af26266278acf151325596eb2d8998aaff3b0cabf508ba1162662c2ec92530b9603e44c980eaecb5d944c857efafde2632bb9c20d2ee55d66bac8998a11342244cc575583f65d52ae5cec32b9559267639648a81f3b1c764940eac8707d4b2158a78ffa629ac2ac43530a9635e29f98d6b0c3226cc3052c181764b02ba2d745132d5bde05c96f6ae470b64b9154e38ede538aa8cce552a314f5e40093d6a1371ab444d865f21353e8e8808fa2afa744044c385bab187630cbe957af9c925eba779cee11de53a96752964f132e601cc779802b1ff00ec09081d70096482a937c47508ee3f9ac77c7752b66185c30a95af31dd5f2e01a817d2f95600ec018ea50eda4a0e4319494b0af262ca7998571345600e4cb9803114e26649a79869250614240fd852b24dd4a0e4c9898f1382265cc0188a71332225445488ab269e601cc3489891d4a2634b278991250626444c9898f096a12fc4e089973006))))) (q (q (q (ReplayFast.packedGroup 6 0x599eb3b87fb2ccd442603f9108b4b354044c8512fa69e44bad2bc99906ee614ad2ac991274e1a6499e53d18ce64f4288cc98b013a4462d29c92534a31dfcb475a4f8a3e14348f5510d83ea0a5c88650f7932641cc87b89c1204969360fa818d029e4c22d25d073082e2162b3cc2990a1a0804b3c5a49840214347325a478e7254eaa2ec6b528b969167c38757076d690e4cc869f12c63fd28dbc98b024a10448db5a4182be47e27e0d2dd1f81630ec61987ab47f120c90d5a3daf0a4582d1dc15d230a39a48905a398802268ad1bc65f2a3d68d64c8809d240168cecb48f34b4633f9cd155a2f9c4e401ad16c7fb132a0b9ccd35a2b931655cc79880511ead433671890ccb453263c79a93031cbe54cab69c3512da551161e082f12889689e1519678b44b185c30a9286b44753b433b867920554a1e7f88f3320564a1ad10c98903a64c0c7f39a1f810a5302a8fc8072a3d4fee98593faaa4f4724a9359f382fe67caa18d02b28616876250972ab24f262c08f9926b437637c25084631cce401ad0cc07f1e613de604c8f78aaeb55ccaf695751e61685e81591c0b42b21b442c55119292201ca885a138e363ffad08c98f02fe12ec96751ad9316264404e82c3235a38828aec15721fd5b966ae8d531ac65b946bc915cb41f1dacb2b59af931e12ec02b99aea9f314aca7c5a0d941247dad05c74320df243c8375401880e5002813d0271f07295c4805801931a1284c004f1d9e263c7492859abb3561f847c14e439c8638dc1dc575fac565d7a86cc29b21b16826798901b340f532cb095a058eea21644c480852ab5558e4ca956324654f865fa94c518224f82d01ce0d1c0e024c80383b8b40338dc71e9232b3ff264c439877f0eae4922cfece491c8248cacfdcf33286e4d4acfcc19302f651dc4c659f7878a024c08f926ab3eb26342508157260605fc90359f389424c62cf8c55523c542ce48b89152409440e8819694b32b1444cca58c39f8e4a445de963b17ee455cc6190b2b3df35dca30d16728c167b64cc87fb23c167ae1fd95f4b3d3244448053b38ca64ecacf3d1053341617e4c5811f30bd5ffebff8d6cb17b262c04b98bca40f481c4c659e580fa54bacf1c2e7260567864c58b2d28824b12cd0d1bb3341677e37192e6b25f326cc975349932a1ff49a459dd86b6484a9a1c753268566de4cc902b23c1667ebd6817b131966660409226a80f2f1c5e4898f280e6662cedc23704664772c07cf550c5647728d6c99102ba46b2a80c9990d625402c2bce5b1cc654cace4c6b123cd5e36b84836124ed3c5e78b8f36a9eb4d8ca7a978caa572664403911aa27726644b096f8b34f59dc1e09556a68b401caab5965a2e62422cd6c1ff29494c4e10194a4b3870ee48399248a8ab51544c65457931a0a8ca2b52cf83ae013c85f576b931a401c985976aa80312aca0057d78a8e15444d1515986da5ae27afc76d122e1284b8e537b933215549bd549f853207d4a4f4e519f3e21743bd9560a1673f1c9488bbd2c763eac8598e5117da3d7c8ac97d7259d675eb3498c0b33b6674ceb934f085a6692cebd99d132e675cce18311063a26243c48863262649dc42b99ad219e659439b93b70f66262c02b9073097657740c993a9023e04248a1958928264d12cebc9990ff6668a9a2c2f123ed4c4ece1831b06421ffc3fd931333861ff43fc9355333a262438399652d6665844c553139322155498959658c1e6594307898b00ae433cab093a91e7a4d12cb2c41f131566ae9d387e31f05466e30796b2b33b670c18e8789333a52444cc842d33860c6c190831d0f126674a48899923361ffc24999aab33b670c18e83210c1e262c4c48057333a4d3c4cb996533862624307898b06425bdc87d59659332471c3fd8991335a0b0c839996523756676ce1831d0c1e262c02b89890c2e1854867831110c60c6c1908789333a12ecceb87fb335a41cc4cb8ff1334e26443589907238e5fc4c5b913b0aaa3cf40a7952b2ac21cdc232849d250e495c9db99c91f0e47dcc2b82c732e13a0674091f6a68b02648e459d7b3860c74307898b00ae262430b90cf0622218c18d83210f12667425d8999316e675ccd69073132e1424b2e913b0906152429e8f3d029e54acab093450e6e11b486e980f1f0e4edc750985723ed659604d9834b3af3ed479e913ab3872624ce199d713160aec02b9964b387670c4cc89910d62675c4c599db0576015cccf87fb09765244a49841f0ed647b44cb90471e762624c1a809305e666dacedd0cf33ae262c02b8ead33b567464cc894733a1676e30b8615338626643fd89910d62411c4cb59d9a0924cd2cebd99f338626643fd860f30d167563b59282b3a72cac962599f9312670c4cb999f2c862642c1fc49d0a860a94c1f552f82ae54babe2d7c506a2453ace8d2e923c139f64c58f8b1cfa3f9aa09c35f2825673e43190cb24ed67360a78f30b387670c4c4555188de11d4a7956d7adae118ace1d9c332c2262a73ece7d2aa1672e7f896c4b393114475090dcb38f197c4cb58a98caa62a2ce2c15504c60882ce1c555085a670cbcd87fb2d99670e1bb82010aa60a64216819301965a349ba82ab057a104ca0e969ab383106429491b8a16b42d473ece7d23d9662e8b7998aa003020c80052bf82ba4afab59c7192d6566fe30797acb2630dd4c9851df8126) (ReplayFast.packedGroup 6 0x498420f82f11df60d247f7831b2792592a80cc2bb00ae3c244c4901913121d5c05e82bb00ae2584403998b20064144a4d87d313123fbc34690611e0e44540449a7aa0c326944729060a9372634a4d9391040654aab25c2912936592c78152e584060a64a684f099ec255ba80cc991017a258414c901f0406498c80c85ed25cd41463e9899110e617b48288f0933be3c1c930911504060a6ca6850518bda41444184ee1900e21ccd6e8ee125c96b5645392e5124a6b52a4cdadd10e6201c492949913124a0ca4f96cea933229c9729ad59dc246cab67dadd2d9e262aba4c36128796b76941880710e66b74ba487811d863b0442f94371dc226244c58925114e1564a92898d28b6263aba4c781114e249442f8ee111fd6b763c0875710e66b744c792830ab226240658961100e064c98988a72e92479ad6ed71d114e24943c788ff1dba1f32a4bc4eb23cd4a0e3c0861725062654b7083610f02201c30b949713124a0c33c9add131626540449ad510ce5b84a5180892dc23b0c75f8ec1017e5264b4a898f05766b6ad6ecec31d7e3b04a719695131a3da47af9209131d6b6e20b9ad9874e60d2b77c08904465bbc28691e4b5af080c3529ac2b5ab1e0430b9101100e525c3ab88731eee1e4449287ccb5a719c49a95ad19fe21dfc86a58fd812a63f2a68d64d0dfa0a42a4fd49f13da5342d67c999113a44f2d66c98d2f324d8c985898eb59724944c95ac981be038c92c5ac7933210b42aa979aa13f601c821909ea3e726349aa91f2a5670a5c9595939a9a664e2cf5c36d33d56b167428e8d08c16a56bba83bb13223d5438c902ca0c724a48315ac190f6683ad0fc9891fce687c79a50639106418aa14c52b266a5e0e8158998aa731d4ca9c5ab9932a19cc4c69ab904066b0c34c86a52f062642d5cc99535720d941b49429133223ec1b383630ce626344c79799358200d48dd8f312a325f74d4a8996b5870a8ca045ac18ce62634bcc84a128a96ae6339898f131a5e642509ab7132a6ae480388fb11e223f433c8677357e5124aab886729a662aca2a59758a4265d2d5fc51f0a0e66dad5ec52b22496aeec2f8f34b57319cc4c78e071c1667d2d5bc98d02a6074c9035621933252f4b10511b933240f488d4efd8bb6179c8eb548d83ea0a64a4657cd9c1a381cb3b87fb2f9a5562b94d72913313bde77d8ef724b93b3e7688ecf28823bf44c553d5a1624f544c85ab58a1208049445a979d923b1cb4194bf339e3e1cd4b8992b18715548764f6b9ed62f1c94994db17422e7c4f78bc89f4326247b48fa0ad3f5a7c4c659438196650acdcd9b9131d67ee86599fab2430c94c9051039ede440a9ddcec52775681e6ff9a06b3973b04ce559a78ff6669a7dbcfb7318563dec7b8998b2db3b1ccb64fbb8ff63eeac79c7f131e55f8e75f97e2b4cf699c4ca59df9e5e677a833d067132d4b3e967898ea68722649a15a479132691acd8d9b113254afe95f898eb3ab1fc4cea5973b2e62662b45cdfd2d153db67b6898ab2d70c44cb55967b2ce264ac86c407321960ee3f9983ab56726648f58a5323c16ac649e8998a2130dcc88459f7810a67da987c37d042e030c9d1540185525002a2ec81128b967cecf9898cb2132644c849262b01f45bcc07576388625d8a9cec31f273965463769950b2af2004cab5433864250cab41cec32d05566e407959ab1c363849875629ac522662d4fce0b1c0e501a9c2ce111c1a501a933c1f507e2499c4cb81f5131e0fc41f98789114e4e14d4f8789132e0fc41f99ab0a70b5c54a26817b27096ac645393d1131a5c044c75aaf90fa248c8315365923e4d92d56d34f0406147c26b99b6b0d761ac4c55aab922e4c62d54c86f205666dc42f9aa790c2460ad52d303240d6a8e4929810b53f0c94191898f353e3804cd05aa18a3e2524be49530b2b72494cad59d9a0566762d4fd2ef220a2622d4ec52d0a4a5a4a72bd0072ee9533623494cd240962268c198889c3b256c7fe958d2c82265281ac993206a435c7fc4e799cf2387472b52838fe24a0a712d1ef1c4a47b2d4dc99912c64532d4cc89d2f756a5ea7c898aa60b4c144c65a83b5062652b9ace592e693e261709300b39367244cc567dacfa3e22af2d5e513296a56c5b911134b16a4e7eb90249dcb3b9479b5737a30a388cb9b5025932640944e091eeb2ab65544cc55e58a1a07ec4ca808924b248c47328e852bc9457628d82e122b96a46a6998deb02f35cc6d59816ad131564b445a8f8aaa4de62169378accb128cb325a8d8d2a4452d45c24d03a64852d44c1570a365a8cbd15a8782fe2632a0bc6a5129247aaa66d4cd282d6a164ca82e926016a0e16e9258b503013c8014f13931e0aec8a854f188ae054c22a95571fa253c2788cf111e261e8ad3fc98b0836015ca845a7d9ed247cad3dc1a3033e488296fc11f25bd69e64ca83fb00fe49629ddc65b27755a7e9818f352d3e400aca1c29932855f8e4c989252fc569de1708464b2531fc4c9459b9a17e461402799b8b4eb4ccc85f5a73914e694a711d1851c463dfad38c60f34df21ec7ae5a6d924a56cca385209931a0a8c0ab945513ce48227c1cf83120569aecc59a6993ce4842d33c08734cb0f149185a639ec23dfad30c07f2b01697e83984132381697644e97ceab4f3f44ad3922ea94f2664403962314aa529ad2dc94733d9)) (q (ReplayFast.packedGroup 6 0x26349e897ad131e12ec4c8928b08b6125ad98db312a92037c0428e1d029a5f74d9a8f6113225eb44b1945d30024d8cb5b989928fa39744c7964f27da06dccd382f134be47b2d98c9890186031cb9489950196560c7988f3d04de09f43ba8997114e6cbc35290cf36623fdc07192f12a9e431c408902b1ede625cc129797131d625e4c897ad12c62634c0096b7029a5eccc4b8f829fef3cf435288a7132a49647fb8507357e59bc4c89825029a6b7a70ec6a5355e229c3ba898d0ce64f4448a8f512f5a4d0448489910e2a247c73098251c3a6aa2d9ad797131d6aa6d5489a4b66721bc8c158258cf2263448a870735be168cc125b31932a59dc508954f265248d2d97dac301122634bda964527a16cb699999b89cc3141c1b28e60b657127c25d84969cc314ac27d4e6b9cd63984d735a81931e075cd405323af2e4c8ac98c2e132616ca64ca836126c16c9e7f89498a0731dac81c5b2583a64d8ab90c2db2e416c8e4cc88a72c515ca6b948988b6435694a665b1f85e643dad8ec0892f6a5912d8dc7151f255ca6142827d01965ca2d38c77f34e15ca686796c330d21ffcb945b198f0e3ddad8bd987362e661c12d9a1ab62f686c12e8f34b62b593c4929584b627141cc2c91392066054c79a513985ce44e2d88c995361f141ca245a65932a0214d325b0d9e6a4c0c01d957ca41b2654283936127e664729d8c98d0546442c9d8957caf671dd4bd953fba7f64832d85c65923e56c2614f8292aecb26440af9764b60f265428f82e929b96c1689d8996b6070f9c4339276b3df4adccf75b01a86e432c42c5665880e5992d7fce0f343d6bf605f90cf10a96bee0a78e05316e1424ad25743ae862652d7cc98d2e821e9c48b9304b0cb57ec7988fe105be6192d7bc1590c9e5edad7acfb531695eee4cc88972f756bce28f851b0a1226543fd9954b3830adc25b99c0aa5b54b44c95af1915260ead77c77535c96bb62f6883710616bae07780e729b95fa64c9933f276a44dcbf459199322646438c93b4b5d3031c01b9a06b5cf263c8c289c120756b963398f82b5c36b8c8b99ae10f0e3e0ad71c8a90f0a241ad70d173216e2412d6fcf391e62263c0c69308b5b7262c2fa88770e32183c8ec5809a7ee6024a03546d840251b2aebc6b12bad5a567ba84faacab203c408902b22e65952781c54d32e169ee4039498b0db1e143c3986c9e0f3d9c339898f05660a42835d06b132d49be93794f2a48f0a7c9235ab3913a6aca7d2c98d02f6612a8e7d1cf1f4941864ca83fb2965526e439964b8fe263a2828c2152fb93bee9c18feeafe35b544c757819cca5e02ad4c08934914b961b291e0af0b26647ba907ab5672524d59500587f6687ab11c51f0a0e588ab6ad6d5132d613e7ad8998aa33012c7ab57fd864a57b27ffcf612e8d46e621191b8b43712cc25c89a2adab183cb6a8555219e06244c582bb256545e68e49178a4071f547fc5a2fb45e48c2c90c2bb06ca155420b992128795e7679891bb2fb95b56b6a89990dfa433c37b860f0c2a185c4c58ff113120a6cc6c979d09421bf430a89990c2e3fc4307898b2daa2624c6c90cf0dee1bfccd292030c2a266430b8ff11292690c0fa8990a40760a44c4829b13162654b9f82bb13320624b84902b1e7a480c4b181f51321480e8f596b7345a480c32f8991257a58e4170842f34355e76b80982913221fec81589630cbe2654d27926302ae5cfc0448221345a5e7280bc1d302a606c2d0dda1b2aad58e64c59a2b1e6258e47f350ff85c243fa901c9952406405c0ac86bf2632539c9fa9263279667dc805c2e133f95b5625085590dfa18544cc86171fe22624307898b04fe09e42a7854504e2433c37f81892daa402c30a89990c2e3fc4cd289951312183c4c590cf1ffe3d5c08f81252ffa4c0cb49930b2a320da4287955eaa3326544cc8ff132aa411cbdd91e70a3e2644a8c94eb05ce557c23a836308d63cc424795ecaffb18544cc86171fe266944ca8fff1ec2262430797fd2a0e558482389913302613c4c99073200a6894bc2875325ca3942805d00b35862622805c9950ff6471c4c8809d3302264c0c4900b03ea12840ab8999052e5b9c83991dd2b52263c0db89971fe2668cbf8952f01ce06c2b6ac98913323fc44c5854f0a8a5b54c9b89952e7e6b0c4ca89992056062477d898b03a65ff432f8991224254cc04e825504ae12cc8284efba00e26648158f3d131626541b49a6113323becd1695571fce592a828d1b713455b564cc8ff1208e5b548f3564b85c268aa77dc51f2d6e690cb6ad8072da94b963c592389fff3d8430a89990c2e3fc44c4860f1316433c02881b72ffa541cab0904723ce3cfc4c89519203353ac79857fda406405cbfe518d8a3e13548f54ed786ee5ae276dc863326954debcc964f259d58e64c7817d058601448df5717ae2e58e2b5dc59f0b663dda9e7d99d32d62632a3cd479279d3b864539283924a23fa8aac99506c2699ac51d8a322a95b3e7618ebf28f7229c492947aa92f080ca4b549992c258a451b91e6b5ab0a649e48290b5bb2494403887335ba6b54a4c96cf2506262405e87810eae258479c8ebf1d823b84b5d953710ba3b6c76b886710ca218443187cd249226543eb878f231a064c4c7518d931e0aec8c680571eae3c2480c8fff22863f9c9728efb017a107cc074efb9062) (q (ReplayFast.packedGroup 6 0x6cee02b841b30696ce62278457240d6cde08f809302396aa6c269594b5bf38447059345132960965de963ab12f3ed4b734ff7887a35b272ec9951eca555ac3ad875132162669a788a72f355a7e9339358b2471c6c9d3522780fe489ad99c949132e225cd665a939326383c7089a92a4971ffc1bb9276ad5f0bc4b5759b38a9666caab2d5492ac960b6492982ca4ab080c358828ea15f1dac85754f5a43e53f4a7a5251932e494452b9254a7fb5a4c0e857ad981e308a749c993195646547495b35864e326a724ce3b1c920ee2beac9472fa94a2e20783bf2ee96cc638987009fdb0c747f65809add6602272bc3611cad66c620999b0b527104cd4954b182b640ea8e1c6b123d54d4e04a97ccae334334ac256b38eea41d442c5801924a1dfc4834e1d8eea49c282fc91120bd5fae3ba97ea9e0710744d1569d921e5a72c88d91113316c6e3819b1aa63b0bcc98e5acdb00e14ac8f55a9582ba074cd734e7793261db49a34f09a1aa4a1a901c5b524055266a4c8998ab6b56d47845adb931617d438c9ada9dcb3b9c91c5adbb5b621dc77c8ee49dff264438c85f51dfd4d360af934ca47f0b6491f5323922e24448854e758a3e56927f6c78924e1388eb278e22ab0714a425f9168b65f3dbcd2c536f9ede582a881cf6135cd507e72f9ae6a277266435b913aa397266435c952a9c2b4404b278f7ea81323fcb278f7eae5321645288856ac171dd44878f82b0c319dcc3051e992ce1c7449191e8b4c7698cb055ab3b5662662b2ec9972cba030c4c4565dacba1becb94828104de502421695fb1c2a6bbc3ba898d1f06245c0ab91caa81350240658988a8135ca4a04963f23755026b2e89990d721adc352827d04de433cd77898d2b1e2654a048988adb30554b6c5a59924a51c2c48c41331216a4e4c9830f35255a9ec0396a6acbb59740658988acbb59744c580bd1311538e3bf8ee0acbb5ca4b2e8999086610d487e8988acbb265c4c49af32e524d3c140827d219e09bc06380c32bf646ec3ba96c335de263c4ca898d327e02240ab822d2cba2654044898d01c64bc4a2a93632f1a538ab2ed4df2cba0b9cb8490e934b1538e221930b2465386e4c681572f6d5976c9f898d2cba037c9b181d32892110422391caacbb265482c9007356e110422194dcac633d84b1854678efe519aab1c995200e558aa5ac98f200e388c02584b9266652d2a33da231dc15ca6b9483f328cd5b1e4578753281d519eb94878928ce264cb6397092cba2622b63d1612d8d5976a338993219e02f44c5887b2072219c05e898b018609f4142965d132a63d4a338993132e5ca470d8789050209bc044851b29be0b847988f3d304e053cb40822d2d9e538c72f898d283e00eca24565dae521e24142827d219e5244b2e5467ae521e24867946722064dbcd9780bd13116cbe4c594670df641cc4cb97291c361e24142828104fa09dc867826f31ea52444c480c30ce619e433b88a7131a263c8159b2f357e64fcaa795832e521e24867867704fa0a147f698f50cf240acaa7867304de0a044c7993f0df6265c4539abf131a52447b08e752646056ca244e75a1fa39d473b8e73352a6b24d665583afba6b9c87e81d31cee5122881c99510c6215c3fc87fd1edd519ea33898922062654b949583063609f413790fd1e065ca4ac1831b21fa3cf4061827d050a440c4ca98f5132e433c70e827d050a440c4ca98f50d4a5ca4ac1831b21fa030c9b7886f132e386c3c490cf264660043838f512d65600618d90fd3002038cb8c5467931602f44c44f0381125ed2991c8a70d4a0da41b291e72646263a881d7290f120a1413e90cf29225972ac1c28504fa560c4c497290f1209f414298f5132e229c47f964f131e433ca489aef131a3e0c489890b122e4dbc437887d1c360a0413b826f01865024a0086a52d661c0cc4489a52e123ff48818f0301c610047a75583932a3a44b2e536f932e5ca470d8789050a0a0413e8277219e09bc8e088591eba5c24433886110ca26544c480bd0186262c9b787891eba26548e09aef2b065914b7f94670ce21e247ae89952382560c50696452dfe575c9a991c313214dbe4c6940926de63d486a880f2e323dbc88187032d655c664c680c3132a386c140827d04de0c6cb2284a12f3a6004b8c80df007652c2881c8a71f064d9448b9aaf114e263c4d2920d1ff963d6c7a8998ad675acc38089910e2a1c744c7927f2f2e398445396451ffa4d944d254678e0e519cbda5aef922a6bba8e1d10123853fb6b948789050a09f48678fed017a26227f6c98b2b22266443b99291fd9560e4cc95c11eba41ec4ca4fed932a57047f65729ae52262c05e8988ae535ca44ca828504fa560c4cc850724d1560e4c495831326433c06597c729da688c3bf96771022203c4cb88a7124a24244c9877f2e5226543cd878f22064b5479e8f87261a43f2ac1d729132a0a14140827d04ee433c1378989018e032c0618775132e229cd9786a52b063cc479e9b31132e229c3ba90cf2516433cbee9b3513225eb44cb89630e323d8479e86a5355e229c3ba8995219e4ff493186d7249619e4d5c902b2d024d94d999922a4971c64352899712c63d8493186d70dba4cfc0a68a0505ce3cf4d5788a70eea575c38486bd2cde511c1b2902b2702492c4c7964f123e64fc0ad969f134a401c4379a04a517) (ReplayFast.packedGroup 6 0x639440095452a86147cb7b94550546055c01a98b72bf663b479895a5299a6454cb458e5b712264c4c4899506ca141cd5b90cf0c1e26244c6841f30be0a8c4ca8989131a4fb4c72955ea7c74f8c4ca5b89b7122654cab9539114e249430a877f36816e26a9c9b892ac254e428390cf0efe3b8445389252d1e2634bcc898f2e3a245cdc48365235a1ac4dc89957211e5f2ca9c877f2e3a6e243cb9a24af970d94be584e52a7224943a991ad114e419c26f84eb32ae68d43bf8ee12d1e2634bcc898f2e3a245c3799b9121863d044c49ab73715430e867841710961dfc35890c31ca25a7c4c44e519da226347288f550bd617b4af88e7f2bca2622728d25f13124e3cd61508fa8ce541cd1289892d8e1e4cd5b9adf2bca555c8478e51268a6394985907300964f6c01d82a91f163d849058e4f1d2a54cabe5c60f235a54e44538925219e1dfcb8e89172d1e2634c1087532272105c7709799131e2624c2f9ab705464fb2af2dab71fcd44e6283913920d568d6a9c877f2e3a6e243cc9a24b71324943bf95aeaa7354e44c453e38782557a9edc60f219e4f6c02595f127c63d5aa5ac22104c6498ad19c9952f023994d195539b2c2263a8aec98d22ba515c7985af9a76e6be2727c2b1058e3972dc6c98f132a0d94d6f955707860efcdc684fb1c9e394c2318465093a54e4a5a82b1058e5042a9cc98f331a54e487d5b8d8736149c1d195f102463f9ca0896d6a1f7663423e964f20d55d963d187a129a654828b4c4b922d14dc6dc794cca35b46b44c7579da6b65e72b4fc3fb2d3d46b68d68991013a6e44867860f0c2a185c7f8898926e25d9487d9b8d235a4dc44c8852b06ca630adc6c9950ff65bdc79891bd082e6e3287dc9910a56185c2aa8e031e7e37fc1bd8437209213ec28f893f0ff643ec4ca537183f62642847c09d1fce423c0259344a35b263c8d68993124a229c4c8852b372218543bf947b0ea607ec9b851ad8c1e433c4c88ead131d6e46dc889889d5b262c02b8eacb0eb26444c5809d056a61d47105b91b722183c4c5896313222964c0381fb2dee46b4ab08f3f3712263ccc09a35314257944c9821d043e3cc44c697cb2e356e263079b912ac2258c4c89b8906ca2654cab89933302263adc4c55537126e44ab08963132207ec4988a5912c2601cd4b90ed13296e26867860f12c626440fd8961300e0ddcdc4898ea35b46b44c695e5131d3f067e096b0abcb183c4b1899103f66e44cc089932ac2258c4c8893114b24bfca5f958d132946b6dc8860f219e258c4c881fb358626544c7896112c6264449898073302264ccab91ad06ee62d28d6c99103f60a8c4c591ad371241ccb73876b255e5792dc8c60f12c6264433b9b91219e258c4c8860f12623cf42aa842d320a4f741bb8fe1371a263a9eec9631322601c9ee5905885a15544b18991320a2652dc8da6d132666044c75b8f9d0e118adc6d98130d66e344c953dd83f64f72dc6d0732dcd6e2e1fd9b10b713262c20b91acb70f66744ca4f498e1e3d227f2c7fb1fc94da67078e07053243a404181f5235542364c580bd056a4232cefcfef33be4da2dc2c86510b16e0e3079ac0b703064cb3a596d9d9240f4cb655799312383c7068fe72af14d164ca836526896dfe67693feaad31bf4ab45427817a509ad98c6990e066cc2772cee524916df64c886990e324cfaae2d3f1131d469e8d395c52c8d63f612783c531f956362aa958ca0a71dac4079342a1f7155487d850d20a55bc604496f0b6f7264c1a991eeab7f56fc969d67713315feeb2397fb2f3e4b4ad41c0891cc96216bbe9a9f2dd66212d42c995080a6a12b8fd71f35056826798803934114e4e70182df27255d364b5974cb6f30f741ec9692a95f26240448405053252bad95c31103266caa82fd64f0976417a82bc05720ad6dde4cc99a514b25e92dbacff1133159d62ac9674a20f02248835b73a082479adb8c55929f56c7ed8f8992a3e726347618ebf1236168c8f95b6f923e242c4845b69acba6da2b57d0071e6a5abc1de5b6d8dd2094c4c85b6b931e015cab7562593321fd4b125b698aae5c02d34da691efd6d9e656899325424a94c209650b37724a438e99bab2e71424cb9571b8efe5c6ab6ec0bd13220ad410694f9013a14ac20f82f12dba6d1c79a8121009a0472db2c1ff03fa43f4d03cf31239200d4d035121932244848749b6386a65b4aaf2c9952bca0224090803b02056d86a69879ea5034f249405217ad52485adafc2bb32856d760bd901eace31564b385b49914e60a2b84d7090ff66d24bba5b5bae121fec1dd83c513296d5e4c982f336ad6d661dd92791eaa601c8c85b57863647b2daad3e1303d6a564c7817b35296d4ec0384db23cd407688e8a1d20396cbe7618ebf365d533e43d94cea297258c34f88a7201a452ada8d07310f660d277ec8111df96d3e7038e0f2d216d3628f894924d14dbec3487fd0ff24dbada5da9536896d261e08994b68b14acda25b479322025472491feb68b0d94c475b43b52a263ad58d34f300e137cd585805928e6012da0cf6f11fd68ee4c79a3b1321659e1889966aecf1d54bb3570f853a1504257970eb67f4abca6052a386ca3cc47ba9a60a5434a84951979f19696cf64379a54a5cf015c25d91eca17b265416c9adeb0ef3cc47f098769f573f1c7d559df8fa61f44cef90bd25cd)))) (q (q (ReplayFast.packedGroup 6 0x5312889c9932392444c7985b8b9f56624ad85c5a336153e6602b8f98a1871d0c43187a6b46b21cc4048830a0cf21cc40488549d673004c494e3fa0e6105c8e054b3932a0d84a5993611c7e3cd2757c9951d6e3abc7598eb9078639741708f312856512423b8257204139e64c88c032162302cca94fbd9f7a5fdc5da98d2ab8b4b1cc4e95c5173d6d5694a9b549f0b4b248e7929b32da3e127bcd2c9239e4a6ca628f84b6976d2c4c75a639136698ab1cd639131d3d66dac8f58aff33324bfc58ef999263babfaccc92fe94a8666398eeaca7594c9505865aca632dab28d65125413f4e6108fd2b0f73084c3d4f6b9ed62fe28e8cf6b17f53ec67b58fb0a5274a4c5fc51cfa5262fea964d2931f615e56bca92c8a5975e5496552c7af2a2fda7e3cfc7258d4a467e392909f7b3ef49635781af022652d86c17b36196c9ed9389989dd73b9c7658eeb239e4742a3ccec928f1406e80d9864a35314ac8d4553b915254eab60c4a12d816d6e4039b5ab6e30c74db855758ff65af282bd057131d5c264039708b6776cec4c55b4f9c1a6d3a77ec6091df966ce25f99b2ad3f0d84b4f5a5bb4b626629a9c80726a5505ea0b8998b60f252cd8352dfa5be26228dcc2bf237155b64aa956ca0a310d4828574fae9e2662d51c895354559961529664a9a3080ca685ae986266ba2d3dda7b13314eee76493bab4c30d9cd3057cd900e5f32ce5c6b333956a66d4c8998ad5b5ab44cc521da43a2622855d0ab13155c9eb938998a03b40744cc53939bfe4e4ab87c4032e1d4bce2f786af25e54d360fb934ca92f4d3ca4b5afb9bfa6bead78c77335e15f8e76097e2a6871da49a1568b831a5a2abe5c8772b2a217a785d595331d691e3b88805348d52563b59494b61726343839b0ab0732184822559ba78a2ed47b5959b1f8e60e2c65d4bd3195557620b955cb6ab4a6cdaa4f85b03e3e12daadb551f09423e48a91dd8eea2402747c991180642c494c5b599f7a4a42d14c995080a0b8ca6e569783260a642aa965d26ad566e5fd8bf7232d462e44e918aa9f3264460190b12f5965b64c88c0123465eb2aa2c6991d8a19b432799cab1cb0bcca345017895a405ab56c8a72a014c761b1931caf933dac5f68fb117f24a6ad19c31d35dd618eb158908b50f6674d435833869e47baabbd57703da07bcc1951a9b00e46a2a66ce872999437e18b90deb00b6324bf45037852e40dacf1c92524e15906d0d999aa07f148481f50df87f60c540208fdaa4b7496c4c653db93124bc4922553b8efa54ead35c98f22de3d84d3550ffa1fe549aba3c6152ac258aca9d52e7a5ce264a739da1d2a4d3eeebab93d0b3273f9c0759992b723262c02b98bca81f3cec7f887571e6640f4c1d940f34f146b67018dfb316e6792a9cc71334a94306860860f13156e2648b9ab6aa630224a9850c1a1826e244c9841f2a72229c8d68989131e015cdc889950c2a185cab08fbb1e7a5bdc7b789930eea6bbcc678901131a593c48b9209006a3cc4c7682f31ce647b2dc8db89132654e44c790c1083e229c8d686b13722433c30786152ac23ab4c2f8f6f1e7a197cba393db02b2437c0ac88a72c8259e286fd7b306ca141c9f18f352dee1dd4a3b8901131a245c86f9ab702fa57eab95c98d029a05e4b9599e3240d437e48b846305ce0b8448a8f351e626adc70b9208a183229c8d686b11d92263c8608673131a437cc02899506ca618ca839543131268ccbe4840726165ab2c31d0c10ce626344c7986303b268cac31d1ad0d62437cc02899506ca4304339898d2f32263cc3188f30de6593cdc4899300ae3b0cdc890cf13126394aa294d332da53e4acd5a33a19e263cdc48993083e6e4486086f3235a1ac402b98630ce62634bcc964f217e54cc7b091910c463d54af890df300a26541b28ec31d92229c4c498e530be0484a83954328625f241519a332a6a1384b4b58e5a35a3b24453851f2a0e550a86fd0c10ce62634bcc898f30c6593cdc4899300ae46b4dc890df31ca12ac2539a2936b268a48608673131a639425684a709566e448d690df2f32263cc3188ed11e61bccb279b891326015c7638ec9083e229c35890cf10024f5cc1d87371f0e53e48fb84e906ee637c43199cf331a1e9c4c4985f28256d664ca8365131255164ca95571c9e4c2c8015a29a18219cc4c698e513be129c2559b91235a437cbcc898f30c623cc379964f3712264c02b8ec31d92107c45386b1219e534ccb4996d0c1e541cacd8ead1312231ca7c985f27b60d942769a29132a551486e54f9ac9e264c02b841f1f0e231c8fb94f936b246447478f550c465a5c8ee82b132e9437e45386b10a3e5adcaa18801132963968608673131a5e64c72898ea183263cdc489931e7e3b1c7649539114e46b4bab90c121be4f4448b908f29a63c2c39b95430a3e26541b2898d219e183c4c49adf2f966adcb6b9575356e5b5c2758f791cf155d60bc84eb2ae95f2e4c4841f1fce5772847d539114e3b1c764975727a2263486f90c1122e263cc31964f3712264c02b8f3f083e46b43589b91219e423c8fb860f2b363ab44c488c730be4f6cbe599691d16055cbd357cb9e6a6adc0bc817d2dee3cc2847cf872b35645673690dcb0c73b1c764962b1d8e54e445388ff2d1e241c4c689172f32618cc72c98d3712264c02b8f3f083e229c8d69b911312) (q (ReplayFast.packedGroup 6 0x263425097daa1db32848b155b99dc61e8a712c9930ea654d2d1ec555131e68f40c98e2505660834ac58988b47b38944c9898f21823b1c764852b1d8640ac3bd885520e668f44c585551e7e655cadc8995131243b4c5f8051262138964c98e2513263b0c7638ec9205622bc3a99479131e26444c98ec31d8e3b2494394d3115e15542849343312a26244ca836513160aec21681931e7e4f6405e958b286a6e3410b9a2ab12b264c49289930ef63b0c7638ec9250e40ac3a992d50f1649da9a1c9931d923b0c81593429c4b3b247638ec32056655c94394d321823e7c4c4886729bd665e25097dab60f1014d8356958a0e5a52b9cc3672e7139b67369996a3e3246c4aa886523e15a1e4919686a7b302f49ec532da65a2662ae3c29113da0a32d35d25f34d649827b9cf732b8d64de752979f2fe966c67f497f92f3f5e7c6584f719ee2282c8fb5119a232265ab36c60f2cd946bed748f30b40f681c4ca91af342266c42aa9a07132a64dc4cb99a313323894431956935e662544c4827f33ca655413c85450a9e597487482f136c66574242848f2376551c3078f9aa35f2634cce898eb2bb055c250995d235d681ed03965d1d5a263ad03da07336209fcb2e9999340e3804b1b99a1131d6666ccc9644b40f2624cd8827f340e5974190983304e2146cb6c969113da515c4c782f10642183c25d999d00aa4f8ca349658b40f0c8479c8e250c1e66c42aa899904fe09e413889ed0a8a153cb2e89970d4a681ccaa8989131e12ec02a9613365a3dfc85f8f6134be470443d90792a963a6404a80851cde39c48ff89630e32411c97985ef0d821b52738ce99248a39c409589a29cdf0214077926b1cde0964a275a07932e66c42aa89992c6e09e44f689891e7220447f8902b1bfa37ecb2e898f09760154d038f7f2c6226327cdc98b00a63e6acd8d65d13120a64ba5898ea9530b9ca54599981360d9cccc51ff812a149412c91feb2bb147c4a3928932ba4f4accdc31d0976666a712c9892c86263ac19c19b28a551be106958cb6e75934a7f8988a07b41cc209885cb04715542168496afef497ccc5997caa33262c09095189d174c0c0ce82e71d1611828dad64f228646d27e3cfc72fee2ed47d55a69b4d2263ac1bcf37266260dad46c5a7351969fe4c5841b34fd5bb62ac904ab4ff262c4c9898f34fe54b2d96db2d131d6e568039230a097412c4538915372a3d9c33a86730cde155c4ec96ed122a229cc119b950cde19d48159b950ce6229c33a8557207a6dcc4c8898f13b23d9c159927b1311608e3ba8906addb2654a5e96ed0ce63d9c4c782b324f62622b76c99112c65bb43b9873727ae608cb478f87118e593c4c4829928de45bc43189891326104cc1985a71ed20fc41f391ef1c4a4884a7e99b11e6a55247a28ef7248160ce4c998330f3d3bde77b8f36b0671ea41879832ad535df4a039892b6e7258cdb9511fb1d65cf4c3d911ba1623aca81ec3f1207a446c101904b1326104c28f964f131e447cd7896a93196147cd418988ad535aa48e6511fb19640f488d82030a3e447cd418988a23f412c4c984132c9e263cb54903d2236080c1b0904b1326104c28f8f3f372a23ccb2798cb122a263c80391cd0e6e4f5c40f8f8723de47b41dd805533623cd488f808f33996b7e4c780570576450ad41c29935053a0e1fd9300ad53381c02791b52e2d66c6cd896a90f4d47361b089930826473417891ef1d066b7c4c451cd86c23cd41f39a66a2370d84825899308263b1cb279b950a8e15442ab866f0cea3d9c4c788a722364734dca866f0cea40aa8e6db53208e60a48e656d3a462389ca5b503db72a155c3378675114e40f4cdb904b04066e5433786751ece229c81596d2a07b40f4b145b47ac7651947de5871a77e61c2b69c3611326104cb2785470aa2155c4c791e52332601c8e6c991239a0accb69935d368e5abac65db950aae19bc33a88a731965b2c51b87732d1e6e8c4ca9b951ece632c34f898f373a0acc45386752d961dccb478203209619bc2ab8a3706c2593cd1d89930826263c45383f1205669ec8f29807118a6d1c9eb89953122382c0278e232e3266e2dd1c8a7297a4f5c46291e49caf104c70582f11cad47364c782b3368e4732c65db95131e6e7415989d90a8e15442ab866f0cea3d9c8258993114e446cc65899508263ab41b09ba3300e6e7c4ca8361122a263c15988a72a926e844ca83fb13116e86dd08775120d6e7edcf87752d1e593c4629ba11c8640acd5f9b2933724ccc1dc922f1eaa534c92b9173286e475add1db950aae19bc33a88a720565c9a8e6d64f06c2104c4c782b3063e0c649e59a3b3122382c71199b902be473404d93ccb74326544c7964f20b26cb61e283c136596e7e1fd8988b73b6e542ab867522962642dcdc86110bd6e668c1907123d56e5ec49946525956deedbd8992b72b229c8475b7b85e26deab69c99103ea263c159935d1326104c2a385511c0e382c0278e252b0a46d4179835b1c620d5cb6999b904da532c8fd809b2fae14949005b9382f65cb2cd8c993061e66c29eed64f09762412c82c51b2d495ac60eb81d331216a5e4ca836128913a564a387fb2a853c6e98183c9079e5a4adb5c98f05766daad85c98d12366c2a8cfd19f23a53c6678c8f1b0f453946b69835b21d166d6c0f9b66ada75b4ccda54c5a39e) (ReplayFast.packedGroup 6 0x26643529ab2a90b4f3c4c88997282f26644b19416b30b66147e356dfadbe501add5c993212a2494c039918a2c7326c7e5916331dd426e84d9baab6ff2634dbf96472ed65212bbcc99519ba424cbbc59919316107c25d9b5730be57749d48e3502125f0c7bf99912369432611c823b34d155b6432956cb6ff36b4dbf94d721915dae4ca8365080a01042569629327e5daab02d5612c6951a61b290072ab14e5eb0c8dad272d4f3e10093ceb41b264c8399a0d28d156eeadd9604a72b4e544c95019a6da4062de3c2b3378e23fa7f2c8552a8e56529e7d3cf0e86265c7f2982113262254487910110c66bbc3ba91651c3a582caa38edd1f6a3b8c7d185bf22e23e84c9a8edb069e40f4d8a91f7061e3e1ccc19868aa232654283898d286263d414d844508964c649a253cf932e3f949e79aef13196ec61a891f6a79f265c7f2982113262254487898922026bbc3ba960b2a8e3b740c093cf1fca265cb0581811dba387449188950eea4d9448795473042264c8b2899513124404dd895112b2a1a8c30a954f37463cec4ca998f273a5e4add1c98b37465ca48e0886510c241cca008507264a54dc85f82c303a6560cc1a8f550122475c79a954932d26de29e7d3cf112a45944ca860f2e2648d29e7d8d913155c4e85f81d32e260b147935235932a2644a18850731ea0a6c222844b263264fc9a25b79b6f248d2992c99112d617cc9d39a6ab7473cec9ce97929dc71d0c4318ee29fcb265c7f29ba3264a4f3cac693492fd53f969e79ba31312264ccc0860f333a263421693791fca61a29e7c997279e6e8c992907b26925fae49297eaa0f76e8c4c88997320e0d9483d4ed5a64a2494c3097eb1d7e6bd29e7dba3085a1d0c4c9999d10c63b8c9e78ed51f4216bc8a48fa29dc73b9c771890f1db71dd43d453cfa79e1dd44878edab7476e8cac68994b69b597497c5ba3885a6e8c4c88997369a49a48298fe31022656a934c9950a1a49a2dd1c991132a265cdd1842d21123b8c773899506ca264c4c4996b121e1dd4adc87a129a6219c7d45ba3931a1c1c32c909b23e610b4da69ba306ca14348ed5bcdb3a66272844d08913126f34cdf8990b79b63644c55089885a26248449b4d02fe264ccb5899506ca264434c899713121c64de68fe312c60a6cb6c98cd327e6184d88873f2056219c76a906eb79b63d44ca5089b1b2262aa4ac9910d3217b436d97f6b5531c549b55635ab2a58d2cddd9bb0c1e2644d5487190bea25aca4a991910ca21844909a54ae27075cda2840f34be5c4c8159088b7971dac3399067374166a6cd49478a0cf185483355b99dce56e2de4d56133a962a67668ed331516f1e880964f34d16f168158856a52f257494b5bc3a3be33d4683961930e255c4a6b8d651a064aec678946119c235dcb2395c921496f067aa9064aabb55744c556219332229c92696cf2c416efe159829b2cba08341495bbd9322258cbf45bbba2023d8490c5bb987f64db418e9962ac6b58d47995b3d90fa6cf2c56ccb11f5662b2ddbcf6120a16cf63149b3caff75fec6705b47977a6d1addac99112d64ed2dd9c6fb1f0562b6c4e98acb2134e9cc845bb1912a582c76e94789f3b0834b2e92f89e031a944cc51ff980647fc4c85253932e1d5c49292531e023e72dd7d2c728ca6272c5ed855317a3cc2dd6c6fb11fd3b7e76f8858b75740ac4a48fe2aa231a94a884e798efe2494a7190e124fd6826c2a901b1bfe68228e8d4db2592474494d8ced298a4a7c952908525524f0495a94611aee3594ab896191a0e33d47f4975b1f56627473c5379863a154c9bc5ba9981639c2dd3ce8d31bd6e9623a9032b0ff591cc3f4e43924a42dc4845a7f93260c74d3f5ba1921e445c4804e479c8e4162c07d80f34d56e7eaf18996a35f46bcb8cc995080a01fcd415891b21e521a8efcc9f23bd52cec04989caa771fcca9d51ffb13a47fac75d89d31d545464ca836126c2262c20b9151228652cc79a5931886664c2d3dc18102fe3b82d65dacb120d6e763fd96bca3bf6194cd859a3933252f4cd154b183a652c2a59d4b323bd3fc67f891c6b74740ac7f157d3a57a46ba82ad0552fa5493649295ae9dbf3b7c3dc8f9f0f6e20444cb896320563fc492656cbae52216483987bb311e264ab57c7ab0f622162a0bc999112e505ab14c99505d2141c91759cda4ce658a8e6c40f24596a0e4ca82e90a0e4962c65c789061e6b2c47f5241acba30aa77bc86707f62172cb9d973133140a648b9028a6b72634798935b28ad3a5644b8e94ac631fec49f57f99322300c85892d0b05f154cc1754879fd2521cbfc51ff981639c6858973c9cdf2fb488f4e9985d20cb2b73d073082e5b9ad82d34f360946868d08ced19e13ea60448fa8ad234304caa56d9931a1284d5b59ff924a67facccd4ed13153e6e30783fb10ce5f1aaa3c677120165763c4907307d22152dc6c52109fe49b2a1ad96d17da4f82c4ad65d2bb94d0e28397dea8f33cccaca87552a5142be1518157094256760bf959cb7033ccc7b796c4a5ab262c15d96f2b1870d94c615b098a826c22d87c98d132a1284d5b9b0eb47b38944cb4e839d062652712ce2513261d4c3b49a3d124a4b52d1ec993131e68f4712880f04026e043b48753115e495c3c590aeb7036e044c44e259c4a10b44c9880f2d8e51e44c78993347a262cc2e9670a8f3))) (q (ReplayFast.packedGroup 6 0x245c7b49b7d132a229c4c889630d4a5adc38c94150cee19e4a5e899506c20fec9f1931f273a229cc988775120e593cd8a921921ea056c78e87a2a97b40acb5659a3931a0a6c4ca836107f64fccc9f8e570eea26340ae81d3356e52ec90c4e579cae3cd278ecf3129a669e2adcd8cb357a265c453899112c63c2438c8ed713262624d4c86a529ea26541b083fb131a5adc9f1931f27e61e2488093ed378e6adc7b48917120e593c90c9bbb02b64f34d3c94d32b721e8c78e98cc9daf2624d4c98cb132a0fec1b08997114e3c242db89252b5a1db4ad793f3336726343b69a7b356e265445386a5357e4f8cd8658cb931a05ec4c6899731966a644c4910133660a6c88098cb353226244cb898d114e6e744c98ed7273a104c4c886a512966b3433b8679334652f41bb96ab13222634c2a97b727da4c0c0ae9ab7237e054c85f89172c9e60c44839b392eae485479d8fdab367264c4c688a7373a264435291b32c9e42fc96781d333666ddac3bcf5530ed3f6e11a9876af6f264404a98b130ee084c9004ed7b73a499c4c859b383aa0764209837731ae66cac65c997373a26444c69a9913121db499b9620b57b26244c682a3131226340209a9907fa265c4539101357a632c98d8ed7132a5edc0bc8fdb1dc2264c20982f323da593c8d957b79dae6a6488097b69dc31dfc7704ed7931a05ecd4c8989220226344cb88a7357a632c98d8f091dae1a944a59acd21be264c2099887082626244c680412f72405c9f697bf1f220bccb8150df932e538cd5eda99131a44040c09abd2f6d4fee4ca898d00824feabdbc99506c226244c6804107fa5ee4c9f90172f6e6f1c86f94492636111cb918fdab57b6a644cb898d1e123b5c4c49a990cee19e44cb9337334566cecd99abd29563c6a76bc98d13120a6c4c89b9d114e1a944b18ed71312263402083fd22026cf44c89b9d114e1a944b18ed71312263402083fd22020604b65898d0302264438c85b5319a3d1c76e56cb9326104c1879887378d6cf6c6580cb367a24948d95b3d9326104ccb1988705066f1e4c68edda63e4d8ab1ed4bd2c7953d64c6829b13115efe4c6898907fa010425697bf26da53d2d4cda9935de265ad4ccf0935326c6c76e87fb2cee265ca7189930d4a26344c488a7355e183cb608775236647749b28913378e26343fd8995114e5b04b3b86a505366abc307871912c6667cd9896b7327e6adcd1690071e6a6814839886f367a6d14dcc5bc793226f1c0ae983937325b2c01d9208ad9726542959b1110ce5b2ad8dc6a5363560e643798389dbb265cd4c8f09114e6abc30786a51db96a664c686770cf240acd4c8997114e1a94da98f093446264c0c089891dc63c24d1189930cee19e4815898d0302229cd57860f0d4a1c644b194472d7a5ab414d8945132a64fc3ba91c134be4d94314886f367a4e9cb3f9b4a9dc7264477189950eea512c14d993f05666a5413f9007295243aa771c60f2d853c264cb9aef1316265c784880f10223dbca718993083e26248809981057660d404987fb132a26344c88963114e1a94b5b91b3345a593c981817b20053c267849aef132d3c264cb88a713164404784841713123b8cc5f89910aae5402784c98d132e229c4c591010d4a3c24a718993083e2624771969133026d4c4ca899112c654048c684e702f65b0414d93e334066472784c9891e1202f44c54f09931219e433b8997114e440478487752202265c4c49691132a229ca8085071dc6139c9f190c10cf226340c0885510ae41cc78f8f2c9e132644cc098bf132641ccc00877f1e121e4c42e56918d4a5af44a589912d22417a9a0cc1936da305a769ce111c1e3dca765cecb1d9a5b22768ced11da65b228a8ce071c123dca771da99131244044c5955d017e105c4c88997114e5404dce8377132a50f43c49aef114e4404aae8991373a26541fd86a512c65adcd94898b017e26340bd8ee31eae4544af294bbac9e52ea771c2bb13156a66d4c899702f66bbc4c65a998d4a6a643078ee3268218bc8e04ee3932e229cd4c9aaf131a183c3ba91c126ca49dc437862f0c522194d2a965d2e013b763ba91c123ba4d94437862f122662243818f92b5336a644c48edd132e538cb568ee29dbb2624d4c91011dba19dcbd28995132e5ab44c898bf330241cc4c994e50efe3c24a6994deaf4b3b744c586a52202252ccf697a531c623dc30a90d51f1a215c78f8f2b1eaa415415d9b50b5336a64d778996b53326244c69a9931724eb44ca8775132e4304453829b2a9e5b049064ee3932666044c858b9b532262c4c48edd0cee1dd49d689950a0e4f8c4cb90c1238238fcde28f1f017a3cb2dc4d4dd359203849b14f2da202229c4c6898b1e5a41547af95e505763d5a796c98d1e5a0a6c4839b8931714eb6b6190c1132d417ec5f998120e6264c3bf8854b53326344c5898909da6362c08d81103264f3c4cc9a99101e20447b797b2b5334f3cd4c5b9fa32a3fa2c08d3cf13321a94a4291013022263432c82b3373e265c44b97bb20be203c4088f7f26aa3d84d8593acb73f60444c69b9f132560469e794851312604477184bb13321a94d99910135326acc97a95bf132a0accb829a11237e401caac823b36993b8e9e789993532203c4088f6f2f6560469e78999132e5eec4c98811101e225c4928f6f302146d659592ccb567) (q (ReplayFast.packedGroup 6 0x3f84d228e2130ea0eccc6d81531f0e4692a75c99506ca49fc28394eb27c610ccb1c547dab5a6adac41c37706ca69c44ca53ffa56a591ca3093ff310547164c5809d082e4712c4bcf5d0c2e625a8d2c76d249a608449286db234a1b1c36285e928fa49449a788a930b23dbc814850908d1461e4cb91870ce6264cdcf92ff1332155cc4c9a58a30f264c4cb92ff13226e7c4cc8557131a249434c8201230e631cc8c898aa43f36b4ae9953d256e51846bb8d5d1ac962eec5d8992b73f265cd7792ff13326e7c4c989970a0e0d944c6817b0efe24944c4829b327e487cdbe9a7110f63e6cca59346a43f32ac4c9921f232a30044c891a31742536c964929919362c6c7e391cf32da4a7c9528997304226340bd8989053664fcdcf92ff1aba59746a6899921264fc46878dad1afe33b44c58b2d057651049638c0b32a65d6c75292a927820804c89815736121534ad09481131235b4895989f1d4268e4b165481a56a51846bb8d652ae258646838cf52542591c6588c9f2dd22ed4966594b9e8a5122d1cc25d3471487edcf8993243e265aca4c98d02f60a6cbb5521f8efe24944c684ad25fe2664b87836502f62624202829b1f4a01040ec81d52cba141cbb5921f34e2262c092997524da4d3cca4994b30d16e7e66d8cab180226448d18ba129b64b2494c8993132a69c45968fbd239e65b4dcf8c9b253e46549529085132e6084b2e8d4d10c6262c15d898d02f64fc43bf8d0f25fe36b44cc8d7f19da262458d94412a324b1c60599532eb63fa467a92ad27820804959815736121534a40898d02f64fbcc0995771f924ec4b50989aa903341cb0c957129023544a6b8d0319e23384b238cb1193e5ba45da92ccb73f4c1c4c4590f9956264cc879b9eb5eb243c33c86770efe3ed4d7a98972186227c3d69528a5ff4bfc4c69aef132d6af604a83c52ab161ded748995080a0d9480d99a5ad166c42967d2cf2c9e46ca97fc99725fe2624cd29877357a50a41fd836133020a6c159907135de4fcc0bd993f3686395aa14c17b334a6af44c49981132e6abcc3b9b1b0c1e229c352829b25fe5b048ee9aef30726adc489890b3112460cdcc91a90a0e4d4cd1693ecb0ef2624c3b89970cf219dc3398181114e4bfc1fd8361334a6af4352902b28525ac4c989b7732aa147cd9499a327e6270415999b8b2634e74c98985526224062c3bc1810cf219cc33b99a5357a2624cc092ff30ee6a64352860f20561dd4b619a5f3072470493b944b10fa21944cb88a726ca50a4c44871505660a6cb2e9a95327e6d14c4797bb32aa5ab41b1851f29fa5cd41b19a951c325ce49e5815f23f24fb417394deae6b00d4b9c93cb02be5e5cb9a91f935ce0ea40d08e8b204953f64c4998125c253f432293ed05e25cc47aa809d23a94bfe3529abd132e265497f9b6936ed41c645391b3123e1a944a596310ff6183cd8d984723ba21bc4899070b5270bc4d4952ffb57a669497f89950ff6183cc3452ffacba3ab2c3bc99730ee265c45392ff132e538cd5e89892d9e265cb10946707f6670c1b099a503020a6c7af93f3356e64fc72b5877b4e62632b10d9a5357a597475656cf932a670e4cb9a73131a6af4cd28997338669c44c4939d08261a94453894b359a24943b691b332ae56bcb6796211ede615479d98772c79670eb2e8eacb34b264c4cb9a73334969164c99a45338566964c9876d1326265c3529a99357a24944c499a5319626541b096cf2b5e0fec9f9898d1ebe66cac65c9951326249445394e30efe6cbcc6598010cee688ca14898b013a3f7c3c6878f344a215a7efcff91fbe41ccb0f59a5932626344c499a50eda265cd5e8993266e5882cd2c997114e66943fd90c130d13c26211944eb57b6af4d778996b3df3594a9e99eeb57b26444cb9b9d132a2624d5e83fb131a3c249ce86a5114e258cbe89a992d6e4fcc9f1931f2cba05ec14d877527ea52ecadc936502a61c648598f832a8e241c33c86ff124640acb2e86a51322258cbe895012a8664c4b4589451eea3cc47918f55244d3c8ed2a8f2323a96af6784965d0d4a265c453899112c66e744ca97d113125adc9f1877526ca52ecd57860f30726af47848989132e229cb2e86a51322258cdce89952fa25adc9f1898d0eea52ec3079839355e1c649b2817b053664fcd4c90430c1e60e4d5789910e321dd435288a712c66e744ca97d12d6e4f8c4c6817b053664fc33b867920566f14a258865378e5124d2a80352d163d542f78f6f1e7e55fc93e8f30a0873e0c8cd9b312d82244cd5b93a734aa6224803944924c63d542f7880f2ab2100420390431e66149cbe08f4eb57b5ab4b378811101e460c7b79b1aab73263414d817b00ae107c15d9b3726064fb480181532c9e42cc48354bb931a05ec4c592d500ae107c15d95e529765622972d5bf25c93c264c98997114e2494784877f2d1d3c264c8899713263c244c4898d053605ecdce89630d4a56e2784d8cb2d5956e64ca8365218226344538f5f2d6e6adcc9f944907f61dfc978924d2d9e6f12c65c8a729c66cbc33b902a9daf055c85951a7994232c48d350178536010480b5a99b5326bbc4cb5a99931a05ecd4c8ed713262624c658997114e4404cd191011dae6a64adc98cb132a3c244cb86a513226af4453898d12c6264c4c483fb06c24fccb5b93e329ea6f1c9f69ab72d82) (ReplayFast.packedGroup 6 0x63dc4cb548f922a523c78b56dfb5d2406ac7bdaef31ed5bae9fb96eb2dbd461e5cf8faab1ef63dc8c382b3131a6a5497f89992ebe26541b2852b357a2624cbdc98d053626541b2850727c64fd2d2bc86f10c22162971cced25c55d7e4cb975f25fe2664c7b852b34ae69c46568d0f131a05ec10691872cba65ec30793f1174236b46bf877510c64dbcc3492b31eba492c6a687fd0ff23924ba98f6f0a9a15041388f83122e4c647b989892dba6c34d84993f27d62caca228c9b313e3ef466d8d5d176a4742724c0951c924802cbdd75f0c1e63dc4c692ff1332262499b997b2b7e61a2cbdc997131a5d7c3078699230e262414d999f314e65ecddf92b30f0a1e1cb1590b735ee6e02ddfd97b25fe26648c398f7131a5d7c307999f13126efc2a6965d05366c264c68041041a0accd84852b3412405cc9f9363261e3c6c892597b9742536c964975f31ee263497f8999230e262499b8b1b1f8e473c94d9a71195a343c307829b333e0accb2e98a7234614ac9f88dad1afe33b464d877510c661a49b792b31eba1fe46a68bb5352a21f44378f6f327e65ec7d59b45224a466cd9890272b36627466d87092ffe242c94f9845274e26944ae8843249e2394c60937f254a421495493c122ae0acc02b809d366e39fc9fa51579656455cca9975b1fd233d468396192ae24adca308d771aba3592959d07308263d72bafd18731ee597475658f7932e2c6c4c8898d25fe26644c4817b053663dcbaf993f25663534c30960b0cf20804a8852b3b1ee26544c692ff133226240bd829b25660d9428393e32ebe64fcbb58cad124a3e6cd889bc72d164c6401a95ad040263c2bb5d8f7132a424c6768cdd1742536c96489912346300494c898d25fe26644c4817b05365dac64d92b3230e4f148e7996d253e4fc45da8fab313a302cca99651210a4aa4b978d0f2782357434c871936fa0d94c62975f0c1e35fcbad8fe919ea341cb0c9b7f2ae25ba4600898d27e22e844cc89950a0e0d94dbe89910e321a646d68d65257651846bb953d243e39ac8da58f7931a4acc4c4972f25fe26644c898a72ebe183cb2e87190d321dd443198691eba492c3fc887d10de3dbc8cd9b311f061c2448593a7134a2574931865f2ec23ce4c7b575f96365d7c4ca909319da33745d094db259226448d18c012532263497f8999131205ec14d976b19364acc8c393c5239e65b494f93f1176a597413c83650a0e4f8ca588b2b31a6627460599532ca2421495486990e326df4c628d5d04fe5cbc6878dad1afe4b34de196e91a9a327c8ef982119ea32b46838cb12c3261c2de1d72f1a1e5d7c4ca909319da263497f8999131205ec14d976b193633745d094db13224acc8c393c5239e65b48d18c0127e22ed47d5989d1816654c13c827f06ca141c9f1965d29622cac96696e923be33d4683961925924a6494f9651210a4aa46ae9b7d1b5a35fc9e09bc3195a3e6c9f9957133dd6f0ebaf8995212633b466e8ba129b64b244c891a318024a644c692ff133226240bd829b2ed6326c9599187278a473ccb6929f2ca24214954972f1a1e4f046ae836504f215042a69b7d0e321a646d68d7f193e477c6588cf53786341c0ea93ff26c66b9c9878129006a3d84b2d91fb300e6aaac62cecb31894b365d08bb5131a4fc496695d3275e4c0c0a9941f2b416aae36f9262a9631dd4283993f00ae107ca589b370cf23cd4d559026aebf5cbc9598991314e183c38c86990eea218cc348f5d0ff221f44378f6f23366cc4813870912164e9cc2289a512ba498c32f975f2702633485d97ecae5f26344c491872cba4acc4c887190d324bfc4cc83770aae4e74c7b58719f8661c4b23972eb18b3b44b6498c5319a41941e298072ad565eec9f898d27de604cc0a930302a64d8c8598f8331561cdc7b758f7853626444cc82010a12055cc7b807d32f665141165aa58892110cd5252e3a5c65e7c67a58ef99da4ab49548cf52126336c8ef579fa5425e7cc7750059c1e38347038989017e4012735c995132269941e299f70dbe4cf41fd862d340952c63ba841f00ae2634d9b930327da4d8c8018153296239ac01a964f21663874483934f216e69dc9d052b3932e4bfc4cc898d02f659744c582bb25664bfc4c59187083e6254b2e8057057654249d48099297626642a08271131226644ca850706ca26340bd8123024a4f8c98195e526c6129c01a99752cb540867a59974a9774bfc4c494bb1332262c4c6820131b152ee97f9187131a26444c5841f312a015cb2e93a91eaa1dd44cc85410aae15344c4812502460aec0bd86992b7a3adc29084fd24de52ecadf839730d2408437b994ca977266427e8521131649b49a794bb05e20f3c93c53ff99da54f4c6293fea187243c86157db931a1424151815727ca5334bed5187a5fe264c8c3899729d6620c4c4898b017a461c04e94eb0ce6264c4cb892525fe2664106852b34ae1dfc870947134da39e44ca8f5d20e646f4d268fe12101620e3398999041a14acd2b9a711cf22652a75c98925fe26648c3852b34ae26340bd8993132e2494106829b327e53acc419a7132b22654433927f0a0e51249a7947ca9d74bfc4cc9187131a6154b2e820d056653ac8c3898b013a26340bd829b327e597497f8999041a0acc2959a571326265c3bf924d30aa2494c4b907336a246f4c2f97252202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bfea2298f7085a2662a22c99731ee511497f9823132a2624ddf87fb2d2e5eeaa22d8f725fe608c4ca89911d2a6b1ac11c99731ee608ca3789990d4a6ddc97f8897340e264ca228988b047265cc1192ff35ea225c4a4899131ee690c7f18e2510226c2c97f898935ea48043ba982313265214492829b1292264444b9a4321821a6497289632d6e641c9f1965d31ee064cc8c898b34965cfc79a96d935a6426ac11d2ff35ea25244c88fe31022203cd859af525fe25244c8889713125974c7b9a4321821a64972990724021dd4b1b8193290a128414d982330c250c4d5c96951eea6404d699b190a42149c87882ab327e6c3c7b494512a156c2e4c69b0b21356bd697f9af5131a578cd7a898d31ee4804b2e8999131263d410a82170eea264497f89932c8a225499399bf00aa6642d7adaf531ee59744c48999240263d410a821704d60d94250917913221a640c99bab1316648413a951913264bfc20290171daa6c42d7ad8f72cba26244cc920131ea085410b826b06ca12848bc89910d326eac4c59921132609d497f95e335ea6e22721c7192fd148064c892ff31ee1554a0b8996a5ff265cc7b92ff340e264c3b592012daa263430b86151c8548069008996b43b21ecd0789951c9259649f95201b1ee4bfcd038993240261744c4920131ee4bfcd038993343a21ecd0789951c9259649f9946f36121dd483186a52cba064c4c696d909426c349b0850f265220444079b85131a4be4250924703264744933841508165c84b49991b27956e16dc29b1ab613265c4c492ff31ee48042aa9a1d340e264c831855910f61dac8e09b85299e203cd8dc6a536ee6ae44539b1b361168764cb98f724021a9497f9a1d132a262c4c49b772ee6263497f98f7340e264cc2e9200b43b265c4c49a1d25fe1dd49009401236d491e24e8515080e491aa00d8f725fe681c4c9985d240146dec7b946f0d4a6ddc4c58193257a0acc04e965d236e54644c696d909424be414d9401200e0824d2593f51c7e68b4b3b851f0a1e55f4d4e81d52d26686c8dc557d931a55f401a8f3105de46a41db5a1da4026874c7b92ff132e681cc2e8992b43b2624c7b92ff13160accb2e809d236e153c2a2899728de48043529b7704fe09c495e9a071326064c4c696d909425e5c3b59a4b27ea0b9c71f9677334e143cb49957d006a3cc424997209c7f0b9c4c593291c7e4f8cc359a1ca5ff265c97f9201132255143529a6121824622d30d2ff132266fc97f920134c261744c956d7adae5122c2bc2bb132a0d94d889143331a615cb45805134ee4a8ad30c98b05764bfc9008f5134c263dc8cd877513222624aa289630e0e6e744ca965d032612ecb1b96f335be107c7cc80572b6a6dac82b81271fce3d5404c8f4705e240b4cbe86f50e3666ac9c786950b4e48f488996bb0f7e685a889d11323ee392c729927331b2245cd465a61b73a2654c7b898936e2264c97f985d2401466e97f92011322551435298f70aaa462413c89892cba63dc90092ff2336262cd309ba50f12064c20f9b370efe54b2dd2c77f132569869009a611326617497f51898c2a185ca839046b4c363dc90092ff2336262c4c8827f04f209c44c4954512c66e744ca86a52cba064c25d96f334c26b7c7cc95b51fce3d547a382e7205a65f49c786f52d764624815932901125372d30c4bb0326262cb799a4b34c26b7c20f805736d63f9ca9682f1090647248fb8e4b24e5466e2aa89912a8a258c38386a50e32466c338902b208e67c497985ef0d824cf297fd2ff132d6cde20f8057366d4bfe900899112c64bfcc7b898d374a1dd40c98989053664fcb6c96d509426e744ca86a535ee1c64d2b966f3572229cd57836532f66c448cd9b6f261e392438493a71326498cddb9178b5ef63dc0c9965d240226342509ba513160aec4c498d935ee4bfc3ba829b2db22644b6a9b9d132a692ccbd9a12b5ef262c25d9af700ae394c7bf5ba5932e63dc900899125fe6e942aa8989131a5b54dce877534ae59badccc07f20b159be3529ab9114e59bcd579b1b36de2514dcc5ba5a4022644c7b85450a9e09fc13c855503262624dce8995131a4bfcb6a965d13166984d09898b131a1284b1b96f300ae549c09181252bca0534dd295bcb497262cc2f9a4b25bd684e4c9876b34261a94d5c88a72cde6cc4db78ffd128a40d48c190d710c23b7ad7bc98b22f202647cc52ffb1ee6e744c88989132e26540c996d9131a0a6cc9f83fb06c26a8c97f5b9d93224804dce8996b77f6b1cc7b5823832612ec1909822a4036b1cc7b51d186c2499ca1e5445924a6ae4b4e59b78cf219dccdb5b098d4a1dd47b7983936de6e62747cfb11d1d5b76d73840708025a4a724c86707f640e2bafc98d13166154884975e9d3f326c4c98cab232a3a7a99cc9952672512ca2452ff932a0fec97f9a96b3c32c6ccf054b3a966568a749cc9f1d254dbe3ea9af8aebf262c1619b88b54726340bf993f361d6436251990cb71326541b2898b131a05fc25096d90a0e4f8caf29a2b05c24d14c9f81d72a320394dc45af5b5ea6a8a968cc0125a16ea658d993cb2e765ccad15bafb27a65cc6005985a5222ef4cc292c5375e6ea297fc51f2cdd45a629691689c8719cc48a8e42b43b59dcb9c93290862687281ac9930ed626647fe9a43128a40d2d25c86734953c5e7cc898ab1ef) (ReplayFast.packedGroup 6 0x6a0e4ca8405350549c6d778996b04333c4765988a9eb33ef4a328f58b0e74ad4b0c9872a72f4aa49d293c1272d57d604483c720b14e669cc904ea56f4e9495b5399a73254e28e9d0991edb357495c51339aa256ea9e7ccab1326465495254b39fd2521c76894b2a56f4ad4b0c91352f0e413c6bb916725194b7696e8d74a77f4efc6b35571aae24adaaddd5711acd58ee67b8d08a55b33d4956529999ea3422964d2c925314a5694a9298a5374b2494d4fb19f624a6a78ad295253544d66d59134a51f36ac947528d9b564a32728cdad226954e66d6928c9e3f215478f8856a3af55248eb548f8cea523acb9d9731cdd4b3ed0892ceb45f68bc4ca4f2f9e5e54e2bb3d7671e656e0685b9b80a5ff42fc97f4ff19fe226628a5d14b13316c36d86898ca38b37fc8e2501782f6405a8b4c2c522d1480e9018992b41b21ecd0658a98e0e62a2dc6c36537196c162169b04a05312848144fa99f522652db9c60f36e56d8edb18e50a48f1514923590d8a7a6432d49da93132560bec178998b0670c84c1958a3b1462642bcad2c72f293bf63558efca63b0c3498e505183064142d74cdfb35d1672e76299cab1236244c8752c79f8e4b1a772cee51e2a3cdac30d3a31e613d5e4c5812100963d5ad52c2e735496e9edd3955ea0d7262c05f8995023e0214af88e3d294544e6bb99ab722726c32721c99310fe480c4c8869912d6390ad59c2e7280d5dcea229773356641ac99b98609eb33d64b1d54179e7661548988f30b0c36184a0b899713225114add960ab0c31dd4a2298612ee62654d598557132e5114a0b9ab3279e264434c85f50e324cf4899977320d621dc3078f6d23a657d2899d1e9112a264c492887f120e243489958618eea262cc309417132e60844c95861a82e265c44a94452ee641ac4ca80572bea106c05f83fb132261844b5890f304249c4480964f030219e41f89479216a17ccd1092feabeb6acc1b683fb1322618434c88952bea3fb49b2964f1246582cd23956d0cf255847b79595264a21acdcd5625a10a4aaa74cc4ad1d3141aea0b898d0ce6582c4cb4e9399363a4aa0bd41735665112a0bd7732eaa505acffd9ff132549267fc8e152471505ebb99445282e154cd595417a82e5dcc924999d20d62632924d4451322505c924899912ca5892924d445132e4f3c4c987570eda24944399248a82f2644bb99445132a505ccf5898b302263dacf5c31d33d6529aa0bd4451322265ca0b93cf13261d5c439892520613bee4c8896b376a3beac84c9910d326422bb9d4452ee6262ccc78805101239f4bb99ba1288a262cac889991f3a656a73ecf6f2c16265a7cec5551f395dcecad94452ee639f44cb960b0cee19e478599809cfb264cc108996b72312ecb94885d219e41ccdc891c91cf95dcedd0995b288a5dccd59595bb74251144c894a732b63c4ccad9ba1288a015c9a48fe5132d3c4e4c588770c1e17d438c8f6d233e4f3c2aa89971fcb1dd448789910d3255b470e960b348e2254b27891f124619e4b5f8f6f264a21ac7f25349b2b6015c4c89445294e6e840bf84bb2866265cd23877530c24d24ab0972910ce59747899adf324a687c21b831b06e248fa9a4c775121e264434c956d288a26549a489590e861fc4b2590ef214e61a44358875105220ac41686172b965fdc88b8f6f27664e9c4848f251175656ea2289930ed6419c4cb9a4732b56e864c69ba1131a19cc38394ef0eea19648f9891b2ada51144cb8895348e6074db7975112466aa44c68707379619648f99445132e691cba882b30ce6597492d95e3333a265425d9ab32212015ccd791c9257e698c78595952ac239f48e05aa9931621dc307998f34ae5ca4404879535525acadd0daef132d5ace44a96b3134a254445d55e39326578c4cb5bcb931a1c1c32c867329de1dd48f9956d288a264434c99bf13166f2c02b9ba10976265c44a9861348e25accd49b6f2b2a55842f991c103261c0443599232fed6e8633986992cba1dd4dd088090c2a4d24ac9954f2a920a647d74e7da0e621cc73e5bcb931a2644cdf898b288a1c1cb2e8659356647cc4c99bcb0326155415d915eb4c7015c25d819334c54bfe90c90031ec245bca3f58f790ee3db2ba3c6172b2a5d1aaddd5f72b7564962aa9924b627183c43b867711fa19e4aca88549edb262c3078f6ca0d751149bc9ab2b017265c3ab8925132225acc059253227241ac7b08fef1e864e0c9819b1322de012c81d5539aa7226429a1c99906da4d0aa22d44531ee265c97f86a52a0226542169b76aa034bfcc7b9501340e264c4cb985d30453abe2928eaeaa03265c97f982313225514a2298f7085a597438386a5269e5404408880f2056541c9aa936b1e72575c8b791bb131602647cc985d1325608ec1192ff0d4a265ca2298f736ee2624a61995d257a263414d96d503262864b6c9a07327e46ec4c994e710f639242239659289165764c494c3257a4bfcc7b898d2daa51144c580bd0566263414d8193143210bc21891bb345657b4c3594e72bca65742239a2ca98726344c4829b132e4bfc352982336ee63dcb6a9445269e064c4c89a4312c6540428f89452fa2204440793e32cba2864b6c993f27da401ca2480852aae10041fd84070892530c90394e701de07640ea91bb011e49acd0992d52f9a3a744d18f533635608ea22842d31ed)) (q (ReplayFast.packedGroup 6 0x3faea2288551e3e3fac7978f552cba5bf2d48d2712d5e262c4c6977313326a4425094331eae5cae4ca8507131a383cdd3972b1fb13d5e4cc977324e22634b579a91132a05fc25d84a10eea51144cb899112d6262c02b9495321a5b6428386991fce3d5c30b86152c9a56cca868e0735fe68044c6817f09421dd47039aff080202142139b3f100a5654dc08f3d02b243fc819920708c60234b4983871d4249aad00d0a9340202341b883851ce53d5e938898b13322634b579a9126f226543ba9445321a141cb948867331a381cd7f80b906ca3f42a86c997288a26444b5869924e2263479a93031e8200eca869b81100a510c7ab99891e6d3f464ca8085131a12840bf898b00ae3f4482c82e11c7a0f7c1ed9527029a481cb498427058e60d2cc6c98d02fe5b6414d93ecb5235dcc4ca89990a0e49c44c58997288a1dd4d48998d0c2a551cba38e0b05ce4d12ba3c98b288a5dcc9388997132a266428396af0eea6a44cc686152a8e3f9cb26841f2bb96806ad9964d132225ac7c590a922de3d54d00947f29a6197cba35131a9a65d9acc6da91331a44c4cc6944524e226344ca97732d5e1dd4b949a911322262c4cc850700ae265c4b5869902a6074cd5b89171f0619dc33c959510aa41ccaa385f323ae4bfccbe86df06ca219c92c955b089e48540e19ad8a26326544cc8365288a1dd4b949271131a265443389990a0e0a6cc9f9448aa8f6adc48b8f830cf242dcaa3597db2fa4cf47b0916f35cd6a46938817b13196636bb99271131a26544cc850706da6e9c4cb898b288a2644b57841b017e1dd4cc6927102f62632cc6d06b0c2e1854ad995471fce5772aa3c98d356e245c48395472c9e5d9ccc69a90a0d75dcc4ca836d2d5e262c20d906b24e226342839ba7260644c49388775132e6adc48b8f83288a19dc33c959524e226344ca97732d5e1dd428389972b263dbc85b97670eaa534c87d98dea2630a6c9f65593a4e22634d5b84a702a626541b698d7017e4e741fd850700ae265ca22896b0d323cecac985f323ae44c497f94a32982496479884bf29e6113c0ad8ea2b74f26541739ba6ad5f265ca22899324e226343bf96af24721a94b36952b266e390a91cc997288a5abcbf189930eae1dfc4398925247267fc8808e4332b22664307877f132e2494938898d132a5114c1793432b5e0fc4be5931b0f1e6004d7190b72ea2505c9bb5959b2b2419ca3c90b736261e3c48456af932e5114cff910113261dfc492875710e649c44c6899513165abc40386a535ba3d7c4539a7b2a565be480291392aba2642b57d271132e51144c987570efe21cc492923933fe44044c689952ee62664b57975f131626644ca850707f60db4c6b80bf26860fc41f5854b0fae4c6c84398ff317a0b84c6f926f29e23a5c231575faebe51e2b57c99924e2262c4cb944513261d5c3bf8873124a48e44c689952ee6264434c96af1332262c4c98997288a1d5c3bf8873124a48e405f9271131a26541fd89910d32141c0bd829b2e7e3bec37a9029356e6a5ab57d47902fe1284b5795b330155abe4c689930efe26643ab8873124a48e4cff96af2b82219c14d9aa2a8f3264c3ab877f10e6249491c99ff28f269b2721c997288a264c3bf89251c8551e64c9877f20ce2494ad788730cf23dbcaca90b725866b8ad36da6d1f061e3cb574e479c8e2652b11c60f131a0a6cccf993e9c8f021472394c0b5ff3834d7f5271a88a49c435289972c466c14d775623ac4649c4a228807331e51e4a72962324e2064ca228997132a68cc4b0860f0d4a1c1c33988a72a5666fcb2e855722b24c5c4c8943d21e24dd4a0d99c1081a4ef2a72d44524e2265c4b0962310ee183c3528807132a264ca72875735ba66eca379b270be268d4b2c95f4a8f36bbc4cb51afb5d226547ec91aeac47588ca3c82b31316015c20f809d306951e6938899728f226444c5819305765974a228775122a3d4435288070ce6229ca95985d36de24248609a7f12466cc478f9888ac4751149389479100e264c439876b2c46265cd6e96f90ab22654b4f898aadf3419c42a90c1364d588e938944513261dac4ca86a513222594b1196f935a20d84b7090671eb56b46a2292710d4a26444b296232df2264c4398807132a265c3ab9add364e6b4430a95930be668d4aa483c72945588e93889912c4643044cb5623a4e251e42aa9445100e2654b11899310e6262c3b59afd29ca0aec0c98f9706da68f44cb875735ba55147ab940f2c6a6c449ac92ef1e8a056c7f79248a8f36bbc4cb5271a4e251e484a89990aaa26644ca83652eb14256cdf8990af0b2f24c04867b284551e64c582bb28f25e144c5965d366d51e64cc899506ca262c15d94792cba3d5aa3cd2711332262cbc28057097626542839479132a266428392712f0a262c02b9095288a5f7c9388285031e065cbc289952c8a38d478b57dfafbe4072a3cd14327c63cd2addd5bb281a459ca9c91d3a3a6413a84ad44513165e1402b9271132a4254befc98b083e0ec4c1a5785932a26641b2927113325e144ca8507085a1554bef5785933226541b2978524e215544cc5465a8ca6092bc2c99924e2265484a94450a0e5e1417083a52aad5e169388997132a42544c5978500a2264c3bf89910d3251144398757075a0ec4c1a916f1df6249491c5873a55a33c49e0963b30e5) (q (ReplayFast.packedGroup 6 0x1834a70584d8d3a1a6cbf991730b6e67ea807d445131602f415d9391131a265c48a8775201e15547c18f6705324022807d445131602f415d900eb25324543ba9026a543465495056af9ed21e7aa22d4452d5e64a4c2655bb9a9a56ea95bd3c1256d6136c2696af288a265c77f977326f26a1c9bc944529365abad43c993350e6674b6c898d30aa262c02b82c30fe2218c3ba9b90a6f36134bb994452d5e265c77f9379333a67fc880955ca6f326349bc99ff22025572bb9d84d2ee651144cb8eff085a262cb5787f113221a64afb9b05131a05fc2509ab71f2a264c25d805735e2592cc3495612d7e41ccb2695b32d8a0564cb48fe72bb965a6cb492731d025e9a7cad5f7288a526cb575b05a88a25ac3f8999d360a40344c9939533fe3e54439875730923b9ca9d88a928166bb440d881d31523cdaafbc997288a26444b596af2bee3bfcc26924d131a4de44c98757124a6bc4bf29bc8a49b265ca228991309a5abccce900d3792264ac26d4452d5e64a4a2296af132e6134cc089930efe4934de4584db09a262ca2296af132e3c0402b9847132225acafb86990fe21dd4d78964b30d23dbc839886b10ea5934ad995611f0623fcdb7865f1226593c9d3980f3211611ec2689971e0251144c8896b2d5e57dc34c898b0eea6bc47b78f831226242cc23886b10ea213c9d382bb36626cecc229181134a3d5492796b5117a230447f58478eea5abca2289912bee6bc47b78f831216244c4b5898b0fe2611c30b98cf2c9e248c15d96af10c6262c20d80bf00ae264434c944536763e2c7aa812734d61b5ccd596db274d3c06a2296af13261dfc9269bc9b5e26f22d82c7870f0a57dcafe584d931a6bbc4cb56afa88a5abcc269b05085a3c02c26c997132a511477f8507309a183c43b97e30eea57048f48995309a183ca2289971dfe21dc938898d0eea5704bf196af086a10cc1fd936d1c8d47a61e29a04afc75114c2688770c1e5dcc4ca89971dfe141cb57934f24e22634bf187752b8247a4cc7927102f62632cc7daa52aae663c4ca8507273a69e4afd598fb31e5ca440488052a423dbc03f96c1259e57ecd5b8f3900aa3cd47859751358a0acc0ac8fff281147a64ca984d0c1e51144cb8eff10ee49c44c696af2fc61dd4ae0934f26ca47a44c887190bea667c8cf9aa534aa26542839a7931a96956d2b972910ca6952bf1c60f269e264cbf1876b249a6004be5878f272961364cb94451dfe49c4b57984d1316401421984352ae6015cc939271132e262cc26841f200b26344ca900528f1613693896af288a265c77f8433086a262cab9898d132a613488495fb1f9e0144a178789330251144cb8eff2d5e57ec79c934f13264e544398925249a6004aca92c30f1e558442f584da88a265c77f899506ca2654a2289971dfe141c9f18997288a3bfc4c8984d24e2262c4c689952d5e51e49a79253354a6cbc30b877500ae25ac34c85072a1a19dc37996bf2b2a6ed49c194431e6e3d0479a9ab7122e129c483964f0956393c8a1550d8c2a185c9299271131a265cb5794451dfe6134a3c87751316015c4c8896b086610d4ab9934f2d8246ccd5b950d2c9e5252d97c995288a265c77f85072aae49c4b57898d0eea5ca4a90807f2bf600d414d930b26c5494e938817b131951e6a3c9444b09b2644b579445132e3bfc4ca8507269e49c44c6836d309a6a94d3c95fb273a1dd44b58993272a1d5c926980124a66cbc7f7878d2a3a5812d52daa513196136938817b13195abe4cb9271131a2654a2296af309a183c43b993102fe1dd477f93792b8241acb948e0710ce6c3a835d93124e226340bf96af132a5dcc3ba96d9288a613443b860f20d6141cae09ba734223cd2c98d445309a21dc3078995132e1dd477f85072b8264c48ec944524e226344cb8eff266e41aa8ecc3c5340964c6bb99271131a2654a2289971dfe141cc26860f10ee1dd4ae09ba73262663c40488051ede3e0c48b91d924e205ec4c651d9b56e6c32c98d271131a2654a2289971dfe5abcc98906ab09b41accc096ae9dff2664352952aa0d749c44c689952d5e265ca2289910d3225ac835860f10ee1c642fa8eff24be467cc26817f2db212ec3ba92ff03ae47644c8906b288a5abcc26899712d61a64aa98f6136d547668ec9adb1e8e3cd4042812d24e22634307829b0d32265ca22952b26f250cac26c99120d61c64a22860f2d5e17d48cf899712d61a6492f8eff309a21dc938898d132a5dcc3ba851b2a560a6cae09ba72c4649c44c689952ee6264434c906b132e511428d860f10ee1dd4a9595c1374e0a6c78c8085023e4014a194f19a0d6183c4c8999f132e511434c9271131a5abc4b595531ec24c0c15d9ae6ac474764d6d9623010a04b4b2e8e4727b60fecb945623932e51143a89271131a183c14d999f2c461dd42fa887712d64c0c79a92ff26c6054cb2780411ed242ccd718f1931ba2024ba65433ae5259749ed55c186da5702835d06b24e22634b5789952ee612843ba898b2866265cd4889910d32511440393292d5a229ca2390c126f26a3cc86972b128a250c20f998d2a9e0c6c7f58e0735fe247c05c95731fa2053427690332f3a2384ba2506b932e6a444c88699288a201c4c596af0eea5ab4453944721824d944a28943083e3fac938898d132e2644d48817b288a201cb5690c120d5) (ReplayFast.packedGroup 6 0x5b7e4cb949b132a264434f896306ca403cb6f9a832e3261dcad995491e824becc61945d0a9a1504b2a94772c52510c51598cc9c4b265c4c9892513226b8434f8963114e403cd39887b1c4a54948b985ef1dfa3ecc73b5567a666559ad70dae1288a2654dc696bf0a9a3bc41b2850727c6357482e85571a1e15546bf85411f2a5574600899123464b244cb900d212633748078c2b2c9e249452b8cad176a56cc64d8fc5304a24543ba9929246e473ca4d86751a9a65b4c0f9b672eb64214c64869d2fe644c467692a92782674ca228f95132a4174b278997124a56cc91b8d4d2d7e155c6878cdd2aba30044c891a3259230ac64d8fc5176a6e342a68ef1304a473ccb6981f36ce42148498365201a141c52b87750aaa64a433a85411afe632434e913119da4aa49e08a35195a5d6c48a949b27c6601c6ae900f1e8617ac7679251118249748b78b1b1a9a2ed4d408bb51fd252cc7b992c535be2caad40d3a52c3256ecbc38d512572420c7288cf1209e3384a9c91671aee627c8a89a812c8e2e7cc5652519d9e3d0ca228f95132a4174b278997124a56cc91b8d4d2d7e155c6878cdd2aba30044c891a3259230ac64d8fc5176a6e342a68ef1304a473ccb6981f36ce42148498365201a141c52b87750aaa64a433a85411afe632434e913119da4aa49e097f3195a5d6c48a949b300e35746b7925119365114615955d239e65b4c0f975b1a9a265ca4d8bb5132a0d9428393e31aba424c66e900f0eaa3c34676944b25522c6c9e092b51ca2413ca9c91671aee5e1cb0c93a51fd252cc8a892c530ae2caa928d2b524a239447b0904f2a72459c6bb97872c324e947f495c92b9e3dccaf3938d03ba6b9ace9d9d3132a54f484893f30b4e219c787944ab3a74ad4728904f2a72459c6bb97872c324e947f494b32b9e579c9af9373017a2c6cce95ae1a88a2654dc696bf0a9a3bc482e98071aba141c2ab8d0f0aaa35fc2a089fb1f2a265c4c8900d06ca424c66e955d201e30ac48a877532523874a4d9ae11a9a3cec30485ef0d3a2ed47d99825239e3e14cb6981f230e265482e98070a0e26441b2900f0db651d499f967f1ec26b9c999955705c20a64c1390fd2c5d461eb148c9b2ca242148c39b6125564f0495a8e51209e54e48b38d772f0e58649d28ced10ee6152db0c9950a0e0d94db0518799365b248ef8fe92b465d6cc4e8cad1fde0224bb2867f230d58a64ca850706ca61dc20282e9009e0d3401e962926664bfc90584b5025e3972898c3a52261632666e94452aba30044c891a3259230acb278997124a56cc64d8fc5176a3bc4c1291cf32da607cdb39085195a5d6c4ca8775122a526c52b98071aba141c687900d06ca424c80798e7331633b495493c131923fa49d296192f0e4ae4728904f2a72459c6bb9b619ada35bca9e909108fa381c9f985a7268a219cdb058c993225b24c6498c49de32f1c5e481e51de1662eb27899506ca141c9f18991201e3d0c2f586db28ea4cfcb3f8f6133166b9c711805526663cd4aab968b03be07741708f31289e6e6291bd6bf0aaa265c4ca8f95325219d43ba891513224174b2789252b6632b448f8a570aae343c2a0854d13f6403cb43900d0cb26e448f8984d246e403c4c88997201a26547ca96bf0aae1dd482e964f124a56cc48f968723e261342aa8659325219d448a949b14ae601c2a0854d0bd65f9cbf987390d7622ec46b88c124ba45bcd439a5705325342bf3d00f132217ac7a1964f132a0d9428393e3300e51d4bf3967f1ec2031c06191851c464ccc79a95572d164f0a91bd2372fe61ce435d88bb11ae4cc4afc85a71dd21e8c43090751dda5b1291bd64f132a4174c038991132e403c91b88c12b3d48de6768659132e4394a22949b2aba30044c891a3259230ac64d8fc5176a265482e98071aba35fcdc683652126337480792370bde28ac9cd98c524c63cfc39c92a51ec222ec58d908512a251949549769239e65b4c0f975b1fd24e94b0c8fc3256a3944827953922ce35dc942908319e23384b238cb1193e568c14c982721fa4dcc80f8ef1379948de4ca83650a0e4f8cc038991201e5114b3f933d24c2662c7b0804f00aa6b9c999955729a60b8422f88bb246e254479890fd350e4c3c9b99020ad8b6a1c7a455b3932a0d94b8c9877080a58a4027834d07360e7c8fb56bfb2222652921c0e724595a1e38f887d2d0d3bc64ca8365353e4e14aef944f3621639e3ba85f5074a639c898d1312aad6136cd593a734ae2184a1b8739276d5f9ebf3900ea0433cd40ef90209f2b265c4c8900d132a0d948078993124a3e542aa855710f61dfcb4788a920ba141ca1b9733300e21649018915309a5fa4d708a2b1de23ecc73b9243078e4baa7cad91113295f9e4c8933f053258ba921c9910bd61b6c99f94752486230cbf35683ad0651da88ec5410a0a4472d82d89d16364b12bd5c2bd2f5557de05e901ea3af16dcd8c56df842e0854b6f58e78c123b1caca98e723ae556aaaed4db36b22e7c9c88b2aa0fb18a4317907ca8cb51947e354fba79a53eacffcd7f22cd4a0e3bf9282ac97155c43b964aa8ff2644b2694372c5e197ca3f554d8aae5532dc8c89510ee1dd4b059a4728ee19bc3049855a38264a433a9594a937064c0ca8f82b50f1c5c38f89a49c2b3854cfd53798cde5dcea1b91c09dff4d7c7a69768a9c3)))) (q (q (ReplayFast.packedGroup 6 0x35fc6ae8997132a0d948498cdd053605ec9f8900f13264f3c43d8925210a480c70e8b1b1a9a6e9cc9f994922823a7c95593c1256a3944827953922ce35dcbc39619274a600c6768ce1272a3a4c3e78bb51ec63eda7b2c99506ca263414d817b327e6524d708f6526e60754d64936305c2038ccd290fc9ecb26541b293e3131a05ec14d993f0a82153472e944f1eca0b84de39b1120b200d4b459a18b5c364fc4ca8365131a12d425381d9356e6b849b19b11268a484c7b4886729a6518cc7c59299fee64a4d2880c7132a0d944c6829b02f6141cb4a82e135916946a228ff7131a69440bd84e12b1664a4268899506ca263414d817b327e6b2417090fd2d164144d8881b501c64d8ad64d93f132a0d94d64898cb4a364444ca51039e8651d49819102b25351147fb898d02f640dad64dac9364a4d12d70d93f36724d129a3d0fd22d55c3e4ca8365131a0a6c0bd970f27f60cac2548e5cb00b480cc0293469fef1dd4a228ff7041a5c341599ae1132e403c48a949b2b16155c8ebd1d70cde64a27fbdae1132e2644aba9ac71fed629e06383212c293fde4cb8991201a6b848078ff70aae629cb1591d7b25219d4bb04ff7840251147fb80c723ad3fdea2294a4a3af52940619660b00b60144c855fda01a57f4a1b91d6b5c351144ca836535c23fdc159820d0a564af4d2884e52b16064497e5a51a88a6b844cb8ff7201e26541b2934f056614ac106970d257a69444c9911d0a0e10d421998532ea64f8cafd94cb21fa153402a9373052264a43ba866f2d1e593cd9690031efe450caab94d3087a110cc2a9abd2ab2433479a8237275638b4a0193bd289e4732d28c92534a13fdea2289971fee6b8427284eb122a1dd4a4d8435086659eabd5c4bf2f553fde7fb8cad132a511482e955d1322468c60092c9132e4034d70934f06ca424c66e900f185610b42838435086635746bf93e321fa46bc64d89150eea3f145da82011cc26b844ca944520ba10d421991af0eea2ed4aae8991234630049648c2b19363f1448a90fd06ca141c9f1842d1afe35747fb8cad201e265cb43900d269e424c66e90e5087e112c22291f12aae0f1c1df83c50786501cc1291cf32da607cdb3975b210a44ac2ab854d0a826e449b2949b22ca6134687933319da4dcc95489a32bce67747f48f35274a6b7cb0c8b2b1f864ad4728904f2a72459c6bb9285210633c467096471962327cad19b0516863b3c77f95f9252d44aea229ae1086a10cc10090fd294939866a68e610aae15342a084d93252526c687867526e644acbb390851c4a473ccb6981f2b9e4aac9e092b51ca2413ca9c91671aee5e1cb0c93a519da5654c2a96032896534c02a94dd00fe596ab01dae1085a1dd49a7968f2c9e265c48a949b0a8215342ab89950a0e40341b2900f2c0617d4c2a956725fd3986a228435086643f4a524e25b68e60945959407366f0aecd9b55cfa7c633744ca975b1fd2573c8a895e71cba3d9421e998728055d9e65692a536ce3b44c0f980932da60948e75855b25219d43ba887730aa1824bb34ff78efe265c4929ae1269e10b4b47512ba2563fdc72e505db5c210b44cb8993124a4d3c48a876d120d6b86a22899535c20834b86852b132e41744538e25132a6b84295905d041a39842ab85410a9a265cb279445041a5c34d398993132a0d9428388a70566403c48a8775211e526c33a866f365a40ac97592769c4b1dd4b475ae1b5c22654a228e25201e265c4c8968706ca141c9f1869f12c6229caae8c0123464b24806909319ba30ac48a87751ea2526c5da9431132e2454d7089951c4a1dd4a4d8f51201e2644b43869f12c6229c80683652c9e247cb6f85550aae15342a084db3252595433a893f24ee250c43093a7350e4cf49318f550bde17d446395591e66495c82693330f161e54c669bbb1f1e5082b6fc99713224034d7088a71c4a2654a2289150eea593c49296df123e526c7a8900f2d0e141c34f896306ca460cdb8924711ea50744ca9445248e58dcb2787752936141c4c8869f12c60d948078215042e13847ba90fd23925eac79c80553066486c9b99375362a40ac99c541da83a4becac5852722de662ca47880f288624fc93b98cd128621847c790d3134a4e9c7a4548f932e264434f8963276a24543ba949b1ea2403cb43900d06ca50dcc1c93a7267a498c2f78f3333f6523cddd933325d5460e4cb8991201a6b8445389150eea247c7a8900f2d0e1a7c4b1908f2caa19d449f894323065114a365183a4ee21848c193a7350e4cf493185ef118e3ccc82698cd1f1e6a0aa18c909120e19d42aa963736e2491c81594313656343ca25893f24ee353458d8c9b27e6250ca328fc5280e473ccb6981f2ca24214c738775205649dc4c8869f12c6229c43d94cf2e66454c94387532a1e1e2c3e685b50c4a6332c73ccad2eb6639ca228555365612ec4ca92472c6e526c28389910d3e258c1b2900f042a085c2708f7521fa4724bd580553066486c9b9937526725612c73d41d25f6562c6ae852731ce45bc15d82ab2bce3bfc676933f16563fa495493a536c24b149e09619313a4ad4bc395a31aee327c658964719c233c48418d511ac635cc7dc90991f9a3f0496d92d7307a64f45cf829b22da0534bb890af25d65ebcad05339a6723da472e8f452286534c8b787a3267e43d2d41d0d31e91) (ReplayFast.packedGroup 6 0x2634487874331563b92aa6cee51a9945aea22946cb76b51147fb898d2eba10d421990fd21b20af4c948991132e55d46ae842d1afe05ec14d993f201e4e5c431955d17424e445958fbd239e4a6c6158c9b1f8a65b4c0f965127e26ed49b18dfb042e4c3c7b4916b2a9a627cd0585412c96343c6a6927719da4fac5da98d3313a568c64f9865326e63bc9e092b51ca2413ca9c91671aee5e1cb0c93a53362336c40b8ed731553b96226844526096ed64c69363006a57ea9cbcff7260d45b64c98d5d132e26448b69397040633b499f9bb512d61d5c772524b89ba136493a575d8eea5d742ab9929201e218c92592770ff649b4c9494452eba155c83b88630aaa403cadd964d2f8e32b4c5d92b324ee492cb258ced2aba3fdc5d0898d27222cac7de91cf253630ac64d8fc502f60a6cc9f89970a8215349f884cf0a4214ac6ae996d303e5944bad95771ed2038c06e9a0b16362d0496395a3193e64dcc3f8917356e64b40ea81d92d26067423194d3297248b4ba0592d922e64b2c3fcd4d01ba2d04656975b0ff6218c6878d7f315661fc40b88151d962ed466d8cff2282520aabbd077193664a4a22975d0aae218c2aa900f2b765934be38cad185655747fb8ba1131a4e445958fbd239e14accb6981f2eb64a6c7e296511aba1484c0392772496592c676817b053664fc4cb8d0f0a8215349f8936303aa076cabb95e71d4a4aa4cb9899110c649dc3fc8959112a243c914962726fa582c76c97612fe6197c3299475306d65ce6a693c132e6245c90459739a9a1fec6768863193635fc7de8bb531a66274cb98c9f1962591c9719619276949b6284926ca7d733f467f93eb108a20547a29ab7122e540aaddd929201e5d742ab886324ee1fec92595bb288a55747fb8ba1131a4e445958fbd239e4a6c615907719363f1486c82b332da607cb28817b26e664a4807975d0aae218c93b924b0aaa592c67698bb132e343c2a0854d27e21484af3947f195a5d6c752935f1ed2682cc3f89172fb6103cb49992cafb75114bae85571a1e64a42aa907710c64d7c7b49a0b201e592c676854d1fee26340bd93730a821484af3955d17424e445958fbd239e4a6c6158c9b1f8a4364159996d303e59444cb947f195a5d6c75293f1249649dcc3f98bb122e263401a817b32725f6cc969129261e06d40de81bb2b864144bc591f6ab771424936522dab8648b2c3fcd4d0ff6218c6bf8fbd3156205c40a8bb519b633fcc698fe925526274cb993a52782327cb0c8cb130fe56ea9afd4452eba15347fb898d02f64dcc2a085212bce55745d0939116563ef48e7929b185641dc64d8fc521b20acccb6981f2ca2265ca3f8cad2eb63a944c89929201e155c43192770ff6492c2aa964b19da0a6c6878d7f27e24d8c0ec957726be4aa45da98d3313a65cc64f8cb12c8e4b8cb0c8fc31f7a634cc4e9973193e32c4b238d5d16366ebcc1e8ce319e2420c94292b92dca4b6c96b8cdb289e439a9dad5bb2f0e354495c90831ca233c48278ce12a72336c8b388171aee3ba48a0547f8a42601c80785570aaa0acc4c8968722de64a443192770ffa1fe42a0854d1fee263414d817b10f65f1cd80947f0d3622ac32f861b276a44dcb8d936524c6244c9d38f4b24765a4c40a974126c541dec5d94451fee26340bd829b327e265cbae85570a821534c94900f20ee405c256984b35d2406c7f08f3b01864c3c86c93f51fae3c6c15981bd03760bc417298a508ea2644d06950530b25a4caba8f5d24da103c30691f72ec242dc84f58bb932e5114bae85570aaa64a47fb898d201e264c492887b1eba1824306964d216e4364b8d916f05662644aba968726ca218cbb089133176492c34d865f24c6601c284926caebb511480799292f361feca3696ccb0f324946b68d6f2122429423e87d50b6a103cc3c975cb1f726443f898fb35e217d4a3f501ba0ee406aa82c4552a0964a63ba99292116031c06195faa1175114845992909a615042a695ad1fee26340bd93732e1e26541b2898d053605ecd708e5d354a110cca454839f7a634cc4e8cad1a1e264460095a331224aac9e092b51ca2413ca9c91671aee5e1cb0c980319c26ea4a41508bb252422c06180c72bf5422ea228ff7131a05ec81b55adb252265c7fb8993124a56b484580c7018657eaad6d34f132a0d944c6829b02f6155426995ad327e4f8cd5b93451e6a6526224930f29ce57ea845d4451fee26340bd9036b25364a484584db09aa51142ab85410a9a265c4ca83651fee263414d817b201e64fcca493e3371a3d94d708eb9078639741709a572c9a43f4ac3968b029a65ecd8898b101c6500c2279304b4af5114c94854d0a823fdc4c6817b053615542ab908b09aa65244cb899506ca4f8cdc69ae11eca3ae472e94d30786229c9b284db201e4364a45916f05662644b43896334ae18243069447132268dc8bd5447aab23d54a3f967f101e1b5ca239aa724ed695e159899129a60f0c1b28ff7131a0a6c8079a572b0e55647aa967f0dbe4e9ca01891310ca113c22b98ab26096e36a228ff7131a0a6c0bd900f132621ec4929b8d2406593486c948b22de0accdde5b8d931a05ec7af9a1d356e6c32845d92913f626548459445132a6e34c948ff7099e3d94a228c2b2aba3fdc5d0898d27222cac7de91cf0a5665b4c0f8f853252133c2ab8d0f0aaa)) (q (ReplayFast.packedGroup 6 0x62745da98d2a6e75d744cc9445131a4dcc9a78997272e690c80a87fb30da07d43559727273e5a3c4629682b4875d744cc93971296265c9b9934f348626429cfc491273d58c64a5869f12c658c29cbc775288a5d744cc898d132e26549cb93dd257a6604159909319ba4dcc9a78b9f18562454a2699cd1ea21244243939f1e4e3964be99373288a30acbae898d173e4d3c4cb8cdd132a424c9cb93dd33022664ce68f5109224e7c48a944d305a21eca6786750cde5a048b99aad2056425cabf96c72896629c07994dcafa710bc92391bb21fa5f4cd968055314e425c7bf80f501e603b4117823b20b249acadf9a3a9ea3343c4cc8f51176a526467694db34e65a3c8478cad124619d4337914b20565c9c93b895b10c23f1c7d595e11ef253148ff981f2ca6624484292ad22cf4e94b0c8fc322cd673606583fb06c25bb4ce653dd932a4e5cbae899926e64d3c4cb899112c65c9c4c68811101e51dccfc9b7127b94e5ea22898d26e64d3c4cb8993124a5a3cbae8491272e26440fa939ea72f4d3c48a9862ae2b0b9ca6f5373aeba26649b989972e2a1fecaba8991272e5b34cc05397a72e265cb8a975d13325114aba899105661fec4c995d124f53a3e8b99524ae2b5d744cc8997114e4dcc9cb898d132a5c547478811101e45cc48a877528ee24249ee82b333024af470a8f3900aa40acb68956e9d1f5c544ca909319ba5d749b98997293233b44cc88a71a1e4e5c5cf94db131a51146159727300e258c4af895b13220acccc092bd2e86326c7a8877524ee2ed44308e8f2bc23f147e38fab298a47fcc0f965323be421495593a52c323f0c9e5975d132e51144cc88a72e4e258c4c882b3272e574493d53cba2ce68ec9e5963f24f54f2eb1b8991056659149e59a409c2b203c40896ff2c8a3b040af8e14a7bb5d744cc88a71022263440791730eea2454484892327ba6dbc7a889910d3e258c806914b1ffa5adc2d19a2d29de67eca1b9839350e3fec4d293a7222a498c3489bbaa9df262cd6f955ca63b5d744cc8811101e45ccb3b899535d24c7420282e929de12ec188849f2ef65b5c4c882b333024af4be9815f2dfe168cb82860d363153bebae89991022203c8b988a7211d5dee1a6977aadaf26544cc88a70d3e258cd6796b72dad68eea22975d1332229cb938963131a1dd4687949919da424c6158b9f29b62644cc092771f8e5314c0f8c9b12b6257c7a888612bc22ed47d591ff23be4e94b0c8e8f1f8a594c84292ab1f86459c25d96373476327c6568cb1122a0acc7b9964719c233c484194ef12126684b1f805530660c84c538d5d313e5614aa58f69250a4ad4a0990730f4635dc9bc8739251e3534b39904eb34358dc4c892bd334159ce6a89673251953be4c689151332256c4af88a7123e23d445f8ffb1aba35bc94292b51aee4a3c827928d1f7235cc6b18d511a9a19644a488bb0f2a53bad1dc991056668ec8a180552795459eb9389991afe5a3c46288bf1aba35bc95a9135209e4a348b38d772f0e353499695350d564e6ab8ad75d1332265c453898d13262494b8a8811101e45cca925715aeba265ca228999132657449cb88a72e4e258c4c882b324f555764c580bd1fce4b529b9c98d2eba2664a2280cb26e6265c45396ed262640529b9d44501964e5c4c6975d133226549b9955d132e4af4b76971529f55576bae89992aba229c4cb555d93225d744ca937336e2263484786752296265a9b9d75d13324dcc4538996a6e7264c4ca836107f651140659397131a5d744cc9373257a499caae8559248e4c4ca4e971523a2404420a8997124a549433a866f357e3abca089640a6e7264c4c689152eba26444cb9863a29640344928ebf0cea618a807c66f2ca9617e4c5841730bd4e8e06593c91e623e449d151d399c233c48418d51277e50348b3928d23a55576d398996a34f469c74955898196262c15d805708365622a4ec29529395c561049714a933266440388a729314e5e0ca8193131a24543ba8f83132d64a6a1b98f2a56f4aa495b4ff7a51a413abaec7752eb943deb8390f6aebb5d74a228ff7131a0a6c0bd99290566402406380c32bf564a6c94939710c65114aae8ff7174226349c88b2b1f7a473c94d8c2b19363f14cb6981f2ca22644bae934f053605ec9f8900f327e10b421a84331afe265c6ae90fd2aea4dcc86c962f24960af4dda81d903a62ed4c69989d2b46327cc32993722d6343c9509037132225acc7d5037a06e63bc2a084e324ee1fe47728d4d27824b8c6768d0f19363ef4c69989d2b46327cc0a8d7f1802264481c928316363bcc99f9879256a3944827953922ce35dcbc39619274a66c48b18cdb327a51a4de098c0a5c732b465892e3261e52acafd95591c6e38e4af55037886a10cc87e898d02f640da950d16b1a1e5114aae8ff7174226349c88b2b1f7a473c94d8c2b272e326c7e2996d303e59449f8975d086a10cc87e9bb5176a634cc4e95a3193e6194c9b817b053664fc0e99815201e2644b1789972d0e64a4aba8d5d085a35fc4318c01269e264c749887b26762494950920322824d1cb25936528be40e4b8d928319da353458d8ef3122661ccbf48ce312ba64bcbb4993ca68f51147fb898d0536403c4c8817b2eba10d421990fd2c5e10b46bf934f268e45b401a954ca5c7627c7b992b52c8e394497193989dcb) (q (ReplayFast.packedGroup 6 0x265ca4c9981299e3d7c49288a7288a0acc14d817b2916425c14893292cee203c747993f356e4fb480382f1345a5c24b5395592516143c28a841d06720cec11d93fca6535114b189373053605ec15982912eba2664a458995132e52644539b07266a4ca4abf803500aa584c19a8331066e4324b98557fac620824bae89992e5a6c1c9b989950eea265ccc094cf1ebe2494453829b02f65ce4abf93e31d1e6472d83d373053605ecbae89991326265c4539b070ff6599c80a5b07b60e5d744c989991d9602f4b269a1d13153b2eb18944505664dcc0bd927aaccf5744a455b07aeba265c4ca93731332264c7af8925114e0a6c0bd9b07017a5934ae8898b1c9220444078e8f327e6adc9f6900705ce599ad83d4452c624dcc159817b24f55a9eda996a734595cb6b18944526e605ecb96563193225d744cc899712c6229c34f9373053658c48f597272d72265428f880f0eea6c1c7658085078a4fccaad955729a60b848ba957501c643f479e814d35364c1448b99332d8155d6bae8991132e55d49b98999114e58c44ca8ed1360e3b2c042869f12c65ae48f5851f078a556caab94d322ea2e841708943128a51149f18e0d2aba5a1c9f984070802574c7a1949919da1dd48499acf1a9a337414d93f1185635748e7974103aa5a1424990911f7a65b4c0f9b371a1e326ca228c2b1322468c6008ba129b64b247e29651210a4aa49e0975d176a61b4ad18c9f23be4e94b0c97871aee605cdd48d62ad0b5114b425741a6e61284aba84bb2eba26444cb8999114e58c44ca8ed1360e3b2c042869f12c65ae48f5851f078a556caab94d322ea4f8c706955d2d0e1dd4b93880f1022251414d817b26c6481c7b4974131560564cd588f133966a6ca1b9b0136326eec83e51cf9aba6c1c64d9445185626448d18c012eba265caba93731332229cb1889951da23b2c042869f12c65ae48f5851f078a556caab94d322ea2e84a6d92c91f8a250c4a293e31c1a5574b4393f3080e10047a187752932343cd678d4d19ba0a6c9f88d7f176a4f148e7996d303e59448429b3903aa4f1c84892b723be568c7d5989ca78f51146158991234630045d094db25923f14b2890852eba4f1c15e9397214a568c7e55b39aeba26644cb88a7132258c466e9b071936511461591a318024dcc4ca8ed11d96021434f89632d7247ac28f83c52ab6555ca6991751742536c9648fc5278a473ccb6981f2ca242146bf94991a1e6b3c6a6817b27e26ce46b692b723be61b4ad15091a9a626446b69091214a113c22b841d1d4e4c1489483b933563e047aa871724bd3f2e8ef92b6b75335448418cf119c26ea47e55175922a45d48a54ecbb60e326caba93732eba26644cb88a7132258c44ca8ed10eea5264687869f12c65ae48f5851f27c66b3c6a68945128633748d18c01288a0a6c0bd8c2b26063b2caba93732eba26644cb88a7132258c4768877512c65c9c40788110d3e5ae48f5851f27c625144a1817b201a2454a3b917309766dbc48494ef124650dcc1c99fb274e6a1cddd92629d972e84c9f93f529b6627c0a99ab733e64b248598f5f1afe3f144838cad278a593c8e78ecb29dd6c1eaba93732eba26644cb88a7132258c44ca877512c65c9c40788110d3e5ae48f5851f27c60a6c0bd8041080a6c1cde3807f263a51dc8dd8f3922953b46bae899913221a7c4cb88a712c65ae4b1891eb0a3e4f8caba9373132a5c9cd67829b02f60fecdb8885127e64c7c7688811101e2124426885328ee6f1c9fa80411ed23d140a99ab72166129c2559425120e62aca11964f29a63e9cd6f9589245e1d241e183bf22b64e3477591031e6d3b2ecb68ecb303e4a94bad90851fd2357495b4ed1aeba52644cb4ecb932232f465f8ecb1da253543f49a87319951664ca808528964fcca2c9738aaeb5d744cc8991132e55d44c9899127f6265caaa876d232a326cbae899912c6229c655869f23463004a229373053605ec9f88c2b132a33748f5913d2e4e5ae428f8d4d1ebe5264d168ced2126618c5d0993f356e536c79a9449200e4b247a1886707f6555c7e28d0f1f8e4a948e7908532da4aa4c0f93c11d3e4e94b0c8e932eba265c4c9899130c62e845da8faa9d276274ad18e9319c233c48418d51277e5034a7b94d31ada424422b936ea9ef605c6ae8d62b02f55c4c0b58639332229c48a9862aaab5d744cc957526e60104bae899912c6229c34f8995080a47acb5c851f2aaa53dc1c48f5f202e3a64ad38fa5122a618add4cc0113222cacdd44fbda9b6473c7de8b2b02f60aecaf69ad4a7f7264cbae899913221a7ca229373053605ec9f88789132e229c4b189252c6247acb9396b9132a147c7af93fb13264dccbae8999132e264445389631ebe1a7c8f5851f2c622654b5c829b02f60fecafe975d1332265c453899313222454c3155fdb27e6adca2453fb9a1e5264d168ced21264fecbae8999114e258cb93880f102224943c49373288a5a3cc31917309261a0ca2d95fd13154fee9fd9ab7361a3d0c8e9849328b6262c43d9804a3a75d744c8899912c644f46a6963119ba264c8ca8cab1936511461591a318022e84a6d92c91f8a4a9484292a9278235fc9e291cf32da607c74f93a52c32474cc36d3c5176a2e847d5989ca3a7568c74991d2b487336c74f52b799da424c95b5397a8b62cac5d08fbd27e2) (ReplayFast.packedGroup 6 0xb8474154afa95e389c9e4917f1e6954c6bae81fd2a6161869e49860ab0339a411059d78c1e40e2b32c5452cc945863b5899522c2183cb3b8e49345d52260fa9488a6834d04ceb57b583fa5ed2a56cbed32a652b488d4f91864a0c8c9e492ef1f2201f4ac059b7913a66daa15c325032e50aa964d2c92536468c5f692929d9b26342509454a35b14248d65a6f819669bac8ad799327e263adcac08906ca1434dca4e679cce6452c37c867289650ecc375841932a0fec7d452ad83ce4ab2860d0c1292168563b5886134296086bca93f919da6082baed75d131d54561569514b11b6234bfd9841311567fe48b891529cd57a694691972bd267fac10d8211d9a33b466d8995274a4a64c098fc8a1c75d744c7582199b6477c9fc8cdb132a4e9494c982121c558ee85996a127114686c698e70a6e312840ab937127a55dce43b9772ae5b21cc3b588630fe221729bdc9990aaa0a649bd82012e5961f6676909330f95cb6b968288a5ab262c05e92d4b4df02f4b269a6f1315600ec0191a12c755c463fd9710abcf096caf352ad83be3cd2899d1331aba4ab27dcd88b1da65df2947c9251d1d4ab695692b9251e3ee482755e9abd24fa27dcd28d1f7235ccaf492dca2fb0acc8be965d2e0157a6af48d4c9f633dac7d859e982f667a2c8bd89127f24214c458cf12c76645cadb5083a12633b49fc9891210539c6c758e711d6661ea769ced322a26032823cc03132242c49645083af2a622c84158819a9a424c6768fd33101420eb0c8cf11f86420c8238f6cab6f420c7e19285257244d4827928d232e56dccff57fba1da5fea7b6cd4d1ed94aae95596f52fe955c6bc395711fed620667890831edb44cc7b68e513102413a8d3ccab234d3fde89a91971fed6206a9c99ff1aba4fa2b23d3f92c8e6202a22d093255567a60ca99e91319411e94292b91ca2413ca9c95e9232d475e3ba91d6abe70de40ff95f29d8326647609046b68f263cdac9b46a51f35e494759ff9af267fa7dccd791f71465e6bb99fea55b354c6b1586599426192728cd7f1ca144d66bf91349d4b3a9495657f5afea4ab2842d08525594aa675292a8a5575fd4955589db13a465a737d64719c56be6d7c8988ab8b571473756a9ad526e4a953d2a71315483e907898ca9c31ddca705b97b72e263a7b8cf71132547166fe91c4ab8b3d64ae253cfb6aa4f3a7aec5571eb93d667ac898eb717263c5da9b8aaf2b33b484993a49cdf39bc9f89794b7174fc4dc5577999da5de280ac999202a479aa45c999113a479ad45c15d3515405652a91e2abcf3b4caf35373a7e22632cb8c2bd32e13f4e67690932159678e3b699e2ae3b1db4b8e582b8cf21de448053d5912a265a9f3d09330056a2e0a89a8ab6db6db49f354ada95a4f529a5ce07269562165f68b9f18024b2c4c8898d310a5362aa0c6512a814d2e4c88e0f26962794c15535d93220acc0fa935cabcf4544cc395e6aa8319bcce556a98aae5aa288fc4a708c611a474384711e694676c51815d2339483e14b817b241d5846b319610af2b2fb45cf8fc717ea2634bca8fbf223d5bae02a93c8a23f5cf4a568bed223e5cf49ead3d52dd5403e48a900f211d5aa6b2e9700b02733c48a8988ab6bb0a5cdae5b21abb23cd2823cec50d66411abb8d1472c89665e216898d332e5dc474384a102ae14241008189052e6c829f7d8331e69521e7f494871da64544c06973cb07b645cc1e8bed27de604cb5493412cd2550288dd95322363f4a8d3d1a719c16c1ec03852b22455cb61b88373298d605e6bb9816b2cb2444cb2575daeba2664b9688a7132d5cb6b96975d13326c1c9b9829b02f64054748948aac630bcc87e5b07aeba2664d8388a7132d6c1ed839631288a52648469373132a0acc14d817b2eba266495e80952dba0a4406394592cee5f3470a93f30a5a1494200840701c64992a2cd6dd2c626c1c9b99499211a265c3ba82b32eba2664a2c972702be601c4b191f8adbb58c4a4c8995360e4dcc84680950eea0acc0bd975d13320824a2c96772f9a4fcc2968525047a5b72a4cd75d133252644538996a9335cb4d839373132a58c4159829b02f65d744cc9499017a031c061964d1316561ca678e15352a64fcb3b964d27da401c17882e7345a5c24945850f0a2a41cc20e90452d26219c9b180df2455533eb189b072e5a5264b269373132a5d744cc9445017a262cac38b2b0186031ca678cad0eea3374687829b02f630acb9392772896697cc038865163668744cb89992e4e258c601895b12be601c8498ced36b21dd4159817b27e22ed4da198251ee653147bc981f254a4214954988f1c0a057c104979d26ca5da4cc2989122cd623e3ba97392c8a623cb479537211d6876c9f9a1d02be0824bee9aa529bd68761599739352a623a70ac80f10221dd448a947722e638544845499a6e65114b18817b056649eaa67d72d360e4dcc4ca8775288a58c4159829b02f65d744cc8997114e2494cc094cf2932025404283c5343a5934148820928b259dc40797cd27e63a3c296852504621004203969324d603bc9b15499ae5a6c1cb18975d132a265ca4c998110f626649b98775299e3d7c49288a7053605ec84b964d2ba25964724880f1d1e64fcd5b93ed200e512417882e72e1248ac28785152516107406f9264a12f5d744cc972d360e4dcc4ca87752c62))))) (q (q (q (ReplayFast.packedGroup 6 0xc8402a958521ea0a64c818915148a4bb2c81c9930336515c9fb898f09760154b0a89152b0a3da4c815861a1fa5ce4c3053a986ce0d8ca63975d05320224bda90fd2e72491c28d944b1dee553c957898b287e0aec83f93a929a20eacbe89633132e4d3c458944f24de22bcab0846528060864ae35207aa9e537287cd0f9240d6106b26860f294952de9188e272bb652da769d1df1da63fa29b9cbed26e53b4e76996e8ada7032c18b80370322486a81fd03f13121dd4b69898d28da6104bae820105324e1c4c5850933ca055c9ef89972b4a5524b0b87fb131e5aa47e4899125e651ec4c9939d2bf6614474a911eb0a32624bae82010a125b4c4c699e50aae0ddc4c9939d30a21484afd8413019605ec8af82ab057a0a640ab95a531ae65d4b4d93cd2d16609c9f681c303820bc4dd8561793125d742848557040240fc1bb89972c2e5b4c4c6815733ca1dd4b30898f273a67fcd65547bb2ae51eab69d46d207e6bbc4cb546d931251b44c75717931251b44c75841931226541fd975d0532022406595a9040214341b692312bb661047428e271e6940fe4c4975d04020a64065903f132a0db428683fb1d360224ad4971730823914b69503fa07e10dc21c898f0aae262410083772f2e264cdc3831d0196658c1ff991f08260a64a3681932d1a12eccce938d131a6dec24d81d9273a4e8c9d8503faf2e264c18e898904020a64065855706ee40fc209991f2f36263cb46999d33365ec489a579ba8da263abcbc98f13125d74a3685572f2e26242ab9643132251b4216979b1d2a265abcbd997085a5e6cc2e8996b70f10b481f5b6d84a66db44c8538793124e1ccb0898ea70f265c9c385090aae08041bb961701aa1dd44c782bb370e457a9c3d46d131d6e1e0bd93d1131952b6c7594acb393266496e99c8b3ff0a64cff4e05932e38147009b87131a4e1c920899918565e5cdc3898d1312681cbf89309300e5d744c68c2b340e641c4cc889703fa6a848e18991221a54c4289966502960a6c7028e01270e39544c7917d1f920accbd5848f09025ddc890920705e2650481257f1985626644c49a07112e2634bae81fd3542470c4c899072fe2052c14d8e051c024e1c79e92412dde443c8f5902b21961bec9848e55131e4be425d82b309025c14be092f6af2f26243ba88a72eba263c0fe814b1f925e5c4c481fd133230acb059aa1336d5e5ed6189950ff65ef44c8948d2f2e5c040af82b335ce6a5498199ed0a3e6d4c4c4975d131a052c0fe90dd1c0a38046fe829b2a7e30ac4c7938702be0accd7381d5291a4c0c0ec9ac3132a218c3fd877524825c04c579867376655a448b85510a8e0f9cbeb92f7358a6d8c9215b53b6a63ab4178860f238e595c1f783f121ed67b6615886313321fec3ba98af2f7a26444c788a7248267b4d5886fd2ad26eb475682f12cae499c1f7964f2e0e47bacdbc6fb336d4c266158999112e26240fe9aa1238626440a58e051c024e1c984898ea387470c4cc5a07aeba07f44c6829b1c0a38049c38999185610c4d039ac31322265496e86b12f426bcc0419370b70f263c615935503fa26240a78299132e5bc4dc39aeea21f266440886b923cd470e96e91c2a38f1fecb665907932e26644ca8897320e262c8e389910ff6443cc50898eb20f26544cc88971e7a1fecc839a5b21e62644b21898ea1e726548798eef339d4776bae82990112477428d8e64a3bb477444e975d05320224d2492dd04063fd4bae898f2a82064402a91dd053202247318e5b2432593c8d84ff58a3e3fd2aa0c9972b025d7414c851b0112055411082631cb6398c9e482e1176a477444e898f2a826b9c9919668aa8322740bd898d2a822444b2a9b48a3bb2ed44c795812eba0a6404481550a365bc41108e631cda396c13191dd114e265a8eed1dd2eba0a64b7881f50406263c96e8055032240ec90c90b322de0aecb3f964f24c6262c4cb865f0bde5d5c48351dda7920b842308997122e59a4d73819523b959a6bae8bed1ed659a40fa8c012f5a3ec4615981f253a080c14c808934923d1496e82bb2cfe262c5958ff50bea17acda39b49103233b4b64938b2e365c7c66e981321265cf4db38c9b1a1e645a974d2e910224052ac0dadf131d396e72f8e5b04416b7e96e9adf1312022428d95812c9e265c45394b53392203c4088f6f236556064c482992b02262c02b93550a3626240448e6320b654cc4f49210a96b26249aa82990402399282dce5b20b55c7e0448e652b524f24b5c91232e3d416e9aa8e5f0a3608829aad75d13116b7e25d95811316064cd6f558193125d740448299132e146c7318e65114e56044c6815102f6088472f827535cd56063588719053256047318e6525ba09ecc148275101e20449aa905b3396197ca5a505bb3f6440482d54b582b252d2ac0c24d03ea089ac8bd71d195a3574c8b4e639cc6560296ec963132d4fa67158e2f25c1453ea6994de9d574f24b78553fa79254fc79857abaf563aacb1957c5af8a0d4c8a755e9a4ee5c4497894dea6e752b49b9911aa26b032c15582bd2fae5a6a70dc299131a4e1c70d5285ab2e263ac87d90f2f2a58648d3987d1f864a1295cc1f51e0d653e7088e0d32be653a942d285257244d4af4904e9f9300ec0eb920eb02726541fd94dca3475d748d15299aeba265474191a3b5860b849e4517f932a) (ReplayFast.packedGroup 6 0x534c17093c9299667fc8ae8915291a45cca9287b525d967fe79c876b053267fc7ad92ed0f6a241ad21d52133fa690c7e4942510223ce4c198f5b201d5096b22900f122a45cc9a78f5b1206118c2d187b52849416e05e964d21fa262c1708e492601690e14c935501125ed428d8f353486416c7319664ac2b201cb0a4fc99f922632b0ac9932c2a07f48f281ff1cf61fec4ca89890532022482d935536ca147c7319664b6cb264cb0a91e51cf64d7496e87fb132a262414c8089040620449aa9679291a47aab32c4bb0326591402a9218ac2b1fec4ca935513120a64b784e7ba6aa1fec4ca898901120a6473d961526aa1fec4ca898923ca0a64b7887fb132a26347e490072cca264c25d8193011259dc0fe81ff04366d948e4923105e642f4b758401330e097471d90f936b539ee28d8220a1f31074b49d69321f1558ecb39562add726540448993200e3cd491990bd2dd639eacb3c9930976659ab0ad3551326262414c87fb132a022440891e5291a12ec40796792cee58dcb789a850a365ed4d1690fd040607d40ff93c91322472479c983300aa58543ba99ff25ba453479a95851ed24eec7a190f52ec952363fd89951eb6146c79c82232c6e4f228f2d1e5114e265a8f2c7751022203c4c482990ff62654b3b91e50a36403ccfc99ff216626348d1930b2aad4796408880f26aa1fec4ca8989132659dc48091731ede26348f2948d13224b74d618995078a2634a26898901120a649aa820303fa693cd3282212466219c203840104ba099471d98b129a662ac90781d92d263c0c9c68ea7077658c483451e59022203c4c49173131a3f243fd89951326479410181f513224b748ee9a4f345a3cd28f2c7fb132a4d54d618988b48726248ee935c9d570a644ca917f1d553a969e2938ab5ab45bc38c9ad4a553264c8ca8cab193633b4bad92a91d4a424cd2155dfabbe263aaedd75d2bb6479428f952e9ceb576c73a91e4a72746b44c693931c3560264cc88a7132d441e883944e9f0f3e1c4cc54078402266410181f51f0e4052b99ce851f514e16a5b8fa8abbf577c4c493f1131a4d549c29a9f1792265cb9989952e86022480389150eea3e0c33a866f0cf6501c4cb95df13125ccc3ba93f1131a2454a4d9aef132a146c14c9385353e5c5417393e3268a56fc4cc9b4930dd501ea0398092f0a4da478888671322478c4cc88a7209a6a6ab99c9972e66577c9f8898d2877262414c89150eea6bbc4318f83293619d43378fb52ec250ec4c582bb29424024a51db4913314b564c5811f25a95cceb9995df27e22634847903f1332229c4cb5733a07e2664b9988a7132d5cce81f89992bbe4d544c4829927e2263406592b913224b74337867520562f2433e867b0ce62f1c8a29733229a479c28f83ef1d8e3cfc3c282032d1e528ca64964f27124d54aef898905325b4c0a795a5132e501cb8d9a92ada7577c4c493f1131a5b4c9d194073526694c4cb5389a7124f5c3d79682abb7266410181f522463e1e96e8990a7af1dcc48a899327ae4e247c38f111ee20d54c0454c9836606eca6454a3932a022428d94a31d06576cd5954a18ce63d9cafb5457900e2662b8ad7151329478e4ca850d06ca48c2820d2dd208157de14c95f6a08341048f155dfabbe515c3fd9ac6a8af515c4c44f03881e3c0aaefc9892bbe064c14c94a12bbe666481f9aeb132d6666ccc89932bbe4fc44c6934b269e6444b269b94b22364449a582992bbe064c45a88b328726e52c88c99932220804b318994a9432644a50965d26ad598ecce94a4b72b61a4a2b534bb332264c25d93550532577c0c993f1131a2f245e3934b017a5934b2e898b372a26648cc92dd23ce080cb31925510aa215c78f81bb20e621f47949b5721a259ec4a098b513294d2eccc89932bbe4fc44c69385353e5ccc1009961294a262ccce89950112401c286836524621dd4a2558b581125ed2dcad64d270a6a7c3ba986910ae26544339b94ae67266496e9312b333577cccc95df207e032c4cc92dd2626229c4cb5999aba266644cc92dd2626577c45a88b32e66262ca1398b528ad6666ae8820132c26664a525313a3ce67249895aeb9332229cc1496ad2b2d577eaef9aeaa3c326648f291e104064d2ad75c98935d6264cc2d841f1315616e2aa89990ab2471ca2b5aeb8926264cd7592e730b6262a9a5d80725ba4d2ad75daeb0ab215544cc82f305e2265ca0388a7305226244cc93550532020c9b491ab1322391496e919925aa479c28f96632b4a49dc0a790fd27b56bae2aa89990ff6515c4c4585b8ab21dd42aa89992e22515c4c455df8aaa26644c495df101e515cc2d8996abbf15544cc93f1131a262414c8997114e4a3cc2e8ec51d7e2044d4d95d129122642a2bda9f132a4e14803975d01120a645e48bc70a365ed4d63906128ae5374aab934510ce0d9cadf83632e72531c87e898f2bbe0794d7589930ed649dc7cf92af131661ac15d899129a24b74a4593a8b5d75d7414c899501125ed428d9a9f270a401ca2b955706c6263c87e9739358e0c84b0a9aeb25aa6a7c4ca8089270a418428d90072aae56fc3ba95e8a8af2654bae80892e860a64bda94d305c20b9c87e94071e8661840cd945732064fdc4ca975d05320224bda82e105ce501c7a190fd29a65d0c3b58fef122a4bb2c81c19b28ae4fdc4c789930976)) (q (ReplayFast.packedGroup 6 0x6674c2e89929df326444c585eb1df2497acbcd4e932f148864c69303241d67a64c499e92bed5c464c4971104024884b66964d34e2139ca52898eb4e342acd38898905322654ad4808924425b34c2f88b5116650dc4c5964d04026b0c4c689150eea1424b009a85270a219c957999333fa41fc4c490ab053269c44ca95a90a12022410087753586263448a92212d9a5934c2f88b5116650dc4c59a85270a219ccc981212f0141fe911907f131269c428493e2a0ff3cd470f907f131d664e04494d305ce1e7ccc995eea70b26540449384b0bf42acd38971130be262414c89952b52022491096cd2c9a1dd41009ac3131a1424847898f1ece5cecc3794b71f5148868559a7130be26244ca820135862634499900ead9b69c44ca90ab13120224b8882992f6a56a410085090eea553cb6690fd2442389c92295d91e6a5cccb9d8e171fb15c4610087752156617c4c49a71132a6b0c4c68673211e24cc45988b52ac2553c14c83652156265404485091cca3ea4b2e94b6ad9b26544c4837b05c23ea2860c98d00764822d38d03f0eea2624d38898b017a08044cb90c12d9a5c44dae898eae232634a50898ead9b617c4538989211e263c9c8898ca8db52944c75a71b4e21feca3696cca7274e4c4c65a718ff6183c81f9868b0bf617c4c59a71132a40fc3ba9710b4e32624d38898f26aa1434c2f898b2e1a2644b3885550112677c4c984bb35be064c14c8365207e0804b2e96792c02457ccb8899702b20aaccf390c5339645847c993df13193e4e4c886b10e323e4c30790c725ba67ec40885ef10b6497c43e886f0dde09a47a696e2b3f72644cfd9b011e66432c31493812322497cddd826932a2079ca275161ace2677c4c9965d2e1a0d944c8898f05326b7c0449a710a1a68ba862c98f0a1a69c404499df132659c4b86899135be617c4c5860f05320d94b2e99e7207e4312cf3c867345d43168638f6f0eea4312cefd671131e5c344c899df35be0224d38850d30be262c14c99e72cba4582cefd9df307e53b4c2f898b2ce2263c9aa970d1322679c96e86b10e3221ec77a82990b6e16d481599d7342a21944cb90a32142418c32f8f3724c642ec10086e51d35677ec1f985f131659c44c7970d1322679c96e86b10e3221ec77a99d70ed621944cb89910e321ac496e906333be3fe2a76c98f2e1a2644c2f967133ce53b44c54ef5931626442f58ef524bd60fec2f898b0c1e59c2d38d85f131659c44c7935513120804d61898d333a264c81f9a70ace3617c4c5898f26aa155410089890532529406380c32ce260fc8ce887b363a264ac1fc98f26aa2624b388365040214342aa94a5018e030cc2f898b3082022414c9b1d2a7e264c1708e49260159c64c7946d132a155410089891d2252928cec7fb0aaa263c100898930be262ca3698410eea21527a6cf4d289d5cceb999230b0bf263ccb08988ae973994a5b4fd79fae5612b86c9890aaa5c3414c974b131d5c36b2e82012e1a263a855d75d13113be677c90aaac87679cb218990a38b26444c591c5017e0274c2f919cb3cf590ccf396892ce221ecc1f8361341e2652b38d03f33ce4b744c580bf2ce2105c15d86b105321564b4681fd1f225d244ca97d9224560fe43d99e703264d54c1f92dd2d120a640658559262a5d547418dfb335a07fc03e92812be64d9cdaf99430d6246ac7aa91010b6a0aac8c990ab24be3d84db6995104d23d1c098991f01960f94809591fb23e4e34d0d92ad24313a0ecf393552d123a0c19292ef029e683c7554e83aeaa15640659355053260fccf39689341e265474183fb0112146cba482e727e648c4a9f841507860e741cd83992856265c79a81551cca396c736994f31c23adcda45755b3ce5a248bf877f2cad679e81f8998ad135a2410199e713225d5435889990aa65d3abaad689040659342ac94a5131d679eb44820333ce183cbb6898eb3cf262ca4f86172d12263c8e299e72eaa3cfc824d04913315a26b4489912c86263ab44d689300e4b744cc855306ee10b483652d9a5b259f2b44c8532d12185430b903f2c1d41be7b4906eac1f583c4cc5689a07e266442991e7116a22cca1b898b2ce2263abfed7fd13120624b3a81fd03fe4bbc81f89992d12264496e855901966064a0c916f132e6d24adf88510ff6203c408899507f650f4db8935920e6264c4c88997285a3c1489393b91e6d3d667ac898eaffb3d644c7542b819250aa7accf59207e26627accf591322590c4c44f5993123d64bfe93d325313d663fd903f3392229c4cb57fda07e2624bfe83251eb2262c307931b22024e744c98f3925ba1ac438c95b10bde3af47ad91229d7b56644ca4f59ac8626429e9c9892b7e0ddc4cc97d93392590c4c85b8f8942055cdc793d2a883262c59694411eb165963bf892532c93ade0c98eb71d7a3ad47588ebb2d2620444079615132e5f649475519931602f4a8c5693ad262632d21da431022203c9aa87fb132a59e404482992c2a59dcb789a852f6a07d40ff899125ba47ac14c9355132a0224bda905aa3d71dac9aa96f10406227448791eb11724bb43da91b11d1e58dc9ad5a438ff6265404482992c2a4d54b3b97b520b658543fd9677350a1dac14c9355132a022428d82212de207fcd1697b51022203cd2196150ff659dcd42876b132a4d5414c96f103fe0224bda8811101e) (q (ReplayFast.packedGroup 6 0x6d04839898b2c9e02fc7be82c333b669a2bb1c98d1312497c4ca965d2c0e58ec4c9945733922644d7796ed131e5d8c7ee898f2ec626544c98dff37713f767ee917f377159764c7965d2d862634d778996acbb2624b1d89932d862634cce89950a3659749ae91e1334e58ecb61898d1f5259744c88993333a265404484bb1e6a659c027983529a638bc19084930636125488890bf255a657c7168867208a41cc8b48299220d38b67148e2d132a022414c92249c5f5b0c4c689150eea58ec4c99585282638bc71587a710ce4872c1ad63b13264784cd38f35009e5b0c4c687752cba2644c1a999d132a022425d94dd10ce100420390452f1a41ccaab83c31c6212ec249849522d269d2718d58506b638c499081932005669e3ba963b2d8626344c9999d132a0224cd396c3131a58ec4c9999d05ce2652cd3d9a7240d5976b1d96c3131a47844c9999d132a022425d92dd20460a64ac081930a3659747eb910100aa013c79a877535a63dfcaa5831b06ce380ccf38e33338e6f127ebd63b13265b0c4c691e12cba66744ca851b2b020a6425d8fd70eea245485a963b132612ec8f096c3131a66744ca9581306a19ccb2e8fa90a36064c14c80890642124c18d93c926ae089c14982ab057a54fc81192dd132a02241b38e03345e38cc7c9865f132d42d6ac2941327d24bb479a94d3216a669cd2f4f7f932a1dd47bf92d3334e5a64cb790449eff26548e0954f32de5372aa5c31b064254fac1acfa9132666744ca80890976262c02b841f05766d5cc1a82990132146cbe1954b1efe4722aa5c9930976262c02b841f36ae60d404c97c32a953dfe7bf8e4d1ca6088a7ebc99306223f5a8f0d6c3131a24543ba8e0d2c76264ccce8995011219cc1e291e113220a6428d98fd20fe5e0496992eb2ac6555cd0294d320e645dc3cf97831ed23cf4aeb89930976015cdab9578abaf262caeb86811332265c8b999cab1fb47844c896ad132d4786b1d89932d862634cce89950112093c8f0963b13262634cce89951f5263f41e2808909764d4c70792d3132a022407890589c1f383c28f9b4f056658dc0fc823d22225f0ccbb51e1932e581c8f0851f03ea57fa707c9972c0e383c7039acd04065e3ab61d6c32922263a719c0991c66464cd6a898aa92358ec0ab9614ad875b0c4c4899526aa022415194912d5a265aa48da89132158ee4c4963b131a52444ca8f5f1322055c9aa9904a92358ec4c6877f29223d64bae938528f6265abaec77f29225d74cf49ac11ebe26444cb9607360e263cc5082c3238a26227afc98f20464b74bae963b131a26243bf93550546055c4cb96072d5a5ef47af9a7b35e65ae4d16899521824824af29319344e02249f6944920c2401c13a82211c7668140718e492ba95d76b1d898d1312262cbae9b83132a0a8c04490b30efe4c7c4c7898b10f66e0c4ca965913123924bae80892c76263415192dd20461c64980851b02f6699c9188e8526166a2477c89950112263415181572e864fb4b508f452ec942ced448990aecb3fbcbb2531f931621ecdc189952cb22624724963b131a0a8c0ab9715131e4c7c0bd90b2ac7761744cb59d5932a553cb8a59e9b3d22634c2e8996b3d367a44c49ad733aa2652cf4d52b132d5f3ebe799e8a3fb0a8c0eb91fc9f274bc47c98998b3cf218ccf355abab5658ec4c4574bae96496273ad73b1f5239d2701c0c31c064a02da4c2013691528e10094a2ab530a647d495a8a1c7438c4c454af9f5252ba989d2dd2625659644a9964b7730d84ddc59d98a5667644cc59158ce66452cbcd979131154fe7d4953eae235c449bd5609a07e58244cc53f585324fd28a6d2dd22994d469a88988ac234b74b0855c5ab8a263a89dc29913116bce2849af3133162cec599606a28b4b748a24e059c0a264a8eec98923ba2662a8ac2992a295ed67d497b4b4e369c489d54e78532539ab7dcfa92df557fe7d495feac3b0804b88961ca5133ea49445373a6aa4dcabaed75d13116236c4691a6b32f3ea4ccb510d9f524432d5acfa9356959e67d49678a5934b2482354ad97da52b2daad3e136aa66d2728cc2b1ce14ad695a8e51232e4a3482757c9976a4d54be44f6b976a4d545f68f6a9f535d744c45539aeba2622946d28d2e2254e2997c9990d724cba92fd25f133152de92f8998b487690c4cc573b8ff62662b0ad615133147968f28998ab0356044cc547ba8f62662af4d5e913314ba69748998a08341044cc51c7a38e2662b08d61113314b7696e8998a1075c448414e51ae223942c40d71131015c76b8e8998a01f403c4cc5b49b6922662d2eda5d13316f16de28998b4f769ec4cc56edadda2662825d04b13316b5ed6b8998a317462c4cc5565aaca2662bead7d513316e0edc18998af675ecc4cc5353a6a62662a4bd49713315956b2a8998abaf575c4cc5ac1b5822662d63d711358d68b6d168998b34f669c4cc545da8ba26627afcf5f1331547ea8f8998b2af655c4cc4e919d222662b35d66b13315986b889660b0bb61744cc56e1adc226628fad1f513315b0eb618998acaf595c4cc5649ac922662a48d4911331563eac78998a18f431c4cc55ef91662662bc0c80f133141fe4088998b3271acc4cc52af8d6a26629c2c6b9133158063fd8998b0bf22744cc5a7191622662b66c8b5133165564cc86b91006655292fdaef131e) (ReplayFast.packedGroup 6 0x479c1f782032e9557be3ba95ef27a16a7e81f9351131a1dd448a9a9f35ca265ad4fc99526a22634a9c851b1a1e6a7c6158b9f29b62fb49498f15131e6ba464d8fc5176a577cc1293e1303e594466e8fab1ce2477cb8b89892b520a641008775122a0d949a2944927c6534c9788f350f3e5ca4aec92d51ed251aac06cbed301a43a49685717932a2624b3c95a92e2e353466e8ced2f2a4d1484296192562357422b97871ada4ad2d4fcbb526a22e7ca6d9a9f304a1dd44c689152a722fb47d5929d1ce230acd728996a53b4d445cf94db131a54e45f69293176a6a7cc1293e11e2a3eaca56929d0eea24544c489950112594cd238c2b248219ccc959ae5053259e46af81592b9a546c3789a7cb48f691c9a88b9f29b62634a9c8bed25262ed4d4f982527c23c5458d8fab295a4a74b2987751a1e08044c48e091c164ebc8a8898f132a0224b8b8d4d19ba19cc7b3866f0cea57dc14c898b16565364c328fe935d2326c87697fb288a4f9c9e098812b2a21dc42a944b2c9a389ad23d351131a24543ba8f83132d6ba64c49ae9348d60a64c49607209660a4942518b85325ed2b8bc989132a263c044971726a226348c5877530be5374b8b898f13122654044912d231644ec22f935504465854a03585f9222617c4808f6734ba44ec4c4900f280e61ba8c5c51b13293b163c28ec52c2144b6b8b985f26a22634488912d26a2263433a866f131e5c5c8c581951222617c9ea899113120a644ca935501121dfcb2a9145229a5a3cae8940730de147c79f8e652faa534cb2487af25da68a4a5753d593120a64896866f25725954ae85717a6a22634b8b877527aa4f42ae6cd0f131233744ca91511c4e10144338c9b10b25ca48ef95cd19da42148415717932e4d44b8b8201131a582c6ae8c2b26a22e7ca6d89952e2e438c5f692932bbe26345da982527c2607c48888952e366d54656898f0a1a262414c82011d36343cb3c95a919ba33b48498365204e66f4a508b2b31a639c422f9a8533fa326c7b99082b48f265404482992f6a3f64d42560b931e22543ba960b348e5f3c337867513165654bb95351a6a242ac4c4899504026b0aab0cf83132d5b364c489172411544e839841f2a262162af7d5ef2d9a55829a8d351131241e494c8157132a146c91997b31d1a30ac7b58bb5131e343cc2f89952a56424c6768989351200ec7d48bed2bbe4d4483c8cdd344e5a949e49407180242f480791e5348660345d093c533c63eacbd6938b279e357c88d8e71312666f4bbe990ea4672624d44803b1f524d441518995011241e40ab851b23465beca9f93e3044248cc75f8f352f5e44342309a77132e264c48b934f2e3554ae4c48fa9132a6b0c101952b132d3a3637f965c9d7f67f41104ec59d8a3afc8a65a899f524d444c482a3132a022483c81570a36468cd4482212df654fcaab99fd13224b747469301131e055c910891522a94c064ca89891f52055c28d935120f20224b7d82a32a7e468caab9a8913224b747469301044267f47c38f3f13125c2c3ba89892896515c83f900f22e6613ca7091e5131d5c2e4c580bd13123cd4090970a9f0f48844c74e8db58668b47468f87292e69da9a8c989132a031c9a889952b32263c4c4808905463ea4d44899125ba6b0c101851b1bfe26240638fa90eea146c0ab80351e720a8c93b97812f0641fcd1696cd28ee65e49104dff93160aec6ff9607132d37fe4c58989006a37fc6fe8dfb23ce403cd169b253461455688689932e3a265a9a8c86726a1515622e9454a233264416191189f0f6b0c04482a304066a247c39014aac35584b2e5b2582fa6c9283cc989132a3ea4d6192d33692265a886d10d23ba2642813c9110eea409ab74d6e92bbe624ab2ed65d132d55ee4c9804f2af641e2b1dc9972cbb5974b1d899313124554bfe898d24be6dc44ca515593125974b1d899335de26344c793552276055c8aa945f1312263cd779355260e326cb1d8cad278a26349f88f6b17422ed47d5989d17da63ac9b9975b2f924a74db381572c0e1dd489d89932cba4e746a691cb19da5ef4b2b8991180642c48829981320a6e2c66d96e91da64fe4c109085256246ccc8a9111131a5e6433c867724ce58040ab87751326104c79f837505e66c7c7b799d92eea4cbcb8197071d124c0c7a290f52b5544467989111221638149a6976f08763574bfc989f351655c4c469815215946cea2f8d4d35de4f144c7898d27e23dac5d08bb51f566274be4935517da63ac9b9929d2c766d9c8e58ced1312055cbde8991320a336c6019b8b260e326c656975b1da6421485896e930424ac49fc96010eea264ccc0965d220a499cb2b960722764e748d996c12c9e48248608f6922163cfc1ba82f3363e639488093351eee412299ac98f266a0accd4a9706a2ab265428d83fb320a4554d9489912b0205ec9f6510ba6aa43044c68157320a336c7e7911122165dbc7b998151aba627cc4590ad2ae1517e4c4945f1312581cb2e963b13265ff418e898d0ce6497c4ca851b07f602241b0963730265ea4b76969d0896263cddc964f32fd517e9aa96070eea6bbcbd9890f28be60acab2913b131a19dcbc199c913226a244ca961b2c1a655446298d0a397581c8e59a712c565974bb197fd131e42ac4c4952b0406515cce489913646147cd6b8157132a4374c1d965731e6)))) (q (q (ReplayFast.packedGroup 6 0x3fc64c49355131a0a8cb2e860f1316433c7f889952e7e0224720817f25ba67cc25081570a366b0cbf78221240a6e3ccc381d927da3f9cd0f8e3b1e1257c27f8d65d0c2a185c7f88996b71f26247209b8f345a525aba1d7431312265c983903f296d651e81f9946b05340fcc1450c7a07e431ab1dd03f2c75597681f965cb2af40fccab502fa07e40bab03d03f2c0d4ba681f92e89d8b40fc762585da07e617273ad03f1ce9690e81f9a42ae7740fcb9d5615a07e5852ac0d03f2b01576e81f95dab01340fcc045041a07e41028e3d03f238d583e81f960eac2340fcb085313a07e4c4a96ed03f25b944ce81f9132aae340fcab85015a07e4052760d03f1d81605e81f98169fe340fc7f8504ba07e412ab56d03f2d5969c681f9a70a92f40fca4b5a2da07e68b2a2ed03f28b9547e81f951eb3a340fcce84e91a07e3a42b35d03f2cd5597e81f965eadc340fcb7051f5a07e47d2b7fd03f2dfe26628ccd03f2331563e81f958ea5a740fc9695783a07e5e0abc0d03f2f016dd681f9b74a8af40fca2b507fa07e41facc9d03f3325408e81f9022a55f40fc9575601a07e58028f3d03f23cd3dee81f8f7b1331464610181f5232140fe81f9ac726a1598601a8988ae875d0c4c4503f931240fcb30898b131e0a64cb080bd1c82436c4cb943b1319598681f898f2cc20804c208555132e536c8eb9306a9b740fcb30898f040261042aa860d29b6182488b99e31326265c2a0854d2186218c8eb890f0eea682c4c6944d1ed2055cd5a920f2411678e4cb99e329b55986b3090ab10f61dfc7ae50aba07e6b1c14c899721561424a6d9939089a111475495fb23ae539ac9cc99332726b1c81f898f132e475c9835939a07e6b1cb3085410a9a536c4c78997112a0804861886323ae243c3ba9a0b131a51347b48157356a64e4907d20f28aa48842298f1b05e2485ab30dac71c8208044c794a50186031cb3052aba5566a7ab74cbed1322300c85896e8b3c367844c45487a90e4212c75d75b17da63ac73894873041579eaf38f72a9b7536c9f39996a9b74f9c5d094db207e42ac5f69293253626340ab89890a12353468793511c8230ac6ae95df04024e4cb3c9ab52512326c66d898f176a4f1443187751f8a05ec8fe939127c2627c4c58b2b303e634cda3965123be5bd49e092b52f0e5864c0197fb301a49dc70887f127494f9ed6393e7132a40fc4cb943b131d4f9e9f39ac71c814f9e9f3903f2c3a265ca1d898eac3b2624044918b0a1210b4b0e971106e243f29f3c50926a210b41b2961cb007600c9f38994b68f2ed4da3898d17424fc2dcbcbed372e57149fc8fb931194fc64c78bb527e246829a0cb2b13165df49a098849c833dbc4cb5ab59f520a64d5a8e4127bd6cde05e9b369edf263c9a889891ede5ef47b7877311523cfc4c7935513125b347639aef13195b364c98925120e2454b668509131a00d44db8157235a62dcad28fcf2bf64f92bded7bd32ae26444c9994733013b1e9a88f6f0ee61cdc4548ec71d92263c9aa898905464cec7008dfd040a05e40a585092bf65f74d7d815b1f764f949f69307120e0bc4b278925273a62ac3d39363282606dc8fb8f712a254e764319350a677263c7b78f3f13124d5499d939d235a3cc299dd3511ede22a499d8ec31d923ed4d7788631312263c1519af10ee61cdc79f8ec72c56215cc74898b2c9a5bdc7e78f31258200d4b669ae31dd24bb43cf89231e423eb47d053a599da60549d25b3599da60849d28c9b366a64ec9954f6f9ede61a49a8925f132240fcbde53e5931a245c48793e5299a63b292fcf6f24be40fcc34525f931e4d547b793511312497ccaa898d0a3e5a8cb8e898f131261a4b6680df01ce651c953571dae3a264cca39980ad47055c15196a32a5d3dbe7b787751f06581c47f93512f7a263cb2e99472c9a44644c54f83931e4d547b787751f0624544c4890f131a5b3401a81570546430448b8509235a63b4afd93e51d0e080473350c19312245c48a90c0b28f183cb2e4e679cce651ab15d3512c565d82b7ad0852dea5892c9cc989131a0a8c9a899393215430e3ba90c326a161a69a886150ffa61a2c9dc98d02a264eaa89c8630eea544a974d2dd25d24512d4fccdd132a424cb1256e9a7165ba29a8d351131a6a7c9e88993122a5c744cb53d1932a141cd4f899326a226344c48201053259e40a780890efe24544c793d11fb252844cb8f832e3619bc33a88a9216e50dc79d8e491f1254faa50d351131a26244c594a12ac154664c582bb2a314f464c480c71e726a7c4c993d1232a32ac64d9351173e536c7d48bed25263c54aef898d176a60949f0929f254a2654044903f1a1e0a64100850719ba3eaca56974b06ca2652ba5d74b1dee4aa44cb8d5d35de39448414ef793126a7c9a8898d13261dfc4ca88731dee2024402959528ee22ac4cb53d1932a26241b29a84b53f4d444c68995131e6a7c9e892b9132a26249a8898d2a720224d4f95ef23160a644c78775122a146c96e91dd201e6a7cb038996a01f403c847944d23ce19bc33a8203229a61bc79f90fd1fe6389caec97151e694ae64c892b92c0e265a95cc1f5131202248c582990eea403c84792b9294243f44c582e12bd14f464c49351131a6a7c14c898f132a54e428d808907f6032c9e89a9f2c0e265a9e8d00f211e4ae44c892dd2626) (q (ReplayFast.packedGroup 6 0x509c05e96011ede528cdae898d209650ea9ecc775248e4f6448a898f13122634dab945aa7b326244c78299328e4f644c7949b132d51b64c499472c026d24a365247931e2624ca381932bee5804da48996a84f2624a139351248e651c10189ed2bee263a923d351248e2654bb88989202a5804a13899125ba4d44cf8851f23ce15644f68995017a0a6404492471fce4f6c3b58fd324ee4d3cbf08f3529fe384cc93534f9312265414c80892f6a4d3c05e91472a7e5ce4705930d2aae401c1d090a91c3e488abb8c9932ee2263a80ac989132a0a640449601284e264496e901523ce4d3c9a899f10a3e15644f680bd328e491c7f393db0f12120c93b951913120a6470c92e0aa33382c2319519131d509e4c49351328e509c4c7524793124d444ca99470782451c04496010532491c4c49351017a651c14c9601280e571c15d898ea48f146cbda92472e2a0b9caaf83632e7247243b5944b131e2624a639069017a58044c892dd0576509cafb80513456525c0779551347e5e428e4c98926a226548a3829901125ed44c9841f05e24724973898ea0d3262405e854f057e41a2b00c98f13123ea4b00899501120a644c892dd0a366a147a28997338a05547329a432c2a080c3b596fb22024b4c79c8051287e5e0c4c58ff90cbe51cc7f752d393123ea49699601350a05544ca851b053202247328e5b1cda4f8c70499951cc648549a88e0d248e064c9e482e1227e537c24c8401362e4e34b9b56fb93120a647d49601132a0224d4281550a364b4c9f18e09332a396c7318e6d242a39949a8924703265bec4c49601132a3ea428d829901126a14732820302aa4b4c9f18e09332a396c73199c526a2265c9238193328e264496e8f39018e5e0c32f951724c2498c2a7827314560744259981aadf74f24170913f29be12642009b17271a0742d42c98925a65804d42899505320224bda851b27c65bec9a881932a4261844c492d336e25804a90899526a2064c28d829901125ed4b7d907f2f02264496e8b1b21725bc44c5963710f643f4d809993306626249699601350a1dac83f978129a64edc3da98091d1d60ceaab9007306659149e48f7b1c66197c4cb56f193125bc40ab9601132a146c96993e3275e5bec85c9132b0c3264cb1b90fd30c226244ca829901125ed49a889932c6e43f425d8193328e013c9f498332b0a124c7ea5861a00e3cd4aab986129a60c8402a8775122a5abc90d577193120a6404497b52c6e43f4bb89b3727dd54664c4898b2a3257dc79a821933ed54864c4899505320224bda851b10ce5484d1782e121f942e64c496f125a66dc4b009351132a491c28d93e303260224ca3829913224b7405e93d92bee3f9c2a78219244667dc79a9519217238a481c8e0b2a2a188c3138e5d232212cc7b09522ade32624b0089951f52146c96993e3275e4d4492396fb0326651c14c899125ba690cb0a96f12b3a3d0c79a951916364ccc4c49b711f524b4cb009a852c2a515c4ca851b27c63d0c79a8b1b19ba690cca38c2b17da4a44949959d173e3f1ca1a981f1d3e5e5467690931956465464d8c0125923f1495299bd1a1e58647e1876b05325bc49d780892f6a5bec83f97811322534c17090fd2792389c85c886725c26be47f387cf165650149658fbf2efa6e5cc97987d2ef14ccea6f95571c9244cc15d93d90096188c313854f23224ccc7b0903aa2672624db89601132a515c66e8fa925a66a14ca38c2b17da4a449498b9f1f8e50d4c0f8e9f2f2a33b48498cab232a326c60092c91f8a4a94cde8d0f2c323f0c83f978116564b2c7df9b9730fa44cc5da9340a26764bcbbcd7792266265ccb28d4c9e8726247d49601132a0a64b78820325a66a14b0a876b0112146c11097b513224b747a193f31d7e53a48008e3b10ce534c1709af921fa4f247f78f39213a5e0c32d959eab3b26247d489950a360a649f19351094256748038f352aae53a48d180c72cc24b82b7dc9892c024d440c98fa9132a02249698299131a055c28d93e32f6a5becb6c935b0442402c9fa5b71b6e25cec4ca5b71b6e25cec9a85b7193126dc44c99643131d6dc64c4960136e24d42dabcf6f132d382e4c482990112451c170953e9fa741cc20b885cb28f651c4c74e6f9cde4b647e98cdab6433994d905947b28e26247059b5713223904cc08993132e1dacb21902f2dc25cb48339a7110ce453ca8f4e0b9312382cdab8c0326aa2fb44c890b1252a5d0c64d8ced2d12343cb51899519b65804431994713162cb4cc082c3013a6d644c98cab132e357494991951f3e5b9ccab94f91636185c30a9b7323ea4a7ca209b7533a24a949c59b071a9a654cc51989f25523a7c0ae93c1274a60545da961933c25e1cb749647302d5a8e4c49b5713225a8c4c9994733015a8e4c4935536ae2644044851b2d462634c2e8996ad13262472096892cb9382e4c489971c82382c70399f530ba2624dab89911326651ccc05b5793126d5c4cb92e913263fc4720999d132a560428d99471316107cb1d96ad219e68b4d5d5b579312265c7f88e4125d2264ccce8995328e262c20f84bb00ae6d5c09098432f8658ecb5690cf0c2e5bfc1909452a5d33fc4c2e8996aa3354644c459d59312265428d808924ee6754d9093da9fe33904b2e8ff120464b7480a97430c2e4ba44238989131a05fc76688b920dd) (ReplayFast.packedGroup 4 0x581eb0389969e7f3cfcb0389969e7f262479f8e1b193632b44c995db325233b44c890231856080cb3a935101963ea45f693d916566d6494996010532577c96e8c012cbe52948cc8d4d0a8e154428f89971aba60a44c78bb5131a2e849e29b4729966b0c0ab928931a64e2ca1a9b5527f264fc66d8e752bce446cc759891313e622cbad92ab19e24ac4ab8983d25b13cfe4c78f3f13260c641798413204a5f14b038996af8b26246568e1b193626448118c2b1f522fb49ec8b2b36b24a4c60082032b2e15442a389932f8a5eb4c0f975b25923f14db3967526a2580414c965f1a9a4abccc99757325233b4aef92dd2f1251dccfc851f131a2e84752993f3586055c9448d5d2e7a336c73a95e727f26244d9a9487313e2ed495898d32ae2624cbbf8e6e9c3726244c892af332659d4bab89931c363cfc1798375225e51dc983898e9c3726244c896752bb6408cb008e1b3052265aaedc9891322408cb3a93512c024b7403e89972c0e576cc14898cb2532644cc9967526a24f644c5992935e2265aa52c989294a263ab3ad6750326263ab3ad94713125804b3a9b49132d4f664c493d92c023ea44c8994702aa1dd44cb96073692466428f90dd1cd2397c4c789892c0e02f414c82bb2bee571c0ca88ff2c9e3df490853d9932e26244c793d9248e))) (q (ReplayFast.packedGroup 3 0x4f644c591c726a14b7696e967527b2262cb0091c120e6265a8e0c99310f64702839c9892cea4f644c5960125ba470443d907313223b044c78fa9053249d4044851b2c6e462c87e980925ba59d49ec898b2c022644431958f2926431ca2e882120816026c048ec536924c4caa78e6533aa124cabd5275acea4f644c591c713294b76b3a93d91316471c4c4898f328e593414c92dd24ea4f644c586092c023ea44c889950112146cb089b031fe6389cb8a9b20a5bb4f644c5860d0c1258044c892dd0406583ab3ac9892cea4d444c88f3f0196265cb04946c9e7f59d479f96071322664c9a893d9131658044cb94bf2cd5) (q (ReplayFast.packedGroup 2 0x527c4ca81f50532263ca44976d1d21527e96e898f0566527c96e8989131e651c1598fa926a20a6404497b503ea571c93d81912e725e8c4c68f07132e62cc84755c79312032c748549fa5ba2624ca3829901125ed43ba81f5293e571c4c5964d018e030c87e91bb05c2463c4c98e4934de537a96ed2dd2cea) (ReplayFast.packedGroup 1 0x263c4c492dd0eea651c1598997293e49ec0bd949b122a2632a4fd49f132a3a444c492dd328e07d4a44898f3726565c4c6904b132d52264c492dd328e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008002000000040001000000000000060008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008002000000040001000000000000060008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008002000000040001000000000000060008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 102, 156, 174, 205, 219, 235, 250] 0x400080008002000000040001000000000000060008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
