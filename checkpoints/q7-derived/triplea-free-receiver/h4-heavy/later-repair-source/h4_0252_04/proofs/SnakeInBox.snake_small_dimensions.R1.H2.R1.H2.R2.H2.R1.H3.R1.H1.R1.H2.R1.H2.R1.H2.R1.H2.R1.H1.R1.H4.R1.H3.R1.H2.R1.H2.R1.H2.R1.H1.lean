import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d66d981759b86375a0b9ce5102e7393c0b9ce2502e7320471340c1819203060a080c1828a03060b580c19ca2030672780c19c3a030670f80c19c16030670680c19c0a03066f780c1818603066c880c19b4603066d980c19b8603066e980c19b9603066e680c1818205ce31f8c2c81873834061ce0b01873944061ce4f01873624061cd8b0187030c0b9c641185900560b48015802a39320b4ce3f02d3051c7204015802a05a60b38169802e05a671d81699c7a05a671281699c4e05a60b481739baa05ce6f9817382da05ce70e81719c1605c663e8e0c82db37e470341699c4e05a671281699b9605a663b8dcc802f059c00bc0171bb5059e0b3816982d637120b3c16702d305146da41678282059e0b48da4802b032400a4141819205060b38d92819303240a0c16f1afd03260a080c9803e03260b280c99ad203266b580c99abe03266b080c99aa2032669e80c99a6e032662f8d38802b0054064c167019305a4064c017019305ac064c1450193388c064cdf90193381c064ce2101933834064ce0b0193364c064cda5019336d4064cdc50193376c064cdf301933754064cdd70193372c064cdcd0193370c064cdb30193368c064cd9101933624064cd8b019303240b6c6431859005e00b816d82d6371a00bc01702db05146db401782d2005e00b8da682d3059c0b4c1711b2d059e0b3816982de36020b3c14102cf05b46b74141803e05060b48d52803f352c00fc1411a99005600a801f9bf2382200ac01f002b05c400ac017002b05ac00ac145002b05bc00ac169002b37d400acdf7002b378400acde3002b059c00acd81002b365c00acda7002b36dc00acdc7002b376400acddb002b373400acdc5002b36d400acda5002b364c00acd7f002b00540b9cd5302e735a40b9cd6102e7180461540159a96005600a8d4c82cf05b40b3c16902cf35b40b3cd6f02cf35840b3cd5302cf01c46a6401f82ce007e0b5801f828a007e00b801f82e2007e0b7801f82da007e0b4801f82ca007e6ee801f9bbe007e6e5801f9b8e007e6db801f9b4e007e6ca801f9b2e007e6c4801f9b02007e6b6801f9ade007e6af801f9aaa007e00f81739a6e34f20b8c16f02e305c46c1416f9aee05be0a18d7882cf05ac0b3c1671b9105ae6dd816b800636f20b3c14502cf059c6dc41459b5605160a28dac82cf005c0b3c1671b51005e0ba801782e2005e6cc80179b36005e6c480179b06005e6bb8017802e35e20b3c16702d705d46ce416782d6059e0b38d8682d705bc0b5c16b1ae905be0b9816f82de35720b9c17702e705cc6a44177a2a605de8a88d3482eb059c0bac1711b09059e0b5816782ce35ca0b5c16f02d705ac6ad416f82e605be0b78d4682e745440b9d14f1a6505c60b3817182da35c20b3c16b02cf059c6ac416b82de05ae0b58d4482df453c0b7d14d1a6105b60b3816d82d2355a0b3c16b02cf059c6a1416ba29a05ae8a58d2e82d3059c0b4c1651a81059e8a58167a29234b20b2d14902cb451c695416182c244220b1d10702c33104882400b80163f1a0aec00b1f8905660058fc282af002c7e0415580163efa0a9cfbd001730dc7dd40098012002e65e800a82a300240a8ccbb0015001e00480079972002a002c005000f32d4003414f800a053e6598006829b00140a6ccb1000d052e004814b9906002a001c005000731d400340018002000e6398002829300040a4cc710005051e000814798de000a0a2c001028b31b400141438002050e6348002828300040a0cc67000504fe621813f9872315209ecc41027b30dc629413b987204ee6218c50826730dc099cc41189d04c6560800a825f2afc005412d957a002a095cabb001504a655c800a824b2adc0054123956a002a08fcab100150476557800a82372a1c0054119950a002a08bca810015045653e800a822729ec005411194e6002a087ca7100150436536800a821729ac005410994d2002a083ca6700150416532800a8207298c00541018016040652f800881ff002c07fca5b001103de00580f794b2002207ac9ef000d03ce4f4800681e3279c00340ef93ca001a076c9e3000d03ae4ee800681b726d400340d99362001a06bc9af000d034e4d6800681a326a400340cf934e001a066c9a3000d032e4d08006818b267c00340bf933a001a05ec99b000d02ee00380bb932a001205cc0070173264400240b7800e02de4c68004816b001c05ac98b000902ce4b380028163258c00140ab92be000a053c95d0005028e4ad8002813f1db4001409d8d2e002a04dc69300150266348800a81171a3c00540898d1a002a043c671000502162da8006810716c400340818b5e001a03fc5ad000d01f62d5800680f716a400340798b4a000a03bc5a3000501d62b5800280e7159c00140718a8e000a037c3e1001101a61ef800880cf0f6c004406587760022031c3b7001101861d8800880bf0eac004405d874e002202dc3a5001101661d0800880af0da4002405586b20012029c347000901461a18004809f0d04002404d867e0012025c33d0009012619d8004808f0cd40024045865e0012021c32d000901061958004807f001401fc327000d00e618a8000806b0c3c0004033822a0022018c10b001100be08480088043041c004401d810e001200dc085000900660258000802f01240004015806a0002008c0310001) (q (ReplayFast.packedGroup 6 0x187c16dc62b189908be361822e85b315e416cc58118990b5661782d58b220b36574875a859725e4165c97d08810b2618d8440858730fc161c96b05872894529417d988a05f6602817c85831b24160c7790e0d0af661782bd95360af654882bd8dee0af609f82bd8eb60af60918764855f09fc22542499426092214ac29520f90aae14a907a85270a4c86b42a9852a41fa151c29521010a6e14990d8853330b414cc9f7052f18bc3324295a0ee0a560a790788527434c149c15121a907ce38c81f2852309a4148cc31052309a4148c265052309c4148cc3305231e5c3f3425b84b64252147c25b21250a3612d9096850f096c84c4285a1e60a1620e90f4850705fc6244281800e0eba13fc41304ff103409e427d985e09f63ad827d8eca09f609181f280d33124034c4f700d301a413ec413027909ee616827b8cfa09ee504866484f32a9413ccaa904f330ec13cc31b04eb0bb461d4273985e09ce3ad82738eca09ce091827395ca04fa130cc3b04c30bac130cca905dd0136624804d8092013602684fa84bf30bc12fc76104bf33c43af425d93ea0976500813a84b7423c12dc0052121095e2aa82578d461c22034c4f700d301a427d4255970a3112128c3fb0605093e502824995d22f3a11fca2b027508ce5968233941a269210fcbf5189107ce388813e81a30994068c26301a3087c068c1f301a108c64e58231937e04ea112c9bb044907ce61f81f3989207ce5fe81f3965e07ce61881f3969a07ce0f9823195362e2a0f9c9d51855034610f80d184ce034613180d184ca034614680d1989203465fe80d1965e034661880d1969a034611880d18512034606881f3998207ce55081f3846607ce5c681f397ee07ce08e81f3961207ce22481f3888607ce61f81f3995a07ce61e81f3940a07ce5ed823e81a33124068cc3101a32d34068c1f301a32ff4068cb2f01a32e2c068c0d1049304fc124cb8d04932fd4124cbf704930474124cc3f049328e4124cbdb049321d461740d1989203465fe80d1965e034661880d1969a03465c580d18d9e034606882498fd209263cd8249987e0896624822597fa08964e38224848f2bac123c4031879034662480d1986203460688247819e091e3f18247822e2fc207ec0fd048f19fc61642458892091665684428487035c121c07b0275090606b813a84633124118cbfd04632cbc118cc3104632d34118cb8504632e1c118c23104833124120cbfd048330c4120cb4d04832fdc120cbf504832cbc120c23304830474120cc3f048328e4120cbdb047f21d4617423b943e04ea118cc3104632d34118cb2f04632ff4118cb8504632e3c118c231185508ce0f98233952204fa118cc3104632734118c9c3046304ec118c79b0463176c3f3422f8d9e04fa112c13b044b287c111cb8f17e908865488221953604fa10fc7f3043f098c61842198e26086638e813e842f30fc10bca1f042f27dc528421592fa30fa109cb5704272d3c109cc31042711ec624421186fa08461bb82119496083e4b88c3c841b0f3c106c3d1041b157c37f420b8b2230f2104ca4d187d081e35682078d3e04fa102c6891855080e61582038bb6080e2dd8616840313f462441fb82a204f20fbc5c90c2107d627d8c4883e730c40f9c6c303e71e643f441ef983630fa0f6c2f1187507ae8a2915483cb450c8aa416d82da41420eec16d209d07660b6904c83af05b482541d582da41220a4c1491df5074e0a48ef883a3052477b41c982923bd20e3c1491de507160a48ef0802b005474240c1818239c20e1c0c11cdd07060608e6c837b030473541bb818239a20b4c1691c9506e60b48e48835f05a472341a782d239120d2c1691c85005e00b8e388347005c71b416782ce386a0d0c1671c3105060a08dec833f05046f5417782ee37420cec1771b9d05ae0b58dc0833305ac6df4145828a36c20cbc1451b5d03260648da08187030c6c74195818636320b7c16f1af9064e0b78d7a803f007c6a84191803e353a0b2c1651a7d063e0b28d3c831b451c694418b987223920c4cc490313104c0c4c47509f902fe61f80bf949602fe52680bf817e062668d813a830f30a40c3c023030f315c01241858aaa06162b0802d805a30a20c1c6c103071b2c09f4181988a06064058181965e2dfa0bfcc4502ff1ffc0becb4d170105ee0ff817b840205ee615817b988a05ee4ea817b95422dfa0bcca0902f321e45e74175882205d620b813c82db41140b6c001208d0526776814982923bba00bc167002f387c00bc01702d9059e0a0816782ce05d200bc167002f005c6f9414182ee05060a08dd282cf05040b3c1671bad05de6e581779b9a024e0498177985a05de2e38c2a8127024c0bbcc2902ef173461541759bde05d66fc8e04828305040bac16b1b8505060a08175828a36ca0a0c0c9028305046d140c9818603260648d9081873624061cd8b00db01b4061cc2d0187164c617406d80da030e61480c38b1e30ba00ac0c1002b005473940c19cca03060a58e66802b0054060c0170183059c060ce6101833944060cdf901830304061ce07018737c4061cdf30187378c061cdd501873734061c5ff185503060b480c1802a030606480c1828203060a280c182ce03060b580c19cc203066fc80c19cc6030672580c182e6030671b80c19c3a030606180c19b2203066d180c18182) (ReplayFast.packedGroup 6 0x30f2213c00714ed10965c18c4488471d9461744218cca30b220fc6611859105e2a18c2881c7038c61644158c2230aa209c619185503960728c2c81cf039c6164339829a0ce2185c30b187910465258c3e881f185c615402b805630a2011c023185110364888c3a8817243c61d41178256045a0d8c1b108171e9461844099866102604c84098136210a203c31b187510164a88c3c88073044201cb2f179d10060a689a485ef098c17bc26905ef30cc17bcb911891045e08b83928427084c17b401f803e35921c1c3831e010ff61c18f0287f30e0c782438187023d721f9c3811ebd0fc61c08f5a847308e47c343ef84723e221f4c2391f090dfe1bf8f9687cf0dfc7cc43e586fe3e521bec37d20e10f8e1be906e86f70dec85043e186f6427a1bcc379219d0da61b490de86cf0d9c873435786ae443a1a9c353222d0d8e1b1912687bf0e0c78343dd87063c221edc3811ec10f661c08f6287af0e047b243d584723e2a1e8c2391f190f3e11c8f8e87970dfc7cd43c586fe3e721e1c37d20e50efe1be9074877b0dec85143bb86f642921dcc37921a10ede1b490e0876b0d9c87443b387063c2a1d8c37f1f3d0ebe1b19128802f005c74143ad86ae44421d5c3532231005600a8e9e87531c841d4c715027d084e2368213842631121d3cc45074f27541d3c7ff17090e9629383a58a463132114c30d04510e8e22f83a388a62dfa056cc2d015b0dbc056c0ad01c90e864e98c3e862f30b418bc06d062f163418b439f93fa0caa1cec55518510e6e2ad839b8aa231321ccc117027d0e5e5508397955211021b0c12106c1099e131826784ce0e5e624839798620e5e5a68bf4872b1bfc1cac709072b2a441c9c099027d0e4661883918f460e462ed83918ff61f9a1c7cc2f071f1aac1c7c587031d0c0e4b98303987a0c0e035830392e60c0e181838f856630f21c3c627070f18bc09d426b84d60e1e4548c30834730c40d1c13f034708bc0d1c7a70fd1063e3ad8c2e82e730ac0b9c61502e7184c0b9c09302e703f40b9ccdf01bd05be617816f8e221d8a0b4cc2b02d319f40b4c7fb02d318440b4c31502cb171419540c39856030e30880c38c36030e4e180c3939a030e041813a818337e47014015802a005e0608017802e030e0a080c382ee030e0b580c3828a030e06480c3818605960b78165803e05966b281659ac205966af81658ac230aa00bc01702cb059c0b2cdf91c05005e00b81659cbe05960dc81659cba05960b98e32803f007c0b2c16502d306340b4cd2702d334940b4c18f02d334dc0b4cc5b1a71005e0b48017802e068e0d081a39c1a068e70581a383460e1e712838798fa389a1c1cc2f07073bfc1c1c7851df90e066158381902e3d6211cc239070330cc1c0cf810703218c7c142399f0208e611c8f8286ff0dfc1c0cc3307033e4c1c0c2671f210dfe1bf838198920e067c9838191463e421bfcf9306ff09c47c8437da0d60df60a6906c86f70dec1becc3d06fb30fc1beca0521390dee1be837b985a0dee84e837b86f6426a1bed09d06fb285c84d4379a1960de600390cc86d343741b4c34321b50d9e8718367801243921b1d12306c744941b1c36306cb2e6c6194363a24a0d8e17d912286af442c1abc35706c731141b1c45922190d5e8858357a21a2cc21a9d11306a744541a9c35305ef0bdc624435386a60d5e1ab8c4486c306cc0f4435f8b7204ea014c27f0401009e014802798c2009a1aec21306bb2d340fa42319f9208c646a8fca81b3311406ccc3b01b304ec06cc23101b32e0406cc0d912210d6e3f38c3086b31aa41acc75b06b31dfc1acc785055906fe3ce81bf837e30c21abd11306af11b488a4355a26e44ea1a9d11306a7084c88a435181d604ea115c22b18650d2e30a8c2a866f0cdc62443499bc20d262f68de280c31114030c06108810d1e74383478da23a221a2c6cd18990d0e1e8834387aa0d0e6228343954e30ea1a0c1ff18890cfe61e833f92aa0cfe6898952867b313419ec6cd067b1544384433b84ca0cee131833b84ce0cee624833b98620cde5a6833285d307fc174caa1188907b617481ed98ba07b219ac16f01850cce5fb8c488663236c119432f9f920cbe46f8fca864b0c94190432d985a0cb606f832d81c60cb604a830c8657176c195c5eb02750ca603583298122037a193cbf918910c9661e832599a62562191cc4906472fcc191cd0b17f10c864aa8c3c8633099418cc26706332fcc624431781be0c5e0488c28862b184c615431395520c4e550844884170fec105c3ff0417082c3ad431198620c463f4831199c61f82187c55f061f2a9437f420d879a08361068c3a861b0294186c0ad02650c1e622830793aa0c1e1098b84803b30cc00ec227003b00741154305923a0c164938c4c85ef0bdc182cb5d1861038661680e180d60382181c97306072604180c30318790bfe3358c2c85fb30ac17ec55f05fb276c30842fb97260bee2548c4885f32e1c62242f784260bde2398c4481d303a461642f58c3630aa179cb7f18890bc63548c2e85df30bc177c6a90eb50bb61148c3285d72ba461742e786fa0b9e1bb82e7987e0b9e52582e792e630f2172c2b30605037e06f8c2c85c709a4171c26305c709ac171cc4905c730cc171cb9117ed0b861738c3a85bf30b416fc66705bf336c33542dd96120b76585813e85b7))) (q (ReplayFast.packedGroup 6 0x12665a6835a892f0cac24bcb5506b512566178495959e125638c847689270c5c0c7449185e612462358491965a12465aa813a86bf172c1af448fa1ea123e16e90f2859b1634166411385e6044e0898254891b2ba45ed43d1939a04ea1e7c2bb0501006638c813e801b0064006c00d18950f2e031813c870308241c0c0d3017d0d3e1a7838193ae3112165c2cb06fb0c7c61d437b98560dee3fd837b8abe0c520eac1d520ad064e0c9902086f3400c8104353a006406a19acfcf1fd105160a28fee834b3f3c7f74157834a055a0a9c1a502a50aae7958380833b3cac0ce419183223c4a154cea51d7d06f67528ec4837739ec74641779cf63a4a0b5c16b02ed069e1e88193879e05561e58145828a03260aa80c9837603261be80c986f603261bc80c9832603261a980c9866a032615580c98552032606481bc8283275461f40c98282069a00fc01f0191067e00f819e8183007c060448b803e122a1e8c01f07a10f3e00f83ce8797007c1e54145803e05120aac01f02a906ee00f81ba86fb007c1be437b803e0dea1bcc01f06f1064e00f819286a7007c1a94335803e0cd2155c01f05550aa600f82a8837b007c0de41a7803e069a0a0c01f0281059e5d488e6818303040b3448b818238520cfc19f091503260648e108917032470b4141819205021d7c3af22650ff61d7913082c343ec0b043e1a1f60f821f4d0f907c10a3e14790f087bf0f7c8784287850e0fa21eec3dd07d105b6816816c87b740b41ed43f9a0560f6a1f9cffb20250f167fd90148017002c7ef43b5878a3f7a0e8c3b503a10ef61da83bc87670ecc1de42a39e463cea0a4ced10291005600a8eb68373005475a41a1834206e20b3c167054503260648dfe87e344d489d418d9a6e06321f7cd3903190a4e69b829287cb34e4149428d851a43ba12dc25b07c90fa612d90b68473096c85841d38472074a1f3c23921590f9611c90b283a7074c85743e383a642aa064c0c91bcd030606480c0875f44841d74363a23e0d8a0b0d10302c10f86880816082c743fc0b1428fa18a0a3a1efd0c3051d0a1e830828687bb417c143416da08605b21edd04102d9077681f81dc87b340f40ee41d9a07607621ebd03903b1075e81b81d687ab40d40eb41d5a06607521e8c3d120390f3e1e7900487a30f3c80043cb87963faa1e7c3cb1fcd05160a28fd0879705147e6400b9f72002a1e2cfb7001505767d9815c82b33ec40ac43c39f5e05620abcfad02ad0efe7d5815682ab0efc0aa41539f4e05520a2c14502a50efe0a28fa883a33dfc0e843bd9efa07420e4cf7b03910eee7bc81c8838f3ddc0e343b99eea071a0e2cf7303890ede7b881c483770edc0dd41a59eda06ea0a2c14503490ede0a28f6e876b3d5c1eb43b39eaa0f5a1d8cf5307b10eb67a883d887573d3c1ed43839e9a0f6a1c0cf4b07e50dfe7a483f286fb0df41c0419d9e8a0e020a2c14503390df67a38145828a3ca21bdcf2d028b05147884379828a3c520a4cee902910666773819886d33b940cc41979dc6065a1b3cee1032d065676f819486af3b740ca419386ae064a0c8ced9032505160a2819086af3b6c0a2c1451d790d4e7608145828a3a8a19acea7028b051474542ab9d1e05160a28e788553051473e41c39cb6070a0e0ce59038106f615481bc82ef39540de4145828a05da154c1451cad06e671a81b8854738cc0dc41af9c6206ba14dce2f035d069e14d81a682d738ac0d34145828a05aa14dce2d028b05147074141828a384a060c1410181067e0cf80c0828b37f40a2c1451bc9007e00f833483cb44fc0f24295a28207920c6cd2503190a4e693818c82c305841d5416382c60d4a0b0c1610759058e0b18356851f0a3c1da428d851a0d9a147c28f076d0a361468368851f0a3c14d428d851a0a4a147d0c907710a368638378850f0a1c1dd425b84b60ef211cc23906f5074e0e983e0850f0a8c143425b852a0a3211cc23904b5074e0e9828e85470a8c8464295852a422a11cc2392111074e0e9908685470dfc151429586fa0aa211cc2390529074e0e982aa86ff41a41df437da0ce0f0a11cd06506f9074e83183e282a73e940a941d1879e0ec20e4c3d10789071e1ea83ca838b0fbc1f341bb84720dfa0d2c3e5034b3dac1f4419d9e860fc20a4c149076506660e983dc832f07441ef419583920fe20c9c1c707f906461c181919dae07120bbce53037505ae71481a4819303240bb4145828a0672064c0c902d505160c88198819303240a24191832e06466cf8191832a06466b18192831b06440c6c18d1a750d9617d836489130e8461d41eba27a07ae0f58489a272122689b8489a26a12260f28489a2821226665913e890b205c615435986b230ba15ec6f305790c5e2c8831689071aa4617426784ca099a198c14d06610bbe0d682ee846705341194027804e30a2116c22d1865089e1138c3289032114619447f8ec630ba23ec761185d11ee3ae8c2e88ef1d7c6174147828e19d223ac83d186511ce41f8c3286130c2461e447197e23122237c667185900960128c2888db1f8c618446b97023112234cb891889119e4218c3288cb1fac61844638fd230c222fc7e51861115e52a8c3e88a3294461f444f800a27c221fc953187910f60048ac28877052c34e415182a22a2221ac4f9189110c627a8c48885713fc624442992b2) (q (ReplayFast.packedGroup 6 0x9fc013c14b09dd006e624801b954a006e61d801b8686006e0a0801b87fe006e40a801b9662006e617801b959e006e66e801b845e006e110801b840e006e12b801b8e12006e0a5801b9852006e2b0801b80d2006e13f801b8896006e100801b863e006e25c801b80ae006e61f801b88ae006e208801b8712006e511801b8cfa006e304801b8266006e072801b8006006e00d80278276009e0138557857e10022a9cd0117a9153e03582e48a9b0c7c208454b84ae30a22a4c15b1865150e44388cc8943026421140298052312202bcc2f00af015c250c4a10a8703942a1c54318650a7e14f81188a8f0aa40c8454595b630ba27cc55f09f330ec27cc55509f1150e42c827c89f330a427cc09109d71584275c555082f30a420bc2b30045046608c841689a730fc269c6890821105e56d8c2e880f07c46184167826a07a208cc1ff0233092c08ccc2b0233059c08ccc2f02332bb408ccae9023330f408cc417023307f408ccc4502332ba408ccc3d02332bb408cc4070233121408ccae302332b3408cc11909a71dfc269c1f109a730c4269c22f09a714d427e411985e604665d5811988d604666228119959a04666808119855a04660f881198216046608c84d39862134e5a684d38a6a134e62484d389de134e10384d384ca134e38384d39866134e39784f8882f0c9c20bcc45082f30fc20bc9d1082f0b2461d432793aa30fa165c445059732a422442b1859611020b3c16705632b6c617416783fa059e28d8167988a059e6158167987e059e4ea8167848e059e28681679892059e40a81678206059e6178167959a059e5748167987a059e0f881679862059e5a6816782fa059e1178167874e059e1a181679522059e55281678442059e5d581679662059e5968167840e059e61d81678636059e223816789ee059e4538167914a059e0b382b183160ac60ba82b1864e0ac650f82b184760ac619582b18f4e117a0c5c13509a5059e61e81679876059e18d81679892059e61f81679852059e2aa816784ae059e39781678e8a059e3c0816789d6059e11d816788ae059e19181678156059e0ba81679306059e1d281678562059e4c28167882e059e0b3818a89ef312427bc4dd09ed148e20a85238a460c522a0c14b04fd1496619852583e6119a08ccae302332b3408cc1190a4914fe3558c2884d70ddc61e4119821604665668118821709c413541038206042a29ec22f0a7b1e842314539868614e229dc7fd02f914e61cb82cb987e0b2e16584108a6f30bc29bc47b0a6f33bc23b4535988a14d63fe853596a611aa297cc2f0a5f11fc297c4770a5f1abc297c06d0045148e03d8523819a130a257c5230e0d060e5718183959a060e0c184af85b212be36284af8da613ba17bca9b0a5d0b261e682c884c743d4131c17521e5046617b811984c604620bac4af02e914be3fe852f969a14be5958b8a8a5b3f94296cca71fc50b1e7e482c7858e3f2a26fcf0d09bf06c47874409876e1026761840986fe102626f8f2e8733429c1ccd0a905c70e24171c385026504661cc8119881204661718119823204fa295d0190a5732ac80b418d85260636296818c8a533f24294c8d71f950b4e7f282d385a63f8a293c06d0a4f140c28c4525845e30c2291ccd70e11148614985218a5e063228fc30d0a2114763578c2e8a33197406f45178e0a145e67986fe83f707ec1d44513880204ea288c0e90a2331ac072436d86da14461b98132873310241cc450b9142142e5a684628a130aec284c1350045141e5e785079a1e2f62282cf1b1e65140e5058c3e89e313c462242f996a60be2234c2f308d3342423443d387a60b22280d0a70a0328cc85444eb8f4e13aa27fc06d031d13f6103870689f72a4423544f98f42119a27bc23b043d13d662284f58ffa13d617c84f58e0e13d65a9820689e30954278ccf908d1101e5528407880e0e5a277cacd09df2b8c09f44ed845e13b65a9846284d709ac62444eb8a5610ea112c1290641068e62281a39892068e61881a3969a068e12a81a385f2068e11281a3947e068e54881a39536068e10f81a3971a068a120c0f30481139e61f84e792e2139e4e7841089cb27f4272ca1109cb30b4272c13b09cb0e1c272c5bd05fd138e38384e3999e1c0226fc3571e2d137623684dd810a118a15acfc9056b0ad47e5435b81020d6a26dc0f302750d16364834486b701ec1ad44d986861366165839689af30c426bcb5509af035c23644d59862135619584d5827613563d1846489a70ac4140410b82160bca173c2e7099f275461f41ed83da30ea266cc3f099b08ec25144c5985a13162c384c58b82107a261cc3f098708ec22844bd8ac21052025c2750097012c17040bf81ae02fa25dcebb09770ea475c44b7987612de18d82e0896b43d425ac17521e5128e2518c3e82733a2409cc1391d0d12ce15b82808477289c11d44b1987e12c64b784b1841212c60598b28895f052c16e401988fe00660b78018895b3114256cb35095b2a6c17944ab988a12ae54884ab88d612ae08c8706895315f4254c21908f90e76049839d81220e761ce8414894f3834253c0af1c150b5e7f282d785ae3f8a252c0cd094b04ec252c07f094b020421d44a388a2128e68a820885cb0b9461e449f992607a224ec6ab093b1abc24ecc29093b02440f442418106090204dc09b08d9) (ReplayFast.packedGroup 6 0x26423f40e781ce174e63d80de8ba3013c0f645cd969617364e182548b8f12740c745bf865611b224cc49918610cb6616832d847a0cb2194c329185916f661585bd8b8a16f620785bd80e210522dacc2b0b6b205420a45b394122f4a2d8cc2d0b63037c2d8c0e90b630dd418645af801204f20fcc1f9186116b661f85ad941211421fcc31b07f30f34225428787f20a1e813828787b20a1e82e8287a0460a1e1eb8287a0b60a1e14385ada03e16b61ea85ada0b216b60e985ad851e16b685c90be8b4b07fc2d24547876e151e0e285479ed2151e0ce85478a0a151a2d5c1630ae342ec22ac28d21ed07060e08570878f0f1c22ac455058b0b1411445a980aa0c22282cebb0a0b1c6c75c44df8776137e0e484df9ed2137e1c184df89be14122d0d05d0b430a1c2d0c2390b41169e2e2813a8b4b31142d2cc11187d101e24284078e02101e117840688271c04209ccef0e050b1e6718412853f0b1c14fc29f1851023e04781328b470a1c2d1c1d30b4342fc1ef459f96a62e2a05fc415017f02fc18a459d882a167603d831482bf1c6c0afc15f1865166e619859b96aa166e5a9859b870e166e0f9847488d311a4622446598621196232859b9a16117a2ccc7d90629165e6158597862a165e66f834a8b2b16542cbc1ff188916562ca8597982230fa2cacc2b0b2b201c2cacb2f0b2b07fc2b943e1a17e0f861f08595a1760a322c9c6c90b271b342c9c305045d163e87e858f850a0fa22c5c9f90b1724842274589986216263cb84648b0706b42c1c1a90dfd15fe036818e8af715ac29b457780da037a2b9cc450ae72a942b9c9db05e5122e2c88c2e890f0fb422243e388860f8e22083e387ee09fa041c41f0107020c17f43a1848e1102193c361005102fe03d80bf817e082215ac343056b121c179425b9722087a0e9c3a104b5070e1d081d2834f0e841f14155856a055619381a682930c9c0a4c2b502a9032619380c9856a032200ac0150291007e15a801e833f0ad40cf4177864e05da060c0c103850f7615a848a83270c9c0c9c2b503250f2e1d083dc828b0c9c0a2c2b502890a1e1d08286851f0f2c14741bb864e06ea1efc3cb07bd0a361e5828c84730e8411c43e787420f9a2b8c3271cfd03b61938e80802f005c74d4083810603b6076813a88b32cc422cc459188915be0d6847e8adb30b42b6c38708dd139661684e590be13922b5c7170ad71c34626456980d615a61bb80de8acf01b42b3c58d04d709ac06f45658686159659182b08ac7084c2b1cb4d040115864918561923631322aec7d3062915666158559902a1472238cc4908e32d34238455784fe0b2a2a7c6e708d914ae33e8c2a8a530b2c294c3cf04fd1476615851d8b82147223acc3308eb11cc23acd0308e914762aa84148a330cac28cc13b0a332d5414844f5a03213d649490168973116c1e744af81ae12be04384af827612be50e8c4c879f0f241e741f7985607de2aa81f689430f54250c1d7041f0ffc1a941b986ee06e61078c3e836f27f40d8cb9917a5068661681a1987e068650481a188de0686120845082e306dc0b8c1b11865005600b8015837200567508015802a05c67438171990e3a22060c2b5018303040b8ce2702e338940b8c17103410ffe81783ff8a5640c21d0d08307430e841ffcc3b07ff42141ffc34f187d0e8684183a1874242121e5d0ed0797091c8754017802e0c9e73a83278a3a39da15acc2b056b358415ac5611abd005674c80148343122c0d0429f856a0a7e2948c3a84af01b428c418b8aaa062a106cacd041b3404106c4ef041b081c250418b8d561bfa08fcb4d074d006e00d811f985e2b6a08cc22f09e9006e14f801b8232006e0d4801b835a006e617801b9856006e00d811f848e047e566811f95c6047e574811f987a047e0f8811f9862047e3fd811f845e047e013811f823e062e34f818b84420d0208fcc3d023f009c08fc343023f12bc08fc709023f047c0c5cc3b031715540c5cc4503170c6c0c5cc29031708840c5c44b031701ac0c5c14b031730ec0c5cc3d03171c240c5c257031715840c5c4f9031730a40c5c13503170acc193411f987a047e106811f823e062e257818b8e12062e61d818b8aaa062e0c58c28863f0c6c18f432786120c9e13a806f80de0f2a18fc54f18790aee7e482bb857e3f2a140c2bb045304d4140401b803608a60ff8c4483b701bc09e411f987a047e106811f895e047e384811f9876047e2b0811f8aaa047e18d811f9852047e225811f80d6047e159811f8612047e27c811f84ea047e037811f82420f2a081cc3b02071584081c555020712dc081c2b31851009e38380278e02009e27180278a3a009a02bc2291865006e615801b8232006e617801b8352006e0d6801b9662006e40a801b83fe006e0f8801b83b6006e618801b8036015e08f805785d6015e61e8057864e015e17980578226015e08180578442015e1038057845e015e12b80578e12009e614802780d613e200dc1f1003730c400dc1df0037076c00dc11900370a2400dc1ff003730ac00dc1a90037205400dcb31003730bc00dc1ad00370a7c00dc24b0037154c00dc3ff0037116c00dc45d0037050400dc3a30037044c00dc103003713c400dc34300372a9400dc21300372d3400dcb55003730ec00dcc490037006c013cc3d004f0c6c013c44b004f)))) (q (q (ReplayFast.packedGroup 6 0x17c42a34155846205562f881558c6a05520a4c5f1029318d40a4c231029103262f880c98c6a03220eac5d503a905ae31a816a801708c400541938462064e2f881938c6a064a19ac23106690ed62ea83ca828b17c40a2c6350289069611881a4854708c41da41918be2064200ac015054717c415146678be23c5a332c2311fa5198e2ea9058802f005c76540c181823a5a330c0171d99197e2f88f1a8cb717c478f465784623f5a327c2311fb519362ea905a8c97175482e464981823a52006c00d00490d460788350805f00f40114021804200be017822a849321e412445f78bee19264e78c448c8b30fc322d0b90c8b14042d0c5d50b4112861bc84a08c8312ec6174217987e085e61582179412085e33e8217842e190630886418b6e130a12dcc3104b7312412dc25b0c832284320c3910475067e060819f8c6a067e2f8819f8462067e2ea819f9d2a067e756819f9d8e067e1b3819f9e36067e799819f8706067e0cf8641853619060e086419d22190675486419d8619061ab86419e2e1906797864186fe19060e38641878619067eb8641986619067b48641894e19061db8641803e19061df864182d619067e98641837619067f98641855219068058641832219068148641833a19060b6864182a619060d28641a00e168681285a0896b43cc25ac4b50c8310bc140463b986618ee0da863a8c7f30bc31fc0190c7f2e5c103463b986618ee05282ec836f217c0db4639847618e65f6835a85772ef400d429f95b60a7e60a813990f216ca076c1f301db23dc2b54015802e005600a8ed2802f030400bc01701db3a54076c29f01db30c4076c0ed027304e4750429f81820a7e00b829f868e3a52118c231053f30ec14fc29f05770aec61e4637985618de622863793b618de23586378fa60dea060c0c10c6b394431ac0fd1c9d18ce0cf8633853618ce0d786339c4a18ce253801e865f30ac197c13b065f0cac197c9bd06290aee19782bb857630a2318c3630c630f9c2d5462d8f9a103a2f0c0d105590d666088c3e825b2b34096435181a604ea18cc10b0633221c156412d972e2f4a094c12d025304a4199412b8a0604ae049812b8b8604ae06f812b84ae04ae2f0812b86b204ae0958319825e0c66085831984ca0c66199831986320d4606983508c571b24315c7790e1118a68538629847e42a22b8c2390ae30f9c2b8d0bf0ae11896580843c8c3f0fac30fc3f50279184e61686139426184a045c18f0117022c23b45d5a0aa175610a90528b7f1e0c0c74543959a150e5718543845e150e20985438baa1c2229dc84b0a85096e624825b9142096a28cc53b1889141661f85059822115a26bcc3109af2d5426bc0b909af02d426bc7ff0b7d09de26b827789ba04ea07ccc4501f31fe413b40e3985a038e11a80e381f2038e05080e2822311dc088c18f022304440f94137826e30ba204cc3308133d9c204c505081109a613485198a3230c2172cc3305cb07cc172c6190a4909f618d82e484d730b4135c85304d709f4135c01904d701b4135ccdd04d50af615e861f8dee187a311c9bb187d07be61f81ef81fa07be0f7862192e61042267c4cf1855187e04e84228c3b30fc30ecc050999186e4ea82f289171644617402d891630f2012c02d004b31740124123831e048e09184228c3303d424042f9988a0be654882f884ef311413bcb4d04ef301c12a427184ee09c61388619986218664548c488c2f0d0c30bc2210c2f1504225461598520b3661782cd8d560b32309c591083d0df618a837d882a0df606b835e842b08541be405184fe0146014805180a210d2308cc2b0c230cac20742d98bca0b662ef82d881bb01b406eca1701bb037420f41a18342103a296cfff0a5b14b47fe451f93ea147e5c78bd286db30cc1b6c10106db2e5c292432d985a0cb6196836d86da147e1b9851f811a147a04cc36505d9025e2118097813209ca047c097011d03f607e8c2a830b00cc0c24125824a087a2b3c5870acd18360f985368c1713ac61d46078a06006a301cc2d0c07285c2b64565985615964e185658bd6103a146c565082105861468160802f005c75940ed802e3ac2060c0c101d917f651285fd9452313209bc6bd026f04dc61445678ace30b2106c20d185d006600c8c2e895312a461745cd8b9a31122b4c5691859040e2af810289730fd425c450b8a1630c224ec6a909390b361668c2e878f0fdc1e3458b972a162a15acb310569154e2a98bd889ff06b427f45118a2230b2290c521185117ee23585fb8fb21c0a213c8d9084d17b680385eda01217b62f68ffe847f288c11f4231853e08c61188c3c888311040d645f9985a17e633e841e8bef31142fbcaa50bef204417945f58d3e13ba1b8c7f711990b1e1638414823f047c6224251987a09461b882508be721b42f9c25d179d17c678685f182e23c3a28fcc2d0a3f08f428f4431989210c60fa8431998a10c22f7c4410bdf331422340e781ce30b22f6cffd0bdb14b419a45e986ca00a22f3cc310bcf0cac22f45e380da063a04dcc3101372d3404dc09b09311786036847a8bbb1a2461f45a183ba16862d085dda0b617661eb85d983b217661ff901e8baf12ac00c45c7985a171e11e85c7811a171a2eaca91040d171e2e38c2c8ba7049c2e9c1370e0d171e0da85c7814a171e07485c780da171a044c0890ba7) (q (ReplayFast.packedGroup 6 0x18a210ec21d01d10fbe1ec83ef83ba0fbe1ff902287ab192c1eac14907ab05141ead00907ab40941eac5d907ab12841eac64d07ab198c2d14395940a18821c0c9bd09850d363ff832e80ff01fc1f24339940a0ce64b984d286430a6c0e0428787320a1e0a6862883d70a1c0f5d01f03d7163c0f5c3d503d70ff40f5c66303d707ac190c3550643074c190d12f0643140419041ef940a07ba03ec07d06730204240429380fe0a4a190c3e7064316ac1b1431f8be206ea168ce27033d06c64fa81b0857f140c15fc0e70bc50a46281845684d728142464269873209a60018628844f0f5c326403182d606ea000c001006321d46174001800200c661e80318b9200c661480318062089e61f822783fe089e622822786ee089e267822799c2089e1fd8227965e089e04b82279876089e6088227954a0bca018c1ff00633114018cb2f00633384018c5cf006316ec018c26b006300c4113cc49044f1734113c13b044f2e3c113cbd5044f27d461f4031852200c60ff8031988a00c6597803184d600c66708031812600c62e18031800200c661e80318b9200c6614803180d600c62dd80318b9e00c61258031987e00c64ea803184aa00c60c08031860e00c6286803181be00c607e8031870200c6113803193ea00c612e803184d200c62e6803181b600c60b98031921600c661d8031856600c604b8031807a00c6123803187ee00c620b8031805600c65eb8031806217a2148c1ff05233114148cb2f052309ac148cce1052316ec148c5cf052330fc148c9d505230954148c5030523089c148c403052303f4303426b83fe09ae622826b982230fa113cbd5044f0d4422841318dce117a095c34d0671041e5c78bd4812f0c7c61e40018b920006614800199c200062e180018b9e00062dd8001812600062ea800184a6000661f800183fe0006622800193aa0006113800181fa000630480018bfe000633c80018d0e00062b480018002025e08580979936025e6188097812e041e624810784d2041e13281078522041e61981078b12041e61781079866041e3cb8107988a041e5a9810793e6041e085810790a6041e172810795ca041e35c810783fa041e31581078d9a041e25681079536041e2b081079492041e28b81078642041e3968466812f30c404bcc45012f338404bcc05012f126404bc7b3023d00062ea800184a6000604980018b860006113800181fa000661f80018d120006304800183fe000662280018a2a000667080018b9e00062dd8001855a00060d6800185e200060d480018dfe00063848001985e000654d80019522000613580019866000600080979892025e11d8097980a025e08380978c3a025e04b812b872a04ae036812b99ba04ae098812b825e04ae09583ee820f3114083cc3f020f3014083c7b9020f047c083c1f1186100062ea80018a2a00061298001987e000611380018d12000607e8001855a00061788001985e00062e1800181260006000810781be041e574810789fe21d2000c5d500031454000c253000330fc000c22700031a24000c0fd00030ab4000c2f1000330bc000c5c3000306b4000c093000306a4000c1ff00033114000cce100031824000c6ff00032a6c000ca91000309ac000cc330003126c000c70900031724000c687000319e4000c5cf000316ec000c50300030004083cc05020f041c15fc11f057f1ee42c1410783e230c2000c3750003140c000c2f1000330bc000c1ad0003094c000c1a900033114000ca9b00032a44000c26b000330cc000c30f000330ec000c19b000306ac000cc29000315a4000c51500031014000cc31000308bc000c59300032b3c000c107000312a4000c0a1000302a4000c30d00030d14000c04d0003000415fc96b057f312c15fc429057f00dc15fc2d1057f0afc130440584a6101614e840598661016624840589361016622840585e210160d48405835a10161878405985e101614484058a2a10166148405880a10ce2d8843380da10ce574843385de21d2202cc49080b0134202c479080b0804202c1f5080b10cc2e8422783fe089e2dd82278b9e089e617822799c2089e43a8227988a089e617822795d2089e61f822793aa089a12fc0330049089e6228227987e089e5028227965e089e608866a80c7018c13a41078d9e041e617810781d2041e113810780da041e12f81078e3e041e1d48107868a041e083840592d6101230ecc2f0c3b06b430ec66d0add160e61f85838476160e0d48583985e160e0d685838282160e60285838c3a160e22b85838c12160e33c85838d0e160e4b585838b0619c638486718c5619c619e8671952219c636186718afa09ca2e8c4370ba118760a0861c87df03a41f7c5b107df02bc1f7c14f07df113c09d43e18c9a0f8633183e184720f861f383e08027036c09d400f9852003e1f2800f87de003e00780138026312a2d0c1a50b4340342d0c2310b4340a42d044979862125e24b813a8b4305b42d0466f891e0fa22d5d0bf0b5519b666e84228cd72f6c335c4a30cd70d4412a466987aa198a31ac3c30cad18661ab86668be3007c0b545ed877e1992215cca3085517563dd85d5987e175650285d583fe175662285d588060baa012c0251851151e622851a88cf1864233416182c2151e1428454881317c42044231846217b20e0c63503810a1e2ea82868797) (ReplayFast.packedGroup 6 0x5660e081598182056659781599e4e056600a81599e7e05661d981599f4605661518159987e05662808159a17205661a181599856056661881598ffe05661a481599656056622c81599da6056661781599bf2056600f815982d605660bb81599d5e0566330815986d2056632d81599e6e05661d68159877605660ae81598c9e05660fe81599d4205661a381599522056655281599d5205660dd81598976056661d81599ffe056676481599d860566154815987e605661b3815986ae05660c881598cbe056633381599e6205660ce81599e6605661d5815986fe05660e2815982a605660ab8159877205660ac84a18cca128632b84a19fe612867fb84a1a02212862d084a187d2128687984a1891e128613184a1885a128636184a18502152a24ccc2b093330c424cc7ff09332cb424cc3390933002c24cc48d09331264250cbc30943130c250c0bb0c21126661f84999856126661884998ffe126659684998672126600584998a3e1842246cc2b091b0ce4246c00b091b2ef4246c40f091b176c261448186721206615848183e21206618848182fe0ba223cc09d0bcd119e2ba847c880724bc21e43ff912a23321f0c81507390f6e59683db98560f6e19c83db8a1a0f6e61f83db83e20f6e61883db969a096a153cc2f054f11fc153c019054d0cde624833791420cda0b6c3db02db05b41f0c3ff204d0c060368300879f30fc1e7c5eb079f176c1e7c32b079f09741e7cbd3079f03c422843398a1e0ce62018c48854f0ea411542938ace063a0a2cc2f028b11dc0a2ccd108fd03264f980c993fe04ea005c51b00170a9c005cc2b00173114005c8150017446c005c3390017100c005c29500170004005cf27001730bc005ced300171dfc005c78300173e8c005d0fd00171434005c51500170fc4005d12b001730fc005d0b900170ff4005c50100172754005c1f1001730c4005cf3f00170d1c005c34900172d34005c17d0017047c005c2f700171924005caa500172a44005c6fb00170334005c4bb001730ec005cfff00173a84005c25b0017005c005c00b01933ab4064cc3301933da4064c369019330a4064cec70193129c064c65b01931704064cdf901930d9c064cf370193389c064c6330193007c064c65f01930eb4064c29301930704064c16b01933ccc064c4df01930fa4064ce91019306ec064c38301930574064c48f01933aa4064c2a9019306f4064c3b90193193c064c52101930654064c3c301930524064c0c9028b199c0a2c657028b3cbc0a2cff7028b0dfc0a2d00f028b0edc0a2c3bf028b19940a2cff3028b05141e7d00b079f08c41e7d029079f0fbc1e7d025079f17641e7c4a1079f192c1f042a798560a9e62282a7854e0f3e4ea8c3e854f3114153c339054f07c4153cc31054f2d34153cc2b054f0d24153c347054f3cfc153ced3054f30bc153c815054f446c153c403054f0a54153c001054f3c9c153c17f054f0bdc153c4f1054f2a84153caa5054f2a44153c4bb054f0334153d0fd054f30ec153cfff054f1434153c515054f0fc4153d12b054f30fc153d0b9054f0ff4153c25b054f30cc153c4a7054f002c153cc29054f1704153cccd054f1aac153ce27054f0a9c1e7c1fd079f3e8c1e7cdf9079f3a841e7c709079f0a4c1e7c6c30cdd002e286800b9856002e066800b8672002e618800b969a002e201800b987e002e12d800b9ed2002e000800b9e4e002e00a800b802e002e1b4800b8cb6002e79b800b877a002e79f800b875a002e1dd800b80160f3e61983cf894e0f3e28083cfa1720f3e22c83cf85ee0f3e1a383cf8c920f3e1a483cf902a0f3e15383cf83fa0f3e7d183cf9bf20f3e10b83cf9d420f3e0ae83cf8c660f3e00f83cf9c4e0f3e75683cf8c9e0f3e0e083cf82d60f3e76383cf87e60f3e74883cf83760f3e1b383cf9d520f3e15483cf837a0f3e32f83cf832a0f3e0c883cf9e660f3e33383cf833a0f3e1c183cf9e5e0f3e0a983cf87720f3e1bf83cf87860f3e1db83cf8cae0f3e0ab83cf9fee0f3e33283cfa01e0f3e7f983cf8b420f3e1f483cfa1e60f3e13183cf885a0f3e09a83ce8673143462442578a06095a134c339187d00fe01f826888671574235407f9ed201fe00a807f802e01fe1b4807f8cb601fe79b807f877a01fe151807f986601fe253807f87ba01fe14d807f838201fe060807f9d2201fe757807f9d8e01fe1b3807f8cbe01fe799807f876201fe1dd807f82ba01fe327807f87e601fe1c1807f877201fe1e1807f8cae01fe7fb807fa01e01fe00f807f82d601fe0dd807f9d5601fe761807f86ae01fe333807f9e5e01fe1bf807f876e01fe1df807f8cca01fe7f9807fa01601fe814807f82da01fe1f7807f833e01fe1ea807f80fe0a1a106c6ff041b1c24106c1150419101604b8c2888072ff42a3408197aa020615d8bd280f701ec040c08108bd0a4e7b48293802a0a4e00b829386d20a4e32d82939e6e0a4e1de829385460a4e1ee829385360a4e0e0829381820a4e75682939d8e0a4e1b382938cbe0a4e799829387620a4e1dd829382ba0a4e327829387060a4e1dc829387860a4e32b82939fee0a4e1e282939d220a4e75482939d860a4e1ab82938cce0a4e797829386fe0a4e1db8293877e0a4e33282939fe60a4e8088293a0160a4e814829382da0a4e1f78293833e0a4e1ea82938526))) (q (q (ReplayFast.packedGroup 6 0x30f402dc31b00b7016c02ec46b00bb0d0c02ec3e300bb06cc02ec49d00bb0a9415f405b96da016e3e8805b804e30aa017c7f5005f30bc017c86d005f1dfc017c8cd005f042c017c3ff005f3114017cb2d005f2cac017c459005f30cc017c23d005f002c017c54d005f093c017c46b005f0d0c017ca91005f14e4017c3df005f0e84017c067005f2f4c017c365005f0174017c1e9005f05c4017c1b3005f30ac017c3e3005f0ed4017cc3d005f016c017c2cd005f00bc21dc12f08772e5421dc47f08771b7c2f3402f985200be117802f840e00be384802f8afe00ba02ec02100bb01741da424f8a9a093e3fa824f985e093e436824f8efe093e1ff824f919a093e22c824f847a093e622824f8016093e5b6824f96a6093e3e8824f8e0e093e271824f8e02093e152824f826e093e2fa824f840e093e24e824f9852093e01e824f8102093e004824f825e093e0d9824f8a52093e1b6824f80b60ed2102cc49040b3114102c1d5040b1fd4102c5f7040b0be4102c255040b0bcc102cc3b040b2d54102ca9b040b0a84102cc2f040b21b4102c24f040b30f4102c31b040b0d0c102c77f040b0754102c7f5040b002c102c3e3040b0e84102c14b040b2f5c102c5f3040b04fc102c12f040b11fc102c6f3040b08142ce442d842a1412204cc4508132f3c204c2f30813091c29c43ff873a30aa1ecc34307b32a941ecc3d908950fbe85c819e87bf0d0c1efcaa507bf110c1ecc54d18750f562aa83d58b32138a1dac27f076b04f41dac3c10885075661881f0838707540e141a783aa069a147c3b5051d0d9e1da83de83af075c33141998cc2066200bc01706cd0da633083668183030475641778c923ab20b5c16b02ed055e0ab866483bb077432541d983b219320ccc1990cb50d9e1b4865a832f065c32f41c186ce197a0d7c1af03810f0e2eb8c2e81371ffc04d42bf94120afa1a6c34d18550efe687863e86db051429742bd8de60af2088c111185d01460288c4886af0f646154269982e09a207fc0ff06d90bde5fe82f6866303f425e429b8b960cc214ac295185507be28d81ee831b04d425c415d9ed2057600b815d86d2057632d815d9e6e0576619815d894e05761ee815d853605760e0815d81820576748815d9d5e0576763815d86ce057632f815d9e6605761d8815d877605760ae818d8c9e0636754818d9d8606361ab818d8cce0636797818d875606361dc818d8786063632b818d9fee0636807818d86fe06361db818d877e0636332818d9fe60636805818da05206361f7818d802a06361de818d854606361f9818d82da06360cf818d87aa06360c686288663273419843db8ff60f5a1ecc9d50b690f5e61583d7852a0f5e20a83d793920caa0cac1950ccd07ae81181eb87ae07ae32681eba04e07ae1ec81eb8c9607ae14281eba1fa07aa092cc49024b2d34092c12508e1088e62482238bb6088e19582238476088a1e5c0fd0b690e965a484fa86971e0c0c5433982e207a2192c4d709a90c8e1ec864a863f0574327409b971e026e5c6809a81d730f4075c5df01d71794075c32b01d71584075c0eb064906360c68c28858f0b1c615400b80160c7e28d8c4485770ca4614429586960a5667282f48017146c005421f8ffe087e436821f8bba0ffa05dc0bb185d002e615800b8016087e0f8821f986207be19c81ef8a1a07be62481ef823e30fa04dc32b0137026c09f41bb9da606ee61781bb881206ee1e581bb894e0c7a0acd0a702b342a40acca3502b328bc626400b801605662868c4881770864233409fa14e027e854809f9486027e511861080f307bc61f400b9856002e005807993aa30fa005cc3f00170ce4005cc2b001707c4005cc31001705fc005c34300171454005cb2f00173c9c005c01500170f6c005cf6900173cfc005c3b300172d34005c7ff00170d24005c159001730cc005c4a700170f74005cb2b00172cb4005c459001744ac005d11b00173b4c005cc2f00170a54005c00b00f3140403cc2e900f343f403cc50d00f30fc403cd0b900f30ff403cc2bb00f3120403cc0bb00f3287c03cc51f00f327d403ccb8f00f30c8c03cc45700f321e403cc86d00f31cac03cc73f00f3130c03cc21f00f3027c03cc079037702ac0ddce2703773e8c0ddcebb037719e40ddc29b03770a8c0ddc017037737e40ddc1fd037707040ddc3690377007c0ddcea1037703040ddc65b037705ac0ddc34703771bdc0ddcaa503771b8c0ddcead03773cdc0ddc177037706ec1d2c34b074b30ec1d2cfff074b3b1c1d2c3ad074b3aa41d2c2a9074b06f41d2c7c7074b0d9c1d2c3bb074b06441d2c357074b197c1d2c15d074b06741d2c667074b3ccc1d2c64f074b054c1d2cf2f074b0e0c1d2c3f3074b0dfc1d2c3b9074b0edc1d2c3c3074b0efc1d2c657074b19941d2cff7074b3fcc1d2d00f074b16841d2c3e9074b43cc1d2c48f074b098c1d2c42d074b10ec1d2c281074b0e946144481986212063ff8481965a120619584818dee0d2a15dc33905770aec240c0fd0919071607e840e82b330ac0acc159038b275461f415987b605666198159894e05667b481598a2a05668958159a236056661581598672056614a815983e20566618815982fe05662408159a1fa0566286815987e2056661f815987fa056624c81598d12056633e81599c4e05661ee81598536) (ReplayFast.packedGroup 6 0x12ca021c1ff008700bc021cc33008707c4021cc31008701d4021cc49008744ac021d11b0087002c021c1e500870d54021c3fd0087163c021cfa300873cfc021cdf9008730ac021c67d0087389c021c0fd008708f4021c4850087026c021c2ad008706ac021c19b008719e4021c6870087006c021d0b9008700e4021cc4900873da4021cea100870d1c021c177008730cc021c4a700870f74021c3490087007c021c1af008705ac021cea900873b24021c199008700c4021c1bd0087065c021cf3900870eb4021c3bb00870c7c021cf2700870054021c3b300870a8c021cf3300870e0c021c3b9008718d4021cff700870f14021ced300871864021cf2f00870dfc021c3b7008717b4021cff300874044021c16d008730bc021c1ad00873114021c23d008700dc021c49d008712ac021c30f00871904021cfff00870aa4021c19f0087402c021c1910087429c021d0a9008740a4021c19d00870e2c021c38d008728bc021c1530087093c021c1a50087003c021d00700870524021d02500870de4021c1dd00870764021c367008742fc021c1d3008719a4021c20f03ad00e66228039953600e65958468806f312401bcf69006f0d1c01bc177006f30cc01bc4a7006f0f7401bc349006f007c01bc1af006f05ac01bcea9006f3b2401bc199006f00c401bc1bd006f065c01bcf39006f0eb401bc3bb006f0c7c01bcf27006f3ccc01bc383006f0ee401bc635006f3fdc01bc619006f3cbc01bc37f006f0edc01bc5ed006f3fcc01bd011006f005401bc3b3006f0a8c01bc3c5006f311401bc23d006f002c01bc459006f0ad401bc113006f11a401bc573006f154c01bc307006f2a6c01bcc3b006f3ffc01bc365006f10c401bc641006f18ec01bc2ed006f080401bc039006f067c01bc0a9006f028401bc437006f312c01bc399006f053401bc043006f011c01bc15d006f00dc1704075805e01d67d180759ed201d6619807583fe01d60f880759e7e01d67508075986201d61a3807582ee01d6253807587ba01d66fc8075985601d61a48075803e01d60d780758cfa01d6713807582d601d675480759d9201d60cc8075806201d60de8075832e01d679c8075875a01d61dd8075863e01d67938075802a01d61d98075854601d67998075870601d61dc80758c6a01d67fb8075878a01d6005807581fa01d611e8075890a01d604d8075855a01d676980758c3201d6797807586fe01d61db80758bda01d67f98075a02201d60d680758cf201d63438075803601d6622807583ca01d628c8075874a01d608f807585ee01d61a18075954a01d6320807588b201d661d80759ffe01d61548075a01601d60c88075833a01d60a98075834a01d68038075834601d60b88075836601d61338075a05201d66228075986201d608f8075965a01d61d28075969a01d628c807582da01d661780758cf201d63438075a23601d687e8075a25601d6322807580ea028e1f480a38dbe028e10380a387fa028e18880a38bce028e23280a3971a028e1f880a3914a028e5f580a38a3e028e2f280a381460a9639982a588063132133cc2f04cf06b4133d0f504cf43cc133c48f04cf12d4133cb0d04cf1a7c133c24f1851068e01781a39f46068e7b481a39866068e0ff81a383e2068e79f81a39d42068e61881a3868e068e0bb81a3894e068e1ee81a39bf2068e61581a38692068e00f81a3835e068e33e81a39c4e068e0b581a39d52068e76481a38332068e01881a3837a068e0cb81a39e72068e1d681a38776068e18f81a39e4e068e79981a38706068e1dc81a38c6a068e7fb81a38016068e07e81a3847a068e24281a38136068e15681a39da6068e30c81a39e5e068e1bf81a3876e068e2f681a39fe6068e80881a3988a068e28c81a3954a068e7ff81a3a016068e17b81a3874a068e32081a38552068e0c881a3833a068e0a981a3834a068e80381a3823e068e22c81a3802a068e1d981a38546068e1e281a3985e068e0d681a38036068e0f281a383d2068e24e81a3834601d68148075988a01d6618807585ee01d65a6807582da01d661780758cf201d63438075a23601d687e8075a25601d685c80758c8a01d61f4807587fa01d61f88075814601d610f80758e1201d6302807588da01d64528075867a01d610c8074843f30bc10fc22f043f0d1410fc71d00eb12a403ac47d00eb40c403ac075043d093e2aa824f8176093e1a28708814742e4051d11b01473114051d12b014728b4051c505014725ac051c0a3049f40c410fd01903d5068e13181a3891e068e09a81a38d86152a04dcc31013730ac04dcc450137099404dc2710137312404dc1a30137146404dcb4d01370e9404dc2f701372cb404dc2230137026c10fc46d043f099c10fc6e7043f08ec10fc35b0529081661582058aaa0df2017c02f040b31140ff41d58b720f5a033c34f091100be017806793aa30aa02ec2e300bb000c11f405b87aa30aa017c1ff005f0754017cc2f005f1dfc017c02f00b7087c615402f80b600be150802e80b71a24615402f985e00be3bf802f90da00be622802f83aa00be3fa802f919a00be017805b9876016e5528636805f0754017c7f5005f30bc017c86d005f1dfc017c3ff005f2334017cc33005f0814017c459005f3124017c23d005f07c4017cc45005f002c017c02f00b7281402dcbbd00b7)) (q (ReplayFast.packedGroup 6 0x30ac010c11f00430d54010c3fd00433124010c28500430fa4010c9d50043003c010c815004315cc010cfff004313c4010c1f1004301fc010cf3f004300e4010c14900431904010c34700433e8c010cea1004308f4010cf270043154c010c365004318ec010c35d0043008401bc1b3006f010c01bc409006f21e401b4043823e010e622804393aa010e02184508043002c010c1ff00433114010cc33004300bc010cc2b00432754010c4f10043003c010c1f1004301fc010c55300430d94010c35d004308f4010c63b004343f4010d12b0043446c010c1e50043047c010c35500430ff4010cc4900430a14010c3e900432054010c57300433ffc010cf3f004300e4010c14900431904010c34700433e8c010cea100433c9c010c2ed0043008404fc2ad013f031c01bd0b9006f114401bc411006f389c01bced3006f0b8c01bc14d00e90086619802183e2008603f80219e7e008614e80218356008600d80219da600860bc80219c4e008608f8021989200866228021902a00861838021801600862a9802186ca00861008021883600866198021847a008631d80219bf200864ea8021a17200862288021806e00860218021804207a203fcc4500ff275403fc81500ff099403fc27100ff312403fc51900ff2d3403fc11f00ff2cb403fc22300ff153c18a40759ed201d60bb80759d8e01d60cc80759e6e01d61d68075877601d618f8075838201d67998075870601d61dc80758c6a01d67fb8075986601d6253807587ba01d61a480759bf201d600f8075835e01d674880759d5201d676180758c3201d6797807586fe01d61db80758bda01d67f98075a02201d600a8075877a01d61518075878a01d60cf8075850e01d604f80758b7201fa023c879008f063c023c3cf008f19540e240439892010e622804393aa010e40a804389e2010e23480438ae6010e18380438aa6010e1a180439876010e1b2804381e2010e100804386ba010e0148043840a010e217804385c6010e15b80439852010e2308228801f00bc007c0fd001f006c007c1ff001f30cc007c23d001f002c007c485001f07c4007cc2b001f19f4007c687001f19e4007ce27001f026c007c2ad001f01d4007c043001f072c007c1cf001f06d4007c171001f06cc007d0b9001f00bc007cfa3001f3da4007cf3f001f3a84007cc31001f0d1c007c177001f30cc007c4a7001f0f74007cdf9001f30ac007c349001f007c007c1af001f05ac007cea9001f3b24007c199001f00c4007c1bd001f065c007cf39001f0eb4007c3bb001f0c7c007cf27001f3ccc007c383001f0ee4007c635001f3fdc007ced3001f1864007cf2f001f0dfc007c3b7001f17b4007cff3001f4044007c1ff001f00e4007c149001f1904007c2a9001f0644007c19d001f054c007c1a5001f4034007d029001f08c4007d025001f0774007cc49001f44ac007d11b001f002c007c1e5001f0d54007c3fd001f163c007c015001f0ecc007c2a3001f0f14007c16d001f30bc007c1ab001f066c007c1ad001f3114007c047001f2cb4007c5a1001f429c007d0a9001f0e64007c38b001f0e34007ca2f001f0284007c6ab001f028c007cc29001f003c0a1cfff02873ff40a1c52d02870ae40a1caa50287157c0a1c1930287104c0a1c1d902870d140a1c3670287050c0aed0bf02bb312c0aec1d302bb061c0aec66902bb01ac81740a1988a028618780a19ffe02820a4cc4502932a4429a40a38d56028e7b480a39e4e028e75080a3868e028e0bb80a39866028e25380a387ba028e6fc80a39856028e1a480a3803e028e0d780a382d6028e75480a39d92028e01880a3837a028e0cb80a39e66028e1c180a38772028e31a80a38c32028e79780a386fe028e1db80a38bda028e7f980a3a016028e0cc80a39e72028e1d680a38776028e18f80a39fee028e80880a3802a028e1d980a38546028e1e280a38016028e0f280a38c82028e10380a38552028e0cf80a380fe028e0c880a3850e028e0ce80a38bb6028e0a980a3852a028e0d280a38de6028e36e80a3a00e028e01380a3987a028e81780a389ea07aa050cf6901433cfc050cf2701433a84050cc3101430d1c050c177014330cc050c4a701430f74050c3490143007c050c1af014305ac050cea901433b24050c031014306f4050c19701433ccc050c38301430ee4050c63501433b4c050c61901433cbc050c37f01430edc050c5ed01433fcc050d00b01430664050cf3901430eb4050c3bb01430c7c050cff701434044050c01501430ecc050c2a301430f14050d11b01433114050c00b01430794050c4ab01431904050c2a90143067c050c1910143429c050d0a901430674050ca23014328bc050c15301430694050d0070143087c050c70701432db42f340478072011e62480479ed2011e1a3804782ee011e6198047894e011e1ee80478692011e00f8047835e011e0b580479d52011e76480478332011e0188047837a011e0cb80479e72011e1d680478776011e18f80479e4e011e79980478706011e1dc80478c6a011e7fb80478c32011e797804786fe011e1db80478bda011e7f98047a022011e00a80478766011e1518047878a011e00580478226011e23480478ae6011e2a98047860e011e32080478686011e61d80479ffe011e1b28047833e011e10080478052011e1cc8047885e) (ReplayFast.packedGroup 6 0x461dd8011863e004600a8011877a004615180118122004661480118aaa0046049801186ae004633e80119c4e00460188011855200460ca80119e5e00461d580118772004631a80119fee00461e280118ff6004614a8011a23600460468011812a00468958011801600460f2801189e200462b98011823e00463ef80119ffe0046624801186aa004679f8011a01e00461cc801187fa0046769801187de163a007c02f001f30cc007c1ff001f003c008cc2b0023004401fc1f11861004662280118ffa00465028011987a0046500801193ea00462818011847a0046005801193aa00461958011807e0046008804388b2010e0218059862a01661bd80598aaa016661d80599852016618d8059812e01661598059807a01661b0805987ee01661f68059827a01661e0805980c60912021c1ad008730bc021c29d006b2ef401acbc3006b281401acc3d006b282401ac503006b08f401ac329006b14fc15f401193ea0046500801186560046622801193aa00463fe8011940a004661e8011941200462818011847a0046005801189e2004623480118ae6004608f801196aa00461a1801198760046624801184ba004618d80118c22004618a80118b720046614801180d600461598011807a0046194801181c20046071801189d6004618580118056004613c801181f600460548011824200460088035806a010e1f180438336312a01fc9f5007f280401fc32b007f311401fc9d5007f1ff401fca05007f30f401fca09007f140c01fc23d007f002c01fc0fd007f149c01fc329007f07c401fcc2f007f30a401fc09b007f155401fc6ab007f0ab401fc295007f06b401fc35f007f083401fc18f007f2d5401fcbc309e1003e007803f83e230c2007c00f185d00862288021988a008628c8021969a010a007c021001f30cc007c02f001f07fc007cc45001f30ac007c9d5001f003c01fc1f1007f01fc01fd11b007f3e8c01fc23d007f44ac01fc00b007f079401fcf27007f01ec01fc09f007f0d5401fc3fd007f163c01fc14d007f0ab401fc451007f104401fc215007f016401fc171007f06cc01fc075007f00fc7694075988a01d640a8075848e01d61d080758a7201d6222807588d601d613f8075826201d61e48c3a807f42e401fcc45007f2cb401fcf3f007f275401fc039007f052401fc641007f0d1c01fc815007f3a8401fc0a3007f11ac01fc131007f3ffc01fc03f00eb389c03ac87900eb16cc03ac3cf00eb0d4403ac5b7038901660ff8059988a01666198059805e0166615805993aa01660078059801601660f8805980fe016611e80599f460166010805980f6016604f8059a256016688d805983ca01661aa805987fa01662c78059829a016615680598822016610a805988b201660a4805983d2016602c8075988a01d64ea8075882201d659680759e7e01d66198075847a01d679380759da601d604c807480b3091c02cc3a100b313bc02cc44500b301642a04099a1720266622809993aa026601c8099829202663208099868e026640a80999d4202660ae809988d6026609880999ffe026601f80999c4e026643c8099818e026604c85b282bb42e40aec34702bb27540aec81502bb2a940aec6f702bb3ffc0aec31502bb10540aec03f02bb0f3c0aec6591c4d01d6622807593aa01d60a48075807201d640a8075801601d603a815d848e0576566815d8a72050a0a6cc33029b07c40a6c07f029b06b40a6c29d029b006c03a4143845e13f203aced300eb311403acb2d00eb116403acf3f00eb30cc03ac9d500eb00e403ac14900eb190403ac34700eb205403acea100eb08f403acf2700eb42e403ac45100eb104403ac075028705c40a1c0a3028711ac0a1c13102873ffc0a1c03f0287389c0a1c879028716cc0a1c3cf02870d440a1c5b7081d04c61bd81318abe04c63ec8412814742e4051cb2d01473cfc051c34701472754051c81501472a94051cb6d01473ffc051c03f0147389c051c87901470f3c051c131062901d676980758c8201d61a3807593aa01d640a80759d4201d624e8075861e01d67ff8075807e01d6713807590f201d62d9807586ca0a9a01fcf69007f05dc01fcec7007f066401fcf37007f0eb401fc3bb007f0c7c01fcc33007f129c01fc3dd007f0d2401fcdf9007f007c01fc1af007f3a4401fcea9007f3b0c01fc197007f3ccc01fc383007f0ee401fc635007f3fdc01fc619007f3cbc01fc37f007f0edc01fc5ed007f3fcc01fd011007f005401fc3bd007f0a8c01fc3c5007f01d401fc03f033d027e622809f965a027e0f8809f93aa027e40a809f8a32027e5a6809e81431b9c050c3450143177c18a409f88a2027e291809f8986027e5f6809f8dce137203dc1ff00f7311403dc02100f72cb403dcc2b00f7275403dc00f00f707c403dc81500f7312403dc51900f72d3403dc4510087148c021c4c30087287c021c6e7008701ec30840379ed200de0bb80379d8e00de0cc80379e6e00de1d68037877600de18f8037986600de253803787ba00de6fc8037803e00de0d780379d2200de75480379d8600de0cb80379e6600de1c18037877200de31a80379fee00de8078037802a00de1de8037854600de1e28037a17200de10b82d0804330bc010d0fd004344ac010c1ff0043446c010c00b00430794010cc33004300bc010cc450043))))) (q (q (q (ReplayFast.packedGroup 6 0x1660248059899e01660f880598016016607e8059853a016661780598822016610a8059807201660a48059988a01666158059902a016642d8059825a01660f98059881201661178059827e01661038059965a01660a580598f42016601080599892016603a8059836201662f380598c2201665aa84a48093012402cc1f11861012602480598a0601665048059849601665028059987a0166194805998520166500805993ea01660ff8059988a016600480598ffa0166615805993aa016619580598aaa01660a480598072016614a805982e601661af805980da01665aa8059985e01661d3805990b601660f98059977a14da024c04900b307c4618404983fe012662280498012012600d8049849601260058049985601264ea8049829201260f880478ffa011e2838047965a011e5958047985e011e42d8047825a011e0f980478362011e1178047840e011e19280478ade0c62020c5550083157c020cc290083025c61d403580e60e6a015c227005719a42b84011985600462aa80118ff6004607e8011802200ae2e583d6802330ac008c7fb00231554008c0fd00230754197400983fa00260048011986207c2004c0091855003e61d800f9ffe003e169800f866a0de2004c00f00130024008c78d00231214008c68900230044015c1ff00573114015c9d5005711ac015c02b006b30f401ac027006b1f4401ac371006b21b4617402b93aa09a2008c00f05d100260078009801200463c18c2e80133e8c004cf69001307c4004cf3f00133c9c004cea100130d1c004c177001330cc004c00f001305ec004c1ff00133114004cb2b001330ac004c9d500130524004c64100133b1c004c19900133cdc004c3ad00130eec004c31f00130054004c3b300130a8c004c4a700130f74004cdf900130d24004c01f001306bc004ce9100133aa4004cec30013065c004cf3300130e0c004c3b9001318d4004cff700130f14004d12b0013446c004c00b00130794004c2e900131464004c35500130ff4004cc4900130994004c485001311ac004cb2d00131164004c23d00131514004c03500130044004c2ad001303f4004c0790013016c004d0b9001330f4004d031001330a4004c06b0013009c004c361001330bc004ced300131b24004c6cd001308bc004c7d9001304c4004c61900130024015c315005730ec015cfff00573cbc015c55b005700f4015c6dd005713e4015c2b30057403c015c37f005700ac020c047008304d4020c16d00830edc020ce27008304f4020c5ed008300c4020c2d700833fcc020c2a900833fb4020d00b00830644020d007008340a4020c19d00834094020c3230083054c020c22700830cd4020c379008319a4020c1d3008342fc020c36700830584020d0bb00830f9c020c1c3008318a4020c15900830554020c53107c900d66158035812600d60488035985200d62aa803589c600d63ec829480230a74008c00f002330ac008c2e9002330cc008c17b002307fc008cc4500232754008c1490023002c008c51900233124008c26500231214008c46b0023084c008c459002308f4008cc2f002300d4008c34b002330a4008c36100230124008c2fb00230204008c04100230a7c008c395002330f4008c51100230ca4008c37300230294008c21b00231144008c2e30023059c0084041965601066178041828601066198041806a01062a2804188b2010611e80418cfa01060208059893a016610d80598a2201663a58059987a01664b98059844a2ca2024c4390ac5010633e80419866010611e804188b20106617804186960106614804186c201062a280419656010618780418dfe010661d8041807a010602c804181d2010607380418a12010661980418016010603180418082012618680498092004202ccc2f00b30d2c02ccc2900b301ac02cc4ff00b330f402ccbaf00b1018e61d8063985e018e1a580639852018e37f8063807a018e33e80638286018e00480638a8a018e0058063827a018e03180698bd20162031cc3b00c730f4031c06b00c70acc031c32d00c70b3c13040598e0e01663668059985e016616080598cf201663438059828601664b980598952016618280599652016619e8059822e1892021c31b089900be622802f902a186a007c00f03f90046624801184fe00462158068801f003c008c1f11861003e0078011985600460488011985200462aa80118126004601780119866004611e8011801600463fd801183fe0046622801193aa00461ab8011879600460088043807e010e0f8804381360ab201fcc2b007f024401fcc29007f155401fc093007f1fec01fc295007f311401fcb2d007f0cac01fc5eb007f176c01fc25d007f275401fc3cb007f006c01fc357007f1a1c01fc149007f00e401fc5df007f179401fcc33007f08f401fc1ad007f30bc01fc6ab007f18ac01fc709007f02ec01fc24f007f1f6c01fc22f007f12bc01fc92d007f026c01fcb95007f113c01fc0af007f073401fc22d007f0ea401fc43d007f02ac22b4011805e00467d180119ed2004679380119d4200461a3801182ee00466198011894e00461ee8011801e00466fc8011985600461a48011803e00460d780119d22004675480119d9200460cc80119e6e00460ff8011988a00464ea80118292004601c80118c8200467618011832e004679980118762) (q (ReplayFast.packedGroup 6 0x1a1c009c6790027004c02cc18d00af30a402bc09100af096402bc00b00af130402bc85b00af00a402bc47700af0f0c02bc12100af01b402bc25f0939004e61e80138082004e0fe80139856004e40a801393aa004e004801384b2004e61d8013861e004e4b880138abe004e3568013893a004e2058013881a004e2098013880e004e0ff801382e2004e46780138236004e00980578b26015e566805788d2015e2358057978a015e3e880578fb2015e19f8057852a015e3a5805780fa015e17280d8809f1aac027c5670ecd010661580418012010622c804188a60106020804f823e013e61881f0808f015c6174041808e010607e804198560106004804188a6010622c804180b2010661d804193aa010640a80418746010654d80419542010612a80418226010622d80418016010662480418082013e0d6804f8dee013e0f8804f9862013e5aa804f809e01ce123807387f601ce1f58073985e01ce61e80738f0201ce3bc8073879601ce2ce8073862a01ce05f8073894601ce06480738bbe01ce2f28073842a01ce4b5807387be01ce6268073876a01ce20e80738afa01ce10c8073829601ce1108073860a01ce21f8073887a01ce0658350809f30ac027c9d5009f2054027c009009f0e8c027c041009f1bdc027c1ad009f011c027c0fd009f002c027c4d9017d0106027804198920106023804181fa0106615804180120106229804183fa010622c804180b2010661d8041902a01064ea804184aa010622e804184b20106005804180e6010603c80419866010613280418936010631d804186ba0106617804185c601062518041987a01061fd804080f3002403cc4c900f330ac03cc00900f3114c03cc1fd00f3116403cc05900f301cc03cc9d500f3205403cc3a300f32a6c03cc11300f3013c03ccc3b00f101ce0f88c30809f30ac027c815009f2754027c047009f03f4027c009009f0e8c027c00b009f140c027c4c7009f0a3414e40479856011e004804788a6011e22c804780b2011e61d804793aa011e40a80478746011e12a8047856a011e22d804784b2011e0058047808e013e617804f809e01ce0d68073855a01ce0f88073986201ce5a68073989201ce1328073986601ce2648073835a01ce5508073888201ce2248073863601ce13f8073987a01ce0a5807380e60882027cc2b009f0024027c453009f1164027c04f00f7047c03dc1f11861015e42c80578b22009a027cc2f009f011c027cc2b009f2054027c459009f0024027c453009f0c1c027c9d5009f0954027c059009f0ad4027c3a3009f1174027c45b009f0964027c00b009f3124027c1f1009f30c4027c07b009f30cc027c265009f126c027c1df009f073c027c2ad009f0d74027c029009f158c027c22b009f015c027c14b009f10dc027c15b009f0134027c04f01030884040c1ed010330a4040c56701031aac040c47d0103048c5e5407f80fe0ab2020c09700830104040cc2901030c54040c6ab01031f64384407f885e158a03dc00900f7132c03dc4c900f730ac03dc00900f7114c03dc1fd00f7116403dc05900f7275403dc81500f7044c03dc3a300f72a6c03dc1f100f730c403dcc3b00f330bc03cc1f300f3205403cc85b00f301d403cc09700f3010403ccc2900f3150c0a24075985e01d6574807590b601d61df826a80e7216c039cb9704d5011e00480479856011e4ea804780e6011e0238075986207c2039c07300eb1dfc6174073989201ce6158073902a01ce4ea80738d1201ce22c8073801201ce2298073860e01ce1d1807388ba01ce12c8073801601ce0398075986601d624d807584ca01d631d807583ea01d61718075894601d61048075987a01d610a8075854201d61fd839680e730ac039cc2f00e72054039c68900e714ec039c1f1186101ae618806b989201ae285806b866e01ae3d082dc80d330c4034c53d027d000e00480038746000e1ba80038a06000e12c80038522000e1718003800601a60da8069847e01a60f480698ba601a661e8069966601a606280698b2610a2024c049185d018e1bb806387f6138202dc4bf00b728141584059954a00ba024c18f009333ec23e404788b2011e22980f8804f009c6174009801207f2013c18f004f11dc013c10903e5004e076801391e207ca008c09101c10026242800980120046617801190b60046008801395b6004e0d880138f06004e0ff8013988a004e5508013808e004e07e8013899e004e03c80139856004e235801385e6004e61e80139656004e5968013804e004e1e180138dba004e18a80138b3a004a023cc2b008f0044023cc2f008f1e0c023c009008f216c023cadb008f07fc023cc45008f2a84023c24b008f002c023c9d5008f0d2c023c02f008f30a4023c459008f2cac023c091008f0f0c023c137008f127c023cc31008f0524023c111008f149c0234011802201260f88c3080230124008c0fd002307fc008cc450023133c008cc2b00232054008c39d00230024008c00b00230524008c03900230164008c503002327d4008ca0500232804008c32b0023004402dcc3d00b730bc02dc31500b70dec02dcc2900b7216c02dc1f300b7010402dcc3b00b701ac02dc2b300b7091c02dccad00b70fdc02dc3ed00b700f402dc4f900b70db402dc12100b706b402dc6f700b70ed41414059801201660ff8059988a) (ReplayFast.packedGroup 6 0x136026804f83ea013e029804f860e013e0f6804f978e1852013cae9004f07cc013c85b004f0efc013c3c3004f009c027c207009f24d421e404783fe011e00480479856011e40a80479866011e0098047985e011e01580479536011e548804783e6011e55280479876011e4ea80478006011e1ce804784b2011e023804f90b6013e02780579852015e04b801a808f0024023c013008f00ac023cc2f008f0ddc023cc3d003730cc00dc1fd00372a4400dc047003730ac00dc0410037002400dc259003707c400d402b985600ae0fe802b902a00ae4ea802b800600ae1ce802b985e00ae624802b808200ae004802b84b200ae005802b831600ae614802b8056015e24d805786c2015e27080578a06015e17380578422015e20880579876015e1328057842a015e0c680578052015e13f80578426015e2258057879a11aa015c1ff00570024015c041005707f4015cc2b00572054015cc330057004c015c9d50057000c015c39d005730bc015c25900570bcc015c46b005700ac02bcb2b00af2ec402bcbc700af2cb402bc3c300af04dc02bc49f00af30c402bc14900af166c02bc577022100ae004802b985600ae4ea802b802600ae0f8802b986200ae01c802b83fa00ae615802b93aa00ae0a4802b801200ae40a802b985e00ae0c5802b985200ae001802b842200ae61d802b831a00ae235802b842600ae619802b808200ae0a1802b83e600ae619802b84b200ae02c802b8216015a001cc2f00073124001c2850007002c001c1e500070d54001c041000730ac001c1fd00073a84001c00900070964001cf2700070054001c689000719f4001cfa3000707c4001ce27000730c4001cf3f00070d24001c347000705dc001ced300070da4001cf3700070eb4001c1d100070a8c001c00300572a44015caa100572a6c015caa5005743f4015c4bb005730ec015cfff00573b1c015c1c100573ccc015c38300570724015c31f00570fcc015c073005730cc015cf690057129c015c49b00570994015c3b900570f74015c06300571384015c63b005707fc015c63500570c84015d02f00570dbc015c37500570e64015c133005737e4015d11b00573fdc015ce91005742e4015c2d30057007c015d00f00573aa4015cff1005700c4015c19f00573b0c015d00b00570aa4015c58f00571864015d02900570644015c3af00573cbc015c32300570aac015c19d00570d8c015c1bb0057055c015c1530057058c015cfed005708c4015c00f005740940154073801201ce020807381fa01ce6158073802601ce0fe8073800601ce5528073987601ce54d8073952201ce33e8073985e01ce6248073902a01ce4ea807384b201ce005807383fe01ce0398075893601d6132807580c601d6270807590b601d661e807586de01d61ba80758b8e01d61668075878601d60998075985201d61038075831201d60488075831a01d61b085ae80e730bc039c1fd00e7000c039ca9b00e72a44039c1f300e70024039c04100e703f4039cc2b00e7004c039caa500e730ec039c25900e707c4039c67d00e701cc03ac85b00eb006c03ac145080901ce0048073808201ce07e8073985601ce009807383fa01ce001807384b201ce0f880738cfa01ce617807386ee01ce61e801b9536006e548801b83e6006e618801b902a006e4ea801b90b6006e03a801b877e006e166801b804e006e1e1801b96da006e596801b88ea006e614801b80da006e24e801b8dbe006e048801b81d2006e0b8801b8c7a179a009c01b1791000e004800384b2000e07e80039892000e615800383e2000e61880038cf2000e34380038cfa000e61780038082000e0fe8003902a000e4ea80038016000e0c580039852000e04880038ad2000e61e80038026000e61980038936000e1328003815a000e1b0800389c2000e31d800385d6000e0ff800386ea000e099800388d2000e235800380a2000e1ae8003831a000e0018073837230ea009c00900270964009c1fd002730ac009c815002730bc009c18b002730a4009c091002703f4009c67d002715a4009cc3d002707c4009cc3100270104009c9d50027004c039c85b00e70bac039c1ff00e70524039c46900e700e4039c3c300e70444039c49d00e701b410e40138012004e12c801383fa004e6158013902a004e61780138316004e61480138122004e07e80138cfa004e2b48013987a004e0f880139862004e33c80138d0e004e4ea8013802601ce57280738d5a01ce1608073809201ce12b80738afa01ce18b8073867a01ce4b58073852201ce0588073885201ce087807383fe00ba009cc2f002730ac009c00900270964009c0fd002707c4009cc31002707f4009c81500270104009c9d50027002c009c01300e70c64039c1ff00e70524039c14300e72b3402cc85b00b30f0c02cc0ff00b305c424e401383fe004e004801384b2004e0fe80139856004e40a8013985e004e0c580139852004e048801381fa004e33e80138ad2004e61e801383e2004e618801393aa004e0a4801388d2004e0f980138286004e5668013802601665e38059862e11da009c28900270024009c259002707f4009cc2b00272054009cc2f0027062c009cc2900270244009c0fd002719f4009c569002707c4009cc3100272754009c1490027050c009c04100272b34009c46b0027084c009c1f30027))) (q (ReplayFast.packedGroup 6 0x30c4012c815004b2754012402180360086615802180120086001802187f6008661e8021985e00861238021808200860fe8021902a008612c8021986600860278021985200860488021804200ae548802b953600ae0158037826e00de24e80378dbe00de24f803782e2142a015cc33005730bc015c1f3005719e4015c68700572054015c4a9005700ac01bcb4d006f07c401bc8a1006f01a401bcb9d006f00dc01fc709007f181423640378b2600de1a28037960a10f2015c1f118610086015801b8012006e12c801b81fa006e615801b8d12006e624801b83e2006e618801b8cfa006e001801b87f6006e61e801b985e006e123801b8082006e0fe801b902a006e4ea801b8016006e25f801b89a2006e18b801b801e006e619801b84ca006e0ff801b855a006e03f801b8292006e1d3801b885e006e235801b978e006e596801b807e006e21a801b831e006e072801b893a006e103801b8dbe006e057801b82e2006e2f3801b9446162a007cc2f001f216c007c049001f1254007c207001f07fc0a4400383fe000e00480039856000e001800f902a003e4ea800f801e006e0f8801b9862006e08f801b978a006e5968020801f07fc007401790b60062007c1fd001f011c007caa5001f3ffc007cc2b001f1a24007cfa3001f3c9c007ca91001f2a6c007cc2f001f12ec007ced3001f005c007cf37001f002c007c009001f0964007c0fd001f006c007c1f1001f3cfc007c3ad001f3a84007c67d001f389c007c4a7001f0f74007c321001f0304007cec7001f0704007cf33001f0e0c007c1c9001f0c7c007cc31001f0d1c007ce91001f3aa4007cec3001f1864007cf2f001f0dfc007c1c7001f18d4007cff7001f403c007c003001f047c007cb4d001f0d24007c1e5001f0134007c3f1001f446c007cc3b001f2a84007d0fd001f0104007c013001f1404007c815001f2754007cbc7001f2cb4007c5c7001f096c007cf69001f0edc007c5ed001f3fcc007d00b001f40a4007c053001f30f4007d02f001f0b34007c323001f30a4007c091001f0634007c0ad001f098c007cdf9001f007c007c031001f0aa4007c191001f0674007c153001f0694007c231001f4094007c227001f08e4007c00f006f138401bc317006f039401bc08b006f09cc01bc21b0939003e7ff800f86ea003e85c800f806e003e099800fa17e003e1f4800f801e015e1d780578cd218c2029c00b00a70024029c25900a703f4029cc2b00a707c4029c00300a730c4029cb4d00a707f4029c04d00a7047c029cb2d00a7096c029cbc700a730bc029c04700a72a94029cc3b00a7004c029c67d00a70ddc029c31b00a70ca4029c39700a730a4029c03f00a71aac149401b985e006e023801b8012006e07e801b9856006e009801b8cfa006a027c6ab009f1634024401b9536006e548801b9866006e0f9801b8012006e12c801b8036013e42d804f987a013e0a2804f86ee0aea026c047009b2a94026cc3b009b2a84026c343009b30ac026c003009b0104026c815009b2754026c009009b0964026c00b009b07c4026cc31009b2d34026c11f009b2f14026c04d009f126c027c063009f2f1c027cb2d009f30f4027c2cd009f30a4027c091009f0634027c361009f09fc027c44b009f10b4027ca1f009f2fb4027c639009f0cac027c277009f1b9c14a404d8012013612c804d8006013607e804d985601360fe804d808e01360f8804d986201365a6804d985e013654d804d95220136020804d8026013640a804d93aa0136619804d914201360348058808f000c015c1ff005730ac015c9d5005705fc015c1f1186100960ff817c8007002c001c00900070964001cc2b00070104001c02500072a84001c343000700ac001c003008f2754023c047009b1384026c04d009f0a7402d404d954a013661d804d8016013661e804d8636013614e8396808f002c023c503008f0a7429c402583fe00960fe80259856009640a8025985e00960c58025985200964ea8025800600961ce80259892009602080258012009612c80258016009623580258426009601280478936011e1b0804789c2011e10880479876011e1328047831a00a2012c009004b0964012c00b004b07f4012cc2b004b2054012c9d5004b0bcc012cbc5004b11ac012cc2f004b062c012cc29004b00ac012c003004b0e74012cc49004b0104012cc33004b1044012c047004b2cac012cbc7004b2f04012c3c3004b04dc012c49f004b30c4012c149004b04c4012c111004b30ec012c06d004b0c0c01240478012011e12c80478016011e0fe80479856011e40a804793aa011e17980478006011e01580479866011e61780478316011e1ce80479892011e020804785ce011e108804781aa011e61d80479782011e0128047895600ce5958033978e0062012cc29004b04dc012c49d004b0094019c29d006700cc294402b985600ae4ea802b800600ae617802b989200ae020802b801200ae12c802b801600ae01580479542011e55280479876011e023804d89360136270804d8a0601361b7804d86ea01361ec804d8a9a0136228804d88220136132804d883a01360ff804d80160136004804d84b20136020804d80c6013661e804d83fa0136552804d95360136548804d86860136624804d9856013640a804d93aa0136013804d8c760136099804d85c6) (q (ReplayFast.packedGroup 6 0x5618d801589c2005661e80158522005614d80ea801b000c006cc49001b30cc006cc2f001b30ac006c9d5001b0024006c259001b22fc006c0fd001b07c4006cc31001b0524006c1ad001b002c006c2ad001b09bc006c26d001b042c006c013001b19f4006c815001b0054006ca9b001b2a94006c313001b0e5c006c1f3001b30ec006c419001b0c74006c31b001b30f4006c85b001b11ec006c06d001b1634006c0e9001b30a4006c18d001b09fc006c12100190056618801582920056619801584b20056235801585e600565aa80159762005642d8015807200565968015801e00560f980158f46005623d801588e6005609d801580da005631e80e8801f0524007cc33001f216c007c0390a49000e0ff8003801e000e00480039856000e40a800393aa000e00a800383e2000e61880038006006e1fd801b987a006e0bf801b823e006e00d801f8de6007e20a801f8b3a007e06684cc8037002400dc003003707f400dcc2b0037205400dc9d50037005400dc1f1003730c400dcc2f0037003c00dc17f00372a6c00dc11f00370e9400dcb4d00370fec00dcc3d0037091c00dc4a90037006c00fc585003f128c00fca2d003f287c00fca31003f028400fc33d003f229400fc2771659006e615801b8012006e001801b801e006e0f8801b9862006e123801b823e006e0c78bc6801f07fc007c009001f000c007c3fb001f30f4007c015001f30ac007c9d5001f07f4007c815001f0104007c39d001f003c00dc01b003f128c00fc30f003f30ec00fc259003f07c400fcc31003f312400fc49b003f099400fcc2f003f0fd400fc247003f002c00fc4ab003f007c010c63b00432814010c03900431534010c411004312a4010c96b004325d4010c021004b0d0c012c0a1004b1c24012c555004b30a4012c361004b00f4012c61f004b09fc012c029004b10d4012c065004b0b8c012c2b904e900860c5802188d60086614802184260c9a00fcc31003f312400fcc2f003f205400fc9d5003f013c00fc049003f30a400fc585003f15f400fc361003f09fc00fc029003f158c00fc435003f0c1c00fc46b003f28d400fca2f003f041400fc345003f0cf400fc3c3003f227400fc81f08c5006e004801b84b2006e020801b9856006e40a801b93aa006e00a801b801e006e0f8801b9862006e624801b8936006e132801b8006006e1fd801b987a006e617801b87ea006e005801b893a006e0ff801b8366006e13f801b8052006e2b1801b886a006e183801b88d6006e379801b882a006e2ce801b819a006e11f84a2801f3124007cc2b001f07f4007c815001f2754007c015001f0e74007c009001f000c007c3fb001f30f4007cc2f001f0104007c259001f002c007cc33001f006c007c137001f1ab4007c49f001f07fc007cc31001f0524007c01f001f0a74007c00f00430d0c010caa100431bcc010c0bf00430854010c44300431074013400f8012003e0fe800f9856003e4ea800f902a003e020800f8006003e00a800f8036003e09b800f985e003e356800f84b2003e24e800f83fe003e1ce800f893e003e618800f8292003e103800f803e003e145800f88d6003e109800f873a003e12c800f893e003e618800f9866003e1fd800f987a003e617800f87ea003e123800f8016003e25f800f801e008602c8021805200860368021830a10ca00fc01f00430024010c003004330bc010cc33004330ac010c81500432754010c01500430e74010c04100430964010c01b004304dc010c49f004330c4010c3fb004330f4010c24700430c5c007401f8012007e00184d0803707fc00dc003003730bc00dc247003730cc00dcc2b003707f400dc8150037275400dc4ab0037006c00fca9b002d006e004801b8006006e619801b83fa006e615801b902a006e4ea801b8956006e123801b85e600ca00ac1ff002b30ac00ac689002b3e8c00ac00b002b002400ac259002b03f400ac021002b07c400acf3f002b3c9c00ac003002b3b4c00ac1fd002b3a8400ac67d002b389c00ac4a7002b0f7400ac321002b030400ac369002b3cdc00ac3ad002b30c400ac347002b3a4400acea9002b3b2400ac1c1002b3ccc00ac383002b072400ac31f002b005400dc1d100370a8c00dc041003730bc00dc01b003f009400fcaa5003f3ffc00fc3f3003f2a4400fca9b003f12ec00fcec3003f186400fcf2f003f0dfc00fc1c7003f18d400fcff7003f403c00fc16d003f30ec00fc3f5003f098c00fcaa1003f43f400fcb4d003f0d2400fc501003f0fec00fd02f003f30f400fc815003f079400fd11b003f047c00fc02b003f127400fc6df003f081c00fc1cd003f05c400fc1b3003f119400fc463003f13d400fcdf9003f00dc00fc61f003f176c00fc5eb003f409c00fc01f006306ec018cf6900630b5c018c323006300c401fc5ed007f3fc401fcfed007f0aa401fd00b007f401c01fc191007f408c01fd01f007f067401fc227007f19a401fc153007f08e401fc3e7007f0cd401fd0c1007f0d4c01fc28f007f069c01fc3e9007f42f401fc455007f058c01fc363007f0ebc01fc3f1007f2fb401fc4d1007f2cb401fc0e5007f04ec01fc0af0b1500ae615802b803600ae004802b83e200ae618802b823e00ae001802b84b200ae1fd802b987a00ae07e802b985e00ae123802b89a200ae5e38492804b) (ReplayFast.packedGroup 6 0x1c1a029cc2b00a73114029c0b700a71714029c9cd00a501f63fd82f480f721e403dc875008d01e66088c3e80ef30b403bcc2b00ef161c03bc55900ef131403bc62309c901d66158075902a0bf2039cc2b00e71ffc2b2406b816e01ae05a806b985601ae028841480d30bfc034c2df0601019620a806584860c52030c27d1879016e596805b94222f3a02ccb2d00b328445ea405793fa041a016c3fb0059014e6228053881e014e30880538fa6014e596825480a316dc2d3404f8abe182a019cc2d006703c4019c0f3006716cc019c74504f5007600e8032809b01040414049941230fa023c003185901066168041942201062e2841e807f30b401fc9fd052d00de508839e806b161c01ac5c105fd00ce0af81fa803b1c6c2a4400d98660036115800d803a0032018cadb185d00ae030802b83b61112013cadb0b7d0096067802581ae103a010c555004300f4614401f890a007a008c50300232814008ca090023004461e401f987e007e615801f83fe007e622801f93aa007e001801f965e007e617801f8d12007e000801f9832007e434801f8d52007e3e2801f83e2007e618801f8c5a095200ac49b09c1004e0df8c328007000c61f400f90b6003e5cc8bd0801b04cc006c1b300a1002e618800b820213b2001c00300173044005cc4503fd000e001800b988a07fa004cc3d00130fec04b400383fe000e6178003801e000e00180099856002640a800993aa0026004800b801600360f8800d986200360068013823e004e0be80138dee004e0098015882a00562ce801587f600560668015899a30f2006cc2b001b2754006c00b001b000c006c1ad001b003400ac1f1002b30c400ac149002b002400ac779002b1e0400ac783002b205400ac00f002b0e7400ac041002b096400acc49002b126c00ac265002b018c00acc3d002b128c00ac015003f091c00fc3f5003f0fac00fc01f004311ac010c25500430d0c010ca9b00432a94010c6f7004330ec010c41500431674010c315004302fc010c0cd00431794010c5df00430854010c0a700430d34010cc4d0043110c010c3b5004303c4010c0ef00430864010c41d0043052c010c43d0441007e109801f86ba007e014801f9446007e1b0801f840a30a200ac265002b126c00ac013002b138400ac46b002b0bcc00acb2d002b0dd400ac05d06b9003e006800f8006003e0d6800f9856003e40a800f93aa003e004800f84b2003e005800f81fa003e344800f855a003e0f8809a801b000c006c00d001f33bc617400d83fe0036006800f9866003e005800f8012003e12c800f9856003e001800f801e005640a801593aa00560f88015986200565a68015914200560bf8015823e00561c880158dee00560098015858e00561fd8015819a00562668c3c801f2054007c9d5001f0e94007c1ad001f03f4007c077001f1a24007c679001f0ab4007c1f1001f042c007cc31001f2d34007c17f001f047c007c391001f0d0c007caa1001f2a6c007c6e3001f01a4007c4d7001f11b4007cb9d001f1794007c00f002b13dc00ac06b002b0cdc00ac125002b04a400ac0bd002b031400ac245002b047400aca430851003e5ce800f9536003e550800f8686003e0d6800f855a003e279800f8626003e122800f8886003e617800f848e003e61e800f842a003e3bc800f83e6003e064800f860a003e22b800f97d210f2006c1ff001b3124006cc33001b000c006c1ad001b30ac006c815001b2754006c009001b002c006c00d001f091c007c3fb001f0fd4007cc2f001f30f4007c783001f1e04007c779001f07c4007cc31001f0524007c015001f003c00fca9b003f1bdc00fc1f3003f167400fc315003f179400fc5eb003f177c00fc0c9003f0f7c00fc41d003f09fc00fc14b003f088400fc305003f10f45cb400f985e003e619800f90b6003e615800f8006003e004800f801a003e617800f83e2003e618800f802a003e3bc800f87f6003e61e800f848e003e4ea800f8946003e40a800f85e6003e617800f940a003e5d8800f801e007e4b58410803730c400dc81500370c9400dc32b00371b8418a4015985e005600a801b9866216a00ac009002b003400ac259002b30ac00ac9d5002b30cc00ac3fb002b30f400ac1f1002b30c400ac0fd002b052400acc2f002b091c00ac4d1002b00e400ac3170c190036619800d98920036001800d835a00360fe800d9856003640a800d93aa0036004800d801600360068015985e00563c180158ef200560f88015986200560a4801580260056235801585e600560988015978a00565d880159876005616580158a9a005622080158792005613f8015829600562288015882200560538015802a006e42d800f9866003e0a4800f8072003e0f9800f902a003e235800f96aa003e179800f801e006e219801b913e006e23d801b806a11d2007c149001f30cc007c039001f2cb4007c00f003707cc00dc7a30037136c23a401595c60056566813e802706b4009c6f70027136405f400d98920036001800d835a0036020800d83fa0036615800d902a00364ea800d8012003612c800d8016003607e800d917e003603b800d802600360f8800d855a0036618800d985e00363bc800d801a005604980158122005661480158aaa005614a80158bf600565528015862600561cb801589b2005661d801589d2)))) (q (q (ReplayFast.packedGroup 6 0x1a205dc0bb008d0246001809080a30144023402d805a011a099c165008d0106001804080b30164023405b80b6011a01fc003007d00ce001803280af015c02341318272011a096c1b7008d04ae12480468143000c0504129842e011a092c48b008d037606e80468247000c2fc411f85b2011a08ec0030c05046e2de80468233165c02341138b5a011a088c52b008d043e001856c8217156402341098306011a083c003098904161c7804682030e1c02340ff8416011a07ec2db008d026e04d804681f7000c14c40998006026207cc581008d03de2bc804681db000c23740eb8b22011a074ca11008d039e503804681cb27f402340e39426011a070ca09008d037e2c3804681b7194c02340d98b8a011a06bc67d008d0356328804681a3337c02340cf8b82011a062c643008d03063238046817f18bc02340bd8c4e011a057c0030841028e001841e80fb30ac03ec32b00f9027e023809f987e027e2e2809f8b6e027e1c08050810b03c4121408384fe020e24383b480e307c46184063808e018e615806393aa1472023cc2d0005007e387801f8e160882004cc2f001300742bd400383fe000e62280038006002600f800986b20022001c003008f2cbc023cc4503fd007e0f8801f83fe007e00f8047817e011e11a80479862011e12380478006011e62280478fe6011e0688047818a011e61580478002011e0238063855a018e1ac806381fa018e2678063987e018e0c0806380e6018e101806384ba0a32023cc45008f000c023c7f3008f2cbc023c07b008f06b4023c1a9008f0bc4023c7c5008f30bc023c799008f2b8c023cacd008f1694023c2210231002e618800b8ffa002a01ac035185900e661880398ffe125a012c7ff0c210076429801d90b2011a009cc2f00271a7c0b74011868600461e682f280130044004c003001330ac004c80b00130004004c0bd0013133c004c1c5001301c4004cc3f001331fc004c0fd001301ec004c083001300e4004c1f70013156c004cc3b00132824004c5ad001302ec004cc290013025c004c41100130094004c0f10013029c004c0870013027c004c00900270d94009c7c500270634009c013003b021400ec0cf003b04ec00ec2bd003b109c00e40118146004600880628147007c051c0030147092c051c1f101470314051c5e1017d0046001801180f6004617780118cba0042031c00300c702ac031c09700c71454031c25300c7027c031c36500c7028c031cc3d00c7078c03140a3814602be0d680af81360042051c25301471454051c01f0147000c051c2ad014707c4051c0d1017d00e66168039800600e603d803981fa00e663f8039899e00e60418039985600e60fb8039987600e60008039985200e60e28039817a00e603880398ab600e601c80a38156028e04b80a388a2028e20880a3813e028e00480a386ca028e01280a381e2028e05380a3810e028e3e280a3831a028e00980a3810a028e06780a38276028e11980a391b2007603d801d985e007623d801d8ad6007600e80a39866028e068822a8073000c01ccc2b0073000401ccc3f007327d401cca010073030401cc1f11861004661680118006004603d8011835a00460d4801185e2004623f8011985e00466158011901200460008011861e00463e280119876004604e8011802200e661980398e3200e64198039844200e60578039831600e66148039801200e60518c3e802330b4008c00300230bc4008c07b002306a4008c809002330ac008c24b002306b4008c30f002330ec008c00100231f14008c4ff00230bbc008c039002303f4008c4cf00230714008c3e1002330fc008c331002307dc008c085002330a4008c0cf0023140c008ca0500230974008c01101ab30f406ac14f01ab036c06ac41701ab0acc06ac30d01ab13c406ac1e70255033e00180cf9856033e00080cf8156033e04b80cf88a2033e20880cf8012033e01280cf81e2033e49f8512807330b401cc0030073034401cc07b00730bc401cc809007330ac01cc00100731f1401cc0130073092c01cc4ff00730bbc01cc1ad007307c401ccc31007307fc01cc1e100730be401cc2570073037c01cc0ab0073130401cc141007300e415340cd9856033603983d0819706a41e940138f3e004a064c4230193048c1c940c787920b12004cc3d00130ddc00440c59862031600180c5965e03160f78c2a8183000c060c7f3018303f4060c4cf0c2102fe05f80c1988a07fa05fc07b017f027c05fc003017f30c405fcc33017f1e5c05fc7f3017f2cbc05fc7c5017f000461540bd81fa02f62678414806701ec019402780f6009a05dca09015502c603d8bd0815f01ec5eb40ad80f62f52055c07b179d02a603d8bd28037006c61540959a120252052caa10c2d013603d804c802f005c617405980f60162013c027185d015e03d8056801703dc00540a380f609aa020c07b008100fe03d803e814301ec309409f8906000a04dc07b05a9026603d827a812f01ec5ed4095985602565aa809580a21842048cc2b012301ec048cc3f012327540d0408d80020236001808d985a02362db808d988a0236028808d93861242000c5c30001022e616808b941217e2000c0011859019e0338c3e8107000c2ca4043879a010a03dc07b185d020661580818102020e0b48083937a0142040c3db185501fe382807f99aa) (q (ReplayFast.packedGroup 6 0x3c009c13300270144009c9c300270464009c0b300270dec009cc3b0027156c009c55100270134009cc4900271434009c007002701dc009cc2900272274009c013004f009c015cc3d0057038c015c0af00570b0c07e40278636009e0968027826e009e0908027826a009e0138082802730ac009c7ff0027003c009c13300270144009c9c3002702cc009c37b002730ec009c04d00273124009c50d0027001c009c077002730a4009c0eb0027036c009cc3d00270c6c009c2b3002704b4009c13700270484009c135002709fc009c013005700ac021c02d00870fb4021c05f00870ed4021c82b00871e0c23f402b863600ae3ff802b872e00ae222802b808600ae607808c8027091c009cadb002700ac18440079856001e007800783fa001e02680079892001e28680078ffe001e0d68007800e004e2d2801385d6004e566801395c6004e2a18013987a004e11780138aaa004e2af80139852004e61d80138636004e00980498126012602880498c1e01265aa80498092014e036805380b20432024c55f009330ec024c55b00931544024c04900a7026461f4049959a01265718049845e012656d8049848e012644e80499052012607e8049884601262fa80498de6012647e8049829201260a88049883a0fe2009cc2b0027001c009c2eb002730f4009c7ff002706b4009c1fd0027150c009c555002730a4009c55f002730ec009c2b300270c6c009c247002702cc009c0730027004c024c061009301a4024c06d0093010408040138166004e03980139856004e003801385d6004e61e80138ffe004e0d6801383fa004e2a180138abe004e61d80138636004e2aa80139852004e566801395c6004e11780138b4a004e1238013809a004e62480138a1a004e2818013823a004e051801380a6004e3a88013878e004e052807e800f30ac003c1ad000f02cc003c00f000f07f4003c04d000f3124003c50d000f1ffc003c013000f0414003cc29000f02e4003c0eb000f30f4003c049000f0c3c003c56f000f30ec003c829000f1c64003c82b000f0884003c707000f1bfc003c7cf000f1f44003c22f000f001c048cb2b01230244054c0ed0153038461f409180da0246615809181b6024609680918c1e024604b8091816202460908091884a02466078091805a024613f83f8809330ac024c0b9009304dc024c049012302a4048c079012101f6615807d80fa04f64e682c6812303ac048cc3d012301b4048cc2b012302cc048c00f01231ffc048c1ff0123014c048c32b01230244096cc2b025b024c096c051025b013c063c9c30231024661f80918122031e07080c7965a025a024cc2b009307f4024c0b3009302e4024c0eb009330f4024c06d009306b4024c105009330a4024c7ff00932a44024c6cf00930434024c093009301e4024c073009307fc024c0530093012408740b98a6e02e641480b9813230fa059cc2b0167035c61f40a9972e02a641580a9840e15ba02fc0b100bf34840544059954a016661d80598ffe01661238059959a01662a18059814a0166027805980be031a007cc2b001f003c02cc0d7187d003e072800f816e003e05c800f913e003e681800f83fa003e026800f9892003e615800f8a1a003e01f800f806a003e087800f9852003e0078059849a0166016805980b202ce04a80b3982230fa04ac03f012b03ac04acc3d012b02e404ac0e5012b02dc04ac10f012b000404ac093012b00d404acc29012b03e404ac0f7012b01b404ac0bf012b2e6404ac50d012b1ffc04ac097012b2cac04ac095016702cc096c413025b0434096c55f025b013c096c1ad025b1e0c096cc3b025b0484096c1350aad02ce05f80b38d9e02ce1a280b3845e02ce0f980b3925a02ce22780b3816610f2086c701021b174c027409588b202561a18095954a02565bb8095954202565488095858a025661d809583e602562a6809588ea0256225809586c209fa02cc02d00b303ac02ccc3d00b3024c02cc06d00b31ffc02ccbbb00b32b6c02ccacd00b32b8c02cc74500b31d4402cc22f00b3150c02cc30f00b301fc02cc60f00b3013c02ccc3b00b30d0c02cc12100b304d402cc54d055d003e05c800f81ca003e05b800f821e003e01f800f8ffe003e00780598b4a0166566805995c601663a280598ea2016604a8059845e01662a1805980fe0166300805996da01660f8845e801f003c02ccd210259003e072800e809b30ac026c04d00b3035c61f404d827a0136615804d97fa01365c8804d969a0136450804d8ffe01360a0804d80e6013620a804d881e013601b804d809a01660878059965a0166200805980b204360f7810d84aa043604b810d97160436484810d8a6604364a3810d821a0516016814588a605161a181459632051661d81459852051661e8145985e0516140814587f205162a68145959a05160ba8145814a0cca0a0cc2b02832ff40a0c13d02831ffc0a0c0d9025104fe617813f848e04fe075813f95b604fe3a2813f987a04fe0658542827b30ac09ec9d5187d00d60838035806a04f607481008273126c21840ad81da02b62818068812b039404acb990159022e597808b988a07fa005c00b040d000e001808a806b000c01a4047812a011a035c06b008d02060408046809301240234037806e011a029c053008d01de0018076809b000c02640698006) (ReplayFast.packedGroup 6 0x30f4002c2b3000b0c6c002c343000b003c002c04b000b004c002c08f000b001400bc017003316a40304017848e005e055801780b6005e02f801788fe005e5b68017825e005e0f8801788f20882009caa5002730ec009cc29002730f4009c2b300272a84009c31b00270d0c009c00f002709d4009c0230027049c009c121002704d4009c70900270044009c247002702ac009c05b0027017c009c36d00272db4009c12f002707c4009c22100270274009c5e70027117c009c0f500271814009c60101d90046184801180de004622380119922112a007c03d001f00ec384400d8012003662281fe8013002403d400b939a01aa004c6e3001330fc004c00900170934005c00b001b0384006cc11001b1454006c6df001b03fc006caa5001b30ec006ca9b001b0454006c0c9001b026c006c019001b0224006c47f001b0414006c06d001b30f4006cc33001b0884006c117001b0ea4006cc29001b0c6c006c12f001b0cec006c2b3001b0184006c18d001b025c006c251001b0dac006c4c1001b2cb4006cb77001b0034007c1f1001f04a4618400b8dc6002e373800b8dd6002e2a1800b83e230c2004c6e7001330fc004c0e100133044004cc2b0013035c004c9d500131054004c06b00131044004c45100130464004c08500130904004c0a70013021c004c05f00130424057400780da001e0758007809e30f2000cc2b00031ffc000c1fd00030004003cc3b000f276c003c55f000f2a94003c119000f00dc003cc3f000f3044003c0d7000f0204003c0fb000f1044003c96d000f30bc003c11f000f1b24209400198560006000800781ae30fa000c001000f038461f4001985e000661580018ffe0006000800781da001e05f80078186001e2aa80079852001e0398007821e001e004800a80030004003c0e1187d00060078001985600060688001802200065cc8001807e00060008007985e001e3a8805e800330ac000c0d1000300fc000c06d000302fc000cb990003003c000c1370003033c000cc2900030004003c093000f00b4003c24d000f0494003cc2f000f0184003c00700271cd4009c4cb00270ce44234011801e00466158011802e0046379801183fe009a007cc2b001f0344007c0d9001f0044007c013001f02bc007c00f185d004e61580138022004e068801383fa004e02680139892004e28680138ffe004e06280138026008609f8021802e00865cc802180be00861268021805a00866178021800e008601580219a42008661f8021812a00862ef80219442051a00bcc2b002f036400bc7ff002f0cac00bc0c700a1004e61580138c1e004e2ad80138aa2004e0368013819e004e61480138022004e06880138126004e0fe8013809a004e62480138ffe004e617801381d6004e07b8013987a004e18d8013802e004e009802180a20086160801b987e006e608801b88a2006e50e801b9442313200bc093002f30ac00bc7ff002f270c00bc5eb002f046400bc551002f004c00bc2c1002f30fc00bcc11002f17f422840138a1a004e54d80139522004e37b801380b2005a008c0e1187d003e080800f801e00460608072801730ac005c007001707f4005c04d00173124005c50d00171ffc005c0b5001702dc005c04100170364005c0e900172cb4005c9cd001700d4005c07d001703b4005c02b0017103c005c11b001730a4005cb97001720dc005c00b002301e4008c0eb002330f4008c31b002303e4008c05b002300b4008c18d00231044008c45100230294008c0a700230b0407e400b9856002e3ff800b8de6002e00580118fbe004603c8b8a801f30ac007c7ff001f02fc007c32b001f02f4007c13b001f270c007c119001f01cc007c0c5001f041c007cc29001f0024007c007001f003c008c011002730ac009c0bf002702f4009c13b0027270c009c1f10035004605f8011817a00463b38011906200460f88038801f1bcc007c1ff004d002605f800998560026003800983fa00260268009989200263ff8009959a00265718009845e0026004800f83e20c92004cae9001330f4004c2b300130c6c004cacd00132b8c004c22f00131694004c24700131434004cc2b00131ffc004c04100130364004cb2d00132734004c06d00131d14004c13f00131d44004c07500130044004c06100130c24004c021001301fc004c04b00130154004c08f00b1001e02680079892001e61580078a1a001e3ff8007801e001e0598007800e002603b80099852002600480138142004e03a801380e6004e61e80139876004e18d80138566004e0098031872e00c60568031817a00c60808031819a00c65968031881e00c63e980318b4a2e2a015c0970057304461f4013987a004e123801387f6004e009802b81c230fa009c0ed002720bc02f4009816600266158009809a002662480098a1a00260038009801e002644f80098ffe00260288009826600264e1800986f6002608c8009987600262a880098ab60026009800980da00260158009987a00260048031848e00c629b8031905200c604c8c3e80130c6c004c55b00131544004c0510013270c004c3970013009c004c2c9001300c4004cc0f00131e0c004c4b10011009e028802796aa009e4e180278ffe009a015c0510057270c015c89d0057038c015c0af00570b0c07e4027884a009e690808c802730ac009c7ff0027))) (q (q (ReplayFast.packedGroup 5 0x8dc00a4001803a00060f8800198620002002c005001b07c46184005803a00160ff8005988a0002001cc2f0007000c002c0bb187d000e001800583fe3112001c00f00071214001cadb00072b34001c24700070034001c07b00070044001c34300072a44001c5ef0007081c001cc4900070014001cc3f0007015c001c74500070384001cc2b0007035c001c09f000500466158011987e00460ff802e801f0854007c12b001f30f4007c31b001f30fc007cc3b001f0384007c9cf001f1044007c0d718550036006800f988a07fa006c1a9001b06b4006c07b001b0034007cc3f001f30ac007c815001f2754007c00f00230044009ca91002717d4002401183f20bca007cacd001f2b8c007c07b001f150c007c00f0023167c0a1400f8de60012006c0bb187d002e0128c2a80133124004c2650271001e0038009987e0026615800993aa0026228800999f20026006800980160026032800981de00262da8009862a00260428009848200262ce8009847600265528009987600262a6800995220026004800f8066003e098800f8bea003a004ccf9001330fc004cc2b0013018c004cc29001307f4004cc4900131434004caa5001330ec004c18d00130264004ccf900130024008caa100230d0c008c02d0023112c008c0a500231104008c41d00231c24008c73500231d4421e400f99f2003e03d8004801b1bdc006c6f3001b33e4006c00500f5001e61f80e0800b0014003c007001b091c0c74007800e0036006800f800a003e0fe800f8e12003e15e800f987e003e073800f83e2003e615800f9862003e4ea800f81ae003e091800f8946003e057800f8c02003e06c800f81e6003e023845e800f2a94003cc3b000f2a84003cc3d000f0c6c003c00d000f0d0c003cc2b000f001c007c709001f06a4007c5ef001f3124007cc3f001f2754007c0d7001f0384007c59d001f01ac2614007800e003e0708c3e800f30ac003c343000f0014003ca9b000f2a44003c423000f007c003c219000f001c007c003187d001e61e80078206001e03380078aa2001e2ad800781a2001e61f800788a2001e00d80078bfa0142002caa1000b2a94002cc3b000b0034002c343000b01b4002c0df000b03ac002cc29000b30f4002c31b000b0acc002cc2b000b003c002c275000b012c002c005000f0634003c0ff000f1454003c011000f0184003c0cb000f0484003c36b000f1c24003c08f000d00165528005987600166148005987a00161598005868600160078005896e00160338005985600160368005800a004e072801381d2004e06a801381b6004e308801383e230c2002caa5000b30ec002cc29000b) (ReplayFast.packedGroup 4 0x30fc002c0d7000b0014003c007185d001661f8c10800330fc000cc11000330fc000c9d50003035c000c81500030054000c3a30003004c000cbc500031044000c45100030854000c0d30003084c000c0d700031454000c005000330cc000c001001307c4004cc3100132d34004cc4900130024006c00d0023288c008c07b00232cb4008c051002330bc008c0dd00230174008c011003301141284005985e0012000c019000330bc000c34100010066619801987f6006661e8019985e00460088340802f270c00bcb550029004661f8011802e004600d801181ce0046088801189ce004661d8011831a00460088c28802f006c00bcc3f002f07c400bcc31002f1ff400bc01700332d3400cc019003b005400ec9d51855006600d800e802f007400bc01b002f30fc00bc515002f07c400bcc31002f1ff400bc0170033022c00cc237003330fc00ccc490033099400cc019003f126c00fc7fd003f005c00fcc2b003f004400fc459003f275400fcc29003f128c00fc015003f084c00fc35d003f00a400fc385003f0e2400fc08f06c1007600d800f801e30fa00dcc3f1821006606b8c2a802f004c00bc9d51855002e615800b81ae002e596800b801601c200ac1ff08d5004e0ff82f2802330ac008c9d50023035c085400f800e003e06b8c2a801b)) (q (ReplayFast.packedGroup 2 0xe07080038682000e608800393aa000e0018005822600165958005902a00160fe800583e200166188005985e00160078005800e001600a800581e20016019800596a60016002805e800f1fec003c001000f30fc003cc11000f000c003c00f000f005c003c05100150016566814280030d04000c001000b) (ReplayFast.packedGroup 0 0x61580018002000e61f800381ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002000000000000020001000000020220100001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002000000000000020001000000020220100001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002000000000000020001000000020220100001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 44, 53, 57, 65, 96, 113, 169, 253] 0x2000000000000000000002000000000000020001000000020220100001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
