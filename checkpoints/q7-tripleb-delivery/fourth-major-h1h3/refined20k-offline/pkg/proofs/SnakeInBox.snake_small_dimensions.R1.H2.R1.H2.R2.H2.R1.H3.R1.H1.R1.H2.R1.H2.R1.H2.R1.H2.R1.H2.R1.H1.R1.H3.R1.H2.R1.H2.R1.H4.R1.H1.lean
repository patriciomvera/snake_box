import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11718f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf3de0258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e638c59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12266)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x116e2626c)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394568a5)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x11161b434)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x114a27)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd4da2246)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x106e06262)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12a8a4)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5563234)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x11e635270)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11e88c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf85e925a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a88d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12689c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a895)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x134838)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x129822)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xb155b2b4)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x11a62d26e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x107151) (leaf 0x120890)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xe35bf37c)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11462126a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec59893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x108175) (leaf 0x109e0c416)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7c881)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb956b236)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf5de4258)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb2362)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3345688d)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x10de14266)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1422741081d)) (.fork (leaf 0x1822c456891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11862926c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xfcdf23e2)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x1358ba)) (leaf 0x1141dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd65a5348)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x102169) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11b806)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x11218d) (leaf 0x139842)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1111a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdfdb824c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c4e89b)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x110619430)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xb355f2bc)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)) (leaf 0x3c43c8750e61c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c72869)) (.fork (leaf 0x111195) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xcb58f240)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xffdf825e)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11562326a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12581a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e41a)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf1ddc256)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbc5712e0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10d18f) (leaf 0x13a8c4)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf4de2258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdc5b1360)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2e45b897) (leaf 0x63e))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11762744c)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x111e1c436)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1181ef)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd5da4246)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x132834)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xed5d3254)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb6565234)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10e18d) (leaf 0x11f637270)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf95eb25a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdf5b724c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b897)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x10fe18268)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd1d9c336)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe95cb252)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb255d2b8)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc037e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x114e2226a)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10815f) (leaf 0xd95ab248)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10a60d418)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xf0dda256)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x12363f272)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c63867)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc157b2f4)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x72064)) (.fork (leaf 0x1ca2d452825) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf75e725a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x143856))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdd5b3364)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x10e615266)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xda19416825)) (.fork (leaf 0x1e22c456891) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1ee3cc738e3)) (leaf 0x10e1b9)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13783e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc8589310)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x12f8ae)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x20220430841) (leaf 0x113e2026a)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x124898)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc778bf)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x107169) (leaf 0xeedd63aa)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8569236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe05b924c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c5d89b)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x110e1a432)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10d1ef)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123896)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04406)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822844f821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xb4561234)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1388c0)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x121812)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1005f93f0)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1288a0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c668cb)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13683c)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdb5af24a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12c828)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbd5732e4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x11218f) (leaf 0x125643274)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5702e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf45e1258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12422)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x101dfc260)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x11762726c)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfbdf03de)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3945a8a5)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268)) (leaf 0x3b83f0700dd1a83304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd55a3246)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x107607262)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xecdd2254)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11ee36270)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc2d7e23c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf8dea25a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744681d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdedb624c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1be35c4f897)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x115197) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c244)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xde19c17827)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1298a2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x109151) (leaf 0xc9d8c240)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe3dc024e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x114621440)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd8daa248)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10c175) (leaf 0x10a60d264)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e470881)) (.fork (leaf 0x1c629c51883) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x122e3e272)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc0d7a2f2)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6a054)) (.fork (leaf 0x16a2b452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12d8aa)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdd5b324a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be33c4f88f)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x10de14426)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c456831) (leaf 0x153876))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc728e3)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x19623445883) (leaf 0x118e2a26c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2844f897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec5a8b3)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x20220438841) (leaf 0x11361f26a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x124818)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10960b264)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x105169) (leaf 0xee5d53a8)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xb7d68236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x11318d) (leaf 0x1398c2)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce38c53867)) (.fork (leaf 0x13625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdfdb836e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2ec4f89b)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110e1a268)) (leaf 0x1ba36c4e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x123816)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeadce252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11a804)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x138840)) (leaf 0x1111e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcbd9031e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128820)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x115623444)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12589a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x133836)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x87)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf25dd256)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x11018f) (leaf 0x124e42274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbfd782ee)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf55e3258)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb224a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3344e88d)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x10d613424)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b454831) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1025fd3f8)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x117e2826c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xfcdf225c)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x13583a)) (leaf 0x1121dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4346)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1328b4)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xeddd4254)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb6d66234)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x10f18d) (leaf 0x11fe38270)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 0 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12e82c)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdf5b736c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c4e89b)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x110619268)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd259d338)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1101b1) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe9dcc252)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x11be3026e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e195) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c678c7)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x114e22442)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10915f) (leaf 0xd9dac248)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10ae0e264)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xf15db256)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13a844)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c53867)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x73066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12681c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ba3544e895)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da394668ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x15a29416825)) (.fork (leaf 0x1622b448831) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e4748b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb0d5a2b2)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1378be)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x106151) (leaf 0x120810)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfe5f525e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe35bf24e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x113e2043e)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd7da8248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x109e0c264)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1101a1) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10a169) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x121e3c272)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe05b9370)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2d4568a5)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x10c17b) (leaf 0x11161b268)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd45a1246)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x106605262)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a824)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xb4d62234)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34270)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121892)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x130830)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe5dc4250)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be36c678cb)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1368bc)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb024a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x10c611266)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12c8a8)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x11518f) (leaf 0x125643484)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85c10e83c4899335d46c2442188422fd2263c42117e513162108bf0898310845f744b788422fb2201c403161112ce2018b068963100c58244af88062c0a256c403160103d607a8afa894f03d457c44a381ea2bda24bc0f515e9125607a8af28813102456e449388122b6a248c40915b111e62048ad688eb102456a446780162b32232c41d14e9118e20e8a7288c31074538445f883a29ba22ec40f14a5105620a8a4288b710545204417882e28d2214c4171465102e51284290816285a22cc4291425113e47d844e886b23dc21a43f791f60fda1f1c8f707c5072647c81c8838f23e40e340df91ea037a0dcc1b90c9e243222bc77b137e1dfa22ac1e305f9114e380843f8f5e1de221dc3cb084e1bec20f4431815a23fa210cbe900022faa20ccadf0a162b82209c05d00ad046e08d8540807707fc01d82068823292c526840d88622412204cad1079a2b4a07acaef15e203ce48180f301ea241c28a890e880f2b7c4a78ae0880b2c2c08ac1151205100e57e83d115fd022623c80891211029e55e8abb151e252454840a3954a028c553400b80162adc5528aa703aa002c20d841d156e029c5328a75150e002c20e840f156e029c55c8a9d153e2a3c5488a8314e610ec53141d594f2251c53d40a7954e2a9452d894114b9002e21f80a7083a29dc20d8a690832296420a8a4903aa10142038409081a100c0058d831b022762005c00b13cd100e20189f4881b10444ff4409881a2832203c409143910162028a2c83ab104c51d40a7883a106c2078415082e2a2c5468a7914f629d45328a6714b6297452a8a43146a029c2058407142a285c5088a0503aa280a053ca25143e28840538420887f107420d840f15422a8c5478a9108562a1c53a8a670877294c525893d149910ae5488a8f14f2251453d4429885228041e48a028853101c5024421896223fa20eca6b079e29b220dc40f0832295a207c41b083a103c2058407144e28a45108a15142e284450281d31405107620b8a368837105452244198832105c2098a38883310545234417945e000c5184415947a0f2c51f4413880a103c51544058812101450d4409881a1024505440d882210344fe44118822104c6c08d7f13ad104e00589e48823100c4f9440f880a102c50c4405881210145044409881a10244fd440d881a103c6bf8d7d13a9103e00589e2881b100c4f8440b880a101c5034405881210144fc44098812102c6be8d7b13a5102e00589e08813100c4f74407880a27dc20384091af235dc4e7440980162772203c40313d5101620284071af635e44e844078016277a202c9ed080723e44f4400b91ea276a004c0091306002a1f8c0091302002a1f6c00912fe002a1f5c00912fa002a1f4c00912ea002a003c00912ca002a002c005125e001a1e8c005125a001a1e7c0051256001a001c0051252001a000c001124e000a1e6c001124a000a1e5c0011246000a1e4c0011242000a1e3c8fb11ee246a1e2c8f911ea24621e1c8f711f6245a1e0c8f511f224521dfc00b11e600221dec00b11e200221ddc8ed00150ee6475800a876f239400543b591a2002a1d9c8cf00150ec6466800a875f232400543ad918e002a1d5c86f00150ea6436800a874f21ac00543a590d2002a1d1c86700150e863e2800a87331f0c00543978cfa001a1c6c67b000d0e2e33c8006871319dc00343878cea001a1b9c673000d0dc6338800686df19bc00343658cda001a1a3c66b000d0cf631e8002866718cc005432d8c62002a195c62f00150ca6316800a864f14ac00342f98a52001a178c527000d0bbe292800685db148c00342eb8a3e001a14dc51d000d0a6628d800684ff13cc001427d89e2000a13dc467000d098e231800684bf1184003425988be001a121c45b000d08fe22c80068473115c0034233883a000a118c41b000508be20c8002845b105c0014227882a001a0fbc413000d07d6208800683e7103400341f18816001a0f7c409000d077e203800683bb100c00341db879e000a0ecc3cd0005075e1e5800283ab0f2400141d3878e000a0e8c007078a00120e7c007078600120e1c007078200120d0c007077e00120cfc007077a00120cec007077600120cdc003077200020ccc003076a00020cbc003076600020cac003076200020c9c003075e00020c6c009075a002a0bfc0090756002a0bec0090752002a0b7c3a3001105b61c5800882a70e240044149865600220a3c27b001104e60ef800482430774002411f83b60012082c1d90009040e0eb80048203075400240ff83a6001207ec1d1000903ee0e7800481f3068400040f7833e000206dc19d000103660cd800081af066400040c7832e0002062c1950001030e0c980088183041400240878206001203ec101000901ee07f800480f303f4002407781f6001203ac0f9000901ce07b800480e3036c000406f81b20002036c07d0009016e03d800480ab01dc002405380ea0012028c0710009013e0378004809b01b4002404b80aa0002024c04f0001011e02680008087012400040418086001201fc041000900f601f8004807700f4002403980760012010c0390009007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x1eb648486070d211e963c8847708ad07b60f581ed07811e7e47e8603085e12823cec54f09dd14a633385288f37044448147759206039c09681228ee71de44de877e8b6f16dc48640af815e23fa3b5c76b144511862308aae86d30da46a4476f86d2351a3b6c461156110162028a4e8e671ccc52f474d98b2087c62d46fb972216d45c946d7920a16bc281857e8c4332743aa8c9e8c3f01a43d988fe8b4300141e24515979e05145e644bf973e2e845c88b93170a258c5be44a998b21b5c62d40978b42241a04ac8fd012e250c04a448f8f261e340f181fe88cf22ec45a890f03820b0222ec4830bdd10ae30085f0863f216418f890e883b03c415f441b840e24cc1014411836a091a1fac1b5121500de01b83f511fd09ae135844d08ad103e4868899113a242c0da82a287cb1d443a6891e831f1454489409f91fa027c499809a831324340da83670545061646f83e4828b05140c2818f1205061630f88fe828b24240c28189120e188447f4143828a050c1e04409889212fa203c2570eaa242a201c90d050e0c1415142bb8576243a1e9c3c907a503d6482857f134615ea051c9070a2216bc2d240a18df61bdc1e1408b8efa270c3bc400b880e1db420180f5082a2bb4204845d0822002c207841b083a2b3455d8acf14f210ac0508a7b14f22af455d8a4b149a022c24788fc8143294c53380a314f629e455e8abb14b6297405084a911fd028e53a8a6314e62a2454e80a3156510462088a8308ce029c54c445d88ce029c22e8a9d156a002c567476d821e2c52203cb29164e1db458b840716311db620a8ae9094e12cc249c10f16251056249876d08c22ad420a845d153d1db65658461155e2a945538ac9157a252c55d4461882a2a6c54c842b082f102c53f441588161044542440b88c21db43b78415082e1dac205476f880a29423b6c73314c11dae3b588ff143e0fd4510476b943e00dc510400797b6001c5ee4761982a001460b45e598461a3c612453399921ed46634315862a14cc4868d1910a2346a18ac9011a320c5468d45339a320c1c68d436986d235143748d4286d324342998d4506d2350a299c5e5122511966b283f11acd118e6b680091add11762088a8908ca1ccc20d8a648823118c208840508b910463998a62880b292c4828a4d082210cc47e410f821e101448485331615043e4808b0b021e24423aecc070cd230220aac155120d1d5e22683c30d161de239cc905112e1cd628485768e67296c0358a5c8e5b314c6328c6718b2316c626897118891cae1e383cf07891b7e2d885af0a391b6636c86de8e4324142848905112e18442be47118afa241216ecd0105ba340a36fc6df078d1c2e486838d06e61fea234c46907ae0f4a2cfc0f300d6167c0aa4709921a1ff44da87fe8de317042de85be8ddb1cac48545758aea24122e0c5c10b8a1472375c22b04420f120afc15f120d1156488831b08a90da61b486e912190d5e1ab89128a7714ec4804115822a14cc48446e991522412371c2070076243415582a3024201ec1e246db81fa0f12369c30106122472368c6670e9100de01b89028d9f0b2416583c48d6f0a5c14a83c0847323fc2618239097d1ad626582008d671cb448546ad8ff22432354cd011072340a183c30712211a7e160895305751a663d687b7123d1a5e38784890ef11a4e5c8816b1725154663d871718f9152e2a58551123d1136387844c8d232424297856f0be119f634383c28bcb350c6a285e51136242a33dc9090c3215b42fa46798c0e17c233bc7650ebe0f1a33acb4516b502c605888fe8ce71cd448546718e9226543a3466f905226e4416462d8c5a2402336c52f0cd713fc27b465d9a5a0fac69746539a02340c41d883d078d172633388b50b91193e47f80b3831602ca323c0b311fd112e3d9852a815b23fc49f80ac80d701ac22588fe8c7b31dc644463b99a20fa466946319a9e18c231cc8ff030e02b231bc97306b118d614383528c67242423b85f48bc317846ac46318bc2355a2f4c5e9121518be4198831123d18b617882ed0a6d17b628283c68b93172439f45e9849625ac12645e79a020b3468145e59a860db46a245e38ec2247a2f0cd5307da35522edc5710ade0f0a2e4c7090b91175634185a88ba71ebc3a345c98e0e0f0a2dfc6d10da6247a2ddc2a712d60aa22dccb9102c62e4a2dbc64d112a1fe226bc4d7121516a638087af0f05113638683c280d701ac226890686ab0d54489438f87da096c1c74599878e147432d86c88867018c219890a8b2f243415182ab00f60b241e244ed83ce13b22abc05d00be2264485436f8e7e0dbc3a2454d81e20ae22a4c8991109150e48380e702bd14b6332873e8a571d1c4dd87448a5322d4379873e8a4f224c42988e68a4b16ec28e45238d8a26e4364452191322274123451f8faa1f5c1e1451d8daa1b3c1e344a1894223f228dc28b0a2b0dfc1a844f58f561ec448f44f38702230c48344ef8e9e13ba278c78f0f0e247a26bc4d70e6213be3a983c6894b129447e44ed83ca0f0202fc05f0aed13ae483837f00d20552274c90712260d44024815489cf02d405b83c489c7192c41a87fa89c31bc437a83c289bb241c0af895502b5136603488b9120d135e485872d070e1cc21b5c36b0aed134647e826500ba025a267c237046a0f0221fc6ef087d1336377877e8997) (ReplayFast.packedGroup 6 0x19560878b308a2b2c74598449788b61d8462f445b800e1d7462540078a2a116c24b800717fd145628a8c3688b718ac22d882f178918ae313882d175d189e2e787cf1731173e2e6876b170517362e6873316d91736256873116b912b624a84ad168d125608784951665104e1e5800f099e104a087c369021e2c7a215c1131212042c08c842b120109ce3de82728aab08ac36e86e704421caa28cc3cd0fa615bc33644018c5610021ffc7c107fd1326430865488eb231428c4439918a10e221bc8e10c4d0fee47085ce873b23841fd432591be173213cc8df0aa9064646f843681cb0644072427784f209da0e6c2790399038619280e085d30e74174440b88162162214c40b155610a432e8ac286d3102c23a84c915590c5618a836890830c54420463b8c762102465ccff1a19232667e8d0c918f33fc68548bb99fa342a454cce319e1227e6718cee913b32e4262489b993632b2446cc991959222e64d8caa91133264655488798ee322a442cc791911220e62a8c6890ff315c634487598ae31aa438c4b1188110865dc842090df2eec210486d971e2e8a435cb8d174521a65c78ba490cf2d8c5bb400b80162d4a42fc00b16a121665558474881721642058a8090b329f454b44639aba118a259cd5b08c5129e6ae8d608927356c6b041d583aa2cea22cc1d51671002e0ea800b1679105622c8b2083ab216424984b3094e075420a8aea90b31164592485388b22c8a231cd5f08c517866a885e086d335041b448419a7e0da23b7cd3d0edd20c669d876e862b345c18a463b9a2a0c52286cd130a19131e68884c6898b331426244c199861302299ccc10c7614cc665463b8c7633523b0cc470ebb145461944b1980a12c2257cc03095d128e60084a28bcb2ff424b4515800e14542f28bfb0eba302a2f2c761183114562f28c2688432f2c2104479979211e222fcbc708bd12de5e1845a800f20bc25b8007178214545e84007800e2f7a417cbab105b2e543e7cb7f0ed72da4399cb590e632d0c256cb2f092b043c58d4475958210a2087c65d021e12b424a8ae3157e11d2087c10f1619197655484c994fa2a4a202ca1108091196507840488c7132423184651ad5118e2318d728993132432e84651ad119762318d70862b197469583151a41197632e8d348a1b143469483151a3d143632e8d32898f131c69383151a39131e32e8d30898b13142998cce898b18ec66c44c1898214cc66644c18c76335a258c4b109821d7460944c18ec23082258c5e5185d12be25784b10eba3042258c761183d12be2f28c2c8947128c257875d181d12be3b08c1c894717946154497892e128c3ae8c0c89471d8460d44978bca30a2210c421092e14545ec4497800e2f9a23cc4c708f214545eb4479800e2f9222fc4c508be14545ea445f800e2f8a22dc4c108b614545e9445b800e2f8222cc4590962075457384a288b3043c5884429885212bc24b847915c910a60878b0e880b117c399840508b610a422c876a87c31434482428f87c200ac47e4289851e243c14487cf12191b6e691831f1a4918fe65f8cbd0c7e32f41338cbe8c7f1e4c48541a38002081c01d86db03450e061bf83810da2243a1fac0010d16198c31f426d84ca242c13686ef0e610aae44b890d113a22641fa82aa80af0f2c040806900ad103e44b840e88d30f24234466b879a19aa142c00103560a140d1482b916a243c45c88bb0a9a241a0f4c1e908a5188e0a286228aff244c44b87d11109146e28d8912887712242b1843a893f23f424f898f094915f6482857f132215f2056c0ad016116ee2dd890c80ff0f3c03f435986b2244a1a8c35112250d6e1ad891285730ae448745a58b4a241a2bdc57b120915e62bc8904905315fc48245a78b4e241a2d1c5a3120d15062a08900848f091c4854827800218fa3fdc7fb12192096413890e902720bc48748019052243a3ffc3ed11a519fe002867e8ffb2094487409b813623f224ec49d11f917d62fa89088be317c4484472f8e5e242a227c06b089d145e07988fb0a2d1fe600081a28fef1cc448547c787d21f1a151c2a312190916122890a84930924485424b8496242a127c24f12150936126890a8fdb0f2c02b4099813223f204ec09d11f90fae155890c85430a8448642a7854e2432152c2a512190aa6154890c85830b0448742bf857e243a15ec2bd121d0cbe1f5832e8247048c48140458006011227bc3cd09ed05660ac890682b7056c483415782ae241a0aec15d120d0bf617e89108fd31ff448647e78ffe243229ec53d120114de29b89008a7f14fc48045398a7224023efc80112191f6e1f888e68fb3222c4894009801223ba3e2c883122517de2fb89088f8715dc48247b78fee24323b6c88d122517e644489128be7221448940ab815623fa054c0a911fd0d4e1a98912883f0f2c20f44c38bf22422248c4c311fd105e2f9890885a717bc48442cf859e0b4c48e41d5892207545628ac7157a2aec053876d03aa2b140538abb157a2b1c26988ff154e2aac54a841714f2022453d476d91fa02f447f8aa515562a5420b846194f2121c53d41d58eda11845538aa503aa118455287c30eda1edc20b8a9714fa117c399840508b610a43b58459141e24d450847c388c22a943b688fd15222a543db841683ab2a3c54a81d5082d1ede53c808514f51ed664e8677193d))) (q (ReplayFast.packedGroup 6 0x1e34123403d88ee123401e43e187c224124f1c48311fd27863e489df916a223a3fbc47709061fdc47e43e18aca1ce206ec0dd07c22432042c085090e23fa455cc4518c2318c2548c310ec111f623e88aa8abf244c16387010bf104f62af813d120d148644b8521036a24324eec1b5060a07fa4edc6830f2e1df24ecc1af040d275e05c80bb1239275609c83c492df2404182890d0a12214429c463592260d9c31a496b814e0da42408aa4928311fc29883f30cd507f60fe896f040924563dc84830ef111961e883c688331064232896a883324342328cfb119626d448a441588322cb44818901163204a420a8b3516912276232894090a7119448a463f8c7e2272263c465098d14ce31f8532896f10644294405924e12da003c419124e10140038c4e8947249c2514627883210143138bb2895f249c2574871924e21c222cc41908b1274e20c8414821f101420c810e83ab10640ea445b8832249c202845a8e63106420287308b9f106420285ce892f101420c8927092e31c232ac40508321952315c419080a18aa454c4050832189c5d644ad8832101425644958832101424a4369883210141b440a78832101405345cd883210142e68b8690cf002c433463b88ca18ea18ac4650629210623288408a1b119428646db8db622a244fc6db113d130631f84c0898b18fc65d84c493a31b6c66f44738db63382237c46f08e60f0a4e7c90d078a1b3c0d982a49397243c4aec0f102b924c64ae82fc8b8f12fc5b28b6e8b87171c2e183c681370274498809a8a7724042a089a10a7526fe4ad81228aab31642aa8c5a937b045c48849818f2226020e2c1c50e9126ee10e8027040910ce2198904937315b448345c5920a10b42e2857489a72af42698aba8bdf24242b689090cf618644d385ee936b341c68486a919ea33da306c90107ae183429c49b19a02261468149a5880a106459684ac933f08044cec219043624723c2c7af0f09265e0858910932b119467d89651196210428689938bc220c4318898c9323168c4d4809690bf1a0434283c28abf157c48242db90720b6c48743878c022412005c41910be2644595898f070e002a4c8c4590015263e0948b168db7244466d828919b9106656f86db15be2b844c784191209263e06e89008db724341f08ae088cb1b6c4884405931e10141478464931f2404232802d080926366b18462870f10540ea4347870e0d1c3a34985908e21141e348d191a22432240cabd017a2aea1c5c47d09020f0a1b2c38b06ca1d02479c8f3120d260e27e81f2930310bc359497f920a16bc283871092fb0c1c48642ed8f860bb42bd47a183821fe2133c2670f42242a4bac13904ba0f124b9c37f06b90bfe17f891c9247044c48442438e7e248c3a48243078d25b6224873e92d733ec465891512cb341c68485e719e633da4a9ccf71a09254659f81371681182e59685148b5b03a415f4579920a16c4216840a8853241430585ad0af9102e4828579133e15ea053c40b014e10a24a7c8971209151e59f85471681252e68088471a0504a659f812916810aee48782bb12da0afa4a4c9010a06151c29f494796ce2dba3fbc0b711fd096613d82590fed1b1e2d382eb012d01fe033807e8d8b1b144db86c6928b00bc0914941921e33d42f388bb19f2341c48a42c7916a0e1448742c5858e0b12496c74904861cfa27cc4f909ed03462d6892c81972af455d80cb01a20f1249ec4f707850bbe1778710925f24bc47f49358cb61d2a499c115120124be0c380a8925b16cc48f492b992a329a02cc0590fd924a66538cb4924f2fdc0db8bf8924b0c6c17e49238cb61d241c586ca924314741e3891b8cb61b2a0f9c53903e614fa48ccceb122f33e46834407880e0f1248ac63b0a1a178441884930c6212ca162c2c5123923ee2d883c691f32dbc5c248cd919a244247ac42d0e6d0a6614c857c91e716c422185a691e313bc1e3865b0e9123be08989109157111420f438d822624421b9c3c7071a0dcc3db436d91560db448548ed8f86096438846e58dca1b8448f48eb921a0c2c480850910a21f9a0dcc60111c617ea0dbc1b9036e242a474c31f06421b02473c30b005207fa472c15912a2056a468c507108e1eda06ac36711a1034e06a80d31239195e16989a70be912463208657104d08e630b861d0c5d07de11c849103ee20da337c66f121d238e298852f078519ae1ec83d2886b14bc33543898fce0e2435640639216018c21a48e18f961f341e148df8c86209a46ec1130216240430081150985233e3e588ce91b70db41b385f8807b00e401e809c91b3021c1544837906a20dc1e348d78226042c48081150cf1235614482810516243444b85f280c7018c206c40d11f9234e0a281830be923461b685f2919f19141fa48cd92b60bf2462c1a90ff121862f885fb0276186448346e9828204fc1e04293835a1fe2093c29305220f02092c125024e0f12189c1b5062607fa34fc69f121d0db6374836d1219216648380e702ce0562417c47b083d20b63e887d307851e4e3e88661104d183e3c982671215149e1828911050211521f8c79507e2183c29347cf98fe324a3e0cc7f191d1dae62e8c708ec330d462445e5986a313a25bc4b70bc91d765cb8bac8e672e5c5d947318b9a2e02395cb6b170119b65b58b86895b12b45ad410f821e2cda32ecb1d166d) (q (ReplayFast.packedGroup 6 0x14fa3fec90f0ffa27244124a578f1a1a0c3c14a459a02340c41e8a44949f22544f049259222256449249898a82262429f40dd81ba241206dc0db120515a648284270ad21f0a304c5ff0c12247a4fec1950326122c3ab49eb85b227f226bc42d09ad248e4868403060a0d2603d83ea81f3176c4f040db92220d2438282351216036406d80f90002293c1a680f901b6233448883490e0a08d448580d90002248c182890d112a29544f5838d1211293e4838a4f120e0d3446689110e0a295c1a688cd12221f24182890c94af295c44a83051219295e1c688b71211293e506838d105e03cc48489010ada293c28c8a0b142d293e1a68911119a0c144864a1791721ebc22b8757088e293c50b49eb88a627ac4f04a55921e03c45064923919a24444918a0b0912122c2ed83050616243448088950a32142c529c0f3141929460338864949f1c543a24a4d8a2613da525c90f06461532524c36d06ce1f62523cbbf02ee2ef20eac1d5165a2cd2522cd0105c6340a49ec82d1279290e48685090c9a27a63db84db93921ab226ac4d509b60f1a4efc0fb01fe09324e0c139020a09324d9c1bd0ff11536487837f0a9924961458924933f020c1484567921a1fec4d987e688ff159c482447b88f611fc1e149638e7e27043a0492799e6208c67a48c38142277a3acc5330c42328a2f1c7590bc5227e27783c70cbe1d22436c8a10ffd21a6436886917222e4c5c48b7d12c62dea36dc3950d6e0d4231fc90d112e1ab2317c3730be108e6369899e83ef23fc11c81f68c272434317891f11421fea183c307121911ce31f8472898b131423944a3898a227a22fc45f0945116622c8b4c83ab07545a7447388e61b6a258c47319d912be25789270962310a308c4af187d13062578c3c890f32dc260411b851e046a1c2c8c3070a241a242c085090e23fa0bbc485120a184c0bb88fc890b2404308890486e7021424288fe844f241448689010a122144476853f0e22089c17883728a0f067c283407f803a01fa4e5c8fd016e020c04e447d8dde109c23e49bf8df227e24a7c36d129d157e1bf855e92df0c2c4b74187830e27a24c8c9130aca15fa475c8b9120e22d416389ca905f042c4884793860a23aa383c7070f25138e2b18427105d1076487837f0839104e271890c85230034209428d83d60a320f0c29103c124fe381847c88cb1b7437586e708c924c6386893e85c70b94171455d937e240a21ec9311221108e2ae8423087a107a32bc657121123de2b084fd0a5e13da467c6f7119d149e29389108ca306dc47b86508cbb12dc32e40af91fe019c05744cd8aba13323b6c991120d0c4645a876c861f0c44187891c948322642fc4a3f917217e251ec5650be528ee35b87f88f4313f43e1428d851a1e8251cccb50981141e283890c935323f4012809c8a0f20dc28387fa914b140427b47db914a1f6a183c2a507d603741838538926f24144d487c2899b109c50b40898f221332042c085011223f2058c8ff015e24dc05849b58c7e227a49cc9b50c42242a432c8ff015e24e43234401880221924e8cca30a6727446588532946f181c517454b967e152c5a0463991fe00d431c48e591ca241a3cecb3f1682151c3ce4a358e461c943564a3385f20f1a4dacc9d04ba327a05fc01d00362af455d80cb017e23f426988fe931b24346728ce919f6232c31d85e1131a18c441889b50a1928c638287af0ee528be20b89af0be124a664a8929098128b662c822918b525c662c897118b528ae38287788cfb1a2433e4a29932e240a48dc113120513963d7891a817b02f427288fc86db0db448240eb921e0b2c07582ba944f11c4212855d142d026e04d88fc935326a42ba40c9858a032406786ce944b047c1e24a23993a25d464f4a21920e2dec37d8a1f970a2e6a4b5c8fd152225aa50ec50d123311cc48c499988a626642d449818f0626643bc46939302242a2dcc6930b72247203fc4e700fd286e15c8101057d286637f87030785285e3818447083d078611a81a903c21e8250ac02503fd0b3e05c80bb059e139a181c48314290bfe18182fe897f2e8425f8b7b1709285638087b30ee5284e1eb83d293bf1e443bd49679722170c5c942038406259c100450b8a3e277a208c60f0f22104448540dd81ba142c48040838102020c1e042e3859a0b8c48783c5107627d24a7c899129d28466538d07196a33e4260884b88e633aa302c60510961f6a507c96704952836487831d057120e6487831d057d0b6616c8839121d282e24584890785250e48581b3127502ae054894301552826035873e93f7242424589fa940f18043e14a058f5e1cfa501c56d140322e444749ff8d16245249dc90b049e24ec124494f921627fc0da894f121919e648488e30cf127fe4858265049d27ee0cb819313f6242204bc619012d26864d0890c88670444481440d886610324fec98500060f121f4c3e9123927ee30088e30be127e62b28899111d26863fd89a10fbd22de2b688b7111d1ad60f186b493ef22643e149f580060f1a4f9c90d036a1b8a4f8c665104d1fde44b888e8eaf114c3d7868d0ead123623b848d0fee27b249fc7d113dd0566483815d127e05624f3c9e7040127be34388de93db23f401382650139277613289dc93d71a342ed49e9921205140c589b90cad1b463d786d093cf009c1e249e58c1e) (ReplayFast.packedGroup 6 0x170647f89d70b82247223fcb7d0b8e11fc5da8bb108f2230a175c513012d0a661758298812f241c22480968c4f243467286a9109622ec67c8626837706ec3fc47eb994e28e43f54af595ea14ca454c8a908092b7e6538c9115bd189e35486271a0e34e45624af9974e2b322fdc5590bf5013e0aa804f02b92bde5cd873289ab135423f4af599462bce6468c908cbf13bc41b865f078d189e2ed87be88bf189c22f4af186ce133c47d4aef906e204a2adc9070a26156c2d2482587ca1d2a17cc2f910492bb651c8ac399e6243c4868ce50d522b0a48bc8bb122d2bae33a866c8edf3244653876e9597229c39b481b96ca22a23f5ccf3121e1aa43f588bb19ca2b2a32fc65f0c9619fa3b6c81b102e1db220ac41515592b962f28adc9563318c558446b88d618645724a47828a17da4a6c84b148d135656d8b9a81972af455d84d501950a96152890c88e3066423842a587d625341524adb8df62df2563cb911726293e0b38a4e957f062c054497799f226544658ce919ce1aa4563416997222e4c0b481670995117630c845c87ef00dc1fb46e198b21b8462d42a78ab62afa150c2a712ee0a824c3cc5918b6297c4c342e3907a0b8a4b8cb191202240c596812915b522ae558897111552ba66268adc95cf2ed423c4a679a02299c6814ae58ab2180c2fa4ae396922ab2570c21713b12b7e51c8ca3109614cc4c64add98c22ac226ac3d109a92b6e28a867495b31ef43c148c38982117c442447188e2230a3b7ca3919461dba568cc6511122aa44da8c85117632545684a878cea2dc23b7c533113918c633a872a898f131c3b786308ed72a1c3b54ad78ec211943b54ad58e561d72569cc6115623202568ca1110a52b264258d3915912b3e6748c9113a12b365d8845e9597212c564ccf9158f341c562c50d108118ae3158404958722ec4258917922e214a560cd011546340a272c6dd09c92afe28988a488f711ec1e183f307a517060c084308a4b1704292439d873a0f9a55cc60112092ade1e184e3888a138a55ac7610ed5048647e841b013e048427340ab815623fa51ec913113228f239ac905114e1cd2559cb91152a2e4a372cc590dca316a373c6e70835125e1f582a706da125a54bc14502b92a4e457891e951724144538509126d29b609e813b0be1293e54a83c48f7f1bcc52740098f7e002252dc90d0c962a2a288c511078d269632286ec93270f3c1e34327893e00b419389930941261e36e83c68f031bbc3d78780906320c4318435f86be0d8c48e4885930e2a5c442489d952e29b220cca970962106444e8a5a931b2a5c4c64995952e2652042ca93010a2692523ca971139214e54b88528ed7261c3b540079526021452380068c4f02145498626910f261c443463d930e18f2087c085021d1cc60428a930e61173e0428a930b9d195604286548c570214549862a9153021454988a8895b021454984ac892b021424a40a7810a029a33aca930ce9173654980850b99219e549886680172a4c0058b6316f1178654b85e08c632a5c3184ab1930e31ca557ca9316c12ab65498b5e9553261c63a479f885e180c3cf81f109391e7e301879f1552127a142c28507812aae3dd86f187e61b02292c6f10a4a16fa47dc91306b625841a945af8b5e23ea554c02d1327099c0ff449781ba1f0a22dca93130e021422d876b1532125a420ca971082264a551ca67079e26123acca9719ca1f3c6548a3910961d644c64aa1912e241254fca93010a195433a898f09591cce399845e953b04e406083c4807f016c01f8a249537244c37c8a40953325c46224a97952e243c6a588c11a992a5e6a583851a99261e636870518dd12965c584be81ab0d9c489836d01aa27342fc43278942261c25242ef864e0bba54ac5b502d2241a549cb55027a2d5a185c911061623322e3c90716fa2e242e34a8f98b2087c62d4a7d909633e241dc68b0d1a0f0a0d0c1cf034220dc41d890d060a29f2546c02d03fd28561328a149517243441a87de950309945404a89921a06d42014a878ec21d763ae8404950b24340da8a84805b0a3c0168900950b0d9c1f54a83836a081a540c027041129fe4868835134129f61b381b5050e0faa53dcb9102ce2e4a53cc8fd00c2099404d4a5d810a23fc5538481092925ae3a189c50e8111861e18a19104d0da6042836912d5021653c8a7b08c2021447f447f96e22e1452e413d827a11fc4844a778982314253ac367050e18d44b0835a943b28e450e49c383221142376c5610ac60f0a269c90b0dda270c397436986d2029c2698aa685ff0bfc17e41b3921a0f140d985968dd731643758c5a94e7117c5cd8bb088cb31642328c5a8e6f1e4439b4a71848e01541274737885e1cda22fca4708bd1016523840488f3291c23c486f948e21ba210ca470841116e523845a892f291c24b4a6f860a2442536ccf3121e12c467c8419119633a44298ce70d52341a500c7011401246628980f3141a240a442cc3918a61cb443a8c75110a32144448c95136a329c45d8a391232214a2a4c9130df21522535c9130e021f124a3cb9f097e1bec4a34a6980061b3a533c2d905b60f12144c289122129962e1890494c70c3418287088a9f2cfc2a78b4094c3196c3a7867094bf31643738c5a94bb2e745b2872a94b733946744a59861a0c143db49eb85b627aa519c1f31466)))) (q (q (ReplayFast.packedGroup 6 0x219405c80bb09ce039c27940f9806206d463d874d04761bbc1ca8ba7195e18846468b6510ce2414300890716f61bec2ac846b08ba21ac59889fb0be212dc59688ff154e2a4424481d5166a12045b98b49153e2e244e684a7128e11e456684af0c2230ec43f872d0c7a2a744448c95194e28e426280f90dde2bf207ccc310bca2b746408c91194614cc258810b12a6142427e8ce7078633a468780cf99f6232c4b289950a1a34e418a88b913f21f5423187db098d024e2be853f03e612ca018c23b0dde0e544828601036e24344538031109a2124049890d036e08ec018884f18620e545d38b6510ce265c58b89d303aa2dcc43485e10e9a2414284884d109203340678aa7014e182c2e38ae7098221fc48388ff03162df442881111a1e229c3778caf07220e4c3108c8d090203e409e85650ac2158c69c81650002282c13641659666020c0348a5110de219463d8693017202ec31e8a9101221fb40428341139a0554566811d18722cb459f872d1152090207cc90516ca0e543a6890d0a12213442480cd019e23fc240884f18622e9c43389d303aa2dcc43485e1154e029c30585c715ce130443f8907031621444538ce5195e0e441c98621191a18041908175166227ec2f8857d0e6a2944548840d010a27345668c390e5a221c44489b502ca12240008a0b0336243468781b7018a06a45258c7b01f2238454e8d39134223dc64a880f0fd50596599806902822c74432834110b205540ad84e7099604740b581050385024e47e842f0e6e1e4423b84a10ea2105c044832d09e902464838093012208e435a81650a8509b641d843e83870cbc4eb40cf8dde18043d9848309c618bc04585611075033637789050c02156421485f70afa186c2c385b30b0a0f9427a8744806324144868509114e1bbc1c883930c020c843db86ad1392243c4cb853f038607cc29c84ef051e2b2c19988fd0ab2241c20e82d7130a2a8c21688f50062087409b804504da1e3406680cf047123663d984830ee508ee190823b12d20bf2154c1550a860cd4060807905511dd648285590bee16242be44f38eea15741af88d889d70f44024804b0dde24140f9895309de13ac0aa8543121e0cd427980c100f2227c154842d114e134a4a9c1f30f411f6e4878cf50bce254a3d0c9050ab22c542be85f70e9e16142c3865b12d50ece24183b289c315843d043b38ab2186446e437189c22ada11dc9050c0206dc190890d1672229c28487b70d5a272408a810b038607cc27786ef066604f444085590476241c397841d085a2612199c6ef0a7e0eac0f98905114e23b43888a33130a0ecc1998371083a241c33887b109ea13c43ed4b33822e2cca5a9c60112092d4630085f6969f23fc4eb891d030221925a6c2d105aa17025a5c90703162cf25a4c60b168f263c5714adf91fe082c56f84ca85870dd407482d505852d1630a85f6968703a441c49af81d2127e097855c87b70f6c24f81f50a75168e2d185a5135e241a572c37b06ea1b4a222c4450e7d0906572899e8477090411d8352967b241c1bf80f102a92576483837f12b92cee30086ed0be1287e50f8acc8c1719743058326881318642044ad98f1a19f456c4a5191fe02d45284b3990a20bf259bc177013d0aee48780e905960aea585c56d105a2c2a27cc50f09f114164de8b32838724340e181d10a0a28cc3db4b3382220f02589c5650c0218ba4e6cb6516de2c4c482499b8bf227342f940af91fe02d4057462f8be2266c2fb417582ea18ba598c603165f11dc2f84b2b973611e2594c0b7008911ae0538369154e11ac54842eb920e22fc1754b0589822c121cec39d07ed0c7e18f891094bb23f45488a5c964f31944434aff99222bfa56ac9050e622b52592c4a918612b5637d875c933f339454e8c95111a26d44cf49b796de2882253cb7b15aa241a231c4a708c51d0e3a289b70e852c8e28f88b6964304f42b2835095b71ccc56d845e963f18446284b1d8282015a47ac75311e92c6e47089ef07852bb64da8aec962b15642d7857c962719b426a4b118282146a587c48b0912282c470864513e12c362ac85af0b0113ee27d84f68ed7225445b44b385e213ba249c493096519d633a876a958b1a2c562883a8ed71cac3b54b0b912a2802355c6ab18b52bfe6538ca314722bfa584ca21159925e64bc8352960f029c28a4b0598a22c0e6328a9c8f8332343e040d3957a034c55d4a5f95ba2ac452f876112ce1d72580c48709892bfe299841895ab24145b286fb15a92bf63d78a5695f7325c6534af182822aba56fc06701552b1650584cc8e8f1d4c3a34aaf920e062c2754aa98ec22ac24f5cd0113d6340a4cfcc8115bd21c6258898d19f2179c68388cb158921be0078011133d11c60c98470895f21bc2574421884212ba2f0c42110e1129e2f084a68927178424948879552221a556caa9190d2a765548c8488b3116455741d583aa2aba23ccbb708f10c9e5a58aac860f0c9c47e40f98e0203e2152c2a5060d29d657889128db71b6c4894861827a218222ec45d1211250653a89128a0f070c283407f803601fa0bcc17702f111ae2358908854f1f34153411b81ba046a342c6851281230e08889028ad715ac3e685130869071e33481c6839319a40e440df81ba037a40dc06d1539101661d82e19036101216fc2df05c2139a150c2a11219) (q (ReplayFast.packedGroup 6 0x213c59c80cd07260e4409e85590ac2158c0b4826c86ef34e41bb869311fe243448285090c020ccc09e85590ac6265c29c849f11c2122c0eb87af0115127e4838321121e153407881c1155e2cca1cbc0e7093d0cce4868905114e1424300832111da265c0f984db078e192c3db89c9120a229c4768a33072e0cca1bbc693120a2434003832107560c344278b3907260e44066813d0ab215842b1826d02d323fc483818b06e611dc50588fd0002086c20d8a5116660864265806901ce05541bb8b4e819b24344278c3116ca219c3498aa7014e12dc0ea8b7310d223bc5d385e10e9a0c844cb8b170c162dbc5c584bf15ce130443f8b39061a343c424884d11fe24142848601000e15f40ba85f7166227ec0a288fd1522120420d8085139a2b3461c872d110e085c6578ba70e9a2434482850916ca339464680cd0c42241c5be81c3111205a43958b33136a1d7400085e515ba2ab44cf8c9518f6329c0f08a39121e33cc31343ab8dde243448288a70a12180435687090712191439b85610dda282c4cb89050a7214fc51981d707561714216808b0ef615d43d887ab0f1e16f239bc90d120a229c28483890e1218044768997146516f62de891e8bf718642fd4693822a1bbc241890509c61a4c2b080888d6b07cc2504693920a1804477862e8bdb24343258a7e8b6f0a6c3fe421b8602086c20d45ad8f7a022a2afc90f169a16b22a4c7250e462682004c8bd0011150e4d289a08a6b109c39a45078c02142429f44f3885a160226dc9050a0614fc178857c899b140c58a44b38a2623da253c42f0e69128648688370fce296c2f6447f8c1a0f0a003c1e3000d117648985650a9110f6486884f148510a648985651132266a1edc90d109e13fc3e985b6800f045400342d78316241a120c9130ada28fa067c90f01e220e2003c0cf000e23f448986f30f4908ee09783c4819f001c48986f3019e22d40b2890481f3151c2a7889e819f001c48986f3019e0a2451e8904819f033c11d88ff000e244c48786f3064203e44828565113205942af882b018a090448682bb09ce10ac47f8035090a193c0348b328483244c51e856513221f4c505842a8477001c487832104760a044b48905122610f4589423b8f66001c48984830116243c3798321121a2414300856509c628f458988d5105a10f40eb896e847327f441641659226159452041058cd220aa07dc3e50e8903e608280fb121e03c415e40cf800e244c48388b90ada2a6c48240a9948e02a2003c1e3000d031e26d8a58812305844ce40898f7220ec0454031822617da003cb6510ce241430081b7191a18840038289018e0a2c143897b121e33cc4868ce50d52229c28486ad0a0e213c6878113021604545998c31174e2c5c1e589d303aa2dcc43485e1195e1bbc04486ef000e0a1c48689050a120a240db88a70d5a0454089828b121e268441988490c021ecc241841700621dfa044c8ff154e029c3058b6f171612fc57384c101f205040348089121a24142848115022618043ba4089812234e404488fd0e6e11dc06740f98dde32bc48689050a1206dc45386ad109e30c448789a11066343c424884d0d52339467986210c02241c5108559151610a43b58a4d159a13d469c888518f61c9c41d8782819f0f6c27740918aca1efa044c0a70c1612044378c7b0d2611fc54880848063185c30e84f0800f045411d89050c0200c40da8969035606c463d808901f2001c09e85590ac2158c04889050ac615843d984831076022a048c11705ae0244284890711fe062c48288a702220f0404181c300d215d4432840d09ce2c74073834102a9024648388ff031606c40d589690dde024459940078dde0e541c989050c0205d42fb862f0be205142448117000e059459981c30afa1fcc27e8090800f2d941ca890516622a441b484b703aa2dcc300862f154e23fc240810f16922dbc5c584bf10ce21a45d38ae7095e045c2f8848913f61d343778caf0c4232344838b7b14421bec5668b2d0216184454f8b1710fe129c31e8c3b11121cb454e8c95194e28e426282390fe613f429a8ce707862d04425800715ba32046488ca30a6633a468780ce847324141ca8b2d0c0217dc37d862f11fe12042f88489154e2cc454889fb02ea1bbc5d38caf0c4232345b287a10afa000c2a78583000e2b746408c91194614cc25882390c020f3447b83c10fc2343c6738ce9132a34e42ab834d06860d3c3eb87ed057601941e2423987860aa46738ce91a1e033a07cc031036206ac4b4823b0dde241407c82390ab215842b1845d0a12044412088ff022e062c041809107811176482823b0dde00c407c82390ac615842ac81b1035625a40da8601036e11742b185610f66120c41d808a88bb23fc0c580350dde0e54482810b02222ccc04181c3012201a44538865015615d427387bd081a039c2758b1c811323f423b87af01110cb624484cc85af23fc0408b328553213442480cc848324142b185610f66120c41d808a847306c40d58969072a0e4c482860102ea17dc31785f1028a122408b81650472142427e809102220f0211cc117028a06c40d5857d03861e6c1e0409191fe00d45288391072601a40a08865015602e405d84e715b2024407382a91639070e47f80690282219427381670a85059647f8035120a180419087750f36037428483c100d2) (ReplayFast.packedGroup 6 0x5760ae826b035a243444b890484d7240c0ae887900021c042888901069a0cec1a1834f072a24244bd826b02ba21e443980010e021444480834d06760d0c1a78395121225ec23b8489141623f447184f701e60994123840d070e17dc41481450b06055403587af0e7e19a43338a0c84d7195c22b860f048e29c420683870be2238c20f806b081a051443c8873154220a44868585047e241c59e859f121e19bc1718a6f092d05762888901072a24241c389030a2224040d480010e020d3419d8343069e0e54484897b0b9a24ec2e2888f04d6122450588e309ee17dc0798595028a05740aa890700d622d452a88390cd2206c2e980030ebe2994388426b92121a442f885310b9e09ac12345cd8352242447e84770b9a173c123860f08ad173e20687c28b9b242447e847709a917162b28904889b00dc36043f58a3e0f0c22683f48b7b1be43d2445d80a6117204dc0610135016603280588b5b225c416888e8b571594300873889b31364437454389b21fb2288c997120513ae53886e289af225c38089e089ab15c42b7875685df23b417783c680eb01d448944bf8efe127e38b874880ff2a5403f449d80560f644ee42499216283c124445d921601b4507845c891f12dc4818b2d166a2d22233cb6f0b8e2e2c4a3404d809a0144124445d80da014c124443d87860e2c33543ab836a09421bec369096e2cd45718b710b9a135448243779a0e0d8e286884086bf173c56d43378f7611043a5433591fe01a455f42c78a2216aa15dc8ff154e120432a42a18cc6237a147cb3f1682240c4a8823a843723fc01a8263015a26e210cc913116a29aa108c7bd0ee505a622b878302571a2c50540e799ea21c448740a1890617ea003c1e3000d01d61bf8354800f01d44898905000e0a243798a3c800f01d44898905000e1bcc214400780ea244c4828565000e10aa044c1bf0581001e003847711f9001e1b9890f00ea244c48285650c020284003832101ce0dcc487890500ea244c05083210112241c07886f302ca0b1c41582bb1436070409580750606244a095c8ff006a139c32780691665039e18281150836085c24188ff15360e1415d84e704c6082c415408980ea244c4828899048201d4379891280eb01d447e84770f221bbc22b407580ea04f40508287000e0c1c182841b043a085c095808911fe24142ac85650ac2158c483818b04da0dcc505816914a2000419b8335078a2ccc07384e882d3022447f8075120a1564483818b0ac2180401a8111022e04ac2678307000e0284182841b042e087408a810b022604f4143832106e6282c5288001078a2ccc49180e700921424322815501560d043de8b3909d5022603a8483120a15842b1808882570c1c00380a1060a01d409e8287025601d448284830ac2158c044412b920a15642b0856302560d8c043816904d904ae4828559120e158c2b08565060a04f4143835506a60df41c8816904d9021e2ac890707260df45904075810e241403a83730855021e0e188fc80eb0c840508305050e01d4043833705f9021e043828f11fe04ac00380a1060a106c10b8115120a1804143892309ce0844131412b80ea1bf457e4075920a1804050828706420c1408a807502ea0bf203ac307000e0284182841b0432085c1908287022a086c4828601051e23fc01a8087006205141508219043a085c18288ff006a0a1c190827104161fe4599834912460d7c095807502450a8621880b909ce248c1af839305f901d603a807305410d2647f84e7078a0194432433386920a8a183c6ef15f902a649780a8855b140c586428f890610ac482426391fe00d431c8a470861021e08a8263072a241459888fd0c02229c28480a1000e042c17a80870fc21f9429c86ef051e123c15686ef15f90ab60ff8265012619ca154c5a506de16ba043c26305ea042c4828601072a18bc47f8035166223f42fb81450be205d41c9850901420a1c00383070436106c10c83330552241c52884cb01ce157403b812b010e0d7c15643338dde229c284860103e614e429f828f091e07fc13283330c8a192c50588f70536135c1e34333914e200c47a86730e9e28ca183c6ef15f9098e050828706420c1417e41d78c0e2cba0e1c47711ad033606c8b328143243448280a112261594215845d0fa21f4c50540a1822a241448680a10aca033414587bf121d0336482890d0c0202841f0842f11fa14242b2857d114e15a4349800706420334186884f1672106c477834f02ea17dc08b8111042e27ec0a286f9105a27e42c38907038629441e084cb08ce030447540cd920a02842b2833307550286349890d120a229c2848601000e0334144828b052a243c21e81d7061a2ccc050855904c623fc4838069031600d420d82110155098e47e842f0f2211dc2ba8307093a1e7c13183d7106e150a050c693019a241448688a70516243c21e81d702260a5459983cb1092213418685090c02001c2be842b00622cc44fd8373028a23f420d821701421dd40e140a18652241c2c2856b0b0e186c1e180a101a21eac1f286650e95075e144869311fe00d44868905114e142430086ad0c8a127c2ac85610dda241c1e4818b0d6e01a4505810b0a7218340eb8376893f243448288a705121424145890f0c0223b408586b486ef23f42d680aa819b34e43498905121a001c1908377061a))) (q (q (ReplayFast.packedGroup 6 0x1444480834d06760e540b3818702ce02940308117012a21ec4408701069a0d0c1a7897b08ae1c5c0b5805110de057421981e90f5e1f4c1e0874902fe24320c3ca71036a243441689fb120905fe334829282d7099404a834d06760e5448483ab121a27f44164167814a018413281170a22240404a8881030e1c041a6833b06860d3c0cc816708ae1c9c20f806b02ba0eac48687c9121e285c59e416787960d3419d8a71035210cc1e0415d80da285c47240a5804623f203dc30513e6081c01d87c9023e058a011c395012a22040e1890880271c0400987af0ee5004e48283951212008c1a6847711fa017458e89070ada0d3c242829100d6136402c848b07961c04288890106760d0c1c8839312f601ec1ca8909069e008c23b88fd09b20d3402e8b1d0e020f2c242829100d601642888901068625ec06e801310ee0374483856d0c02059c388407b80f6122c483856d0b5a2434035851f014a1ef439f815d0cd2294c2d240a58916147c487831d120e15b42d6890d00d611dc47e8483090a05ac48780bb014a02dc2af89ce82d7059c2d385a5028a03cc2188a1b005e058a03dc07b140613f42b983c30b4a03cc3d7852d0e7e19a450641678916147c2b685ad121a1ebc0aec90f0e7e0dbc33485af14d21a7a011c70100461ebc52b40238e020e54484817f072a242419d834d0a222404380815d0046220443b802502ce05aa0bfc8fd08ee1e5c22b416b921a2ccc0d68265048d059e48487d30fa2282c3d7877282bb1ebc06e870106761dcc0ae8a8882c7243c1e286cf168505761ca89090a22240427f8a0b0cc224c207fca090c8d0256288890100f60cec06e8a890a12241203dc51112020e54484807b0c02241203dc3951212008c47f851112021c044ff89150d1a176c08a862e807f24242418773097a195a011c7010a2224041a7839512120254439887d004a008c01f4073920e062c475403f9212240c50182d711d5009620683870f85008e1a7807311fa025426c887d10e609942888901069a0cec1ca8909072625ec48286010e222a542da8433120e13b40b3816b02c6008c2b4815d04a2009400087f911c603fc03d85f0804b23f413280830782009401f89a882bb23f40d481af01060f1427389ec804b13b447e826501060f044d480250176139c36981af0411025619d801315121c041ca8909120a15943fb402391fa099412381a9004501ee24683c480e70e5448484770a2224043d680730ae21d5a039c3950a22240448486070c6625ec0ae80130e020d3419d807315121e643c5860f120a0f6c39c840f081a223c3888411048e0ee41d78329036e247c42486ac80270e54484801311fa144448089050aca04540eb407388ee115a009c3950a22240448489050aca004c08a81d680270924039897b06860cec1a6851112021c0404a8905072a24242b2807b05ee0cf41e284e7002610cc041860113da155c2a4417d920e240c0bf818d02fa06042e0855d0f7a03cc15445499666240a19ec1af127603fc12b8139058222d436842e38f5e1d12011cb1d0496091c1e08103078a008c4e5420b84160112124c33b069a004c04a807b00e60b8c036805304910b8e2888901072a24244828701069a0cec1a78549072a0d3c1a185111202241448189090aca1c041a6833b00c20994125805110de239419e88b905c5152647e84770b0610342d5890d036a152453845839206242423b81870aca23ac4478897121a104422b45498c1e115a26ac18b14a10cf647e8061003a10cc19e43db920a0c34182863f121a06dc39c83a7881a091a03dc51112020e54484890511fe045458940738a2224041ca8909120a18042b28343069e01cc03c83db068625ec039807b072a14444808905069e01e44818839002605644818b3307962424259856513f61ebc2e4883b00d626641d343db91fe120c32b867b152d0eb648681b512450e9e43788fc867b23f42738265010626a41e042e384ba1ebc484847713021d143a4833d088e19e203bc07300ee1572135c7b30a59025604a8395121209ac4fe85da812b09ac04a429f93ee2412135c6610e021a2c41387230b5105762de8908812b14444808395012a195c380890902ba17c4300890482bb174422b87270e4a1f0a04ac0130a2224041a1834f072a24241c884770906122450588fd11fe238c1e684f701e624143008899137e17dc26c85950782241c0ac80790aee1c4406f840d02c603840bd817911fa0994012809480271444480839512120004009815d072a24242b2890482bb195c24488e30bee18044824013828a1444480815d0352004c00080110e020d341a1834f072a24244bd85bd11fa09ac1d3897b072a24241a7834306760d34380815d04d605140d482e312f60e54484834f06860cec380815d04d616f447e81450352004c00080110906282c2ec85df11fe13dc44780f30b2a241c0aa8067060e22d4481883904ca13b4182829f0dc50b8e48181e508ae183c3c683050b7a23f426a888f05c60a7c2c143a7921a0e9c24584830912282c2ec85df11fe24f41ed888f01e616540aa8159120e0994276806b00ce01e43fc81a30cd20c342e987190d590e9e484890108ae1e1c3938a350a920e9c26a888f07720eb430487c28b8b16ac4824583940222d4067890685c727cc030825100da23aa135c8991209) (ReplayFast.packedGroup 6 0x24e42034187821624020c0c02d040105f6486840d00c21b3c24b417b9382277c15e4179834e26ca0bbc1a905190326064890e82d7120c3dc808a82cf105c4d582d282bb255c0914121921215944fd8b3a820b0444488410392220c1414388cc820328ec1e040fd80ba2c72077c40d07c103861828a82819306fc52540b1992e226c4da88bb0c76118c418850d014b341c67c884b1472027e5798ca8813314d4482409590a225f2044c36d112e23ea03fc75b0ec6247a03dc64313e101e607e89d880e7139c16780888027144448083951212004c47f8905022a2c4a02cc2b307d5004e009890280ab06944d9402386fa2b32009c3951212004c4858511120216f447e834d0676045c02a840d004601644838433163a04141e0405b8f5e19c202cc01312161c042888901072a242401189fd087e1a2c484856d142e14bc59d890480470e544848013121625ec28889010b7a23f408b834d06860d3c24280230ada016c02c80730cd201e2039c0790cce243c50680ef00e501e602a840d072a2424009890b0a2224042de848511fa016c05a809f02ee008c2b687010f5e22e433889630e361c54501816904fa14bc2fb85850e21016e1ca8909004615b42448485091601542068013121625ec28889010b7a23f408b8701069a0d0c1a78391072610cc02d807b028a01e433487af11722c2c3388963121a1c6c38a806b164605a43f6890f0a5e0f040de85f702c605dc03f407992f60e541c98391069e0d0c1a687010026242c02a80230866016c03d8181028a24242b68489090a122c20685bd022e2c2c486807911fa14444808343072a24241c8839312f6199c330890f0d3e238c0648b370bed01fe05b809e80f724242b6848909061214245840d0b7a23f403d86690cce22e4585890f141a1a7c48682c901d21b3c2738003004e00bc04e864704c201ac162813102fa241203dc489090a122c2de88fd022e01e42448483090a122c20681170f5e22e458587490e7e243438d806b16461fb448783c1037a058c05b802f0c8d01e6585890d11721ebc20687490e7e1c6c38a806b164616a43f6890f0d1e0a12039c3c109da025202dc3951212008c2b6848900aa1034009890b12f6144448085bd11fa045c1a68343163a0f04276800100b6238c3fc8669072a2424011856d091212142458055081a004c485897b0b7a0cec18387af11722c2c4b1890d1246166c18285f707d605dc0904023872a2424244848b00aa10340118013121625ec28889010b7a23f408b8701069a0cec1a1834f07220e4c4838b1d031610cc1e080010132282c03d89070316242448085bd11fa1224242848b14160f3403f8895105a146444780f30b3e01cc45a81551072283403c890f00ce19a408082cf078a174c04f80030e9e1c842e1890480ff23f44838b1d09da045c1e080dd1212120c2428901000e243418281ab07d61fe4491810109ce027c0bb890501be15f407180e100fe09dc0bd83c502f200bc0c68273015901ee5a980b1112a20b428c888f01e6167c03988b502aa20e450680c100ce19a408083c50ba6000c14c84ee80ab0e54009890b0a22240419d807b00a902662b8856f14161d5a02ac51112020e5448485c5072a2424009890b0a222404052833b01320e544848013121616f447e8117069a0d3c02a81110782020c02c4099880603744828601053d01560db83951212004c485897b0a22240408b80a500461c041a6834308660f041e58055013216f447e894f12090266482860113f61f0c27e83f480ab242448585bd11fa06dc02a8909121616f447e890d0362058c01381b70132253c482409991fa02dc001808312161acc307809902ee0bb4277405589a6253c4824023872a2424009890b12f6144448085bd11fa045c380833b0686008c20680550866040c011840d072a004c485851112020cec03d4103814a0f041e589050b5618042ab89fb1132243417680dd09fa100c0db81030e5e0fd43b4876713ea058a03dc0011212241408285650c02282c27e829e80470e5448480131216144448085bd11fa1c041a6833b069e008c03d8105022e10cc1e041058002242448285650c0227ec44c86910786109c2b4873501ba02c648681ab080501ee040807a814b0e5448485651209008e1ca89090046159448240238026242c01188991209008e1a7834d0e02004c485897b0a2224041ca8909090a01ec244848b022e0d0c219850b121e1ebc1e080a500462d2a052c06b0a521d5448787450ba60c74082409580b61fe203dc7ed0a8601ac3aa82e28047008c02dc00103560314505890d12321f4c21a4023878213b43fc86690eaa19c2009c51112020d3419d839512120e4c4bd809510ee2204009848b08ee121424184890a3e23f4416890f04ca059c4868a89075a12340da83050756091c0d9805b04a6014400380b104e610cc0bf4013812a220443b851112020d3419d83951212029408b82650866059c0b58433014a099408b809510f61c041a6833b12f6004c1e583c109da06a43fc82470cd21ebc25f401382ba10cc00980a504ca025419d834312f6008c03d809511021444480839513f6241203dc51f105a243c48683ad036a0c1403d81b303ca009c4e5416b84a206a41e083cb02d505fe13a80e101bd059e2068387004a03741f08a8882bb029413280951102)) (q (ReplayFast.packedGroup 6 0x15bc0ca81990a160ec43eb8503050e199c37980a912160a1c009831f10aa215c33c867b050a233448f80db035a240418685ff0e9502a6121810b120214bc1d588ff006a242c06d8293042a0e1c054474b849e24144c18676848707bc1214745883e242a379c56f02321f5c27c810b120119e6599890288632434482856509ad03fe21887bd01fd140e1b68a490cf2242a19ac90512021804281857d05e21502007c8ff006a0cd2006c00d1216122c45a83cb0a3e1bcc4fc8904801b0f2c245851f0e02120c47f80fd00ba003400784cf120a241c45b82650a411ce627884f50f0512fe6798cf5097e20343654737802610a2399c11312051cbe48181370e590c8e089890282bb240c19180f1031600d40ae472d9206062c4a247218f661e0a014c02b005214e20adc15b1225115e63e87cf08ad07be0f786c085b33404681884505b2148c480871b8252240a38cc8ab15b90d761aa801305160d7238bcadd15622a643b0470f921e0704525456999ea325444d8ca9136a28e420c884b0a66245c651894b0f6914f62b4853c811f225c047403982162442010c03900421572386c90908ee28da37ac0fd0d6d1b8e0038105099e242a366c901032e064c42783d9086902fe1c288b505ad02f655e8abb017e02f42324627921a06d418282810666165c2658a8082cb244c379816486ef24440f1892482b70a2c313400990ae1874004406d90960dda029ca7100a60cc40ad405380da014c12646c7812a115219bc753066d174e476883686ab0d5c4bd8354863301ac2e9423f847e113a0c7c6e9031d0c5e18b83191239094e129818c8d6b24041eb853a8bdf17bc64e46b383a61732356c667140906fe48781bf059206c234fc87510fe2a64628451586d2145234cc4770f5e276a349c4c11106314431e8ad08d230bac50c4649921a192441a86088a0b050c57c86e90a09144657384790a222e9a304c609121911b60538369154e11b4548467b863e17120f3c1e71429034630d80d08cf322d4379888e8ce727a4486466f9416114a335c0d1105119663d786610e7d17062f285c08c83196432084608cc71e443c0464b97122e7a322c83f1086247a31fcc4509522ba22e0c5c114bd18e6489813b0c4d148e2a785228c0f06a447344258c0e24143768509084a1f0a1efc3df120107be0f786ca8c6f11243d9836e8c67241c30c84490d8d18be3e687af0cce1114470883b1555111638184448c4f244c1bf82d68c1724142b28710834f069c0dd44fb8a1e13ea2b8c2170ae118263ef89a30fd116d63be89c50ef5086635b82891226086438085b486bf2d941af45ef80fe327a2d0ca7b0b42259a098c1311239177e01c82048627099401483128553147c15445db884a24fa1efc3df0a710f6e0428b650e560da430589cd120a1ccc1ed8ab312ce001414744e189c224122e7c9030216045448042d5920a180404c42d1991a18846488ca7194628e429984c501cd0b3e16782d105aa275a2e6c193032a20ec3d786c08b93062c078855c8b8b0a1449941c38226070c48445c38a1210d2090c70d0e1e242447181208b832a6456e45bf8432243a2dac8d5121d16ae626849795ba125c62d45a788d625c22c1c68f122915ce514890086ef33e446383768ae306bc102456d965a10242478b75094a171c5b885ef12e115a64d3853687471b041d186c88abf045c4814557872a242424186568a930dcc3bc454391fe1eec19e40c7812a031a29ac4430ea61d2a135c449117e09aa296c55916a114a6484813d15720b02291c54713260a3a16fc2df13ad144609d8505920a2d944db44ff827a15940c744e38f6a000c0c644db89de196c377805a85a70b4c48944d9870a22e416b42d3905a225c16944d586da0d9c12044d3870a236a25fccf3100e33d2141c91306ce0a0c03a43d587aa0fbc1e944bd853e1552256cce5192e226c04f8aec88bf3204052cc97113626d445d80a510a5087e22f819503261d5a0c0c6c10d9a0f4c10f8180855322d415489ad0f89125e56e8a5f0dba316222fc9111206122c089890888b32b7464080b088af1f04652408f922625e41ab408d811a023c123443d89da040a21ac90111c614e2219c9110622107e0038900813723f4273809b0789104609f814103d904362f88903022a04344804385870a2304487440f83c62a32204c459167e07544e98b19162e257c5a04407921623f413287a287c723f401583e288071ad448043f58cfa10f21afc35f120908361068ade87c31bbc58743db88be0df6256837c804712b401143af89b624021d5c50512210e5e58a890481df0e1c077434f89aa23fa150c7cb054101ee3e5807a869b2c4c4844343872e240a19ec40911fd0cee59889088623042c48842f79622244a171c31f10b50b5e489863706a10b4e48987d9138e17ca0b3c167121103f611b80fc858b28bc48442c18c5e242215ec6f509c506360c68c9c85530c44489401980320054147429f803e006c14740f7828a18640aa40d781ae03dc15c4299921a339c4a642918316278c469428d8b7e1a6429142859222256417e427d860a00ea13bc9050dda02243e1427596762422130c8bf12d9094e1e887b484a307340714249916a1d220ebc68f14de23320dec9090367238c59d41b1921e0b044aa82bc82af01b40288156834b06dc123418d993e) (ReplayFast.packedGroup 6 0x24444848a0b0c02240c26180350e96051418483010156020c1378b4e847f0ddc480420782ba03dc488831b02661f2448987cd0f960a24103890107160f640ad8909027a04fc2088a0b120a171417e8b390c02130c2cd823f120a180428489111392229c39a872914b108fe11f80890abe133a11fc901120a180428482b50e2223b43e1822d00c6270c11f438b9216240c48881870c71081e1bb891282bb1f244898911072a081c2b989050716238409e89fb056e057448045738f92244c099806b040e1f3448882b70f960e544848a0b0ae6166c5a589028ae7244c1ca8573027a1644489806b1696240a2b9c65702ba2402103c38b11c21f2c3e687c9122624441ca890914160adc099806b120e15cc10387c9122624441ca8909083e240a103c90b0b1e174409e886f11fa081c48089971205174648883950cae240c4cb89008b1f24441ca858f120617444fd89048ba3265c480441f9222265c20f4207840e24222b9c38b11c20f243e4891312220e54484890311860f04488899703c21d121c5c1330ae61f24489891102660e5411987cb0f9a2424505838b0be20adc482860102ba24022b9c447120d0e2e09982330f961f343e4891312220e544848a0b07161744086438b826608cc3e587cd0f92244c48883951212282c32b8a29120103de48882b702661f2448987cd0f9612e4399838b01ee238411985570ae50e2e39989090266244418d87c912260a24481874b16660f2c37188e0856f206440b88ff056e111447042b791fe20643e68815056e23fc39987c90f961f3407b8132856f1ee437840f792260e2c484806b122218bc485875506fe0f2448481e10dd2241415b89031356046407880f7082d1d5622489068dc724440f183c91222244c142890112061b8c17b8449120d1bc60c9883b0de11d2e21981e112151cce1c689028e570d6c482836d0a12281a31cc38d1211141e28389008c5f24440c38902884b189c2e343f599461d2a1ecc913072a18e215bc42b120504ce4888819102e1f3440a87cb026623fc15b87b90716240c3568753143220ec1f9877d0c1e0bec17a810b023224041fa8180856f04cc47f8819102e0adc48587cb0f9a04cc47f838b0f721f244898817102a0a24356862f0e0a28641e483f307b21ccc48843d992120cf448381e1031d0ade3dd8962856b241428487cb0c1a109447041338266242448881131205081e471870c8267205c35686ef12161f343a989030eae1f2c505872b0f921d54099814503161db448241338f9a20ec50c8903122204643e58a0b02162404377890b0e0a1ebc3e4891310322054144839107260bec17a877d0c1e04cc0858901109e0f6409089048267060401b81d30eb62ccc0f081a9118a1b2c10382b5056e08941148355024624141b08601123a04cc29d47559222056c48389050ab21d523adc9050856156448380f1155d1d5e48287cd0f96282c481813d0eab244421547538e061ab23a7c7af0e061de23a5c84b0a662632395c911063a240a38dc4470d591c5e542833313a91bce5c28b2a8aab30c458186870aaa313414f8a7b18722a1c50f40a7814e0c9c5968b068d4b17fc543871b162d1a7e005862710d2171c38b407380e6243a087c64b021d1a1e6338a9c8d03319c556466d98ce221a32ecc6515591846308869e8cb3184462944c189821a7a23ccb9d08f119065ce8acc83ab07545b9462783aa2dd2005c1d500150216042866c8c0b021439545ff810a2dc21b4c3690cb912de1b484b6814f029c32e45c983c6189a1bec64107850d7e1be835e818f031c4864031823200c20c7c18f12250aa61548912884b064c212452d8a5a242221ec43d1221129e25389048b871bfc32c45a78b92240a2b6c8a30c09136e0e884da8a5304ec294453d8216240a1aac355122513ee3e684fa888b1ecc22242a18d020a82247c10b122111b635386a50a711086210890302262442210c46d15220da4247846d15220da425b81d516ea2e9c29e842115ce2d94233450b974e0da425b81d5091e14f42108ae70a1617fa236c4770bc230c43d789da88d7286446c44158d0e01ee37f807a88131a0c3c24121920218042e1403f8bc230c42d389090aca1054204848f014e11b45538aa5024200fa204c5a7121210545d38b2d081214f42108ae70de617fc235856d1212159408a833a8adb2a4428584830ad9142e596890311fe2a9c2408a9e89bf2e9c5968409120e2dec26f846b0842123c28545a79222044c4814415965a102420a853d174e108457386f30b4e17fa38bcae70841142e2858ae68de72dd42e345e18bc22cb420445e180162d945b988690bc22e9c48881131205192e05384b68bff2dd45b884a48b432a9c053848e8adf241c5bd86fb0c95006655980190a9e168229ec00b16ea21a2285cb751712251a281c8ff154e120408744df96f6241c005886b10d21bec5b38b72899314f448042498cce09220c3c007030d10c656e87170aaa0a7c1704317862e0bf21dbcc45189a1c621d8cabd09be2aea14ccce7111626d44948298870f1e5c23b85b481532624480400d801a11dc47e400d922200340548a0b00022ccc481431f880e13243d440a9922210c400688b506e6120c48182870026075c2d483cd0e021ebc36886ad00d60a1c00981d70c1e15bc0ca81990a161c4c1cc83b709da))))) (q (q (q (ReplayFast.packedGroup 6 0x22ec1b18d0719f2212c51c8ca70f6a139414d83bb0ff90cc62e58ce5066226d449c8572866331f461886eb160602c46408add189a1b6c61c415f84ce242c489890d0c6a0bec2e5402d9222078c19086bd0d721afc4878667121609542b289130ab2241c2ec85d70ac6158409e81450c0600dc2da8a2b1302099c3cc878b0dfe286401681d307e60fbc4b788ff0622240416d847f0a820ea419583430b9624341dc87fd01e61cbc1e283cf00ce013c41b815f04621174144833105f90ee61dc8a928b97242c1b38592805b078c5708571005a25ba2d1cb850031154e1e8812f0aa5145e4838329149e172a23ac4430b450a660b28c7d0c7a34dc0b2829918fa2c0a1fec51708ea0ff21efc47707bd1d160418348834b18241b681a482e70dcc0b985f08c731abc35f86388e672d9423343f5994e320451c8c9107e91c9639280b0883330c463e8c81013e324451c84c5083214cc651845712722b5a392c4bd19011ace00c85ff170911e65be8b850d6611e2272c4e50f691c1e485826500ba171200cca7300320ad236dcb7d0db6241a2c8c90716fa16444804687989a02f225ecc310979165661c865886af2df44838c3114ee15541ab8547056a30e22c8cc7b186232345b28b6f170a1a1c61c8659192a164425ec4bd0b56151c31844bd986231342d58add097a18c212dc3f306e1095648881c28263327464f825304b609540984593921606d42e880e104fa29c4512437b950e0dea2a2c5930b2a1cfa23fc90111c611fa24bc90f0cce1ebc3658ce51a7231f43548cf31862241c5be842515ce130431e849689cb15142f74497988a31f46578c3116ca2dbc5c2868718721964626845f15ba125c62c863109ca088429146f9970a1be237ec90f125a2bba29bc1df03ba14da25dcaa709762a9237cc63118fa0ad461c86590b56117a378c5ab19011b8e63e8c39189a196422f87190862151c17046598cb20d5a36dcb6511f21a1a2b9c8bb0ae51b4e5be8b85120e2cac23c80190d672d943184687856a0064539445f98fa117a022c137008919ce48880890f26233215bc2b7120102f66188aa711fe2c5c4808add092e316462d80bd0e6219b611086dd0a45190e6188aa7014e23fc1ab8b03187202f42ff8b08856f142415b4641918613b20a6c14d06a918e662d8c45160918be30c804e861713b418545d1921606d41b3824e8b9b1f3445245c5921606d41b3824689e723fc03380b50c8d0966485825909e50f7e38083de88b718143ae8c31156a12f422d45bf991a18846488ca719462c022c8c90b18f61884640876e8b1f13bc18c457394220d8a1bdcb85056901b664a888b194e26d451c806c86eb0dec1ba891c89870a2414085be89630f0c50c866513dd1046481855f047d102628a86310eba311455a80bd08b50f7e3cb8408871b1d7400c82e086a31bf437c8350862f24443698316811f0db4047438b9216017412243778c861c1a1b4c11912050426240810f03b22b9c5958ba7170a042458b85fe86b72c9c193866c86af2c0c343832795323132059cc7b0e4a31f2040c8ff00d200d4273808101650c6e48685091146213433942db81ba1424486836715110ade480884f07bd081e1b48327165a1452073cce5192a226c4da890d19ea324404f80b114723404681894b01ce0b6c10342b596ca241453986410df62df4318428586da225c1ab42338f5e090a118c38506fe204a103c53309c6328a0eccae3131e029a0c7c4b112ee26320aec631131e1812092c125078a04bc054413388821d1a07bc905002324444818133002208c4119842a8023240c47080f700e2206440a87cb051205744888011120e1f343e489130f960e544848a0b0ab210aa0aec6b301172444466882f071a0c34090890880231f34038883b11c21f244898819102a00440ae823512161ebc2e681d9011505760ae838d1205057640a881902660adc03888e1079205743e4891300d6063c48489110ab2240c2cd88dc831f08fc48140118f92244c47083c900e204cc48888190f9a20543e58289031e1f24489837f11c20f244888011040e04ec36d42078f9a04cc48887cb1212282c10385591206166c46e42078f961f3450587c912260adc099806b1222081c481418f831e0e544848a0b050a166c0b381db0b990a1647083c9056e04cc03587c9122608fc4814207969604f421540f78f961f3414487c91222081c48580f7120e0f644848a0b056e04cc0358913120a240c5a5813d085503de099844711c2206403888150d1e1ebc36081d903a6240c3e58905050a24242ac8039120204843ee80f6850b044c488423f920e1ba45a54207902a2064099807102ba1a3c21f415d846223840ec85cc80e301c40f1891080e301c4485815d12220c6c14482851202081c1c68902840f2424003890280e304cc10389070f92244c03582b7088e23840ae891106360a24038890503c60ddc22a81e10b8a240418685090c1a23f443783ab120501c64828071027a04cc10389070f92244c22388e1079205743e687cb06ee078448081431212282c07bc9090a12180447184c30b0a1c42038c7c91226057411f891103c61f8c3ee836d027a04cc10389070f92244c03582b7088e23841e4815d01ee244418d87cd0f960a2414285c505fa01c4267835b06f60dd415a838d12050ad6482860d11fa) (q (ReplayFast.packedGroup 6 0x2df436d8c390661099e58b8515040e240461885ff04cd09ae6578c45191a33946798d0f1862125c355824b98fa220c31e842516fa34e46878ae70ae61ed42a3826a84632a4425b8351162e081c01e890b04f6240448884790146056c1d9842516fa23f42108627165a1454117828719ca0a5414483f319e634e468786a904ca31f461886b903c6044c1798b33174e2b841e580fd15ce2a94260863d195e092c2b0837d12ce032c291837b0e6230e42ca82308497120c21542318aba117a117c3f308f2244448586670f5e240405f8445045e238416b891102b6240428486010d7e08c422e83ef106e158404488ec845f31141d9822f046e08d4599422f96fa242c23c891102b633cc69c8d0f0d5231f4618894119ca2d942338b6f0da62e14260863d02262e9c00c8357187212f4657845e814709ec333835112021804284891111fa242c13289070ab222fc2b5822f11fe045c1a98289050e0a5c35b84cf00ba21bc03580a312d619dc126824b036e0db42e987fa86a731f447e803d084230c45bd8a91096e0d4458b82070c4e15bc13d89010a121804483856b045e23fc37d8aa70212130431e848112160dac6228a77188a241c5bd8479122232341a98237046a2cca1a9c2070bfe2e142ac86fb1a72343c488863506a633941b68b6511da25fc30289870f6a2bdc5818889187232546268ca715ba128c6408c911946121c425898d195e14ca1b5c91112021424300832103c6173c59c825f0a7108be483855909060fcc30c822e86a3042c48842c782162442135cb65150e1be2117ca19089222fc1358637045e16bc163427b92220da408589010c020a84488890f020a242c0908c7d11fa00f42108c311222243c0898ba7152212dc0858b17040e189c485827b11fe120455385ff094a2b9c260863d120214243008117020a133c04783690516343c132890716f62c242ac84d9187216540128b2d0b8a339412f896f08aa23346228641189a0f2c65780bd191a320464885691a721c0414242a183be077429d412184f623fc08589010c02045c267811306d20a2c18e803d11fa13fc07e83c109da17c40008b390912097c090428593fa16b213dc10b1202044c1b483b3120e056c1a6425f83a60e741f1403d92220c1c01e890f06a2242c47e847904be23fc07e827b0c6a08d4599427b821623f412f88ff06a2242c07e89010a12180401e884f0a6e09ec08b86b684f723f447f80fd1202142430086cd121e0a843768479109e02fc13d8235166509ee04488fb06d60e24470822d0ea5097e08589010a12180401e890f12160d44427853708f2097c31a8237046a2cca12fc90f1216240428486010d9a0a8433387af06ee0a5412f82371665097e42782890c921bb42848601050a0e1422284b111c613e41e3844112d6097c13d882886ef1bb423c8509109e180405f844511c212c4471864909f20f1c220892d12d61c1412f836b11f50a16142838886a3241c01e890f0216240430085090ad61b3448387af0cce0a8445f8a190786111c39f422f9432108a0c1c1830bed00f6488822f120e0dfc1458351120e056c34188970aca0a2c18e890701e20dfc2d484530606135c1bb866f0c1e23fc0678a1b0a022d2c0ac818b00ce03041e2810b1202009428c803d05f10d4648583510f5e295a117c307045d0dbe3778720845f242c1fc891102b6242c2ef8901109e142430085370d9a1564117836e87f31a0c1bb85dd0bad0dbe088861e84ff12cc258422f8516242c26c87af1202142430085370ab209fc1fb83f90322044408b8031099e023c4768711126e25fc1e3858500c608bc1b7461f822e133c0478635071117d65478adc8bbf042c48845dd8fa619ba2ecc4890e9d175e2ac8897140109fe2ac86190c66025c47983c704fe286431b45c1952223f42408b7b07b5159e32688a70a9a033c334898511a213bc1e3851d0cfd0e262b3838905dd0ab60cf81d1055915763ae85c08847108c1e142b595d60ad217cc03701e6157214dc29b05f10a8637f82a08b971c144a0437b96fa0dea295c52b0702167a2dbc5ff131e2a1a0afc64b084a057c0948901162e17fc3694573884a1a7c57386928663165419844bb8082177a23fc1170de905e648688ed02f10e1e488810b070d11e62b284d6870f0e1c23b802d0c0624043d784170bea076c2978563143220ec3bc445d921e286447086fc87df08d411b8b32870f044c4884179906e1e4a0afca8708f100b612a85610ac600b433e8386805b00dc0a28255027a15942ac8907122200b4489837f01e2013c2ae895d00fa045c0858b3d0516230c2ec85d70ac61584301883b02be241c0008b330c3e1bfc4c0415f8dda0fcc47f8aaf0c8209b43d785b5121628ac0af84cf120e03c41f986b511fe04dc55783c502f20f02016c255005a158c2b0885f070d00b601682550bb2158c2b0826c866312f422f42678b461b8a016c911021609542eb8603122215842b1883b0f5e260450c81d307de1bfc2ec85b50f161e641338565122628ac6578c310bba2e9c25d864b165a2cd40ec8559084a2b9c0168c4514ee243c3338c8d0d3e130463e863d121633cc69c8b7d120e04f40a2803712022c5c16d8b0708fe15041d4832b06860ee40af86a91a1e0cc46188a770c7216dc2aa4331992a226c198845d05f618d222ecce5136a) (ReplayFast.packedGroup 6 0x2fe00a80170dd5022e2a783da810b00e404287011225021601c807b9222244c44b8565085617cc2bf87d31415011e5818b250b29010e6188c7d16ca0cc201cc0430072011c488836902162404294405583ca2ce2024cb47040d011e483804307662442021c049121e23f401c8043008e015423c87af121624042848601027e05044b088ff122204f408b843d09da11fc37484cf119a02243958001061a031c38888ed0a6e077421a862d0e0608b41a383c680ab01244878039008604f40238901027e050416a88cf11c624042848601114e23b44888117087a13b410c88cd061a089c29b83af0cbd012602389010a1218040218039027e04ec488813d051604542fb855f0092011c4808509007204f43008043114e23b416a8141122223fc01b8b330002169c08a831d051604fc4b08641087a072c4668b390116089c4a4825f0cbe159a024c90b099e02243888589007204f4480850911fa242c488828b008604fc47f855f099e02240128141031600dc59985a7022a0c74078860112c219040e58265035201544668b39049a25bc29f815704be1cbc09240478072010c09f81411222045c0e440439222012454884b7154e23f428181d90c4e15bc00588690072144425789070df62dec47f84811a1e1d340f184330622040c63e8901162e33946578b650c0214242ff80850c0a2bdc308863d11de2e9c3ae8c3b0cb201ec18889010c0223f4219890b04ca23fc4888117020a133c05f81e3007204f401b828b02ee1154018836b1666020c0fd830903f20514023804309a2027412680ab048e030c05d816d04e20c5a03dc90f19e61aa423c8d3908be2b742f28c310d9a1ebc2b58667117e286439f8447163501260c381830a1218046228a91096e2a9c47e850303b2189c2b7800b10d200e428884af120e1bec5bd88ff0902244408b81df162e29742ff8b8500f623f447f8481154e2a4425b850303b2077c58b85ff030e242c488811718fa060c313856f001621a401c8511095e241c37d8b7b1a1e04f408281cb02e20da42678ba716122d9430886050c7a1d7461d83b70cb2320464b809f11363234648804903a6097c353822f19ca1a0c3d78caf07f21e0c69c8a19054e15a2024c601122200c430a861b06d20a2c2848d0f009225bc29c83a9119a21342f78641194632bc1e58707090e14cc67284c51096263469c870111720a1203dc90f0d5215ac23c88bf165a34e46468b6502661a0c366807b14321c6c1e1413398fa30c4260863d195e30c46798c7d1a1e24443028af70b2a30e40998c9519ca226c08181e502862e9c3ae84bd1902027c6488a39098a22742998ca308ae327464f8939156a1d94232413398fa165461c8c4d08be2b7438c8c5918b619b4099413184a604c459440f799ca32442b486a901ee029425f860881df0cfc0778246845f1c1c21e41df821624420c3c9070306061c37787af0a12180453081cb072d0776351825e8397077c0ee804883931adc1854187821624420c1c911021624020a9c7950ad904ce5b2862a814719dc3a0403d991a19646408c950b7e2bfa01cc03d03ba077c01c80499202180408a853a807b028c02488cf007a0fcc376898b0266241c37781531202180415e825b11c2238c47b84f909de112c29584b50305054e0858910807b04cc48380a3009200f421988cf188a343c48888fd084230c454884b7006e23fc55385030902045c0c581d9191a188423c8d3902a6240458b86010a1229740af84c114ee061c1458287052a0a5c23f86b719ca020c63d83cb09e618f4471888904be15041a186eb1606325465384a3158632bc51c4187807a30c40518433188a04cc55388fd11fe120454884b70a0607640a98b1714ba057c53b842109822df42ff8b8512021424300804908f234e43108c8d120e343c488811106d2256c0898ba7003230e41ad8c4d11122cb412f80bd0a721a0459c8c9509da329c65780fd00d228e45a584c50b21054e08589108267012405188cf026624042b58a0b065a09b2099c10b122104862c285808093343c48880a3007a30c454884b7121e33d4082831d0516061c1b4810b022e044c6228901162e2e9c103822f120e0dfc07881210dde153420e8a1b18f619a4024866912220a2c48386ef01e204145a58aaf00d6163c59984ed0f5e258c42380d90ce621ec28d404991fe262c1a68d390a360d646578c8d0266036414e81530c4226c44c283c10392339402481cb0ae623941748a2d01820b9a117c911007a042c48085090c02028c089836905160c744538559076617dc12f861b0c2a14e4424884d16721a3c26d86ef0f5e0f9439c85af161a22c421688f10ffe0efc32241db950e2cb432a40bf922207740ef8311120218041b4853a8147244405181df03ba0b1c480860106d214ea051c03d04f60d44488890b11fa11e433380a302b602fc01e890b04f60d44480891108f2028c0ad83b3191a10845488b17040e12dc3138b2d0a2a08bc1438ce519e61aa46188231188a044c5d381db0d5e316c657824a83b7108454884b712162444143847902b61aa413540bf91fe03f423f80bf03b608d459941db91fa23fc485891108fe03f448085090c0202240ed85590e22162401841db83b6079459941db922224042848601119a0c3412f896f0992076c33d852f05360fdc1fe87fc8663))) (q (q (ReplayFast.packedGroup 6 0x92c6798d0f0a12180433387af08f234e448986a9186217846578b1713a609dc54882070c4e07dc08b801f0ac2158c2ac883b120e2df42e388e90d92041459685150086007c2b0856310760f841364043921631f4132847f01fa29d4276867916ca339408a8113167206a45b78ba7005207cc1028b850456094c0b6401f83ee045c2408b1713a609dc54882070c4e343c62284791a72244c61885e1195e010c55385ff094a015c0ca8193091614c434683d5165a041400f87af00ae199c125868d0d92122c0c9819503ee180423c8227121609b200fc90716f6079c2e086fb098229dc61c8c4d06b609b44858c7d099e165411784ad19022aa456e801f0186148c0994057962e09dc0218a5d154e07dc548824b19e6199c3d784791a72244c354808b0cce1ebc0a0847912261a3c081868b03ee045c28486010316015c23c891304ee2a440fb848100862a9c61885e108fe044c23c860112261a3c08188cd00be31f4672868b162e274c10386270bfe12946798d0f188a34e43548c31195e2e9c57384c10c7a08b44718b2d04ce2df445f84470ea508b658b89d3040e189c2ff84a5174e2b9c23c89130d1e040c6728d0f0c02311469c86a9195e17dc596826716fa22fc2b5859b0ea620ea02bc90b114e015c46680950459050648388bf0ad620ec50c84470e7d022e3648b2d050a2c5c30087af08f2089c4858c7b0dde233c3c1808b0ad60982045c8cf0c421bbc453818b08f2244c08285090c021ebc69c86a9195e022c672843d0796050408a88e1078613dc29587150aed0a16483856b050a242c61885e1162e081c2408aa70bfe274c31384a503ce130463e863d020a045c6878caf099e08bc672829502262e9a14acc7d188a30c458b89d3040e189c25281e714ee2dec584864318721a1c22f4285919e098619683c28117081c2408b7d02be343c61885e101160a120b6cae70032323403640c78ad62b1202bc68b0c020a2435b83cb1076238c27b851301e6015a02fc509114e031c3948734808707dc12586010cce1ebc23c8483008606540c985310d1a1b2402f848304d9017e4858227120e17ea021c009090607dc08b824b0a12180433387af08f2244c02f8113049607dc14e8b1713a609dc54882070c4e30c42f08b2d0a2a0984470847d18fa2e9c23c89130d1e040c6728cf31a1e18046228d390d5230c4657829b16ca17dc5b784670c321b4c0b6804284c3199c3d7826108f2244c34781030d162c5c13b8a91165a14545d381f713a6081c3138c310bc211fc466829705361a2c14b8c7d19ca2c5c5488601165a14545d389d3040e189c6798d0f188a11e469c86a9186232bc2fb86190b8e2b9c260863d00850986483869104c1017e48588a70dde233c23e837111c2238c27b851305d603cc0c5805700be1b041d1836f103a1e3c46e86170972209202fc47d11c2233c34781d7052e233202bc2950d6e1ba4034805f02aa0d1402b429d8906180433387af08f21b2411386910ef1089e08b8913020a133c23f80fd128202242768115044e233214dcc7d08f2244c347810319ca33cc68786670f5e311469c86a9186232bc2978a1916ca119c57384c10c7a09840214297812a14243008667114e1bbc23e837114c617b447184f710120cdc51941f783ee044c5d341f791fe120c14d85630ac220ec12582770cce1ebc14e83c9162e2a945968b0708f204143608a91040e274c31385430b8e33cc6878c450d5230c42f08ae7098207dc1448811052e241c6188a770f5e34e46578a7519ca1b6c61c835b00861bbc24f836e852f242c0b541f7849623fc14d85630ac220ec13b829d079204145488cf3054e30c42f08b17040e274c31388ff0906150c2e38ae709821ebc33385630ac220ec59686c916fa241c5528d0f0a1211e469c89130d5232bc267894119ca0a5c15e88a706de1e3c39181f70ff50af66728c310bc22c5c10389d30c4e171c57384c1160e311463e863d00850a9e485816a853b158447f86ed143227fa14dc113022a23fc30082c0852f31146188a77195e0e8437083b10f022c9c1334285991a01b213bc24b04ee23fc142829708ee10aa14bc8ff0ac21bb450c89fe850b14c4346846884ef092c13584770c0209dc48588cf0cc61a3437684a684ef241c284860108f2244c23f80fd12b604545998001046a01543068539093209da135c4770a12180433387af144e15642b5883b04d61b2436083a31432215c3c183a109361e64335427b8e2e17420f3c90716f61bec37941d3836a079a083c10703a509ae2988a1284b72a9c5968b0684970e1c04240e5873603941cf42318c0205ac345868d09061bb408a85f0845b026447688e311c2100a111cac7044616e2090c5090ab227ec30088a7119e15ac50581bd0cae109c090843a843323fc2408aa7057605720fdc55903f5061e23b8471030e1e920fdc6190aad077e5538b2d160d077607e826509da181c1e041d389da0c4a0e8cb2d0045072e25b8b35009219542db85a283930f0c4718a12833f11dc0de88e30d1a284a0c3c6f70379024604884ca830712540ae41778cba0c9c340406d8c22011c31e806c82e318040cf81d10999011e6228b1f008d05b6260863c828730ec6268718827717f45a2408b81160d7a099cb650c55007e00f801d0dd504960ce819f130d030e0e781d1130d) (ReplayFast.packedGroup 6 0x11840db88bf0e7e01ac04c8b328187115c6518ab5024a094a04cc90b00ba21bc11b8339048d01e645f883b088e1ab202fc0191216099404b801108f2244c00f839513f625ec28486010cce1ebc483829100be006404b801108f2244c00f839513f61424345807901321ddc38181bc8133242c30089070522045c07e868f013218041ca81150581026604c890706fe242c132839512f6180433387af03320f3429784f70a1e133c1e085f70676208c0d489b30e7e1d24496844f0b3e114419c83250322093c17a80630ec600ec28b8828813304ac215407991fe120c215405f8bb2050447f811701fa017c37f8a190e0a06f447183cd09ee0dcc23b81dd078213b441081a913661b040f7803705f2097c27984bb047614ea02fc90701fa199c02f852f09ee143c41088230465017e1e180011665006604b801108f2244c00f839513f6142433386ef119e0064300809880330f0c47184f70a1e047c61885e108f2244c00f8395012e233c02188ff09022e9c0908aa70c961bbc3d28a910a06012431385c715ce1a3c4cb8b17120e077c5be85ff170a006403c8097132e2c5c30086ef114e004428486670f5e017c06381690a5e13dc49387350e3e1d2203ccc4518f60d5c03c8621098229dc61c835b1116313408b8601114e00444fd8d0f0a12199c3d78d39195e066429784f70a1e06f4410880f124e2cb4218877114c6320412c8c97130e329c51c84730186258c478806b054208fc36181ab0dcd030e2098759078e030c55a40798c4230c42608c4514ee30e41ad888b189a233c0218121154e2df437784791a72045403c411f9042208c11940c38a9e0b8204bc4791226007c1ca89fb174e343c28486010cce1ebc69c86a9186217846578cf301861764470811f18fa050447f8aa70902192c04b88bf0ad62cb450c8461166a26040ec8a910c4e0aec2db84a515ce130431e816b023e11e4489801f072a27ec0618141012e15ac47f85d90786000448580fd166505ae5bd8b09187216540ad8c81016233943f787f510021ab42c5871082b731145b284bc812f11e4489801f072a27ec061814111fe047c48585d9120e03f40ad811f121611e44898907003e0e544fd80c3028223fc07e811719e6066c1e681dd09da2c5c04b415b8786000459941418bb2120c48a86ff0379047e23c8913003e0e544fd80c30bb223846798ba71a1e142430087af188a34e461885e1195e229c3778621119e04840c3816b0f060f0c471890716fa2a4447f8aa709ee143c59684b70a060aec240804902be072c2608a77187231341ad80c718f615544458c8d192a329c51c8473031e14cc6518c911902042c05e40c78e4e15da061ccf30186031c0858b16818f311461884791226007c1ca8ba7018e1bbc3d28a91096e1a2c0218aa70a06076431385c715ce29dc2f084c111fe1204300890716fa18846798d39092a17fc5c28019187231341ad805f18f60d5c44580790132238a061c0c3117e15ac41d84470ea5030e347868b012e265c58b4097921611e4489890716fa099463e801f072a2e9c6878c451a7230c42f08caf13a6025c18280e1036a00ec0618aa703be029c64686270b8e2b9c260863d16ca1b6c61c8595097a3254640889b013e324451c8473031e14cc6518457193a327c49c818d023e1d94232828f14f619d204bc9d308f2244c00f8c7d072a2e9c6878d390d5230c42f08caf19ca05044e984791226007c1ca89fb174e343c24181bd165a176c59a8a910092145431385c715ce025a0a0caa703be029c31385c715ce130431e808a8187120c215409798fa30c42f084c10c7a34e43548caf19ca022e5be8c7d188a30c45b286db18721654392407998f61e94548868b174e343c2848601186232bc2f88a0b0f9a13dc2878b2d0862320464b8ca7147211cc0c7853319463234648405f9862178423c8913003e0e545d380c70dde1e9454884b70d16010c553850303b2189c2e38ae70982311453b890711fe120424a8b7d0bfe2e1400c8c3906b6313408b88a71a1e1424300826501fa009402f809911c5017e23c8913120e1bbc3d28a9116fa1884345868f072a2e9c4bd8c451a721aa46188caf0be2123450583cd0f9a13dc2878b2d099e0f0421888c50d02222c6468c95194e28e4239818f117614cc1b18ca31a0e324467c8c83109633941828079158e2d9422d404393f6120c23e81bc803f11e400f8043027a15842b185591076241c0ad890b07c210fa021c4791226007c0858b1713a6044c5d38117020a343c30086670f5e311469c8c310bc232bc02f84810116025c02f808b08f2244c14581050022142433387af0dde1e0c3c880850d82201c53188cd03ca13b4021890700d2104204bc90b18fa133c1178ce501861b243608227103e20844838b7b165a025c37d826b166a2a9c54881d90bfe189c25281e71612130461c85950c7a313405e8c81192e027c44d8a390946212c4c6853308ae2d94099c4090a8e116a061c2550071022e23c89130216045408b828b063a041428486010cce1ebc347868d03ae2ce446681f30116180428481f30022199c3d788a70dde1284384880b1259022e485808b120e22fc2b5883b1432111c39f408b899e0a2c008808902f1017e3008113022a23fc160401f8216007a02bc8ff09060cf2021c56b018e0cb41f0826c803f)) (q (ReplayFast.packedGroup 6 0x4448380191216240447f811304610086487837f0516035c27686e909d100660048901002230c42f08115154a2c5c053864b0c4e171c6188117022604445d384cf15ce2d942608b7d154a2c5c0538b6f170a23fc480834d1a72192c31385c7174e2b9c687890f063a0a2c078837f143618046228483186232bc20b82310a52051463e8b2d009e0a0c31e8b07051e0dec1ab8c8d0c6230e437880e6802323fc3d9805703f60e1c01c4009862200440048901004204540388901004e241c25988bf0ab211e44898007121607841328601006a045c14581e30642044c08883b3166600c4267808300ba1c1c0a2861500320254363884d10922b841c98391085627ec505848d143219941a480ff01d202ec05c82cf024604b403e89d706ea0fb41b082c3071e13d40e24019920e22fc48085090c0207cc00c8835101e28cc2d78474804f11e44898901000e242c0f080fd1665008618880090022240401088ff0f6611e4489805703f60e1c01c4021920e240447f811508f2244c1458901000e242c1ec837f01e2078413285090c02120c03881e30642045c08883b316661ba426782f70e0e01d41c9839105ea105c1b08ae1028a185c30e804f12ba0244100841b004e00ac01481b7078a14ec4268849025e05840608613065e0fa2004c311001100660d287e680132c5c4e980110032044c1d985a10c4e24045968aa7160e18042ac8031028a15ac45f8009022e001c4858479122604442678ba7022a00d4240826518fa33cc3a681e31a721aa461885e1195e343c01082f502ea0b1438689fb15c2282c5488a19000219942db80ff1666129405a80fd0e0e2b9c1478b7b161233942608ad51872165431e802c8043343c58b89d30022006408983b30b42189c4808b2d154e2c1c3008559006215ac37d8009022e001c4858479122604442678ba7022a120463e850919e634e43548c310bc232bc1178ce5003e2dec2b78ae7098218f4162870d13f612245058a91143223842db8b091872165422f812b092200842ae402d8bca1162010cb650431007e08b890b099e11fc2c480890e210066004811700222404003890b08f2244c08884cf022a0994284860103c6241c23f80fd166606a446280191202001c485826503c611e4489890701fa2ccc0d489bb022e0444267847f118a06ec0c58115006a180417a840f083614ec1a189071216099410683c50a52019c029401983c624041908b390052083c0fe400980320044480800718fa30c42f08113174e2c5c55280a713a6189c47f83b30b8e2b9c260863d16fa241c08b890b08f2244c08884cf022a120c13285090c0233cc3a681e3064234e43548caf0012343c2f881670bb216d40a08561165a185c1ea83f307a60f5c583802b093a2a442b88ce50db630e42ca80b119022b742f28021022a0fcc1e986670f66078c14482f30302103c3588855036e0c6c00f86130a460e640d0867e8043021c01082f504060874129888b136a22ec1b18d0719f2212c51c8ca7191a3252010c913099e0bf447d830106120d845b280d303060e3200fc6670f66118423481811522215417083b10c250066480811311fe0454241868d0d1609d2008c01102162402008c7af08f234e44898caf1a1e007c1c9839112f60e545d38019027a15842b185591076241c5be805f121631f4024831d01e20084008890b0a12199c3d78479090624540a08a2b0b6a1bfc55583f3050601d440386c9033e0db41d087e70ff61c2c426831f0ca1008647f8aa701fa192c6468b6503aa01ac0cb848b0a620f545158167165a0a0c59a81d90b8e2dbc5738b85005a062c129802f00421cb40208135026100b603c802d033d01e66728c310bc2130431e8889136a2a9c3258b3503b223fc2408b7d120e311454882bb03960d5c61c8c9502b60fd2035c6ed00022cca024cc8d19e60124553864b08f2244c00f80190ac2158c02f890b0ab2241c3548d0f00d603f42408c7d16fa0e545d38c451a7230c42f08caf0132065c5968b3503b2189c2e38ae7098218f45b28079070e067a03cca9103960aec10c8c390b2a022c2d58c9519ca320444d8107013e324458b8a39071a11cc03c409999e611e4489801f003215842b1805f1216156448386a91a1e01ac07e86ed00022cca04bc1a9166501e60c7853308ae030c05f8ab4809300642ac86a908f2343c00f85610ac6244c02f806b10760e5433387af1a7232bc2418009122a05042da86ff0a620f5455583f302ce11ec42a86c9033e0e545d38a91096e2cb459a80490c4e171c57383a10056185c485890704ca31f45be83910726180433386a91862178464680790972242c28481b7036a0c6c203891f07721e9c45087410872178c1da80630ae901e60fe8b65044a08a41158b6f0b72094c5c28a7300f101ae41d8913072a199c3d78d39195e23fc5528483001224540a085b5165a1bfc29883d515560fcc0b3847b10aa1b240cf83a115220e545d3864b166a076431385c715ce00ac485826518fa2df44838c310bc2323404b81b500d5025e0fe86dd045608840658253039601e60368ce505f61272035cce5191a185c61885e1036e06bc18d83b90bde01b40e58abd019612ac1b2405f90760f841364019803211e4489801f072a017c0fd87af13f615ac50c80971216099403c88ff0bb20f0c00080110cce) (ReplayFast.packedGroup 6 0xecc55380a70c4e15bc5738c31188a29dc00c84810ab2008c0e18a910bfe2c2461c8c4d12022cb45bd80bd0d021784260835b1a1e180408a8031022200246578b33004200b201dc5f5190100e648080071216099401a81e30a12180401485070ae226bc1a484e7043a0112010c6ef114e1ebc30d86150ab224042848601004215e42be8171109a21242d985850b0e03441f284f10db224d43e385af03ea07c429d402d802634e408b890b18fa0994267805d1902171464680e68047044c5d3801f162e274c48383b3154e029c313856f15ce24045968b070c0215640188111022a1424004890f0516045c18e8caf004600b402a8029004207946228c310bc2130448386fb16f6242c63e8265099e06a44ee863d16ca32340778ce516de34e45848d0f1872011c25e803c805b008c0898ba7003e2c5c4e9890707662a9c05386270ade2b9c6188c4514ee17842608901165a2c1c30085590062045437d8b7b0012243c1458117063a32bc2828b331872012c5b2835b189a12f434080390e0e339401688971a723234687803c805b2ccc011804b0012243c18e828b003e241c48081150c021564018811700721c1c6728113174e2c5c4e983b3154e029c313856f15ce30c46228a770a0a30e46268b6516f62cb458384bd0d021784260835b07961bec28488ed005a34e45d38caf191a343c01d403d98fa32046488569033a00ee63e8c81192e226c6228cf5083202943ae82d90c6100e630d86150ab2240428486010dde00842be884d10922ce42d9868f0e71008e3d789010c02007c48385590062044408a85090012243c1458117063a008c0f2805503e600e44808601022a14244838559004200c201cc90b04ca133c26c88c50352023c334802512fe1c4412685850145008e0898ba7003e2c5c4e9890707662a9c05386270ade2b9c6188c4514ee17842608b2d160e04442ac8009121e0a2c00c811719ea32bc59983cb004603a408e8b3f150e2c2461c835b189a00e400f8907120218042ac8031022a14242be8587008100e64858c7d10de133c01c804700ca023c38382b10dd600b46728d0115ba34e4687845e80472ccc0888009121e0a2c08b831d004600ec004890f063a0a2c0118a1b070a007c48389010c02156401881150a12010201dc90b04ca133c02e817a80472ccc1e581110032311461885e102262e9c00f8b1713a6241c1d98aa7014e189c2b78ae7098224045968b070c021564018811516f60024487828b022e0c7467a8caf00a60f2c6228c310bc22c5c4e980a70c4e15bc57384c1160e241c2ac8b7b12021424300890f051633d4657804907961ebc6228c310bc213042ac85090c0212044878caf0cd20abc01c890b18f6229c3778621007618f42c08c8d00b6151421788890f3a1c545488ad50f06008c0a18d0f158a30e401e85191a71012615c8049121631f443784cf0c7a01940478707051e00b46728a871a722c245b288ed1872011c25e89eb009d014e68082bf070a014c483855912021424300804080a7242c63e886f099e18f4032808f0e0e0a3c0168ce5150e34e45848b651872011c25e804f9a1e117a024c3850ab22404284860100831bbc3d7861b0c2a24042be80210b0a213442480fa807716142c3873e8073156426782d7011e00b611c8a00804307cc3d786ef0afa024c1cb85850b0e24d200fc9010012243c1458019003e001c387890b01fa2cca00fc7af0012243c145831d0a9a19a41bf89010a12180400c811100421564018859b0b12167400f802d0cd203f44b1890a805b2ccc06c80c512c6242c01c826506720e9c07a40218012006408b802d154e009c010403986ba0db4388401f8b3a166c487828b063a15343348963003d009e0098d391a1e0bec17a8391072631146188113174e2c5c4e980a70c4e171c5738a770bc213045be8901022a243c18e828b06fe03c450d841d0a9a045c2408caf165a2c1c013813d06960ce437481c316ca1b6c0628a91030630e420d8c8d0b560d6c626814904461a0464a889b007209940ff803b005601245b28c45162e0b4419a8040809331f45388c810d9e039a013c18b06fe03c418e8aaf02b2013c59980c1018a0f14013841a8083116c6414039921631ec64082d0804f01043964021921e2404300828b063a153408a804908ee1224245837f01e2286c20e85090042159444b8701006216b445980390dd2182c0008055065210d40f9862307c6061431240218222240408a890f063a0a2c1bf80f11436062c2a685090c0200840138b39027a1ba4283853903e600c406c872f07c60cac04483e711da1c441fd843705e2145c1de8622809310ac5368565004d00e60888901022a062c1bf80f105160c745578159009e13b40608b39078a1cbc283402d8222044c4808115121e0c74145841d03160dfc0788601022e120c01682f505f608c4430890b155e05640278265099e2ccc04b80c1034500b60898901022a0d34241890f05160c742a6860114da009e078851b155e033200cc8ff0906009c1888009121e0a2c00c88ff063a24040088907083a0324483837f01e2001c48581e104ca18040f18483022e0454089811116661ba41a684cf05ee0d741c9839105ea105c1b08145009e257404880c113cd009e48985650855006647f8483004e042c00c40279226159421540199202)))) (q (q (ReplayFast.packedGroup 6 0x1b7c2d88003059a24842cc83c70d7619fc35186a1132e14e204cc90b04ca171204bc6010b3616242ce85c3105213f4505403d814e263c01e4093921a08f40498676812b22ec51c8ac88123242c3a4892d01fe0114048890b00c209742f4409380060f7436782a4812300dc364851d07a20f1412b8942811f09440e3408b94723204567808999ce243403d89650a1a019c2498087862a232403e85e719e502164e8850d19d22592041c113022a0b0203fcc4511062c94260407380ea32444da8073117628e40388a7d08c6341c286806c80fb212c463407b909633ea03ccc97195101d664a888c80e7325465440719a6e18ea036cd37106101ae69c863a80cf34e4418405394a2014a015c02b120d01962ac813a80bf1804156405b8db6241202bc2870985015610385fe80a702bc27987bd0899013e18782aa80972a9c58b80a712022a4452e86b28093101431f404591fe02dc01780fe808311bc0e4403d821e2b8a01dc1450c5d00a608c82f5005207fa016c07f0e8500ae034804b09b9004648988b902c9002e241837314a100264fd81b2800b2444085802d1202244400486010a121b3400284150dda00ec4808601001214243668005082a002c2978a1914161ebc3b9400b9202244400580071216004448380fd0f3607b401a8601001214243668005082a1bb414880a902e60d0c08b86b7099e0f040d384e7005611ac50c8a0b042202b201dc8ff090610aa016c9130e0201ea015c035068605cc19085cd01e6044c39782c1069e0f12008c0091202180428486cd000a15ac20a8a1914161ebc3b940059202244400580071216002430085090d9a001400f88ff08d60c8c29785610581001600285cf1221001600489110016240448380110c02213c28485390056045c2ac8173014202a415b8035121e001c4858321000a0e4c1c883950a5a0b140a289af118600ea002c9111236002448086010a12213c0f989071222002c003890b121e26f40088035005a051446184cf015226bc05085390ab205cc00282c48077243c145826503c607841e0805d091a02741a480bb017201cc10b81af15ca0822016c9070ab200c4488400592220a2c485852708aa099435181e103f20eac02e848d048e0d241b6800505de1eda005c0091202180428486cd0d06176401e80090d06176434c89111202180428486cd109e002c20a88e10dda238c1e1843504fe1734483803b072a0b0448086010a12002434185d90016105447180a90d9a1bb4488884f0d32238421a83c30b9a09fc483803b072a17dc19587af0cce00b427d81530082215c34e86ca8083199c34187af0c4618a41ff83f70d920e8c3608599051a1494402881d0bc621b201ec9130aca0b4a01dc66708f20c1c48586830f5e021436486c10d361a5440287830b961822005c009060e242c34189111202180428486cd121e0a2c005803b06060f640a0403b92220464005890f122223fc0048307121603f448086010a12213c3d7868305160c742a68669005a1b34054853906461a74365803b07762ccc2fb80010dd9002e00486830bb2240448385590016120c01e89148017002c08c8910807b186437f81b880771b2436583f708020102016c6d50a6e1b22005c00912021a0c3d786010a121b34236878314320f34004830712162404488890700221a645488b2d07f234e458b89d3040e189c2b7800b10d2120455385ff03ce12bc300884f0a1207cc2e0802d072a14b430d80a902a6156409d84e5022e133c16285390f5e1b3417d803b07ee0ffc01e8863008100f6488890f051633d448586831a1e1a7401e86cb008a2cca01dc3071216244408b84cf0d32240430089070ab205cc487828b0075011633488c480830e94171403d921631f4657805d0e0e12346728ac1191a01b201dc02b1202180405489070ab22444487831d060e242c34187af04ca11b434e87830d921b1439e873b0cd2196c1d282e3118a16bc42e83c10b4a09e402e80f30aa602740bd84e6805b00241838c7d162e274c34c8a91040e189c2b789011222241c0088481154e17fc0f38601109e14240f985c1008e14e40548c450952002c43484af110618f41fc8d390ab21bec5bd8cf5121e242c34187af1a1e054c6578105022e1a7435181130062133c09d861b045e13946728c8d01ee01b464082d9005a050a00fc55f003d00e658b8901024a153c0168ab4803f1e6c07e801e805b23fc2408aa716ca18aa012c5470a46073c2cc402395aa050a004c0091221008648380f115e1007e48781270e1e0f02004c00912261c0403d40098216002200ccc45186204ca004c01f120e15645bd8b1713a624043008009121e0a2c00c8117090233d461885e1195e04540898111076600c45d38aa7028a2cb405386270ade2b9c260802103c6001c4858c7d04ca0784267863d1666020c383805d19ca00e404a86c715c2004c687842b038634e42468a91069217fc00d829f1612299c56a8c390b2a02c42f2803a804330c42f08113174e007c58b89d3120e0ecc55380a70c4e15bc57384c112022cb430085590062044408a8b7b0a12002400c8117090232bc6228a770046004c17a82fb0386343c69c8a910bfe2c2461c835b189a02f4340802d0042242c63e8265099e06a46408c8d03fe039c01485c50fe20092016c113174e007c58b89d3120e) (q (ReplayFast.packedGroup 6 0x2444673890f19ea179c646804d195e343c02280150036007449c84f30136222401b8b17136a015445d84a500e22b9c231806d0a1a341c53e8a391256011c012802e808b000c47f8911003e00ec026890f1a1e17543c48caf191a33d45d38481154e0f7c548803d07e2192c63e8045116622e4456854b16fa10945738048808b000c488801f000a24342b280570076013448787010bf20114367804e80b3003451840258a9e0092027c3050555013647f890b01fa036c599403b800615944fd86830f5e1c0401d804d0d2e0aa2026c03b174e000c00f88ff09022a9c1ef8a91007a24441f8864b18fa243c67a8caf0baa1e24687804d116622e4456854b16fa10945738c8d0091013648580031222007c01d890f0aca1804148870104ca17e4022804d00c21482026c5650e0217e4002890d1216236c487831d11fe1ebc341854904ca015c36781b1019e19a41bc8383012202ec05c804e8093001448685e7188a12a4548850b110618f45d388ff09022a9c673810b162e012c023807319022cb40244045863a042c07885650c020a443d788ff0e021a0c2a48045022a198433784fd0e5e02a201dc0030aca007c47f87af0e021a0c4858005121a244402b801306ce03f43bc800d121e25cc09f843c803f244408989070006007c2b288b914d6001448686fb154e192c47f848107be2a4401e86270ade2dec34184a9188a31f46738ba70a1627ec5738b2d1106343c15d863d0d4a2c240238caf0bb2147c4878cf50bce32340398c810c7e30ec3ae8b6502b9007e00189110026242c002890d022e0444267822e80070014486890b1222000c00f830503a60134489828706ce0eb4132805900761c1417d85928077242c486828706ce0eb418287b30906160c3bc89ff0b2627cc34686ed06960d04267855701da00ea02cc91312162434143811114e901361d98906803f000c002890d1216244c1b38911050e1a14341801f009a08dc11a8b32809b244c47d83950281007e1d989068007244c002890d12220a1c48583670006007c13283ad03c6164c11b82351665007e002890d1216244c48888ff0006007c07e818b050e0d9c08b811302220da459984cf14ea07b400081ad05ea069c199804d12220da4300810b000a242c486891311fe007c07e8b33035a0a1c1b38117022229d417a82a301ba02a41998003099e07b40d384e70526062c01a8321026e016409e83550e5e054432780ab011a082a02cc36911fe05cc327872f02a20532026c3c500c2002c4f282750d1216d200fc913000a24344888287000626f447f801f1216241c2ac803506ce18040888031099e051401981eb035a0a4c0268215015500ce088801d0036005447f87451665007e00f89111226242c11b82351665007e00f803311fe02dc48389110ab2000c300836905f605d41318003122600144868911050e242c10a82930e0e2cca019c005122600cc488405380f625942868067010e118a00fc913000a007c4864033921a0a1c485836704ca0c140da827a803f041411740039222242c489801f11fe000c07e8235166500be5d381d0803f000c002890d1216244c1b38911050e23ec47f80fd003e09941828a89075a174454281390216044417d8b3301be023c4624003922624444858003046e08d45994003922600144868911050e242c1b3802f00a6244c002890d1216000c0308098800731f4553864b11fe12040178699152200f4313856f120e24444898395165a0aec35281e7012a011c62284df0952220c31e80030ab2343c4fd8ba70df62dec00f8cf30f5e199c002890d195e339c5b282190eba050c640803280a7099418281b505f613aa017c913000a2434488890b005e18d2019c907117e32340498a45088616c4496855b143100be486890b06ce2a24037890d0e0e10f200fc90b1226244400f8237046a2cca00fc00512162444001890d12260a1c1b3801f05f60bd40178911000a24344898707166500be0d680590525007e0888913045e2432001c11511fe244c488890b0006007c48889130006242c47f80fd005e08d4599402f922623fc485800301fa243c002890d12220a1c1b38283027e02744898005121a2a9c3258003121e2d940ea88ff09022444485828707b20a0c09e836706762a4401e87330a22180447d8175063a15341bf80f10316323453684890bee1ebc3348caf18fa1a0c687802f079e13cc029803700660eec1d186e905c606b442e893b0322055c0318096805f142c03f863d154e23fc240803d16de0014486890f063a244c143841d059603c41bf8a1b09ce2e9c0c585e719ea339c0b1828f021600bc58b864703be053c0a582b516fa2e44023860500ea1d744da8c3b117618fc0358c8108c632440338079143902761328305036a13b427540039222244c4858003046a08dc599409596f62e1448386fb11fe12045538af716ca0572001c913000a2434485800300c20262049c075192226d403c809480ef243436783c500ee0bd42dd4003800a243448589131222243c1b380930b92000a049c91112260014486828712160d9c1328305036a1c1c27581e51665000e002890b121a06d44858265121e241c4898005121a242c1b38247081a180448882871276156436b80930c02156436b86830f5e244c002890d12220a1c485836705b60c144148597150a) (ReplayFast.packedGroup 6 0x22fc29a832d0ab22dec1438d0f0c42339c646801707220e541c98ba70012076c5738b09165a01fc53b8c390caa004c1ad8c4d111624ac4da8a3914fa2324035846300ce14346838d011a060b74522865305be0b9453c8125000631ec5694009890a1524345800880172a9c32588ff090200043778005121a1e94548803d0c4e15bc58b805503ce10844888a5d012a18440038c45163e0c1c6188c3906b632bc00a8cf30022241c00c86670f5e22fc29a86fb16f60a1c687862119ce323407c8889136a005c1ca800b165a05dc4958a3914fa2324035846300ce14346838d011a06194c17280391906000a00bc6ef0cce1ebc33880070c0222fc2ac81d70f061e3c38a871300be08cc42b885507ca185401840158002004448380191222007c002890d000224446578ce70c420c1c20f8421154e192c47f84810dde1e94548803d0c4e15bc00a8395174e2b9c03f8c45186229dc59686550d4a025461c835b16f6004c44589b5189a179c6878c8d125628e403e806b08c6019c2868d0700f633a44e88c910a7a005a00fc10b1201006619686ef1132087c5914017988a2a4448386fb16f623fc2408aa7162e02f46418b6500310056553864b11fe120400086ef000a24443d28a91007a189c2b78907060e107c6228421186232bc37d8b7b1a1e1884673810b02122c5c089807f14ee096c02a8ba7012a2cb461c835b189a004c05e888b002a26d457d8a3901122bd4674401180420014000891111fe243c183890d083e005c008801f122616f46468aa70c961204548803d084a2df46228421186232bc2f38cf51a1e1884673811302162e9c58b8ae70096297403f8a7718720d6c44489b5117601c4231806d0a1a341c53e8a39002624aa010c9971201007e00083070022005c002890d121e23fc010801f1222000420f8aa70216009a00fc1050879004600b8005121a2444000890f05020c743d786ef00221534334801b003e156448886010061007e24789008037166c2ce873e802f244400b88ff1222243c002890d00020c1c4838aa70c96120437787a5152200f4313856f0df62dec20f8c45084230c465785e719ea343c3108ce7021604240898b1700fe29dc5d3825b00aa2cb45848c3900260d6c626888b017a26d445d801515f628e453e8d070a1a0c5423184c70fb633a44e88c8d1921005e0858900802b2a4447f8481154e320c5b28018802730c461c8c4514ee056c0bb400f921a0d9c4f9400b962e2e9c0178b2d0045000e03a89b5192201e451c8a7d1192024c0358d0308c620f403384e301090006000890102162442000c0030002244430085650105000600180050002002c380890b121a159406a81b504ca1ebc488821f00ae0c1400783eb066607a413e89f300c209144ba82488017002c08989108017243c002890d121600040da82650006159438086011222015c18e80170522004c0f181bf021a09f400585c909a6058a009cc4500061594488800111fe045c002890d174e242c01f8c31154e192c240870118fa339c085811103862c5c0098a91014e077c02a8627094a2b9c260863d003613545b2805b16fa05742ca8c390b56320400a401b80061594300891106d205cc21581110216005c148890f063a00144868001060a015c48581b504ca23fc15183eb0666006c002890d121600040da80030aca244402b8305054603746188c45174e2a9c325810b162e029c31388ff0902070c5488055094a2b9c53b803f098218041b481170222004c018842b002e243c13287011172166c032861b0482224c44886e5003e0bec01489dd04fa046c0be83a9005a091200fc005121a06d42b28057060a0ccc1f58d0f119a32bc2768c8d053201742468a228037006c27680e113e60bf4057816f028e05fc139401b9216099402e838b091a091c40d802a802f244400185650c02005c0a28030802f23fc002890d121e242c0da80030aca244402b83050e02241c26a83eb05920ccc27382650c02005c2e4811500c205cc122805110c9005e48888ff000a243400080030aca2dec08b8ba7007e30c4553864b090231f4673810b0222070c58b8a91014e077c02a8627094a079c58484c10b2a30e431e815b1902004c00acd0f121e179c67a8c8d195e01ca009c90b0026133c11740019222044c00180010aca24444fd842b001f1c04244801e8003244408989110006005400d890b000a243430088ff0aca015c1908035121e0454148817314a206fc08589fb021a12240008b330102003c00b80768003243c078800103820f0c0d884fd0d9e1cbc054400f8aca180447f890f064204540b98005121a015c0df8291001e0204034827104de03ac165886506f206c405c821305fd006e488891b006600dc00189070aca1c04488801311fe02d448580610036001448684d5002a015c300810b02220da417a8031004a05cc10d8145035a219413882a300a2091413480e501bd00de0198003122200541908005121a159402b8601004a07ac18282fc8067000c48387011216001448684d5121e00542e48910804b00c40a28032802b24440898014803f003415440158d061ebc00185650e0227ec01d801500b21a5c1544015807631f462284a900060f7c548850b110618f45d385650c02007c1488aa70c9623fc240803d0c4e1ebc38086830a92242c1328005121a))) (q (q (ReplayFast.packedGroup 4 0x4f41aa815501da133a007c90d050e05a43c183cd0d1e133c06f800f0202038c00e82b3039a071a006cce700a62432005c9110016042c58b400b800a24346578ce7122223fc001800900220a1c0eb80010dde1ebc3bc800d191a18843c18117020607943748015000e10842408aa70f222a4401e8a5d02be01fc31e8889136a00641838c451a1e2d9400585eb0025002e5b28005121a32bc673891111fe000c0048011050e075c00086ef0f5e1de40068c8d0c421e0c08b810303ca1ba400a8007084212045538791152200f452e815f00fe18f444489b5060e3114687800b117a005c089801280331bbc3ce8017117a1b42005c7af0dde1e0c00386010cce1b4400587150e26215c1768232802f1e3c3c386ef0f3a152c45786d0802b31ec2a8838105ad004e5be8055170a30c46738ba7005e0d5c61c892b097a022a005c7af0dde1e0c3c780070c02199c36887510e2a1c4c176840b0486215439c832900610026488800100121bbc2ac80030f5e0044333800b02d222fc30086710d5a1c54389858d0af5002e1ca852f003614b2004c00100222444002890d050e005a001c9110006042c4804003801604a4553864b11fe120400086ef000a24343d28a91007a189c2b78307186232bc4888421000e311400a8cf30022241c00c86670f5e) (ReplayFast.packedGroup 3 0x120c4888005122200040858900800b244c2b2842a8003000c3d984831222000437780050ef20e54345868d0dda010a002c005121a244414381d70002000c377891480070004377801108522444001810b1201000e488810b000a24346578ce70002188448880070842002c1ca8ba700122a9c32588ff09021bbc3d28a91007a1094573807f188a0c1c6188a7700062df40258c3906b62c5c52e8b65097a05dc44589b500221cdc08b83050c02062c14386670f5e343c646892b1472003467489d11922320463d836704ca06d407e8a8503120b6c1d6800f18f6154438e871f09c205a2007c3810632003c05987270f86)) (q (ReplayFast.packedGroup 1 0xe1c4808603022a17c42b08563000a1bfc00140018012242400089028013240c0898910800f24440898902800b1ebc41d8778800720ec02040018006) (ReplayFast.packedGroup 0 0x9050002000c00389088007000c18889028007001c48188fd08ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008808000000040000000000000000000044020000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008808000000040000000000000000000044020000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008808000000040000000000000000000044020000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 77, 86, 90, 174, 207, 215, 219, 234, 250] 0x400040008808000000040000000000000000000044020000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
