import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea394718c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10f1fb)) (.fork (leaf 0x1ae2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf55e3258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd260)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c678c7)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61d439833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4e01c)) (.fork (leaf 0x1722844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfc5f13e0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be33c4f88f)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x132834)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16228448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xed5d3254)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d88a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdcdb2362)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x131832)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10d18f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe95cb252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11b62f26e)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f73ec)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe35bf37c)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114e22442)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd5da4246)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c629c51883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12363f272)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbcd722e2)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf75e725a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x143856))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb035e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10d1a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615266)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1d439855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x13e25c4781f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1035ff260)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac678cb)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13783e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5a034)) (.fork (leaf 0x1b627c4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfe5f525e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe25bd24e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c5b897)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x113e2043e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x123896)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13625c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b826)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12163b272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1d439833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfb5ef25c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023c440871)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x110e1a432)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfe1dc39867) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04406)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x112a23)) (.fork (leaf 0x16224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeb5cf252)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d19b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15626c45883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd7da8248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12c8a8)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x125643274)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbbd702de)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1161fb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12d82a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdb5af24a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10de14266)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf21d439855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4781f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10115f) (leaf 0x102dfe260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc638a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11862926c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5602c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12781e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17e2dc4f897)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10614b) (leaf 0xd2d9e33a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x340580a012223846010) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee5d53a8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x139842)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12689c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd219c32863)) (.fork (leaf 0x1722a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xced96242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x105603262)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea5cd252)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11c63126e)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2102202402803004)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xffdf83ee)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1722dc5a8b3)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124818)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x102159) (leaf 0xf25dd256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a8c4)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0x108a0f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf85e925a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdc5b1360)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xba16c2a853)) (.fork (leaf 0x1111a7) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121892)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e00260)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x129822)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c6a8d3)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11a62d26e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x105147) (leaf 0x11f80e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x6604c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf63ea)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f636c5d89b)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x114621440)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e434859) (leaf 0x141852))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd4da2246)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x15629451883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf05d9256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12263d272)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11e80c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfbdf025c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb824c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f44087d)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11161b434)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x420740c815)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106e06262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a8a4)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb0d5a2b2)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x120810)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11519b) (leaf 0x150870))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1308b0)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3945a875)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11762726c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd8daa248)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d452825) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10ce12266)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10d1fb)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf45e1258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x125e44274)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba56d236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf5de4258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12581a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10d613424)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1be27c4d897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1025fd3f8)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c678c7)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x117e2844e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4f01e)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3545a895)) (leaf 0x1121ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1358ba)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xd259d338)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeddd4254)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb255d2b8)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11fe38270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021c434851) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbf57723a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12e82c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdd5b324a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x20238440861)) (.fork (leaf 0x1d22a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xce595242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152874))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1318b2)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11018f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe9dcc252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11be3026e)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf825e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15623445883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd65a5348)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10ae0e264)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16a25449815) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a844)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbd5732e4)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf7de825a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdc5b124a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1101a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0x121812)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe7dc838e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac6d8cb)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1378be)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61ec39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x101147) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5b036)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf625e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe24e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x17e2ec4f89b)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xd45a1246)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x14e29451883) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1a626c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121e3c272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc157b2f4)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x85)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdf5b736c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023e440879)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11161b268)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0xce19431823) (leaf 0x106605262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1a224447889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a824)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc758e3)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc8589310)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x640a813024043084)) (.fork (leaf 0x10f19b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19626c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x116e2626c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10c611266)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x10f195) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf3de0258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb8569236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125643484)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca38c52865)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12d8aa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe16c2784b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x10de14426)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1101e9)) (.fork (leaf 0xfa1d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872))) (.fork (.fork (leaf 0x10815f) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac668cb)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x118e2a26c)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc3d802fe)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5702e)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12f8ae)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12789e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c4f897)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x113e2026a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x123816)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13625449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeedd63aa)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1398c2)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc05792f0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfadee25c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdedb624c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xee1cc33863)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x110e1a268)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xf21dc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105e04262)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeadce252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac738e3)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x138840)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1005f925e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15623c45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13683c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124898)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19431845) (leaf 0x133836)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12c828)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x124e42274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea39462865)) (.fork (leaf 0x1021c43786d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11d80a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102a03) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdcdb224a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcd593242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e003fe)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1298a2)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11ae2e26e)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11f88e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6b056)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f725e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf24e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x114e2226a)) (leaf 0x3b83f0700dd1b43504e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd55a3246)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf0dda256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x122e3e272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 6 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61d439863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfbdf03de)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc4087f)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x111e1c268)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619431843) (leaf 0x107607262)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xecdd2254)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x120890)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x101dfc260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd95ab248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10ce12422)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf4de2258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb956b236)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44486)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116c22e85ea9ed702f405f8ec69ed31c5438c8ec49e2b3c5419089209ecf01f449588cd125d3d9649689211ebe0cb4761820d04ed3d8e7ad8f6185720ad47614f5f92420cb47aec06f01353d6e1268f189eb32484196807501353d5e15f82bd1d853d5614e82a31d8d3d4e6c28d949e1b3c345f84f519e1a2fba7a7cf0d17d93d367868bea9e973c345f44f079e0e2c0a7a4cf0716013d1e7838afe9e8b3c1c57e4f439e0e2bea775ceeb15e93d067758af29e7f3bac5784f3d9dd62bba79dceeb15d93bbe7778ad89e733bbc56b4f379dde2b5279aceef15a53cce7778ad09deb3bd453f4f319dea29f2797cef514f53cb677a8a789e033c045304efb9df62942795cefb149d3bf677e8a429de33bf45204eed94663bb47788a249e533bb45104f27923619aa792c91f0b0d3c8e48d84f89e43247c2674f1f9236130278ec91d04513c6e48c80ea9e2b13dc78a4f1986360c2a78bc52f11ee18ca78ac9210072026a789c5610ac624fa788cecd09e21c842764f0f816a248a786cbe51da22f9a785c5f30bea17dc2fc8ec90e1e1c4449f4f0982c2249a773c06f00d13ba63fa87f71d893bde47888609b7724b413b8dbb04fd3bce287892e9ddf2b347678ace9dd72ba45758ef981fe249a77fcb05160e04c44934f0795ee3b5c57c4f0595063c147818ef5156a3c1c5388a7f151e3c1455b8a95153d3c1e5538aa514ce258c5344f059e0a3c1c77a8a811e0629cc77f8a651df6295c77c8eeb1dde3bcc77b8ee91dce364c6c889e69dcf3b9c4fa4ee99dd2280a77bcef714193bce7798a1a9ddf3bbc5154eeb9dd628ea77ccef914913c1e5418a929e0b2a545514eed9dda283c7658a109ddb3bb45094ef594ea3b5453b4f039e023bfc5314f019e023c0c77a8ef11dda28d451b8a2f1446289450f8a131c8e2842781cefd14893c0677d8a529dff3bfc77e8ef9148d3bfe77d8a549dfb28f47698a3e9df7292c7668a4c9df33bac77a8a389dd73bbc7758a289ddf3bcc7778a189de73bdc7798a0a9def3bdc77c8d911b1e279277ccee713e53bde7748a009deb3bac7788a269dd73bbc7758a169ddf3bcc7778a089de73bcc77a8d8f1b1a278a77acee713e13bce77489fe9de33bac7768a149dd73bbc7758a069ddf3bbc7788d8d1b162782778cee713dd3bbe77489fc9ddb3bac5028eed1dde36246c389dc9ddf3b9c4f54eed9dd227e2775ceeb1dda362c6c489de9ddb3b9c4f64eeb93f63ba648e89f69dcf24644f44ee58012267c0054ee3801226740054ee18012266c0054edf801226640054edd8012264c0054edb801225ec0054ed9800a253c0034ed7800a25340034ed5800a252c0034ed3800a25240034ed18002251c0014ecf800225140014ecd8002250c0014ecb800225040014ec9923e246c49d4ec7923a246449c4ec59236247c49b4ec39232247449a4ec18016245c0044ebf9226002a75ec90f00153aee486800a9d73242c0054eb79212002a75ac90700153ace46e800a9d63236c0054eaf911a002a756c7d300153aae3e8800a9d531f3c0054ea78d22001a752c68f000d3a8e34680069d431a2c0034e9f8d12001a74ec687000d3a6e34280069d331a0c0034e978cae000a74ac65500053a4e32980029d23193c0054e8f8b32001a746c597000d3a2e2ca80069d13164c0034e878b22001a742c58f000d3a0e2b880029d0315bc0014e7f8ada000a73ec56b000539ee29180069cf314840034e778a3e001a73ac51d000d39ce28d80069ce314640034e6f8a2e001a736c515000d39ae28980069cd313ac0014e6789d2000a732c4e70005398e27180069cc313840034e5f89be001a72ec4dd000d396e26d80069cb313640034e5789ae001a72ac4d5000d394e25d80029ca312e40014e4f896e000a726c4b50005392e25980029c9312c40014e47895e000a722c007095a0012721c00709560012720c0070952001271fc007094e001271ec007094a001271dc0070946001271cc0030942000271bc003093e000271ac003093a0002719c00309360002718c00309320002717c003092e0002716c493001138ae23780089c5311b40044e2788d60022712c4690011388e23380089c43104c0044e1f8822002270ec40f0011386e1a980089c330d440044e17869e002270ac34d0011384e1a580089c2309040024e0f847e0012706c23d0009382e11d80049c1308e40024e07846e0012702c2350009380e11980049c0308c40024dff845e00126fec205000137ee10080089bf307fc0044df7822200126fac10f000937ce08680049be3042c0024def821200126f6c107000937ae08280049bd3040c0024de7820200126f2c0e10001378e06f80009bc303740004ddf81b600026eec0970009376e04a80049bb3024c0024dd7812200126eac08f0009374e04680049ba3022c0024dcf811200126e6c0870009372e04280049b93019c0004dc780ca00026e2c0630001370e03080009b8301740024dbf80b600126dec059000936ee02b80049b7301540024db780a600126dac051000936ce02780049b6301340024daf804a00026d6c023000136ae0028021000d36a6002801f000d369e002801d000d3696002801b000d368e0028019000d36860028017000d367e00080150005367600080130005366e000801100053666000800f0005365e000800d0005) (ReplayFast.packedGroup 6 0x3d8418f8310a1cf2f2c85d8bc8a1cb2e6c5ce8b8d171e2e044bc8b78a1c7316437e8c5aa1c3179449550df8136248286ec0fd0751436e496827f12a609ea86cc92b036242741d48dcf2091413682684cd1245435e3778f8b074e1a04497508d9f0a423476450d5890a074a869c169124d434645388a5127d433e2798921063e026a866c931115e08641c550cb861e261418450c98eda1da449f4f7f9efe24ca863c931042a0ec41c750c5862e0cd418950c3925614347cf50c18806046c1ec50bf9c9214d478f8539217b23fc26150bb83e207dc495864d124542e60ec81c8a16f07640e490b5831e063476150b386760cf449190b18a1a1532782c92d1cba398c35e4f318b3a167c7624ef59d9612f2777c92d0d3221d43634eeb925217744d785d89e0f15e42ea4eed9256160c2fa85e8a15b42b47768f071dd63ce45738eef1dea2a0c7988a8b152a2a7277aca951dea2a7c5598f0515953bb677f8b10a15b2c545914efd9dfe2c3a79ccf391dfa3bec55990ad1dea2a8277ecac91df62abc5528aa7158e2aec4b28ab89df742b454a8a9ca15f3cbc54350ad9e5e3cc45464f2f9e5e42b48578efb1dfa42ac77650afa142297a856d09514d942ae8558923145a133451750ab945a413451750a997ae3b6c5ec50a798263b6460a4f0198423c04610825118453c06496869d18453fb67f6892319920d046654fed99923fb466550a5a14a3c044988d2b10fa34a2852c92d124a34a41fb8d2a9e0334a481f8d2a9fb73f6c6aa90571aa53f6e7ed8930a14735d47718d769e0735f47728d7e9deb3cc45488ef5212a3c0c5384f319e62428c8508f00a147425453750a194b2296c03a8920a13f24bc6028681180d42760d6892aa13724c41aa8fa4a13303cc0b78168a12f249c0b9803b1f2542565338faf14d1424e6298c6518ce316462d8c4d131631126f4c92702c237a40b250919d923b54763508f926622ac2d5889ea11b1984363508b8f561ea449f5061a0c2224421f50898bee17d47c250878e0e24fa842c6e70de2132483e8ec90e0224fa841c4f109e62484225831f04220b6274ec6f10dd63a742648ec8a0fb1bfc83e508190d22724431507f8bb624a283ec7051d9141ee82c9072a0f31a6443a8866a0ef1bf449650759256248c281854f1cf217aa839c6ab0d620c2a838c9291d0e3a142eb506f9246153c2ad863aa0db248c7388e7b0a9d41ae832860b1f8541a62e98928a0cf24a431d85daa0cb18343088f84a0c70acc1568ec6a0c3113482b8930a0bf10ec499505d926623243f48896a0b71f843f18ec4a0b31a64190892ca0af22f44944df1925a09fc6dd893107260e2c7078df0a0ab3dac018809c9be337c476350538c72248449280350139414633f8764a09f1aa43578ec4a09b0124493504b871a41261d883b31d8d3ab67568e911d7a24fa823c3db07c224f2736c9230aa239b42a64df79bd637dc1d35045902624c2821cd0d106a343a820c453043a203c1c6503f87e621e4496503d81ce3ef281dc9310766039c1c7503992620ecc0738390a06f07cc81ac1171f2940ce1d5896b074940c605d8ec91db23daa817c2ef089e087416b502d925610cc21281ac9f671cdc7d9502b8ef21dd4764502992d2059a813c605127d40967e38896a0471d7c49750218fda1fac762501f96822d5a80ec7c10f35406e28185eaa03326842ab5017925e2324397867b202b1d944d3875ea02702e4491501186ae3faa807c76513521d8a806c9271f8a25ac7c9500b924607cc05d50099cd639cc2a950079a7a3b7c69f500592e607227e4c1ed1f91400e1ae843e9fc724bc33f88c91fc540060fc80ba9fff02ec4914ffd9246258405a4ef3861a26341844faf9f5e3bcc4914ffb98ee32127fcccd51dba335a7f7cd5f1fdd3fde49181f301693f9e7f3892c9feb263c21e4ff38bde24aa7f8c35d086d3f567ea8d689fdf3f546b34fed8f9624ba7f5c44b087d3fa649581911fd224a27f2c21d1fc93fa62fa85ee9fcf1b6436986c09fcb19a44984fd99fb224b27f1cfc70eb53f8616e897f05bd3eee73b8fba9fbf219c4ed88649fbb34341da8d0e9fb7354c2298d549fb31b3c36b86c09faf24b435f89c50d793f566b18ee11ac93f4e3988ee89fa317142e18ec49f8f1cc47e34fcf91d224527e6c5c10b7e3b127d6cef9034a3eb27e5ce691d893f260c281c69f8f1cbc7624fc582d6249a7e1c6f70df224fa7d5cfab12593f0673d8ec89f5b3eb44954fbf917e231c49f4fbd871e25fc1c84fbb9d3e3b227dcc92f0ec627443ae4fb781fa10040b64fb58dd227143734fb38e6a3b127d8c69910c93ebe03f892b0a2224ba7d6c5bd1f3d3eae34a865b0d7d3ea612382431d853e9e7648f850ce21bba7d2c93107160e4c6f883b11d8d3e8e49380fd08023c227b9c2531ee53e863ad8e9b0ec13e7e49588cd0bc93e7607e83a09f3724cc2da8f99915a22627cbc92f0cf61d6a7cac1d112ee072a7c7cf8f0ca13e4e0b289269f233b94475888b118a24527c7c60b1f1b18247c24f8b8dd6270c3774f89915a22bc16c4f878fe21fcc7624f858df61bd47644f838d62221c3734f8186ce3dfe22d84349efb117c46b892a9eeb1dac7ba4f7b8f461e7449f4f7986420c2c7bbc2c105863b0a7bac76f1d913dce1258ec29ee301c42ea4f6f9256116c03e81ac9edb)) (q (ReplayFast.packedGroup 6 0x103407650a388ca08b2852c48f05e9425624780d8a3f747ec5559095214a2b027a1d1fb1e86428c5565007a00e3f6a8fad00723e947c68f891f4a44f342c68d52259a12346a911cd0b1a3148866848d18a43f33ac67e521d99d633ea90dccb91de1486664c8caaa42f325c6555215993232a2909cc971951484663b8c86a41f3154634520d98ae31a2905cc5518d5482662b8c6aa40f3cd46204f0d97663c32902cbb51e19480e5c58b9ea4032e245cf51ff97162e828fecb5f16e53bf677e8b4e9e5f3bf45a650ad969a42b459b51fba3f63cbc54451fb950a2a6a7a9cd6d1ea53ce66b58f529e6f35b46b84f419ad635c28fcd1f916693d268fc8b329dfb47e48568b389e8b3d1458e51f9a3f23bf47a48f411e6e3ce457251f99e8a2c828fbcf45163d3d4e6b78f529fab35847ea4fdb9aa23f6a8facd4f1fb543f66a690fca3e7352c87e50079a4e401a8f8cd25200d42ae69190aa9fdb34848554f299a3e3ca2778ccc71de13cae6628f2a9ff3330c7fc8fed199d3fe67fc8cdaa3df311c8f6cf0118653cd66018f349e7b300479e4f3f97fe3cfa84fcbfd1e7d429e5fc8f469e033d2c78090a717ee427c60450a7a14e305a780cf0118493c365e38f0c9ea32f147a84f4f97863d3a873cbc11e9d42a65de8f4c9e9747ac7a590a91776439c5e650a9a1522f6a8f5cba523d32e448f3cb7b23cb2d948f1cb5523c32cfc799cb291e773bfc58b4f43957e425277fd0a51dfe3d0c79d8adf157a3cca77fceff1611429655490a3950a2a5a796ca1f1e593c0e50e8f2c9ea73d4c78190a31af53c0e7818d829ea73d4c85290a31af142967818d80a00f401c69d90a51a61401e8038d44a15742ac69c90a51a5d42ae8038d429e533ca469b90a51a593ca68038d409de33bc47f68cd29de33fe466f4f2b9e563fb46684f2b9ff23372850d0a11fda3332850cff919b13cd679a90a1213e3042850d0a7183d3cd67808c2c9e7b3cf479a909f181d3cd68538c1c9e7b3c046154f3f9e7e3cf484f8c0c9e7b429c60d4f3f9e0230a27a3cf471e7e427c6054f3fa14e30627a3cf01184d3c367868f4721ce2f527a3d0a917c53d467a88f4721ce2f4a7a3d0a917c13d3e7a78f4721ce2f427a3d0a917bd3d367a68f4721ce2f3a7a3d0a917b93d167a28f471e6e2b8c79f4f459dfe2c3284ad0951e8a3cf479a8ae0a12b3bfc5854f2d9e5a42548508f2b1de23ca485551df8afa24a28eecefb1241421e3e3892ea0fb17cc2fb85f90bea42143398ec909921bac83e9086a3b724b44908035013a026c13a895d20c540c628689231f5e14148184f8f9db618d47c751d99d9e04ac07b80e2a3af3b4435386790cb147564558931115e08641c951d39d9e0d6c07280e2a1070b0484151d19d9a01f403450cd91564332801c9330896400a8e7c18103de122409a81d2a07b24c41d9903ca39b1ee43e383109f9f3b3c09480f901c53b967728fcea397232446688cf1f3a24aa7f4c1851fd13e067c08932a3930fe476f83b7054e1052788c5310b623c428e3c9231b7a36cc05d51c5839225c40e651c3925217744d185daa3833b5c1d980f302de039c08951bf926610fc4bb84389ffb3ff48095009a012248a7d0cfa1125d3ef67de8930a37b10f449951bb886a24ca8dcc43f126546de2f6892aa36b17a449551b38bb224a28d8c5d7125146be2ee8928a35b17ac49551ab8bce24aa8d4cedb0ca1469e7688658a34b3b7c44751a3902a24c28d0cee111bd467e76c86929dc73b8c248519d813e24828cdced50a4946663b1892ea32f1d7449751958eca24ba7c8c7bf1f213c9677c8f24a3273ebc48e8080a3233b44103518f9da6139276ecedd0fa94636363892ca3171b144965189871624c28c3cecf01c5461676b859aa3073b340345181813224828bfc0a3124145f604d8920a2f702744905179814224828bbc277125945d67658026a2e7059c493517184ea24b28b7c393126145b61c48930a2d70e3c4985169871a24c28b3c3911261459676b8112a2c73b7c20a516182c6249a8afc151124945760a58924a2b73b4c02f5159828e24928abc14d124945560a78924a2a73b3c2b95151835e24aa8a7cedb040545360d8892aa29709fc496514984fa24b28a3c2791259451640b8930a28720644985141903624c289fc6bf125944f67718910a2771b0c49651398ec224ba89bc75b125d44d644d8932a267227c49951319dca2452897c897126544b62ea8928a25720444985129914224ca893c89d1265449644c8932a24702cc4915121886e24ca88fc5531245447676684eca237153449151198aaa248a88bc54f124544562a88922a2273b9424a50af876e0eec49e4efb806e249279bcf371df62b0c5628abb15722a5449080c5154a2aac54c8a83215d3bee77d8a9515322a0c857511183de074a887cc9b20563272886c1491249442e12b825d1d85442649380f102de3f12883c3611d853ede6e08db51f6d441605b8922a2072484061809ca20336fc76350ff90d2271c43050aba15628c27edcfdb1ab143f67ed8d569df73bec55850a1a142297284ad09514d543ee49484f521ed43e6360892ca1ef24a42fb85d8a1eb31641528c5aa1e72e342fd8b8ea1e324a449585f50bba3a142f650ef99361dc464e50ed8f7a248a875c6c5124a00dc4904e07925a09dc7038278a1d3) (ReplayFast.packedGroup 6 0x45c7ca81f5257e0c7c97c818512560c7c496927f217e45f48ce913b1b5e385c84490b5127a3fcc6fe83fb20e14be697c831f0bc24bdc8d88eeb227615e475e8eab0f5e1ec49188f24a5f33fcc2fb90891d9244ec76c86711df646648be8ea700e644ac93491df22bd41c677c83a0a5ef045c0ec8efb217e42a48d88e1723be24f40ba915e9c8324c443a8e411dae3fa497b8ef91d1241c433492911cca49fc16f905b22fa46747098ddb1d9636dc49e8ec7216a0fec11083a0a5bb24c449781851256143449682d50cce4bdc7ba92dd23321d14338919d1d92157c2fb919aa5ef24c47f4857b25ed42fe7328efb217d4bde744912aa5eb22048d252f383ea24f2977c31f25d94b9e12d825521694bb6187898706154bc69788927238a076449252f1a5e224bc499818512564b4c49392ed0a1a248c9738924a5db421c493893325da4b9c49252e5a1f226f489d4e7b89e24472976c9230992446a978d2d3063e0c2c978892f1266061449592ed0a1a248c49392e712494bb6499818f031a49740c2892b25da421c18f892d125e4b1446a88d720c240444988875124e39ec76b8fe90af617d4744907120fe44ac93f874503be19a48ce917d05be36bc6db8ddb216a3b1c6fe92e49cf7249c8438e7b25ce249273dc92d126221d449789231cf6446c7c28ec9099619c4331919922763a9c77d929120b644749778924a5e3249c8e281d912494b967089032a5c319c4331912b1d4e4662977c1d9219d4bb6843831f125e24cc9769087125e24cc0c6818f030a497449592ef126606144959087063e24bc46a88d7135246e4830901108921114498892725c20cfc19b92e525be17d42bd907f03be40dc49252e1925a24cc0c2892b125e235c808893110ea41844d4911b223e39ec96f8ed70bea3fa42bd8e8920e241fc895927f03be199c334917d249e467416f8efb1b6e3f649708ec6a5df4b142868923124e4b9c49252eda37644847be9057250a24c497492eb25be15ec96c8f7f12554b6628685f5124641fc8d881df24fe4b640e652eb8a0a116c49552e9925e24cc8dd8f7d1efe4b127e0c92f1246143489c8fa11f82447a973c1d9206d4b1649592c525c717dc8d652e5925624bc2fb8ff31df24b9493f8e7723321a041d083fb25c54b9687b81df206e2492971c93d0182075c8ce52e185d6466273dc9232236132c88f892f201239ec960919920b61b7c43552df925a3e1476486631ddd4b7649686671eea423496dc4f50e8d4b66054919ca5af0eb41fd83a8a5ab17dc28291aca5a70c7c18752d1897e3bd2967c8771e254b367478e89236d4b2e49688752593199c963d13f1cbe463295ec92f1256143495e52c592563e848d685f51d914b0e1ef90c0a583142488e52bd925624bc89c92bd23594afe0eb81e71f294af62fa8f74a57744b473a907ea5134a2449552b9833a067c78452b7910221bc43552b5925a0f8c01a9176a567062c0c4925ca56315ec421912aa55f160c8db52ad911244c2955c18524c94aa644092a790e221aa952c921005e03448bd4eb19d6224fa951c92522ba259c8af52a1924a381c934915ca4af3e143009256a53f0354069893ca53b0484761529b86b60d6476152998ff20dcc499529781f2461a94ad14712fa4522949cec91f0a19cc3785291926245048a186630af63b22750d1431d424112947c57b23613c8e93f8f22a51b1f6c3ee8ec4a51719748d3508da11a24b2944c5030bee4a1e7f989b123594a1682b844b224d4a0e41888331d914a061b6835506ce24c44559124a4fb107c93e527f80ea2482814c92720523e4a93ed0572249441e1af9106a4f701cc7f05279841a464293bc029023245d2808d011126549d60c581891d8549ce496802d24cd49c61089190a4df03dc8c3526d86e20dbc761526ba2b225bc886526982de05cc7635267925a08641f89176a4cb07b40ec811703a5415e82b84531261498e492803302e6455a930c93311521f7c892525f8a4e447292ec25f04c23b0a92dc7e50fce3b1292cc5ab1251495e7e185fd1f0949563f292538cee469a928c32f0f4e24b2854c92122fe257c8bd4f4fa3d648045cc923f1e1a2eac7a790a7240e2e148548c3b2482483c5cd8f3f18c6490c7fd8baf18e631fc7a88f3d187a31446328c751902485464a921b194a487465a92211e5647c46748fd519ee3cdc6828f531a2a3fbc7f691f2a49f2484065924d80e64672925ccf11a0142866728cc12141492664f8caea48f31ec648524598f63232921cc5d18e1490661a8c489e7f30d462750a9a1523cfa853d0a9214d48fe5c98ba6a47b2e4c5d651e3a3c22df28f5cb6716f93d2e5b38b829e673ccc5ab4eff9dfe2cc27a3cb1916613d3677f8b2aa3db2c6459551ef9e0247bc62f4f019e0247b46254f019e023d347a38f4b17f53c067808c369e9b47a47a691eb177d47a68f391e91751479e8f291e7172947968f091e516fd47868f091e316d1478679991e116b13cce79d8f3316853cee77f8f3b16593b9e7668d9d1eae3b9a77fcf431dfe2c6a82acda51b4641544904fa99b32365c76580431f52009a91dd087068548e6766806f030601a2848c2b30e061c2415690909f5b3ebc85d8faca46f1f3429e523591b21632919c903108d48c6481858aa45f240c269522d91fe19b2915c8ff0c7948a60fe80829fb7))) (q (q (ReplayFast.packedGroup 6 0xcdc494892f260a248c46688ab0bea4bec49891b71df24b5c98792fb125e077c0ee81d721e224f403a83af1fc20e941779306a61f07cc98181caa61b24a449788cd258a22ac97e85050a1a24c44438fa7124641340f98409206203cc1d983a8a61724ac4b9930303960764492506d875e41b2738d1951ce244da984c1dd03ae24f2983c68123294c16466850d21863a1c8d65303822e2492980d12713b644d297fc92725a64af44978185125623344949087258a1434491903712494bf6495892f258a14148564e418be6390297dc92b0bea4aba755c92d0cce3bba75bc4f11d893a467488eb7127d3af603a917ca46b076449252f995762ae406580d11d8d3d3e8a98ec49ccb3a3483f5067a0ce248a96ed05b20f141be1fd893ca0cf07cc8914e418bf224fa970cc93194948de0359182a457329465a52bda57a249c8e281d912493f5e5f9821b17e93afe0f992ef825e071a95ec9331d6a4af418f92eca57b3acc49392bd12660614977892f1d7e24cc0c2892b1186234c4d48fd7206e249275fcebf206e2492918c04524ed4ba672e8e55222d3ad6190830b049e092485a4eb3a10e4b4a75fc92d0df624ac4978923099214343759139235a3afc7598fd7925a1bec49184c9222e1bac7eb85610ac6220475a893ea57b4af418f92eca57b4af4190830f0616421c127824925d2249a95ed2bd124d3aee7ba9138a57b4af48e281d912494af649392bd210e4b4a95ec925125e24b495e8933030a24ac49490371246143496288d7202224c485f887523721114224906103b20c7c18592d31d7624b495e8933030a24ac4978929206e248c28692c511aa235c808893110ea46e4222844920c2234c0ec81171f2a07d495f831f25a64bbc75b88fb120223f44829231245648dc9708931030a24ac49485f50af639048338e91223d4b8697085790b923c947f952e1925e248c286892925c23b242fb906f2362132c80484ef0a693aee75d92dd0af239942658ec51e9e24c44978185125640dc491850d125224b42fb85cd1d924b7c88e866325f13d3e8d984ef219e3b247c28efb1f753996491850d1f4e39b473290f6a15b3e147648ead8ce21bc2975c31f06153eee331913aa5bb4aec9708ec8a57b249418f8933030a24ac494892f03b240dc49192bd11ae46e4830892d089624c443a844b12464b744944ebb830a24ac49485f51fd23a1483f52efa5de0c8418589271266093c12490b5238a076449252efa5de24a2974c933216a24bc49492e91f5e3b9c76181291d754bbe9778927238a07644924fd999ee4bde6828d149d773f240e3892b25e307cc2868922a5df4bbc4978933030a24ac2868923124e40dc49252ef9266063c0c692ef25e224bc6568c6f1d7624cc0c292ef25ee4bb41998319064a4b9c184833b06723f6297bc933125e4bdc3e28fbb12454bde499892f25ee44e43b692ea9d774b4c18f908706164bb492e89271d7640dc4924ebb925a1bec593892721c634746228c79126606144958ed31c7a248c26486eb0dde3e2c88b888111121a0472e85630aca15842048ebb1a66445c7308b3d1cba3cb449185610aca158c67f8aa51266061449590f316ee3b4c617892d1a9233845d188d711861d3c6ad906120220e848198fd7127e32744988ced01e63ab443b913b0cd22fcc85681d9124942b65dc8b6116a642b48fe8ab9152a32f4541924f233a3b1c03a83bf225a343c8ef8b1515b63d3a75dd0e1235a3be42fc83a71fae24fc75688771d7644ec492892703b2045c927919d209201d4498912d0af2201491a50718cfe221c37852d985d63b1a6d7cd33081234d27f3d1f11fda3f548f98f411fde3ce27a7cf451e923cec7998b2f16922d1c5ae8b5b16de2dac5c08f4e9fb3421c495892f259624c44928fd9227244dc8d687690eda17cc493892b1fb2438477c892d1266045c96192bf1fce36bc412882722624b644354daf844e101c22a8dae9fcf24cc08b92bf12563f648708ef91cee46e42218fe7127a209c1fe817522e644c40258fd6a5b321c443b893e9b5f0e9c836c3ad12793f6649988d511ae46e42218fe7124d39de72d8e63222d3f9e2038117257e24f40ba83ad07d240cc14191629faf24b449191171cba43e443892ce9f772494493903783b240da975d2ad25d54bde49981851256230c46992eb925a1bec493892503b240dc49184c9222e1bac72e85630ac2220449f908b10ee43e2977d2f1125a24bc49992ef25a60c7c84392eb124e2494499831f0616061449592d3210e4bc4496892f03b2045c81b92bf1f2a248c0fa850d258a235446b91b920c240442228449126221d496e8e41125a06340c7925d126221d40c2892b125e421c0ec90371246143496288d5022e3e540fa92bf25ee4be43318ec90bee3fcc7dd91b10af2201491a52f7925a21d449789230a1a421c96f85f725ee3f5c87c8fe71ce639dc88b8fd923313f9e8d8880510d63f9c366906d23314bae8dd912125d23df482b92851cce4bac4988f7f125614346d7857b25b136be7d3904d1c9a14d429d922f1e414b8649892e1125d42fe33b865d0fc2469a93fc5f71d9139967328ec51c9a3e9c7399116a46b218c7928e510b4248d42d14fbb924639947dd8e732332445c36f84cb20b621aa97cc92d126221d40c2892b125e421c0ec90371246143496288d711aa) (ReplayFast.packedGroup 6 0x23d49ca4f43a3f63d0c9ba8aa4a3cf3d8497550a1924e03cc0b791729e8b3b5c7645333843624b26d7cfe5273a469a7f3cfe71b5e4cca7f3c9311b5e341c91390431fcd4c1e9838b27124e249458a93191e8a2cbc5a253119b5e4c4290dcdaf1fcd4bfe97f921aa72f4e5c97f90a09e5336bc7944ff9a5fe3fe28fbd30723ed429e7eb90a6a13f3f5c84f4f03a60e3c0c8f38bac9e7b3f5c79e52079fae481a7a4d3071e914f569838f449dff3c0c9838efea3f34c1c8fc4f01a60e3f5c7818f00a3c74c1c78191e2a3cb4c1c78191e4a3df3c0c9838fd723de31c27a6cf03260e3d328f4d3071e0647a2799d3071e063cca79dd3071e063cea7a1d3071e063d0a8fdd3071e0647ea8f0d3071e0647845c151fd9e5e47f28f8cdaf23e1401e6d79006a3eb36bc8fa50ab9b5e42aa7f6cdaf1fd9487e9cb921ea43b4e5c90e4f2ba5fe3caa778d2ff19763bc29e9d39719cd4f469cb8ce89b7344346dc9154a79f04a40968ec2a79b03f48a653cba1ca2d845b553c990de21cc49f53c78c26183c76453c587ae34729e1c9290b4a17dc77553c1924a0764092910ca2f345e44a8919ca77f100407c8f08a77b3824763509198b2424462d53bb8492093c76153b9926616f4466912ea76f0c7c7f053b589123d6a9d9c1ed039d410e68a8d17208633fc68153b19a1a4e0468753af9e064c1c5938f32a75b0a7c150893ca7571ee43cd53a9924e07b407e90d2a74f16ac2d9892b030e07b40e850f5a1ea31346178c38a74b36bc6839331244e47d47f693a39faa47cc7f79394a74346ac4da90e0a73f3cc4430539d8d2a1a6c7624efd8b5a24a29c9c69910cd4e6e43a886a9e5f4c1c797939b164a4e649c98efca7373d2477e5399a6322c4a9cbcce12532338a983cadb260e2b6c56e80e912494c1e49891df15b936be6d789269e073c0c4904fd79fae4c1c49652ffa5fe24829cacd731ea54e4e7a291f8a72314a4283911ca71f07cc989538d9b9a372c8ce536b825a24940ec936b26254e2e0919368a71304941ff83d8a70f24840ec802922f94e161ff83a0a707048c9ae538190862104764537f88121004432537d925224ac2fb90f71cd646b29bdc329066224f29bcc8cb0fd2228a958d2b112614dde204840110d54dd655d80c515714dce49484ef21ed4dc618f8314a6df248c9b6c5290a5a3b129b5c92526ba00a40ab92a2a5ab4b54495536980864d729b3c8f10fbe228a9b2c8cd11ae46e274ccea31d3246529b1c2cf059646729b0c2cd05aa46729afc9330e524d5a9aec02922e9398672c8e61222d39267248e4722354d6e88f8e5722354d66498892d1d924a443318ea523194d5e49988cd26014b8e495850325c54d5620083d8a51f24a42fa928ea6a724a42fa857b20fd4d4643e903f12614d3e49380fd0dde1bc482684091e114d361089348a69744b474591b2a69308948c85347805a45d29a2ce1105e23b1a9a1c55d0ab624fa9a0c1d9024a072a99fc4c9124e07cc4914fbb925a3e147dd8ec8a67b24ac46592faa677116c220533980fa48e291bc079246d4bbe0f692ee9cdf39bc73c91169dcb231c7725337925e233499ac50d226d4cce68392271fce4cc67ee8d14a65f093c12492fc9ce739cc7359116a65b340c688532b967605f459e5329971a180c5c75327964e47b2992c15925454c8e2288ee2a03724ac7c29089203547ee54a91faa57b4af40ec8924a57b4af48e28926a64322ac4944f2d80e649a2781cf031df63cb298fcf8525c94c764928117262d4c6e68688431a1d36de8ce8db722f94c6659d817716794c5e4928ec724d200bc9515015a02a24ba986c46308b64c02818c3a513020ea2984cb6316d538a601492a29bc72e343038b8ea19b46b474390e09dcb222477252c58812249a95ed2bd063e4bb2985c25b04aa3b0a95ec92f257a4c2c1908eb5061e0c2c127824912524bf449592c5119a3b4c98088ad20ae22ac498821905b237140398ec31bbe41248b452c59252421c190892f1256233498092c5115a415c455850d1262248c10c833f066e433416c82e107ce0fb46e28ec31bbe378c8b48e29261224f2985d30b12e6249c9898924a6174c2c49352fd8302060c7615309a61207a40e550cda19a22b482b8ddf05b23ace6e28ec2a6071bac4e086eca6174c2c98192bd125e24b498586fb084e3acc97e8887081240c4491903712494c0e49492bd125e24ac4669301125a229c45292d3210e4c0c4408889261a07cc9898924a62b1324375531383b2045c0e5530d924613242868f13222d4c0e37d86eb2606132449181f30396076449250318992430c3778ef90d020e8297ec92d0df61bac2648923206e2492985c927261625cc98181cb03b22492985d2bd2616109c496892f1256233498092fd081240c495e892f261a045c4925031a06224a2988ccff1fba48846828d151fcd4c1e5f98fe517e940c6497892b119a22b482b88ab12624b4c18f9087258a14142868ec91f4e248c338904d03e64654818902b1bd20b741708129025a3714878c2111d854c3e82483a6a5fb24bc981930d125224bc49588cd25f94c364959305124607cc0e581d912494bfe65e8333197d4bf697e908725a54c2e969930b25fe25cc98181cb03b2249297fd2bd125a4bfc49788cd2602421c18f930d115a24a2986d30d210e24bc9828923067e)) (q (ReplayFast.packedGroup 6 0x540e2988f30a6f316ac9bc5501880e3e72a7fc933297e44baa7ed057089644caa7dc3f7124953e649381ed025e3e8a79ac9330fbe23c479a54f792562304a7ac5f9236953ce5dc9333176d47e68fc8b27165d53c649488ab22593d3e92d8f4ea9df1204a76c2b725d553ae2af85651d9153a682b841b226550b677c942ca9cf14349ad4e039bfe380c16f4e099c22382c16f541f8f424944a0f8e0905b13d764908f5d1d85539611091909f3b116c7ce5369824e4da2a71c921065a00d486f51439262468c4df9142a9c3249c08d8f08a9bf149c2958ec4a9bb05d40b8893ca9b71f7c7e888a2a9b324bc89b89cd232d535e3ca944906155356244812f03a536ee496831b043236eaa69cd1519263414652948d285d534658a8f47124a2d145a39319164a47b2a67c1d9200b40140e554cd864624b2a5ec24529794d2e9a58ec8a99742ec0f691aca99324bc3978f96a98f52fc7ad54c59942328c8778c8b2489530e340892ea98319fc49754bf8e6624baa5ec31b062552ee68890aa9e6b1c7c4548f34a3ff22c48d05203a40647fc5c68b8f170a2de44bc8b76a97324c44559044a96f1e8438f879aa96b1ad44314f35926644944dd9128a43f149c2958ee8a13f2a9454191faa7a3398c72d91189de33bc49e8521d9de24872873d0e7213d3d267a48b48a3f347e45a553d1a7a2487a7ebd3d119f13fe67fc8c9f19653cf679e8fd71e6a310aa59cf3d187d4f4e79e8c3c9ff33fe49e94f2b996e3caaa58c92f11ae118c4955333924a0794490536fa84a072c0f9936e9b5f38e43fa904f1b5e4ccc8d354af83b224929f1c71309e24f8a9a6c255056a4d328d7d1af125151f638b947ca82f415ca0b5433a0ae50ca9f0c45b27c14efe09593bea60b4c144954eb592ee3ad285fc6a1217d52b61f88924a557121495552558e5e4952a55c5b109e2497a7f5c7e912661f5c3f78feb126152a622d90dca1d743ac4964ee79b2e3b9aa47c257291d4d76020935ca86f0dbca1b54a78e564f8a7a2c70320c61c247a253fd8e6a4ff294bc36b252d52962d484ef09fe4472772c7c31dc94b96972892c9c1f380470783a2a94716c427e84ef24bd4a5694a892c9e4f3f947934f47a3ee3d1a7cad0bb0c8a3e52926d24d12414c069808932a20b248c03d9104a8eb16a4a3a53a1a74224aaa50c6b50d663b12a4fc8c92251527684387b9061d526ea44892aa933063ca448928a92f22b48935495919a449aa49c5b32249403e807892ea923199c496548f86d24d22a46ccb51e553e6e49987f71f35522e0229174a91324cc38b88ad0b564d5aa40c7172901521e2bc9152a90b4c0449954839d964bf2a40cee928f946be2ba85f5235d51fe0c2933aa8fb22b4a3dc5ab283151e61b183651d8541a64949069225951de46b88cd237e0d5c499547589e250e2a39c33b0629404e491910512ae404a97fd2ff243951c66188c38a6bb04649ae545d99da31fc64a8ca5196a5172a37c923220a25647ff546d994251ae9e98cb11ff1517679593d119ee4e549e98ff928ba32c2a34c83d1a1d519e59d817f16793fde49180471fed51963228632a8c716ec2dc8ec4a8c3326c1788c9ca08736a46d392f912414e564988ced19e6341c91391f11faa4e547f791f320863fb2a2fc8b5227948ae649922b1e5551766508c89191d516e871892ca72f31644c58c5aa49349249cb54598e5a24baa16c927025e50b2a2bc5330a624082756c7b91d5951562ce87ed10c1514e34c935110d5514633f8f82a89f24948af895522a951361d980f52061512e08f81231d8545e68bc8920a0d326d4834544984a21a744965447a0da032406790489c1b3834763544592562ddc8798b81172d3d0e4908a951e853f667f693d11fb1510e68a8feca133426449354419dd21acc8d3543f874238141d4543d92564d6c8668fc0a8771c9c3958ec4a8731cac285911ca86f0af41068243269142be06080c3215e3daa872cb9d21ca2ddc5c04de3a2ea3b0a994d3291bc63b229e3cb8d278e2e3aa1ac92503b245729facf8727e93f2e7e58924a86722b4a0b5431994a345465a8d051e5650be9e88cf6a85b100c784542b8c6e21ec89e542988020e82a13c4010751509629985311d89508e10b9320a8433ebc89b529782564a5aa0fd2510f420b728efc93123be44aaa0ec7b9226d506e2de9419919a228a7f2c21b1fca24b2990c2e112be0b6aa0bd41704324c844985417865a0b82a0ac64521c1504e01e8ffca82301d4490540f924a0f8ca02540da7023b4c763540b8b6622b445154098b7a232c45154078b6624a2a02c0352219500e33d91a6a80322ac45153fd8fca4ff29fdc67b27f54ffe493917312ae434a95ac92d065a4ad29fec69f25154fee33e83a0a0a31ee482853f983f23c229fbc7d927eb232445153ed8fb24fb29f9c0e707660e529f8c20d1d854fbe7878dcd22453f2e07491df12613a567298e951f954fb64648fc711454fae6228c6118c6438c6189240a7d3116c2319132a7cf0c7c15d92eca7cb46349638ea31d914f8e29492c0a7c324cc231892f0e52449a77ecefd030e24aa9efc8cb225d374e8be8dd322f54d062449340a7bb22ac7c4821912614f6e8868def22b944564919115134a44629ecc0c1018624f27f8c93308963fc29ebccff244247c47ea93111a0a34547f691f31fde) (ReplayFast.packedGroup 6 0x24b401a95e89b833704706563b968a5722b1cc86513a62182b1bc4f1272158d663095ccac6700d4a1a5631a8924d44af4562fa3da407ab16cefb006a44fa9c8c5a9272158ae43389b310d558a643a87d7229226cc43356138d32584ab0ad6151a1d589e90c9617994a4bfca469616ac4348846499620a2cb38ac8b25625a03e2db27f7d01f23d543f687e8feeac4747ac91f5621a862486ab0cd42f1a925862b0fcd0318fa33cc647946cac3b22a4451561b975653cab0ccd051a2a429e7f693a2aa1324cca848f98a297452c49651498fae4e6a8a5d14b12aa45228f4d1e9214d585e910942f25ef4bdc90d561587860f1476356138fae584c44389b32735584e4439078ac2341e4498560f9eea42b47648f85138219848cf55a99a1a56a4687560d8802249a756c7031d59582e47c852f0f8257eab04c1e122b9581e2c29486ac0b537c762960389963bd2b00c635236557ce33388752be557fe2ba85812a9941ae0c49586a0cb4194835522fa45e1312afecddf23114de645693789f5300ac7d455fb8f421a8c3cd55f9917222cc49f55f79d8a52ae28494aaabeb1fa447988c9281557ce2bd881cabe34904ac755ef8cb6500aaf6ce551d9157ae2d385a91d8957a6496832122ed524e49988ad2925579e82795beaab724cc15b955aab172e34ac58b8eabcb248c3e2850d223d56b68b7916b20ae56b2af1d21325fd57862d589289e0f22ec7835253a09e494aa31c5b90b76413ca31905b2bbd494e32f87e124a5577e32f9252abbb42ac9d155db90ea1a6443651318f9244c2aecc7bd0f3552162d588cb2909570eae18ec8abaf1bb44d086f0aa27544c49755d58e063b22ae9c1d503ce072aa89c67f2a255746499844308aa46e2ae7c5f70bea39043808ec8aa2724bc3e2850d11aa53628f9d1f31fdd4c46221844712793f9e82b88bb23115646ac88fd71fce4c44a89545dab2251729cad59127294f5eac893d6a75f56447f353a5ab224e92ac2d58515064eba921d5912621486eac8921aab1f563c9214f03950656147815211ab1e48427fdd58f1ff53bfe5418efea3c72a0cac291e2a3cb2a0cac291e49e9b2a0c7a651e9950656148f44f33950656147994f3b95063cea8fdca8323f5407eac2901ea3c3561454191e0a3fb56148fe4f2fab0a3cbc5af8b749fab56447ea4fefab223fbaae6d58f18e5572eac28b5cab9356145ad55c7ab1e31d2ae2cf3110d9570e339929313421bb280cd019223d57063e284c9215956fe3e295bd89961b9aaddc44b056e3e32adcd04d26053e368b78397237141ae8358f8d1f8556de49991b912ea4482adac33b061156ce0169176a4ff17d493f55b181ca461aad7c02d2a5d56b67e5912ca3df3ddc8904f01ab0a563c5418f012486564c8f753a3ab2247d49d155aba5fa4992ad4d51b1daa4e028efcfcb2346274c8ef540590ea24b49a8940512494986499871f24c1569e2bc94b8ab4b56145418f4d203e4e6479955a3a3d648f691e94f2ab43249401a9598ab3f24cc4559492ab3b4134784559b930645c2accc92501ca0fc48864dbd90ea1f7c4314db19b6236f4806559787060e1416c5595925a0fc48b85593a72e3112ac8cd5b29623572ac7cc6d057631ba872cb8721c9563649988f30fd244ca732ce8f1cc9562e2fd81b512553c164968f051cc6271c8c55589823a249aac3c0e524dd56165a88efd16a54f2e4958b79170a4f2aac1c93308960adc890558186420c2aabfcdbd1d8d55f6190956aaab33294aac557ba85e3412abcc6a70d5a3b1294ec127253948fe91f90a6aaef24c410c844b22dd55d65c681b3171d4e9e08b81d9274d55ce4908073065a45e2ab8c31113120c3aab7c48925dd55b619d830caad70cec18855699506248c55393751e75559e24292eaaacb24bc81189cf232d558e762943b234d55868279302aabf52fc394831b06213d0e5418f42aa2b2db45c09514aabb4f4c628555b88960d747f8897523715566a468fd8aaaf0c7c18755558d421a9476255538b5e16c476255518a1a1d9aaa7c8691396219a7e7d26d1f9d55362ce9152aa9704ac0998f76aa930cd418c830caa8f3bec01a918aaa8b24c476382171f49550e49080bf2a5155067e59068aa7f31648318c5aaa7b53cc5cb8baaaa7731647a28c5a9be737cc763534b8d722484492892d065a00d410c93db23b544a6894912ea1ef43dc9a554fb81ca46226ebc2d91bae0b82873c0fb23a553cea7990e6a14f53cc8534f51a9e63d42902d4f324093c36a798f0c9e0353cc78051efa9e647ba894c9b7225154e64988ec301ca54e29a8d35129f624b2a9cc931253641247de5537a82244742db8928aa6b1fa4443886aaa671a6449682b7063641caa98c1ed038d54be02091749e5b0b8416e82131e5954b6222844929b954ae2248ee2aa53248401790a8aa4f450c7508e8f1d9150663949418aa4b161477c9429124d44d649988ad0e2e44d27ccc9330e3e3e62a91c923008e419aa90c93311ee1ca4897551f8fc6521a984cb9b21ca43cc984551d9da64122a8dc3bf07823b1aa8cc92f0ce21dac807551798b21c2462d551597322d848f5551399da33caa06c3c1281954461f29351125950361df940ca13f427c8f6550fa1923b72a86c8f72811542e07e9428a8df01eca3755098b6a16dc7625507a6ce24c2a82c58522a5)))) (q (q (q (ReplayFast.packedGroup 6 0x2484b7e90ef1a3a2c549ea91f91e5e2e8c0ec96f92172533c0e58efd031e06344958b7712522d8485d8b2721e62dbc5979201170a2e6cb20920528c6101c4935463988a438c34c90bf241e59149cd87df0fc63524a3193bb185e4f4c6288c652b8e249c98c938f2c762a945b591fb288a58bcb0d91eb187248fc84592412db6563c90a8c7f192a3294b798cad257a52347bb8ef100524c94a2e5463a58a1a649cd87e3217e07640e590bb2172063477e892702be49dc7bb92bd2de74dbcb6656f9ab121a64b1c56fd924a2484b7e892f258a2484492892d006a5be4b798e2f28c6142c4948e7b0c5e249449792c5124224b401a96f92de6121428589292956248c78883211d9a58e4a249073061a0b04b7f89250152029c0ec938328965beab7fc1d922f55bf649592ab124d5bee85a90d4adf324b449092c5090a249419096f9124a121449096a3125a00d449481d906423af48bd88bb258a24bcb7d8925206e249ab7dc9230a1a1f144939313022e47140ac815f21763bf40c7818d289e4a3c9dd8de31f96452c93b82c123623de483996f6adf324aca679589023e048cb1c8f7720e55bde75696f5924653ac93f84c9222d5a8e49683212d455bce9299630ad4709148a5828705160c549c196a2ade324a42d78f06addf1f8c2dc85770afe5532b11c92916c243ccb1156eda1fa3ca46888d131fba492e676924aadd730bc84556e999423414a358fd6acff59fc49856e792420b3416a84452dcb4f648bc56e3992a3292b70d0891f8622cc46191a0adbf234c898508b9e7e438cb1a560f8a625b327b7c18b1edd4dce34c84f10b6222ec33388750a164a3c73d861f0c2a3bac89693730be617e484487fd2606583c72a8e590d92469484587c32dbb234c9565311817a030405f9310a42307848365631ac7258c4357905aa4a716749298f309edf24ac0fc8f6ea81b3434a068d0ea6cf23349b34f3da86e3d7c76150a79fae4e546828fdd1a2a489c85350cb9eee432a9a4c2c126913cb61968f2c9f9f06346ce8fcea88338cc71b9440abff1fb42d795fea40b481479e4f0d9e1a3cf2903d205240d3cde78692069fab3f5479b4f419faa3d02ae3d5c724215b6eae38c82ab97571c6404f499e92572a8fcd1f92b953d465d88f50ab932d1cae44eb18ad2157c2b285671d624a429a5d03f2695592e34b964aa9b723cca6d56d9acf224928c7d18f12655b5e3d090870f5a0c3aa42d4851265577e38a95de9b5f38dc6d756d586aa046c1ef9354a4fb4a6493e56d3a892098ab1bc7212c6d41ae1b2906a9dc711cc77156078fba581a8efd1df12613c1672e8f04a69b0d649a653bfa77e249a78dcfcb1e353c76a618f1cada300bc05f81730076456aaaccc932ab15a9681096a4ad9f0adcaab56cd8f424eaab65cf312aaa2192a09c923017e504ab64c83723415b1e2c29414accb2aec55c966525f15b1615b831f25d95056495850d2829456610f9190a3b72494aca892d055a0fc46e991db24d2039c8ac55af849e56ba783cf0712515b0e0c4818b27755b068439070ad7f131c98156bd8a1639eab5dc119022a3b0aabec245064255f44c8956cad4f1214b5381d2ab5f0464ad75615ac2a3432b5cc8f90d562182b5ac2c32d695ade2d28632a29b42746e7914cad6b3ddca3c906aaa2b2e5c91e568dad1a5452a79cc89191d588664496209e330adc78c4f039e0653cab59c93110ea199c82256179926585ab58c58521855abe3dc9070abcf19fcaf356ad9c9e3b12b55c31f1ec24bb2b54c7bd2bf55a9e242818d25ce3ddc18452f7a4424bdab52d5552bde3b1280fd01f1e955a8e16182c1289642daa5ec2b729795a8693f91b4ad3f1f5c498564dac9a58e2b4ec92506f60dfcb4dd15512a2455a983d3072b915346a6895c8ab9b318cae6512b925215ec8958e8f2361593643a859d0b3e5554b2656999d7a4a3ca755697924200d40ec917aacdb24cc774966cad2b50bc921567fa0da59fab49d29906ae59b2988c0c326215a4649281d9023e5682b47c53129414c46498835726223e92b46d669172d3c064938b2726323c02b45c31b06215a26a469687a8d63bc4ac85685a7764d1ab41c925125a0fc40ec963d2b424eeab23d2131926591ab40c92525320d5c9368931005221d433388bb2cc5387e70f9170acff4c44b3c567da4fe46b2b3dc7df273559e6498916f12ce45a2771c3ef088e3b8ab3bc1f303a53b8e19281e31dc559d61b29479261649daac3c1152b0d59ce01a83f106424eec1405671817e05cc8ad566fa04243fab36c93311e6524ab35d28925f63b22992c925022e06dc9925669a1e62de2b33c9252c5a4a8cb3188bb1261599676c94eaacc74a8c8af8fcb20895986a2581c8a0d70454835565f83f2448a833d08720cd59766e2917cac6321a4b189638acb723e43559638ac1305c4b0456599fae3412b2bc15903a559560728ec29e43413479053eb806a4c4c0ac9434a31f51e4ac156078b4e581aaeacc5918b6545caea562f962a24944938b27263258ba730ce61231d4e5eae6939727d5594e6269634ac8b4a64b22565191e64b143ef86992735593e0148ec2ac9b416cb15564b8f824db4a5b5649819a511a9c5c25b2715591e65292ff291a50bc9eb564586ae4e6c4985643a8da5642b20cbaf1ea1546e686951b1a1d58fe7eb9394ac7b) (ReplayFast.packedGroup 6 0x24b401a86ab11f20d5c80e811703b24944771830322ba45ec8b895d11c353f9e49193111fce0c8417e917120a645e48098ead2822372c87b951d2b59386e70d94dc9def132c49153eb92564c94b7e8929258a5cac49786ab11f21ee4afd960f0a665204add5657924a0764b19818f2cad39fe34c892ca64b24ac4949489125d5caeb958485264955a64908a952ad14c964958929291224bab95c929124e1004203972b124a045c49593251cfe24b434c93eb20f21f8c4978f6912424e3c85c931312463bf485d850d2b7e132c3aa9303219a406a9f5d72b1cfe24b4992892708024fac79a971b12494fae4958929291224ba73fd3251cfe2494493811727d60b14b918920a7d724ac4949489125d4c9673f892b1252249c49794892dfa24c41ab9325124139fe73f8713125d39fe4958927080224a473f89252e565bf49f5892d2e361aac77b88f10fea1fdcb258923271e24829f5c92b124e24a473f96fd126224941f893eb124139fea44892eae53225444988609e6b225444990fe9c97368c725571384c25c4a725cda11b4a4c5a849cc652b8d5cae494972b212624c445d8e4b1e6a5ca4b9582c5124a249c08b97231241392e496866710ea1a6449787190e7644fc7258f6920b639fcb5950939e6a5ca4b9582c5174624944939319162a3d0c7a3963b12562ddc9ea91f916e22e14984964112522d845b594452c3652cc7979203240a101c6228c512412100468e8485195a24bc64490ef0e2e3524b1796231876424cae392132e5a24b46179721211631fcb6d9719191e3294650948d28d63bc4ac8839d20215cb649281172e462482b95c9272e5224ac79a96fd12620d5c4909325890a249408b81d9271e42e498989231dfa06340c78f95264a5a0c01486991eee4af2b3dc6992cf55ca64958929291224ba79acf3512565c9c4945725a1c630c2b93c485291224ba79acf350e2624ba79ac92f124e1ee4355892b1e6a249449494892e4e24b43d0971b022e23c4a3e97250f355c9e492892712563cd449883f112424fae492811727d55c9649087f50fee07649b75633ac662492a48d491227d5c8e2428eb521715c8662290e32be15c7e22a93d8ab9f1bfcae7571d9db249fab08d2992c2156ce18c8337061d58461ab9610ae172daca2251398a1a44e27f3c93106ae24b449483f11fce5c2c072830305f256cc7bb571b92620d5c15b844b20220e5cb3c55bb92620d5cadd534984aa4d2279ad6fd1e695c666448c92ac472ddcb11892a9ea7140c7f94fd59faa3d4ab8bc6a311f22192811d1391382408ab54c8f90a5e5aa2b8ad0b52ced5c4e12f9708ae23097cb87d0b529a9585e9099616ae1b0624873570ba0ae22b47c6518b9caa462ab84d0b52171580e283911aacd348f4b348f029c933924b01501d8a5e4072949cf85252613247c5570799423caab82c125299d4456a598c50accf328c79551d183164742b80c1e32a554b6e3b792daa2ff26a47f95547aa8e45fab7ed60d2df94f4685a81d903a545d62d2927f23855a067a5968c9cf74d4c94793332822437a79cc5a524fe177a7a0cf411e715bf6b7e8921125624949558926ae075114b0d56fdadfa5c0c47c8e7b136621d4962892f090a249430e862b0c62188c49488bb2d7a1a64b1587e10fc6416c49090fb26a65a04b308f852ac2249c723967722ea4b92b40c407124d5986491850d0f8a3924b0257039cf621d49628485124a5c0c495892103b21a6480281852b12219c7ef966125323dfab81ce7b2dfa24bc242892512420764b818efd031e24a4b408925206e249ab40c9232d02248c28689291dfa24940ec866710ea1e643c387810f2a51d4b1690a927a25044a31913f124e045c98981591f2a5c04b3353d19246143449488bb0cce1d1c947876b1eea53ac9e891151caa1b22b40c699124e045c98981591f2a5a0415b92bcae07249449081d9090a471449357019c92416a8bac18d031e076401a8eb506424eec85482c11eee0c34a2580a722e9546627a85052335387e1ce839b23755a8e4cb91209cf724b473d96a30492093c85a56a3ad46121449096fd11f253b273dce7b1256249449092ab124d48a691d9229069139ee49289211cf64aac4934e7b925239ec4928927125e5a8c49196fd0b4a1014322892d124200d41908e1f11e623e4962848529da5124124824f056e546494c899706e249b4b15905f1eba01bc1fb8449088a07848bc938322e1546615b89230f8a14348dd91212a323df47b682d5219a5bd48bc53839c3624f2b7fd2771ef1577e3f095de9e2304e48064e7b9cf62484b7e96a311f2121449694ed0492093c85a4e7b890a248449289272cef076408b9676adef031482956e788925b9a70fc92d07d6387aa2ed1fb23d95a8e49689210642249401a92c5125e1214b5181d928ba24944909037124d517649187c528ba3bf40c2818f031a24a449593bb11763af4286914b251e45ec493811726263e540ac815f289e49dc7e58f771ef246c483d96f6a8bb07648e28926ade731449b9cc652b954e6e6449244ab1f0adc18d830aacc30b041619660adf33ddc7bf56eda49233d46818d171fda401c7a096ed1e714ece08b93b2adfb24bc962892512425bf4b7c958f0d3258e49cd964d124e24a49b992ab1255563e2038926a8c700d4190917cadf32494242892f258a)) (q (ReplayFast.packedGroup 6 0x5d1610b92689e9b248c55393751e995d0e2ff9256ae8330bcb90573fa3ea4e8c8f9960d1e815cf694c83572d6559161b39644aaff0c9c4904dff822e249289cc92f0f7a44e2995cb3b167a249c9958dfe9bdf3ebc2a59122a7bf24cc2de93de9bcf379c6f793fea7b74a8c9ed957eae7724cc478872920b95cde34c88872e6d496649988c92a4154c677e953124b224aab9cd2fd2a615cde33f87c50dcd5c661f8971912595cd694d9032ae670fbc991573188f211fc49e572f856e53fab8cc699207e0f7ca9a50a799fe429aa2fc7a328bd4e261ef9388a49733fc67a8d031a2e47d47a091f321564cb49258d129d7724bc8668ebaae5b39043868f0aac9741246f6c22307555b3634b96ccad4b3da4b5255d98e2657626facdf522d237bc6f3816c9beb37d46f6816cadf707ccb7d4df99bf23c22a8ecfa124fd3a4e85d8e929efb3df4497509d81fa24aab5bc6452d6d3f063de8fc09ecf3d9c84e4ead86423ddca394e1b83f6444a8b8c223053a0a6a7e0d35b1f814b36934816ca6d34da47614e8f9d1e45fc96652f383ce4bca79cc4f51e7143b602390eca4a318fc86452c9a59224b281dc50d125537e66fc91729f3324cc2d988f71f315c7e49985b3115a545a88cd1191356445aa4ac9330b7a5252b2bc0fd284d5846097848907b137fe0bc8ec6a92f24cc2d994969c17382c6ff956181fa0e9a9f5d4c3074d51d62989474a65b33fc7ee932cabef3da4afb4e7f826639fa7d5cded1bea4ffa749cef91e11583e49581f92e355b8699396bfa73258ea9bfc0f3284d4c46079816ca35746ac8da89b9125551a6a348d0c9c3b23e4a50879aae2f4134023911aae3724ac22d80fd21394f36495845b27994c9e7a393272b9142c632290b0ac173e1ca01546f924602f4a37572b81e60ecc8184e7f82563b0ab7ec7df2835571634c88750fae5712b40cb6116d65a04494560d890e23cc4995517a24e27648925105924602f4882520b988a483c9058c5918b6545c628870327a64ca479acb971ea159be798966eae4f4704763569fa6a20fc4b4f962aadd3323cb745325a64a24acb938928a64b24bc9928f352c1a5bf438982c512421a6449694492b015b1e49588d52d8d5bf649296fd12620fc473f560d924e101c962960d1e6a5cac4979325124e582cb8d8931258a4d44b15871920b63b2c495871525ba1c4c1629299124a2484b8b892b12521c4c49088bb0b4a0b149a88e1d258a199c8a79311064a0c3c843937f2d7d4c464958929124a248438982c52b661694202871726225b8422a96e723715c5e496832106160924b8a56e192424f6449e81e12151453e137827306155c6e490892f2c161c5c962960d1e6a4d44b95962b25324c941628925124e0fc4ae88405125624a42d2892d07de1c6438a8f3110ca23944778713139a3874b8d88030ffe201c96e93d92b6624f4a6e8edb03c207ac8a796e10bf63aac39c91b0ae3724bcb059325124a1c5cb8d51db91e61fd43fb96caac174c9415b960aade74f4cb79560b92424b14b068f3526a25cacb1593252dfa24bc492893107e224b4b0591db125624a41f78927080a4a6470e95b32cfe05c40f080c103d6453c2fd97172e35476e4928f3512620fc44968929125e4c94962972b23b65c6ab8bc92b0b4a58ac47988cd1fbe1fd43fb96cb0a165af430f91acac1724b4b1589250f7223e4b0587a12e2e2484b07859f1e6219dc7498fab1f6a4b1cb168f1f245e3c827a7c57f0aee3d3ab1ec8750d3258aa79acf3512415b06b60892e9e6b4c9449389251e6a24b4b1e8249049e5c544928f35125a4b14b9593eb2c7a24bc38a87191e624c94ab089271256584476793bb2cae2492b08c7190e2a59847b452dd9e621f8cb30905a9e6b4b14b95892b1e6a16944944f35a58a5cacb0693eb1e6a24ac4929561125e1c5438c8f3125ba41e43f19661124e4c94b0897292e3e4b14b95960d27d63cd481d892b124a558449787150e323cc496e90790fc659847658927264a0b14190830b04925c52b8fc929124a24ac45d88750cce10141fd82c526221cec9658eab0dea1cfc18f971f21ee3bde99990a8ae3f5b9cb80971f23715afe49488bb21f64d4c7c296bf2159598649186452cc15586a2486992c79595e08b9656a6233becb1692e50e721bec37a90f726ff187430b937ea0771c743908f8d9e62596aaddc035064245ea943d28712553cd649393251262249479a892d022e56eab94c7250e463cc4b944f35a58a5cacb06932512620d5c9f582c51e6a112c7c655bbacae5a0a79ac7250e463cc479a53eb92422494992892727d624b4add963d0492093cb8a55bba58a5cac4979325124a5bf449493eb2c7a5124491892b295656ec491864511e651f47f387f50fee167cb3053eb92424c94b7e95bb264a5bf449893eb124a3b8c493840706ae40ec494840507f624bc962972b125623cca3e91db2622558449281e112620d5c225831f2a864934aa25561acfe56cc2199676a3b724ac46686990b4a248c322850d0f8a4c1490f92e326b642b27f3c8f329014fae492892127d658f4962892b124e5cac992892f2dfa101c1fd840527d63f9c4928921125a00d447c89290b4a24c445694190fea1fdca1283212d7a52040ec91db22f655849888ef69fcf24944948921125a00d435585a512620d5c7f389251242) (ReplayFast.packedGroup 6 0x34747c1825928921224a5f8ebf1a3a10040978f8328920964126892d1e923be4a7c8fc70afe567473e8ecf24ba1cc4774872f1f9a27448268f0903e6532c99f892324fe1f14aeb88531096465c38b89d1297e1dd474f93e5297255fca7e979c9d7f1bbc84392d312415ce67048e03074d467e18f806f05b15e7616e806f1241567628685050ea6248c7c281f32b3a1bba7a4cb270e5234747c1824d125a09648718c2f188a53e47e38ecf24ba0f3c1e4826104be512409787311dd21cbc7e68489195a1c5c63c89d1297e249458a931927aa3d245978f2f2c762dc4901979d0e9a14342828753193a248c5538c8916c207cc8fd93092c5e481cb40920f1ea23fec9e9921318a23194ae58c93194a5234778919f1746072cb9c8ebf2c46586c6a38c3b21165c8463e9247248a3284924946b19ea3f5c68392272496221c8389451105e1bec7c2904d10724a0caf6900caf3b24944968d1d09125e746f48f9f1a3a04bc2008925213224b42448fcb0aea15e44988fbd0762371c429884b29fa46247f293bf124a24b43228923212e3b1c76a807700da3e148c1918d037255fcbb59154a77f071cb9c818f277e46d26e3cdc70c8a248c84b8ec71daa01dc7c2906726053e7e7cf95ab124137a668e812f091255348a988551b8d57b609f8fbca33f24b468e88f31e625534a8f8fcb0aea24c47de8f8529fa0ed437886ef2312212c7f2913b233e57b26e3c1c72e72371c8da90892606575c833c6f1209a419a9dfc5cf22653e0ea5f87291a3a12249758920af43082ca7254f98e52347424494bf29f25e8449054f9a5d62482bd0d4bf0e52347424497a113a253e41e783c907ae0f2c12f8ecb124e07cc7c1904d277e37a4806925d26521c5c0378d1d0e5207cc49485ab091252fc969833f2b660c7c4e890b51b8e402c8e380bd1ed6380c7048e2311e652bc0e54e23ad421fa43ef903312625514711845129ba2492994d67712493e0e38b8c791a3a52fc39497a1276a24b412c90e3188a30bc4e894f9154e47ec8fb91f91e5e5b845b892031d96097c4938b612612481c9078ffb16d624a42d58b2709120c7c644949d26ea1a9465686ef1f6a3e0c37a86f70df61be44298851111233fc994979f124e097c76584892b562492bcfd44516ee5e7c7a8874d27a63274628921318ca572c6498ca5291a3bc4bd190b51a8e423c4988cef1fba50bc9108d051a2a4e8c855932d19e651ac6508c8f18fa58d46268c39247a47ac54a95a4af4759dc492579f924e3b2c244927f235a5e7c31f90d122665c54492579f83e64d0449255bf9a3a0f3c1e4885310a25a86899908f20ae5512a7ccd1d04b20f5c1e593b5125a1a94244850d09961f1449386ef03e61bd437d892125a602bca7c8f091df224a42d596a0af433b2c7188d1d09121cc44e8872f12461434bd0944904b2097c1eb824d2b7e24b426587c51102222442a885310a2249c37796610dea1bdc37d95312f3e071c49490b525fa49fc89991ad0c864342bd0c7291a3a1224a5f92eb12415e7e49187c5217607b483a90cd1f4d579e44395e6af3b42ec0f68f9eaf3708448b456a98e265aa26d9d0d31b663c22785cf0b10c95e66749979792de4582bcac92f11aa1414a6c5793a606391c972556b863e55aabc4d7891265548649995210e522754a4a579190ea249401a892caf1f446c0628558af1b375c6e082e0af1724cc47b87292f1352544ea93b89d7f42d475f51d180de4742bc3c06f05bd3a6e74d8ea30dd15e169369419844654029fdc92b1c82169494353fd992a486497f922123e23f548f98fed2f073454682942f291a53cea798ca6af0314bc49194252f025e0c2008367023614cc7d9853124b624844d693fd08020d9c9fd892ea7fb4ff4496832d125216ccbb1892f119a472ca0c892b1c0a07e4bb590d2af0722ac49457818a663ecc298925b135a3df4a008928aeff22ac494577d924246747018f6aaef71dcc3bb893eaef33df446691baa8071974a01577785ce24f26f6cf6b215e37b2b25d64b1d8d5dd610494e49f4b24c476382151f495dce4908031017e45eabb8c92f0f72403a9bfcec720924dfaa10d4211ffd50062d99400a84f07e4a375051a0a224ba7cbc7bd1f2d54968a98ef92a0a54944938e05284d5066a0c88c92cae24aabb7c21123115db649392691d8e03cc9ff5157a09a1b9a8ebc5330a623e1c7628fb323ad379e6f39156aed724840b792691ed65da60399178a6d3442c9b4576782de03c4869576592620f7ca7dd4fb12615d8e455925b11455d860379178aebf24c41ef8fa49be3375c6f8575d91561ca49fb4f918c8e3e42badd1731df240a4bacc92b0c8a4e82a5bc697296d5cce19897329e17275c431572dae5a1c2c7855181924201cc19480c923015d5e490832d1ba540d60ec9034a9174f3ca4556e1a3ee249c5938b2f2dc14c265b593cb170e4c22baac7b90d5619fc3735753a8921a8c7795751a10e1ef418754cd8f5a533281fd03f22a95a3682796049bf341346fc52a1924a248449680351ba64a828f0cf4323ee2cbcb1d8b6d23c25a344945609ac122492ba7cd152e7f3fb4b9f574d863e51caba5c92721a650fc9345669925619149825663924a05cc01796629d6f15e475b51e5a3ca59a2b2fc92300fa597ab4dd69b12495d2619f833729b95d1e761925d2a5d))) (q (q (ReplayFast.packedGroup 6 0x4e7aa4fc8c9293e26dc897533f9f0a4a0c2c1882ea7374e6c65152efa5fa4bba716c2592e854d066d38da31dae248ca7580d6a93b24cc3ef908eac3b2334b0e505f8d52577ab51c9332d46417ab0ec7170fbe5872889c93106ae3e0e4988ec720923e0aa83d0570896541a870cef901fa4382991c5c91d415d0e15b974ca96f1f04a5b560ba09a4282bafc1f9008e05b293dc93107be40f2bb4c9211ed65da47634e0b9b5203f4705943f08b64f8493d90572ebd5d1e496824d1b75522e49280e702de5a6a8f0c11b26a95dde8fc8b1527a93c7e4908efb1e3d48461d99210a05f1d0c7f282d7205e5dda9ded3bd12414b763f092dca4f749ec49951e5a3ca24a2756c2451d595c4613097109e073ccc78154c18676421ca608fb4ad1b3cc4b464f339e6647826cdcd9b291539fe73f97469c6f38dcb055175a2ea24a2895d12b12614d9e3949366abe722ecaf94e258f723892af3ce2f2bcd3b067609742a84f509c4915767aece249a747c7db28053a267448e8ead9b1c4cb6655bbab762482858d0b112455a7e1f1969eae030cc4b805463a8c62482b5ec7192d7957be38a95eeabeb1c5cafa4ff592663fd48dd4fcf926644cc4e89124a3a30afc8e8573383c65cca8bfc92b22fe46da6f7d0bb1bdd446688c8922a463096c91856df8c965b7a9a4c36f269152ae38c94aa9b3336647e754418e6a510296cd2d9193549ce496831b24e5527ea4f8932a6b31204126958ea04b38cc71c893311924092958cda51b424caa737cdab1b4e4caab30d6611d8939b67368e6f0c32189c8d9557f924e045c9d450a3a1460992953c87f254d3b566e99268ad2b24c467796949bab49a4b4d4ddd910e576a830c8ab1251571644395c4a4d749ac4924f7d9efa4182b75d6eb12594cd649788d526694fa676b910ea4f7118c9f089d5225d5d2e9ad8ec89be7434c6d98df2aa2f545c49954e99fca59e2ab0c3ab12da0e9a908c92107623dacadf81e3242153560f6970f03b2535412f826125f95c1624497049b734974a775447a88e56faaf0c2592ad555be1ae92c29eb708447ae53c59a3a52fc39493c504b25c3c49053c5924e4f144958729297e34747ad956f2e1e2482ab7cd1d04be098497e956ead5b3a04b564f5b9eb61cbc38b94bf0e52274439893c5125224942d98f3111e624ac49380fd125a1a6468e811b2bc205cc0b8840103da36e44958d1d124e046c7d1904d08023cc447980fd2ac2415c3ef95db29d244cc443841f08424534ba55561926253f41aa845110a21fa4490831f1c4a3ed4a6183a12ac21184836904905ca49ea6dccdb90fbe21d4aed88ab110e44cc9f4848106ce4ceca5492b32e9637746ea96d51daa0b7416d957f1fca4b1c95893589b7324ac68e892702363e8c82686991b72221c33f86e712420c7c7124db9924e05cc68e893107be05bc1aa9545125605c46dc846108ae4c8c4904db986aa10041d48ddd1baa3f846dc847d2daa0bdc8894dcb863a0c5ca6e4dd59baa372c8a84ddd9bba37448a84db9863a0c5c836532387be0c7c0398fe105ca53740f193229c4b421cab84f83842e59e2af0cd1d124e046c20093a8a5b33274a3092d89d7f3a9c8cb570f89124baa7adc7291a3a0934a5f84892b0224828eed1dd228d4f1668e84890e5234749e2892d297e3d6a9e2c925278a076449053c59a3a1ca449293c513a252fc2448125124e5c3c0f9892125d6097c1308ebf12515c3e398872f2e1e3cc449293c510ea578471886a52cc1578649186450e621cbc79888f31a3a52fc39484890fbe57847c187570ea23f1c7a78ecf12420c7c975944924ba21b403786710dbe45e4a759116ae1f249c68e8925024a122480281cb217607249e281f3124627447c187571a3a1ca4af090cd235a12243ef8751297e248497593e72892097c13090b50ce224a480d927f211e132442986eaa78b4f144905649924e07cc84b53c59a3a24947c187570ea21ca438b89d1297e0c7c9e295712c92347449894c307960f3c1e9867f0ce25c3c68e83cf12620f7c81e83d32e660f2c18f833f1252389468e83d32e660c7c1ef83b1215e36e4072838106fe52726dccdb9249a3b1a712cfbd074e0eac0728ef9035249749d0806f21764edc4938e252e9240340539178ae1f24a449195e12e660c7c68e970f26821914adf94471c5a0e8477c96f50be15926244830aadeb17d4b7a5447a88e59240639048ab7f54a4adf5341863e4d0480290bb235a433493f96f51da656fe9269048ae1f0e9c1d58ef903524e84a0a90bb268152768cf925c9d7f1f7c0e581d311e642d484755b5891256d29f7c9230676011c9f74f4f8e621cbc7a78fc6ab3b050409f917ca64711dc99153c59a3a0f549e292eaa77b0c7c037919f22f20b746ed93bc9e933b3c18f905729fa53a4899893112520d9ca7784210af24974a92806f1dce3b1c6e69178a9f302f49264f839f06249a9c4c355091209649c455b584b256d27c1c9291a3a3e0c126892d04b253e47e39449025e10043978fcd09122744a5f8f491df215fcace8ebf21123e14a658ed51e1236cc8268921063e527437389251a3a098412f812f080242640ec970f2b7d3afe68e8401025e3e0ca24872904b209344968f491df253e47e3857f2b3a1cbc7e6848913a252fc75f85f729963c2482686ef210e4b4c4904ebf8e52) (ReplayFast.packedGroup 6 0x5384866904d00763e14b50885126054ab624489232cee2482801d4b113a2400aa70c40121c25382919d23312420764295933d09125b54126892d04c2097c956944906aa456c49586290c36188449787170e3614343e28f6912665d8c7679521216a5de4494905724ba4b54a0a90cd235a536473e8f850ce241a47b896f50e7a1ce4aa35233a67a1224b6a825f255a248c49787171266548449052ad925e24a48ad892b267a1224a4496d504be4ab4092933d22b624ac244892929125b5412f8261216a48cc12c824d28920d5431486210c6214ac2938921290259dc3e2892b0a1a24b4a4491bb2ef23db475d9089262a4ba49be52ad92465484490523385863ddc791c0f9220d4df642592e4aa435c549dac26126b950b612696109f670934ac0533d9262456c495933d125e3ecc4978931267a1224734915b1256496420086290c3618843178631024a52c4a1693b50a5e14cc3c2877b0f161cb43899521124650ec490836703e659dc76781d912524d4c9be8419031e550c2bc8f7320d241fc4968f230bf2422427d90992466416c43a95db255a220496f8eef234644f475090f91c823f944228e5d26424d1476e53b5a85a52c4498933d0912456c15d93b5125a521c22c887524b624840ec956704be098485a971512464e3492e8ecf252e537c7e5865d1d2e41127d9cfb3125e1224734915b12564964314861b0c4214bc29987850f161ca439689232876248449981f32cee3b3c1b393691252063c8df85791ee6415c83f892d211251ec3aa9428a8f71004377904d29c2416ca3d4fb39f660aec244915b12560d9c7059779031a063c6dc89209c17122415d925906ce4ed4496925b0d32382c8ad892b0c52188431794291242559c969825f04c2421c7a490b52e2a41347fa90750dde3d3c7c24f49824a10048508e0b06ce0aec8ad892b0c5218bc31889212ace097c13090b52e2a3fd42208923112a3f1c494850d2eb605cc7a44fb392662334a4388ab125151ee77c954ca853530c3ab90e12851496eb628920a90f18a431889330fbe44caa16c921267a50b44985525962a47a2a16d05709121e4c15d92eb04be0984a169763926642d4b51542d915624a2bc0c5f721121bbc82684c9201a3b2476c9268a67b24c48ad892b0c624cf42419789125d4cf6497933d12660d9c4989781124214bc4919677031a063c7b9892d0a6614c4a16933d126624c4bc089210a5e248c8ad892b125215e418f81d92a8659dc0c685330a620d9c20086290c5e0494bb184231eae00a46e9905b2a4a5db2bb1c921063e14bc49181d903e60d9c20081252e2224840ec954303e64d74b8a90992ec550b685f8ec4a6d3248429789232cee063c0c6892903e614cc29886290c5e011c9b48ed120b65094a1694869ee70f8c7b991e0aec75e84bb45781924224cc15b836722b624ac09281d92ace5b14969825f04c2421c85a9715125e074c49197790a1a07d489b938d0cee3b0c76794de9c170adc705533d92624cf4bc082b72ec6382c498915b125618c492d8929115651ec4974e0b9d9614ac49189212ace097cb8a57639d9a149c49189212cee06346dc5781a2b624ac314861b0c5e18c429885332f02496c49488ab2ec6521c2bc8e0aaf035e0407e892b0a663ecc298925b2efe26b4a0d892e9c17178483f533d9262456c49586312f1224ba8add2590c5218c409281ed22b6070c0c28181030624cc494933d24ba5b544988e0b0fbe567a705c183030249740c28933038652fc9758920a67b14bc2998531125224cc99e892312423edc49983df06aa3ba44978fcf0e52415c45590391c154cf6498925b11563f3c497515b8912456a705c92112461004705831f2ed1456e93289209f6f05cc01d80bf005e3edc8ad5259a4b2120c99e818524ca248299ed2590c5224bc99e852f0a56149cb6389211d8a52e48c9892f267a4964495852f0a56149c31496c7124252e43e288d5282a160c77c8ec5090618840928375031a56c48c3892912623f2c944928d2f3a5124126892d0cba4a4c15b92551042450c8905193af3a3b4449081d90906049492e8261031e5c540e981f5271b0b0c0c78921063e3b9c03792d3271a46748c98e1724515e7699e92590a5e248424194eca973120cb62533da67a2484495862f24b2120c49189291262581ca5c818f031a49749ae97151da250946dc533da4b252e40c7818d24ba496424196d4ab6b442c8604f8b8df63e2aa6ac7b90de152e692c8483124659dc4905143a0ae450a92cc9330fd224bc92c94b9126618a431888c929fe535449054b98c4218a4499848924b218c449593df119653fca5c95b51245441e76191072b6146de49585852a0a173c8db55b5ab6a4ed4496892b1196248497592d32892421c497892925aa4cf47c29070a97349649da892d126624ac46584890c52188449093e725d64b4ca24908712524b8c99e8887252549663148531126614cc7c39259125d4f960b780e702a5575e82b841d22654c5637d9314a92324b43d09490a437249c08c81f90082442295ac21705d60b5a8d1c9212286468c4968fe5006a4ad47af8f729f9b24bc4958fcd119a50f2a26c45b06ae5132bc1cc7d192a486497f92212f06486a81dc923217607b481d911aa25f1fa44438860a3bb24b437386f31dea0a948ee4e339c6638bc9cfc7e9110e)) (q (ReplayFast.packedGroup 6 0x329c97f948d2b2250bca3592f719424c6c887555191aa5542bd2d44904b209344968f8520e224babbdc63f2ef5569645596a2a74740ac497560da566583a9cacced19e64e54b0693aeaf470ba417194dca6f323c49bc579f849a12041ec50e7a5fa439c76154af90fe21c44364e05a8921e341884df1a58a1004b1c527392620fc410c94fb063649cc7b08df0a92f24cc38b9496a2835e5c784574fa85e5d3a7b3d4b1119a3d9aa3dc7df21014c065b093089fa7415caeb8fd326013a2e3508e8eadbb413414c8fb4a4a324ac8bf864724a1492672092492db95c3677e85b30b4a24cc495970d2df1549e49895271d1651ec8a055a7ab4e24c2ab1c67b2ac54fa69f492d89f3b249ca548f9d1c0a36ca94bd29719355076497867f283948363ec9400aac3088c1d89560aa57076c23a83f52a554826904920d2b263142711d30b2e85471e5b09308ab4706740d09122a9a33d0ca68962f2b4547b67a191eca0170adcb11525781fa382a813c47308f624f2760c6f90dee3b048139256a6533df49a9507b84be098485a50cbab5e432a74dc92f0ce23a6c373900f058a41ea833c69921594556023833b2245567ea58959ea77f0adc80853f9924e03f49fc5189ad8e50ea875c9310cc620c48a251a3a34643aa6e3c65d22895c2e5d1970b2c353e7e597963aac07248ca6f96031d8937a69dd95ed86420c2a925d70b1ea145168a28930ab4724a45b09681030a568a924c6471c81588e985956aa45301bc8c151139b5236ac6d289310896444a880d17b1c0e4402890c289228d4ece0c293b29ecb2494950811502323d928a1c9212f1e46729edd17b1ba64f6a92ac92d1262499c1f894fb27754a4e2258933125216ac3f4958aa97331f43bc94b8af3b2e145cd528d92660adc225934d2ec5566e43a959aa30f31148719652ac935924bb651938c7e18cab14c2592c5152e6a9d9634a2931a8c8a44f178c6a3c5a6f9cfcb24d5373ea5891369f1713247c5559baf224d44acd892ca79b00fc0b9816c9b6724ac07e8db3279a5c6c6e78df2a6d303f482693691f4658e2a4fd49f1265553e9a883e32a9d567e77c81a92829382e70589269cf3248c28686451cf15dfe72d86f09f83248c322850d1f815bf647996fcae9714343de8fa09cf3447c3de8e792e9541d649586450a1a43327a4c92701f2382e2038f08ab37566c8bb4dbd91e636f2a14c93308b63fd2b7cd6f9126545661059158a8f7198c7645629a8920914b145177a6a25e448bb5369a09a4b147845145a28226bc8a24e978d4621d478551e596c24792b03c59d2c0d44c64688649110a44c286bd0d712654a5ebbd8c9ca4b7413c89756b9910e5ae2a43d0d11f9d4f1e3fb8ee91f8e4b02ac5d05708963f3a933c92d065a00d49334f03889e0bb416b523da96223348de5327ab0a2d848f58f43264e5a04494923d1e06562c9e38ed926553c5e3208f16a1b324ac07e90d8ac5358a44964edd8d6a3bd29a2c92f191243bc6478ca519423976a46946b1d0f3bc485350afa15e0ee41de93d89d0b3a14743513d9d8e49a40179434a34726fc87c4e879d0e41fa8b0d161026e3c22ba7cd0524465d3aab8d0870f8255c2777d03d1fe24df66d49768aa8f248c3e290b0aa3324c41ab906d22cd3dd693f8f752a323b22af7c7eb2bdd3dc6282876f0ecd570e94492fb2036570a6cdc02b1b35434e49390d312b63f127cbc92f0a1a23547cb4dd98fd61acc435511f924614343de86450a5e447a6e6cdcd1bb24542a32c5bd28c94e0e19f93d8aa131acc35a9508a203374c8809294ae1706144948b612e1538867109382a88b3b1433b9562a4873bf42d98f7ea2d724c4072835b22d5435e3ef90d6aae7248405e95729cfb249408b9632a55b24bc33894d8a047408c49755bfa21e3b4c96c4df39be603cc76352d3925e3dd433887132ee1473e8ad8926a223122488891cf030649748f3541b9f8e506a919d2d51f095e06a5888cd1fe95a86a7d8ec2ab4724ac5bb90f32b45435e4558fcea4b34b54856533da0b6576a8adc12522b624ac99e84892daa24bc92c825f04c2435cb5090b51e463674bc050d7a67a0d541ef90d7267a1224b6a826104be18c48ad892b125e4964a709789056e51dcbb187df280224a286bd03d0c62456c495892f24b253847f88da921ae4cf491982b725a5435e49993b9243e248c9c68920af0324840ec831f005e3d72b50c63112664ee490f892312420764aa1538d863e5da2791c26104be3c8c92e4ff1a07a3e0aa70d05708965252801c8811112390292cd25924664cf415d92d39242076418f8073249a376c9db5259925e4cf424496d528920f7c092835522b624ac31486210c624964297850d1242093412c825f04c20aec0ec831f25a624b480189291c4a43848d685fb238253840de81f503e63fc4883938d243e01bc6db96a0a9c324ac28690cd203646b4870835508025384bc0904d015e19c486b96f52b7d496655391fb124607cc644892f246631e499e925909125b54a2483df06aa456c49586290c4218c43c9824d04b2097c13082bb195a24b4617900312522d8496a92ad216a24cc6a3949d19de40f473e93c521c631145bb91f723f23cbc49590f324022dbc5c28b9b240e483c7fd874d193a484c97f9243285e52346528c932b96319462893d31ea25114b708b6a9cfb) (q (ReplayFast.packedGroup 6 0x24a4bae976f1d9e4c2abb7c92512623b3c9ae8ec328f25dbc7e5950522a624ac77c81f922c138d67678f571246367471a8f5712461e5cabe4e35925a1a8c8054e398b3a38e471a8e311eae248c47987e92cde218449687972af93d5e29585271eae3b1474589270a5e405c497852b1eae3f1c2938ec51b3a5e5c496892f0cf60c8412296a5210e4cdca648faf1da238dc495892d064203dc816848525d938de6cd8ec29d1724bc33d86a90f8a3f8c4439106aaab1214b62502d925607b481656a5862210ac18650178a56149c7ab8ec5202e3b444978fc70a5e23cc89887e91b3a5e5cb5295551d164a9c71b892712620adc18f89251fca112c9908dd705ce1dcc17789290b66228c8688edb2e6e5b149188429204e3b0c1f49744ae6f24bcb9b87c50a823f8a7abcf570fd21674479888721fd3d5e767852f1b3a24b49dd82b72acd597e49180472cbd36760378d971b3a3d5c2428ecd125e5e5c4798e991e4e3d8c49791a7090a421c3dc96ce9ec7248c295852f23ce5b147b1831f07ae0f2c4969571124e221c33f9737220e53647dc8925209a53247f18fd12b8a5b1c498818b246e40a422592b524d1469e8e8892b125e365c6ce8e9900de3d5c76691a71f5e141477384211252514449587e9125e1ca4a8688a72bea16f447997970cfe3e44828831f1f120b749ee8fe51b5e24b48eb8f31236e52bcbbd5451925e57d474c8f271b2e36747ab84851d9a479cb628f63233e5144838892d1fca39347c28e372bfd469e8e8892b0b7a3a6479388f30fd212147668d9d1b2e24bcbcb94c91e62469cbcb892f0e5250728d3d1e72d8a3d8ca289071125a39343698fe3295e1bdc436858510ee24a492491b4abff57fc7624e9991e61fa40378d971b3a3d5c2428ecd125e5e5ca2494ed0e521a8ca50892d0b860cb445193dd12513c9e4798d971b3a3d5c2428ecd125e5e5c7938d971b3a12144978e99234e57d449451a791e63b3449791a70a6648b46cb8d9d1eae5e5c8d391d1125616f449787292a0e3f948cf522d9c6e4e7a793c9230a5e5b1418f9751110e4e7c33c910729913a6629785470a8a479cb629450a34f474449588f30fd21214766892f2f2e5b14b679087273e54d433c8e3320e238dc39791a70a6e3a6435b8f27245a14e2883c5430a821b9aba2c9251262039408a94fb2e8a5a6aa05c0e52d355ca64799729281624a2a04d48b1ed5469e8d3880b2811531692394c4a53b4a74883579baf3624c2bcbc8c9125d4abe03680790572060c8c1550990b65422760cf851d824aba9fcc927080e03f49fc81f9008e5e5aa5bc52f11ee52da71bce391f8e38da9e0c50d0f7a44da9cdcc79248e4e6abb0d7611241464e2d2863523255dfebbf86e6a33713d42fb876f2335526e49585a50c8a4a22802c9252632249a9cbd3972c695c36b8683d704c2097c2459333125224bc30e81c9200a42d4a4d570dae1a4f04aef8fcb124a2484bd78926a7834f0449983d704c2097c24589252e122482b86d70d278224cc49488bb049a24b41eb826104be122c8d9892529e25e4cb848920af2723bc4729064ae1b4f044998929117609344968859091613d4b86979311de239473290651f0a41fc74695f29ccb53c4492579392420f5c130825f2e122492b86c92912424f0449983d704c2097c24585c72bbe5c2449255df92520964126892d07ae0f3c1308859109a214c42f848b11de239449795df2aa62494b869792a9e309344968921278224cc49488bb07ae0f3c130825f10b2122cb8494f11cca16942e3892712565accbd796b5070e56da732c92929e213d4278885f049a2134496848b278224cc42c88531cca57ccb6b892ea9e30934496892104c2122c9e083cf10b253c4499892911763f2cb59912d070e039477e91eea9e35ebc49353c1849a24b433383c907ae098412f884d10be122c47989252782093449288f3125a0f5c2458921125222ec85c97051dfa24ac87d93531f094f06972918d299a24840ec8efb1d7a249485c970927823bf44998fcb29e15ebe49488bb049a24b41e4826104be213442f848b2f5e23cc9d392ef278224ac77d90fb26a64c7abd7c92911760934496866707ae0f3c130825f10b22134429885f091624ccb8488ef11ca5ebc1eb892904b2093449683c9109a214c42f857b1b7e05d40b9816f258e13d47c2892f2bbe5e4c75b52c792520934245885f10a6213442c83d704be0984499970911de239496394cd11f209647fe89290af62394477824d125a0f3c130848b20ca3e1477593c31dfa24ac8ec96f89ffb4b947fe96e71caa4c0c49756e787ae097c13089332e120f3c12c824d125e24a42bc89331176577cbc995f712460adcaab9769067e3b64b7390f72f595ebe40e970d2f5e24a47fe8e64af5f3ff4896570d92524194b864e65925213d427889331176399449796d7849a24b4333918d25ca096413095df26065e4c72a8ec520ce3b3c7bb96d6af5b56dc4954ffd879e098477e85a512564764b7c52c792520934496866707ae0f3c13092c7231a1bd4832970d12520f3c130857b1d9213d49e18eeb12563bf48ec96f8ae1b24a445d96b32e1a41fa6dfd69b124136d66da8dbf1ff9490649394dd02364ffaae6d6352b9a564c92057ab864251ca9fcc927008e101c9fc5501844a5402bd4c48503a55e9e67f8c932432) (ReplayFast.packedGroup 6 0x4fde686883f1a1d516e1f1979eaa7f54fca2d4e33925a0934933519b92661cbc9dc55c7a126564cae34dcba9ba372c17282dc9b5f0c846d74fa5a6e6572cac9d5931899504e491833b28254006491807d008e3dac80055c99b363b0a86dc92d053a436a73ac48306ba0f628d5d2c5124e07e407e803b22813a4e8d68e932355463636d86d5231939ae7358e7523553d0e7a195c9164e47b2945c92f0a1a4a2a853cced1926486497f893119fe323ca7993fd291a3434687931b214e0f04b405039a0723e928a0d141124d54f65b0953d12515bde49485a521f65bdc8cd561ba6e65e9c6478c7d2c6a31348028c391fde5452b78c6192de2537aa9ed53d2c3643cc5bc8feea0df101483755359c12380c1d1568faf4649a29fac9252556249a6f9d3331be53e1e494905f2aa63b142bc91c2aecb0864225919e9b5f00c494a5681a8d656fc65052d3ac764e648fd51698f6a56f63cf879aa3d73fbc9cc91eaaaf301cc86f4e2f9c5e55e4ade560d9f5e142c284892b2c1a248a876d0ed2e2d3a8e74f8ea322754f2e8f293caac7f33b463c93732be248549cd92ff192a53cca35948d2c7d4a2e49787c529b1573eae7927ea73b4e749455167a2ce25f48b450e797023cd282cd44920b21aac18551fba3f65724593945c9e1b3d2c8f29203298e3c327e9c41d1fa53bfea038efeab97319cae556db98ce5b6aae3cc672b8d482663296daa96752cc9044e6da966314a9e9d3d324113cbe9e98c529ea32e647a8561b9732586abbbd7771e5d47e68fc8b6ea3cb47e45b84f4ba3f23cbaac2d5851e9547aeac291ea9e8f56145b64f439e863d1a8fbcf4323ed47ee8fd8f46a6d34da449352b393124aca7cecf9d12553f067e0892e9b6736cc493513d822e44f2799cf3323c93c8e08d8f229ce739cc7365273a4e624b2a25d44b21cd5116abc9444ae272624b895509939654229e0d3c1125d5ea60c797a8a6f31c7c9bc57ab848a5eaa8d1d1a3125945568aa8922a2ef21d48bb574bae9624baa7cd4f9124150ae45b942a9c8b39149694e518e524f9a6eec7d71bb940ee0f9903a9b37091c6cd53dfa7be24ca8e9c11523a53f7ea248fdea03340644915129a25224ca8cdc50523355b7696296dcaa570caca95513191de44c2af7c6a12bdd579e71895e69d133a2449556bd8b525af2b17c7bd28761e6a807c92f0ed619bc8074e8f8d3e1c9c74753ab8d2e4eaa827d52f090a59dcb8a82c11d695b86bbb8f432dc2413cb178e51240a5a047a852c391e6487ca324f0dac823c32883c8f10d46218aa97c02b025a093ca975407a3f647da728cb7116da43926cec36723c1531e4958b7721e65e7286dc21521b5413e7978b7124054f961f893e49ccf3f1c9dc53df91e61fa49ef555792462a9c9ba8efea1670c34859892eaf2f1c5c49751d7849e5a528e9c0f923a5518e0ec9462ae835d044965397988a31349cb5695863e092401a8f5ca45733bc90a92ff24565a527efd2c507963f7a9acc9272ed25dac0fc954300763c428cec92106664672b2fc9230676597a906d20d12413d5e7e1893f11061bc2959d2b326755e6649390bb1df25e62906d20d1eae120449793591eae249424091d72f2e421cb675359a97e1ca43978fc729be3934443892326b2555ca60892caf2f4834497867f2f2e44dc733904f125e19fcbcb91371eae531c1ae8925110e48342408d9d11e63944a038927220e096496151079cce441c37389231c9a4ed47628ed11b5e5d9476151d7a98e3d5c906835d125e3674bcb88f70a5e14c4299942523ae248c7c38ed11fca4fd42d98928a7eb53f49fa880f2eca249c9da8ec2a41b249c7678f571b3a4974a63835d090224941ef91e0a98f23cc4988e518fb224bc7ab84812f2e221ca998e5110ea531c4964e5190da39442ce8fc7280224a2a63cf57090224bcbcb89290b665d74a63920c9eaf249c4438f57124623cc6ce9797124a5a3c492888711e61fa44979535124a512434c9266aa6b515443095351c663f1c31293f72b1238e449288f32e32522cbcb892f280e221c33f87e91b3a5ca41ab979711e638e4443892f28aa38cc7e389252e32522ca03867f1eae248c75c81f91fc624944799719291602fc05e95449fc75084826803b1f6a421c88295449d7323cc71c87e9255254d4bcb888710c2189449794551c663f1c4518eb90c3e3b94492867f1eae24ac7f1908720e239c47604fe3925e248c8898f6b20263ebc7f187b727f624a2b94c92d2e5200d410c832d2b2a49541968219085210bc1b28dd71bd2418ca6a568f9262584c49680352d1e512472986a926ba4184a6d8e691d2a3cc4b188ecf27e15a3e44388f30fd224bcbcb94551c663f1ca008928a7ef20349fb54219e1e421ca104e398c5e38e47ab892311e61fa4b47900b0fd223cc7ab8923125e5e5c43a892d2afa1ca4a008928ad1f218ca24968f06760c7cb52500b8fd223cc7ab8e39124e367449797971262402c7ab89231c725124b47833b063e5a92805c863280e402ca128ed10cf651044918047124a4d4449894071fca24c491896752d41402e7ab89271b3a4d44805540791e61fa4a0394fca017248c0238931124a59d480596c5022a0394ba2842d2b625a6c0aa93ee9c733d5c4918927008e23cc3f48d9d125e5e5c76785c30b3a38e49628e3510c64d4480587292a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fb2a52d43b29493f06a1d8fc0a35318d431f85f3235158866a496209d0716943229075282a4b547648e8328765d2a72ace5b1ca937e682686450a1a567c26490751bf2582c971975b1d923cac0b9814502863b648c08ec6ad672494b59892b255624829c0d3812521500694c87df1fe95ace49796b306ae5004a3e9582a5171694322928b13424b8c80d86df1d3951f647987df28f95006b5983570b4a24bc43a8921209a560cbc088f326ce1f7ca0087310e5e3cc4a7694491fbe218c1eb8925124253b418f844b056e3c8c850806f277a07646db51bb91f2576ea1296ccad67249449096b30d320adcad28921125e576c8dd929928525e043f187d70b4a21d4322850d1efe41d44d084c909964b8c7928ec920b616243318fa10ce23b3485e872b232e3a9c8ef8f1f1f7636646f456b3acee248a8ddc921125e46ec45d96b30af224947d6967712453dfe2868f7f2ef25d628ddc921124a46ec49789212bb6169415b95a5124a3d3c7c08d1d0c8a23e4656931923ee3d2c5b091f924060c7c63c8c891a9233b4879887521c6584cb1e89a109922c9c37286df165e3114a93963b06e24c245b5830b162a47b480f8f35240a483c7fd96531fde4aac5bb56538dca31144909515222a4dccbd38c8f18fa594c61c9695185d46eeb3b8922ad2b093c0ec96949f03143432288f9056e5a8c2d2840106ce3e0442f8853023646ecbc0845920ea5d6497195c121a20964862952c9e9f24844928f4f1d7e58f437186df0b4a248449795db056e5694492887521020474727869920c64ddcb51904d0c8a1324a93836f06e25cdcad3943b1c3656ccb67952d01624032ad3c875125e169449095db056e569475f963d0dbe1b8c32284c92a4e31e487186e5188a47dc5b091f90d324c1c9848f4b240643cc492931916d62c5459391ed203e3cd4902920f1ff62224b0990811c9e418c95b8d1d19123524ad3850d056e56942d288750a5e447ca1d81d9275644dc85f87a51d623cc48ce92c0ab4f32b4ad392ab16ed569e3728c4523da4c64879904d1fde545488a9373214e31f4b298c391d3230ba7a7d6771245549e28691bb2f0250a47b692e3232e49fc75395269d7f2494490892f2bb60adc7c088752b4a0d9cbc08ebf2cee248a7dcd5bf25b200bc73d4ebf863e0adc2d286450a1a41d49718e2509924a4476486711d7d3eb682f95f6ae6f42fc79894df1d9a4b040ec9736abb7169443a904d11e623349b387df28fa5004a5f87310e5e0c7c79894ed061e3f7c8438dbd2bb60f241eb86df1f5a1cbc39894bf0a1a13242658fb91d8a3d3c9d18ecf2b4e36e47f297869f5b248c70d89252b660d9cb808fad08821154a6e92409f5b1114a969241a482403407c8fad1dce36e2a2dc11b28b53c9e13092769d33248401a83711bfe07647af8edaa04f0764aa157379d8600a4867522fa59244fc790922f1e3d3b6eb42926cab63169447988cd11561f7c31995b111454b3682692c522815e7e20083dd2f3d45368a692cca8ff0d5ca3f51359266232489a50d1a09a3be48b954a5a94a3b12a9ed01f2a793a2e499905d0d321cc474552fb9256235497d502d83e6046c15b9567276a097c9e84e3791e6435aa64cefd0b66560a80bce4122fd3a2e49988f30fd240949cf54038d3e1c9ca014e5396f2394a95dcf47273258926d7c92d048a0a8c6d74f19848a121478c4e859d0a4aec76456538da61b94b2951618b6623dcbae4f51ac4a3d42ab7c259090255ba8a9d65f1d855a3e18d968e9c233844b3c4eb39262112c15b8219063639a4127824929f63aca985c39f073a4502860c259218136f634c8dbca8ff0adc225947eaedf21d482d8862aa0f24c415d82b91ec2538494d94fa9b77375c7f854db9bb63f82ba3d74729b636ea71ac93311e641743f49025297e1cc4798830b049a536ab95d72b2c95452e5b09308a4f3092493c4e0d925a0c6c10c96a11d2a36ec706914aab63393c2ce8fc6aca7316cb294f5196f22e048058f50a6cf22ac9b34e1b88b20cfc70d56a18432112c6eb5675865a01bc73450f5a22a43d2ac7d2092c6a563c6268245188939b661c8e6cabef132cafb568f8432112c74a8dd72d1d394eb128e52a7db22ac9f65653988a594aa20d00b2a293e9608e811b225d39b67368fa4ad4b58d4bc1500b96c23fbabc1cc792f0551564439454a86348849b99430a7e30d94a7d5631a4ee49d274ac21908960b82734c21908960b62a6dd449110e21826f9c6470c7e57e27ffc92300f602f47ff52619dfa06149304eeb925222ec7758df32361418694c958907a22182b9fd299078e4d448404fb187e24d447d8892cab975e5c451555b8902556ab40d68119e543d69b990f52b9550c664994312e7d394e5c0953cae9f324c90a8ca525fe5234ba74f2b88b2115449e54c584320a02743d2451d0d491e92394c5194e3cac90e974e9d0f329c6508ff91e563a1aa6ac92507be522abaac8872ea9418e2ce8862a4ab11148df55b7889656da891c1a70356448a8ced41123395b667f296d89d83371492e4fe3925e1f1499a4e559caa44ea75cd0bb0c8a071aa62d4c527355ca61d18997074d46d649187bd0a5e539e32294e6a8c7518c49055a5a0ae56928b8c407008e0cec8b854e59d863d84a725799a35a5e648da4e39a6ea3bfc9698f3524962e04b3b8b131e8d) (ReplayFast.packedGroup 6 0x24aa6f0c921065a00d447c8efd1be207640de91411df203f4079892b0c8a37fc7c981731ba63b1c76c927f22fe24ba92fc2b712420cb401a8efd0a9224bc0ec943b21523d64b2e925f015a02ac82d8315277637846ef92cd280a58aa7b2cf652532248c3558921065a00d447c96b3209a56bc15b8e572d66413408e95c89caf37c40de81b9228242a407980f91ed6475cbba8f5cabb33cac70490329ecb1aac47c8f1912420cb401a96b31eca248cb59904d023a49827b2c1bd0372420443092cd2cba4d4443a80f927763d92ae4c92324c356bc490832d031e063485a96f724da4eec10694e49ee7377c7b956f7837a5dac8065491a9225accb7b892b11f24982a48c92d29225aa44975491925a1a8c43a94911c8e199c3d0922ea86f50dcae44fa982323ea2b7bc92106425bdc264892f1c8a3eb4b7795d92d2d5bde78c96f71cae39648d4892f28ea5dc2a2fc8f90c6e21cca2f56f7ad662484491803511763bf41908e7b125e3914b7b8ec8a12322ec62c909104ce39eaaa9d33321f55aceb598924abb353ac7ba569f964e5172b59c9212d6624b4b4f95d92aa641344978fad1d9e5a54b7f5091a122369ca9d5695ad2a2482a9dcc592a7609a427a85f71dd5554e49089232cee2492b1cc6cb0da658e2bb8c92f0e2623e426386ab20be494c82d8f8d21024adc36f888910e64324bb855d9924a2484aec96771245576649787bd2d3e1c4ca55852f12425acc496803511f21aac265905f1f5a494c19095d91e32554c82d857920c655340ec879d0f464adc9a88ef920e624ac75e92491dd545de7ae820d22ed4e8e91b9268ad3f5a7c15b93a31cb65d3449096b3125a0cb44928035110e52f4b6790592d81539ea738922a48f325490c9246ad3f4e8c72d974d12425acc49684c9124624bc35597ab2d5d4e8e492892125564e8aa5ec92d0dba52f4122969f22414e8e49093a3125e2484b59892d2e9a553c49585a52936191491e82b71f6548f668e91f726322c9c597963b23ca531c97d95d5221e43cc5bb8cad18f25b84618923d16c233b45b58b15170247b479a8fef27a654547fd8c391cda485497f96c5188a579c62693ed2c6a352463e8c9529e65234a17939528d632846448c8ea74759dc4915595925a00d4196821924ce260caca54e392562354b0385a511f21f5c490803529361ef483a92831d923b6433a94e326a20f8c1f894b52745553e47c974d209a553c4919161285216ccbae892ea2c324bc490954f12465acc496974d0fae0cb482691610d561ee4bd590711c3e1004a2d4e1fad720474ab982b7125623542d280352b4a387c73d8e931d923d1476c9670a85307e407e942907364502b38d6712ed95eae15b97aaaa9f553c9328920aa9f5acc496974d124248f43eb892b2936581c941892f125619142d28921006a1ef446a966b282a3b6433a882929c6553c9a88e4f27474514a1d8e9f2aa15d3649289212e9a59dc491574d89922494490974d2cee248a7d0d19f27755d36b598921247a5d34497523d925e24b42258357065a26849fa892b0b4a1914286923d25c641d476486711f42465c15d93a31d295d36492892124ca47dcba68b27165e4c64b1d91e5162a47b4b1290e52d6624b474e8f191a3a248401a82b7195a31146768c792dc230c44958b7721e62e0479a920b2aba3fecbc088f31a922d84b8e8ff506e237a40ec8f5eaf0324acbc089d31d3a0adcad284cb2d6624b4490961b28363b3c0ec91d725d5586e63c892b23ee5d345938b2f263258ec8f28b1523da589487296b3125a5b846188b771702482c7fd8c4521e63cd4aae8e9d1e3234746568ced209a35245b0971d1d323fd2839c1ed259a2182bc0c92124ca2c5449590f323ee5d345938b2f263258ec8f294c716ee5acc4968e9d1e32347449082b7195a3114676832d18f25b8461891ed2c4a2e0479a920b2aba3fecbc088f31a922d84b8e940120e658ac3698c8918b6586abc0cc7912562a548fb974d164e2cbc98c963b23ca531c49096b3125a5b846188b7723da58945c0920b1ff631148798f352aba169474e8f191a3a0adcad28cad09960cb4bc085270a7e1514839905b15762a945b0886b10c6418c99391e90da6185461c8f3f2b9a316c9a98c7d221e58fca0d8d48af0331e449591f72e9a2c9c59793192c764794a6396b3125a5b84618920b1ff631148798f352aba143432285a51d3a3c6468e82b72b4a32b46768cff209a3a64bc092e320ea46b49d8910f1d9257549b9921525fe58843ef93232b615c7649586450b4a43cc5bb94b125c641d464495d52c353c66200945a9d3b24bc82689252d663a749a88f19124224b4492803512561694322850d26ce538c76c927f1eda3a647fa4e9d92423a74b59892d0b4a4d9cb8e86ab11f2132c8268e8320c621ac74c943b0dbe5e049e04e9da4ca24aa78cc92524ca2482a2dc36728b55c7628686450b4a248401a836707c63fd4a71971d1ed95d3649796b3125a5d3478c54b59c9e52d27e0c6dd0dca21aaa71c925124237fc0ec915d24d201cca71574d89965acc826892d2e9a24949558920ae9b0adc49082452e9a14bca1b832d1256169449281d9246200d474c8f5d2f023b3c83a8fc09d075004a58845b1d0624aa8c0c92b11aa142c7209798aeb73ebcbcc4e939256169428285f71d254fb62d288f32c0e)) (q (ReplayFast.packedGroup 6 0x112c80893652b3e49640de92cc9f5b24846f082b71d6a5acaa3dc8f328f54ec66868d0f28d24ec441f9342a0f75acc0c289211bc20c7c15b830b2d6641ec7d6892d21c63d9463c8c2f1242378449196c5188a5acc54a91f72aae2a9c96991e5298e492caae93731e96480c90393d31ff632246499219125643cc5bb9375270a32b498c8d1d1b7a35245b08b27162a53448f48c392e823cfcae68c7f29e64e6cb444fad9242378415b8eb52d6540b61fa97009ecb5acc0c288bb125e4e14b598efd12563d9449688750d32199c81684cb1f5a52ac2bc87e32dde547cb9e881d208a3be41da928b27264cf4b8696d4a05b37844908923205a3952945c92b258a1b941d494b12515395649096b31bc224bc4958f6512463224877892d21c62a548fb8f4b16ee43cc9008c2f2aae2a9c96991e5238e481c92593d32d8a3114aae909324265b3c43a86990cce395415b8d1d28fa35246568cff263241345b08df116d62e04a8a8c39189a58d4b6d8c93194a523477881bd0372045caa195a925ee50bc67683571dc65744ba4900c9ecb24bc6f096b3124241347b28fad1d9e524475a4f659bc224848278922a9230b0c7bb93bb24ed37c65b0892116ee2a547f78b271e994e16b5993852d664c1c8fb91e526322c5459391ed2c4a439492594d10b3a37c44978fad18f252446178e6d187224b48718f4b24064814a598ffb1bc20adc264811d1c9e32b467f904d1eca3524853819f12ea067480892571f8a3e8c6768c4502e6347462695a92d49429eb59930723ee479498c8b15164e47b4b1290e5249653442ce8df1125e3eb463c9491185e39b47a59203240a52cc7fd8de1125a30e46448c932432393c7b28d490c8a438c34c8875056e2684264811d136632b477e904d214e34741b3885d10aa43046229259189a52c47be963520224a4463e8ced194a323c97f948d1a9224b467f8efd24b252c47be901119da50bc682922725223284a358cf31a06345caee8d112b5206f47b450a7925a438c15b84c9195a24848538c7d2c6a3134b628c44a14f324c90c94f3214e323c72e8357089632849b29075221d4e160c2892aa18310041b38645056e1324b598efd04b24304ab7830907c20f6c14a9385296237e29c2d1b9270a40cc82b8ef91ea64e027b4c17320194a4664d8c9d221e1de49485259a0ea4962948ce8925215246b5989211bc20adc75a4df1ad6653448fb930723ca4c6458a8b2723da58948728f4b2406492c90294b3023a26cc2ce8e4f1bc224848268923125e32246f890e329225acc6f08e4f1be21a6443a892f1242248c4d9859d1dfa22ec82f8f690cce3cc4278922f209e2482917ce55245e3c8426890bd1e3e44ec36986d10d9e53b415b874123324654280960d29623e14b3d90112255524663c96c51ff6311488a93732922413c4905491985e30e4626963518fa524464994f324323d946a48cad191e248418f96511942326c64e82eb2ded594672e902d1a3952460c2892a9be32484491904f12593d964558fc72df93786b598de1030a24aa7a9c5f71ea53786b5988f91bc23d9477e8dff125a1a8c82684cb134237c46f084cb1eca24b4b5988f90a5e3bf432286a310ea1674a4892c5080e10049bb96512c8a59343f08507125e529415b95c10bea3db48dc90570c2e4d4aa48c59d292237844d084cb1eca24b4b598efd1bfe413495c92f5037a5aca97ad141201a3be40bb92f5125d37c66f881bd26d245048068ef902ee547ca48892f25eb191429786a310ea23e4b17917f0f4a1e7c84485f51cf2492441d92f4a923378426584c91eca24b44909491063e5acc47c8dff0d4641342a4913f080224b496296451dfa248429781d92c9a540c77e80ab22f25044a53892eaa074034a81892ea27f248418f8efd0c8a076449686a310ea4ae489f9141212e3be47f985f70bea49fc7dd8ed91df655e4bb6513f92420c7c055917922f624bca088efb2876529c85f968c9bc35acc6f081851255409e4918921204e5da26f0cf65125a1a8c47c8de1227e3934298915b2edd44fe6f096b311f206e40de8f65125a1a8c6f8892329222484826914101e603e415b831f2a865da489f811b06ce403473f81452efa3b048f0513fad66248c490831f1bc223e40dc9543037a3d9449686a31be241348a080f32ed224bc76c80fd1df244fc7b2892d10ea23e484092992cb6222444096392d663bf4a48919303721a8c0bb95032ede391c26390f9227649fc3d2879f100220143fd893f236246144618e6b1d9144fe0e0900c9cff248418f965d1cfe4974bd0550392420c7c15b943928225df48674de19eca24b435188751c9e16746f085312a06416c32e8e551e42134485e8f1f227e44ec3bd86cf2739378608e859d1c9e248c7b2892d292223e4b598efd12424134497943b063e0adc9d590bf1d8a3b34a1c94111bc207644904de1a19e00a49368de0aefb24848bc80c3018205d40b781452ed65df4b8095d89bc342d4b7b8221283e382420c90329ecb248419680352d6641343558f650992378408e940506ce0764b2e8f73281d5016b5994052d663bf44908f650a5e19140ec904d1d321aac265859d023a497c15b89a1125e1434a1d81bd201a5b0c4908035065a597415b9365031a518c6e9968523ae0b3ca729268ad874f04a1e94c32d8649e4b185405830a) (ReplayFast.packedGroup 6 0x371cb015233985e3114597963b23ca3c9c8e392052de655749e98c932126589a9ffc11501f24ffaae7d4df2d6d470e84387b92d9d3a963e287e32dde3b243328671103a3a9499d89c90dd145d62d29175238619c4ae786ee9d2724b46178e929bd30adcb3a8de89dab051476a578ba62a42b2a77c92f1c6e53bc95589249b6748c46d951cfa1765c6a99dc7c50ddd5ad6b5a933a9f6f046c0fc8fb6a9df24bca7784811c6d50c6496869b1f4e3e14a18543f92662334a4b517fa2fe3db477c943ea9df53bc49291cf125e24ac6f09546a9df24bc49594ef063e5e2c919830b29da0aecbc45233925e098412f89252e2a38dabc5c92b125e5e2c919892506ce4ed408d82b708025c54bd0938d2c9148ce495892f2f16097ca908924a5f724ac46a92fb246553be47c848b29de24bcb628e36a9df53bc496869911e65034497892b09163784aa386190c5a248c3e294ef125a0c7c32288f90b4a24cc1b382b726522494b028f7d1ce63e9c42993149cc7398c71d57a7925a24ac491850d0f8a4b8c80d8fa71c774ba49725605924624acaa385270f8a143488c86450b4a4b8c80d8fa70dde4ba42b286772c0a45e4767806f1b7153be49788f91c6e0934a77540d925e503471b578398f231f4bc18c8f1c765e9aa06c48b124a23e4a77825f2a415e0e649921925fe31e467f8c7d2f0653cc647940d291a5184b214e439c863ce2994c92b265241d280bc92b0b4a405a85fc59f217d4eb635185330a6218bcbb74f55865a08641408f55275a01cc7814f93a9a259da85fd43b217e3b128b9d1731f263be485d93a0a9eb24ac46194f4af0b011c49581f92f0a24ac07e8f6eaf0b5e144958db301fa116c2038115031245326e1d3ff1f8a4b148ab4db3a4da540476155f1a7363284af894e727d13e76491852f2161498eabf900d258a413443086e70cee3cc2ac3c18106b6561aa43cc892bc54aa634c92a9290d3b963238ee4ad170914b4553f1a7e224c2b43cc7919fe352463e9783192a53cc6769219291a5a1c4958645125e14342d2893320223224a588f6d191e41d42fd8ca1238256fa6e2c18d23a54fce499892527e65a86124892507e2086418d8933056e249422583572b0639a4b508dc527765aec07292630729439e4958b7721e6439ab8dc92b08b603f493a971b1f3a36cc9368dc32a694fce15b83f1089608641ab93f31c194fe69fc8922a74b33bc4988d49126631fc64a8ca5291a50bc9d28cf328d63bb465053a3a1c63114aae909319fe24c47ee8cef1a9230e48c395932f0643bc644922aab6f24cc15b95b6ab871914ae15431897e44eab0ac4892daa0984ad555e399de481c9e9955d1ff6578ca9fccef126254fcb0a9430a53b0f74a164de7924a3b1c9348de69b9b3734926533b86aa249408d80fd24ea4cec94e93a32d3951a6a3493f7a7ee3c4c9d856f3985e24b462290e32de553ee94294faa67f248c9ba8aa71e9a47aa749cc39230d50ae473942aae030f84b80577f9cc61562756c2ab22c53a5e47c8e969bab0de41bb8dd49e773cec8f55593a412564cb6d538d9b52369c6d0938d1241415615196d0a75f45c4bb64db19b6254a2ba7d4b326e63fecba74e87a6e6324c74353a5a74a121c9d755e9849257a2ab9c93107e255cc7f85553aa365034aa99054a6e7311488a9372abd300d41f8820f2bd151fe242947ea9c7512434c9266ac8f24c47ee8cef188a3474a59911526e63fecb2353e583b200d49f24e2d954a3cca9fdc921064208347ae4f178b663c5ab2ac92507e256bc10c82492d36467cb2a54b5a58a514a931d2632091539e71d8e3d2ba943ae6d08da32a7d45264958b7721e646d2940d6b31c6e24ba893c933224e4a04a58943ea6e74dccb928e6c9f532ddc5c0892b21e654545b08fee9bc35acc4978e37926616cc71b4f2daf463cb2b09c92b2f2e233475d56bfad7e3d0a8c5c92b21e62ddcb128b812a2a2d847f753859fde4e1272dce5b23153bb66448c8e9bdf4bec6f78eecad672494b5981852c253776a6e952d24d201cc17682dcac27584c6ee96c51241584e49596130c8a37847d4892d10ea37743eb96b31dfa248429791492ade09648759743125e1ef446a94e72cd545267d4892d11f250acb09892b1bc214bc3eb86a30c8a21d4b039149296a4a9c442892f0a1a58bc3cf93faa8571e94a155613ac26248c6ee8e2d1241584e7d4892d2c2637828dacb6123d13ea64908ddd2d8a24846ee8de11f525eac495892f236a538a7d4cddd2d6624844918fa9031a3ab26eed6b3030a3784490904d1bba5dfc4908ddd056e3ad4b59577f925a584c08d86992c260c7c15b892b110e1f5cb67830b125e421c1e5867f11aa41c4bbf8e93267d37764958de111f237746f096b3209a5ae426494e3125d5ae649187d71e325ae408e92609bbb24b46ee8e4f125e1aacb0388870fae1ee433f88d52d5e500cbbf933f284a5292793d1e5238e492aaf9ce892be53786b5981851bc14e1691f97409bc35acc6f08921209a53b49c28f2704be42d29c2d04d2d6637849c2892f1eca31e483d84c91f5a24b461790e3263247dc5938b2f2c764794a63924b12425b14622955d26e63d2c901920727a63fec15b8cad19fe34746de8d491e7e33b40de8117201a05ccad497832c6a3134a688c389e7f24ac322892d0d3226842648efd06ae))) (q (q (ReplayFast.packedGroup 6 0x4fee2429677031a063c0ec8117056e0c7c01a95af2b764fec9dd926d26e2539405396f6a2bb4b14981568f9dc6076408b82b7006a0fc4b47915cab2f1aac3dc88f9056e0c7c22595971dc60adc18f8e69282250e485f93f2ab2f24b443a90bf21021caca1c811d0f365044a0f91792b2e50229f9d67508f64fca85fc6ab11f221d483190bf21013a164978e371d0a1214b62517f852a0a34188560b9256143432285a50f8a551caf2935b2c164a949278ec71db249fc8bf4e85924a24bc71b8e85255624aa742c925125e38dc9558e8526861f7c4978e3716ee2c549ea9783124a24bc742892d209e38dabc1caa523f647945b094c716d6439c24297829d0b24bc71b8925255624bc71b848526861f8c3f0892f1d0a537c6ff914f260e0c7c4978e37056e0c3c9a187df2532249419f95b3015e02c4816900d19da05c40ba8ee32ba224f28a7d2812a8d3a1663c90e3188a43cca778e85164e5ddc5bb9201229e30bc5539407124a4c64597963b23ca531c903920f1ff6248c6449375125e38dc9a187df1a9232b468e8a951c723d34b798c9324320764aa1918b16c230e48c38c7d29e6323c72e95252be1453e4978e37090a249401a869926861f8c3f087df125e38dc15b831f25d6453ca058ced1eaa537c322901703b237fca0095a52d464c1c935915d08b240b47e5952d25ba579406a90cf20a641a27aac92f1c6e24948278922a8171f7cb504e85925e38dc4928e85164e169418f892f1c6e0adc246830f210e502c9a18857109e23bc47287e30fc24a647aa892f1c6e2494955892f2b521914a05831f1c6e0adc246830f210e4d0c42b884f262a1f8c3f094df2eee169487988ef11ca1f7c6a4929919fe2ddc92c920129625de49df8ced202e24bc286864521c60c7ca778e37056e0c3c8438cad18f2249498c8d1d1bc247dc7da93030ab21d3c37c93f7191232749194f55925a4fd47aa94df0c8a143480b94012ef23db483a92d50bf217cc842867124fe1324bbf93029eab24bc71b892d124a413c4914e85a55624aa80bc92f1c6e0adc75a55a9925e38dc49292ab154e501c4929319165e58ec8f29777240612344918c892816438c2d2831f125e53bc71b82b7061e421c9a18857109e23bc47287df1a9232b463c8cff1a3a37849818e9b0df21bdc37e86fb2da256a49f4904f0c4659dc30e9017246633b440388031d0954061b79500a6874d0c4978e37090a5b12b04c3f1291658247aa4f2d9bba54b479654c587e25312a05c92f1c6e1234b625343925e38dc2429342aceb24b415b926707e259d4b47824927765aeca055343925e38dc49292ab26855d8e49793f51c6d4d0e9a1892d162a4f5449794ef1c6e0adc18f8925263224ac5bb85a5061e4bac8438249049e5d8cb7e892f1c6e4d0c496904f12495bf64918aa50c8a14348fd91e5298e2c9ca2e962521ce5e0cb7e88cd1dca1cc439791ad1bc23cc42fc85f3223251ecb4b856927915e0e618892d27e633b4b708b1523f624bca778b6116d62e046a490f3195a249498c8d1d164e51748058c892f05595612482b7089659d4b4796bb2ca95e0e63c93d31ff6311461c8c4d2f055d8e15b905711565d8abc1cc7926e65e0cba794e72c694d0e4978e37124a4aac9a18b1527aa3d2ca77963d260e47949018b271112220496290e3188a32b44978c79124a4c6468e892b16ee531c8798dbd1a925644676902d154a5174b1290e7170248149078ffb2d0e53bcb1e9307124a24bc9a1892b1b7a4b1444088892b2233b481689230a1a191418f8e37056e0c3c84392eb0b4a21d401a826f221a4ccc829926b1eb23f2c8d88ea12de9443618f8925022e07648be910d28225502b43cc2f2de6402c61c918719125e0a805d00b2a2940b649794ef1c6e352458a93d523ca531c7a5920321c631146568c791a3a3224816892f1c6e413c492502d985e481c9078ffb205a53449258c3926e6461cbc1502dacee2492ac8c92f29de38dc22582b7125636f4b5194d118f22c549ea930723ca531c92593731e96480c90294b31ff6322464992191fba35242d28cad124a347497596a1185e30e48c38c7d29e6323ca468ef12b2251ac650902d2d0e32242258b1527aa3d2c98391e524060adc63c8d1d1a925a8cb5094d1249630bc90294b326e630e47fd8c93230e486463e94f3191e5234778959128d6328464d8c9d28c20bac9cd8e3d1da656fc824976d238237acb9481191bfa3c7485196d2ad0f5a1c491502d8c6a18dc94b4dbd9b7a5bf42ce859f1f8d4e6e64e8c9b26a640aa9a1c92f1c6e249495594ef2c7a4b144408889164e24bc71b82b72b4a534463c9307162a4f548f294c724964dcc7a59203240a52cc7fd9343125e38dc15b95a529a222ac6a488b7162a32b49df8c89192648649cd96a125d54e6e49794ef1c6e24944958efd18f24c6468e8c2f1872461c63e94f3191e5234778959128d64e6c6509741252e17cc31f8f6d0a1a248c5539375152a45229a1cced12563bf44558d49116e22c482b869910ea32b418f89251a3a0c3c975908726860adc18f833f19125e0c8c38c39185e00d4816826b04de09b47d096d11bae4c8408a93ff2f46379a9a1c9230c8a3784aa391190a564d0c78996eeae9f31e49b98cff2f0658d487593e92b525d3a88cc9230a1a44627d0c26d1f415bbe7d396ef1d12) (ReplayFast.packedGroup 6 0x42fc4928de10a5e0764322892f0a1a1ef471b95bb2f1e12149404de1925e38dc2429763048a24bc71b9143125642fc3228de12afa0c844929231061a4bb47bc90b3210e1c6c76794df2232403c2d2803511760764b4c9696a17f24bcbb18e37124612144978e37048a0c84492923128e60b04b8a5763925e249471b92ab2ec6450c49794ef20be249449590bf2956191428687c51e620764aed9143125e53bc82f9763125642fc86585a50c8a0c8449281d9006a3af4add87c50a1a22ec78395f70af21f8caa691b10bc24ab4b7a4f07a0be52ac79887c50a1a19142d288bb2f1e446429594df0ad2416c2bc8f07210246c431b886f2491576e49688750d32218cbb787e30a56132cb46978f1df642a2865c645124a0764add892f0f8a143471b80c5015a12146f085590a5e537c76790caa17f24bc8a190ef217e24b48718c45152a47dc7a58b77125643cc90089252632555cb1d91e52f3a30bc903920f29de5d8c5938f4d2c4a439caae909317022d847f795151872461cac992152bb632b44919375154e51f46a48d1d1912324c9a28c7f2e422c548f450bf925e38dc24294ef228624bc495905f217e24ac492892f29de38dc8a197632bb6413c49150bfa17e51d47c694ef125e450c49590bf28ea1c4c9298e37124a248c6f095af06425d8ca2f905b21024d4408b81d92e2a0924950545f91022224a3a871324a61ee4a2f85a5117638c42998edd1c3a464c0ec879d1ef6432478a9003118647fc8d887fd1012420285fc925125e38dc8278922abb7417caed94750fc642fabb1c925125e38dcbb192ab125545d66a48cff1912324cb1393bf19d95d8e4978e37124a4aacbb19143125e1f142868645295612346f094ef1366417c45d89251c6e54cc8ba892d10ea42c418f848d11f238dc15b830f2a661f1428686450b4a23bc47289b320be22ec05680af016245e4a0882d32de24a3c99285591dea4504b1e8ef911023d4ca7a8f12a16342c4b3091190c3215e47318e431d493c4e7898fa6a2eb12344978e372a660c7c3e294ab1bc223bc47289b320be24948ba892511f224bc8278e36a2eb42c4b3091192de218642bc941122ea15948bc518ba632462abb1c631091a248c4978e370b4a37844d991431dea5d8c54a91f7124a4c64aab963b23ca2c9c7a6962521ca3d2c90190e7240a1234a7788f9124632249c6892f1c6e53b4a99831f0b4a32b44798d49136631148a190ef117633fc68e96bd258a58f4433892d18625e447d493d32aba30e499282192122554c849958f19da585ab5ec92f22865af4a778e37124612348e195330b4a378447c88e5136622ec49296491db2413c30e892d26a643ec43a866720f23b2496494310f52400c7c35649924a248c9c696489deb5af424691c32a660c7c45d905b109e3bd49818e9b1df6397c73d8ec91eea43ec0628ef6ac93045cb245143924a24bc71b914320aa4a647428dcf0a5e4eb4203831f124a24bc71b86450a1a07646ff90ed2142388c492852f1bfe1914497850d21da07647a48e369c47447c952924f1c46582a8a1d2ab1255388ea0c8ec69e9307cc24297a91e92388a82ac925125e38dc82a85a5255624aa82ace8529de23e43558dcf0a5e24bc3de93ad080e24949188e37056e0c7c82a9143125654047e08925275a48c449794ef1c6e0c7c7428dcf20aa450c495950111f2101c15b82452b1207b4b8d4fc1925a21d485f88631f82142408e91cf2235450ea7788f90a5e2494497954703b237fc7e0928126a221d418392a0a0ab3a14a7788f91b9e24bc3de8925275a48c418f8e372f0a41540ec892d10ea42fc7e094a72822450a6e7ce851b9e1f8c3f09425124a4eb4491892f1c6e4a649fc89d324625e142d28047080e23e415b831f20aa24b479e90a1204e088cb2d859f1e6250ec766850b223a4eaca0897391c12507c07c9033082e388ab2dc9231e7a53bc4978e37124a23e42d29055125a50ac355804724620c7c8c9965b03b207cc44086d5111245547a48e0b1f5e3be48c64f3d822e24928c6d4f5127e1e7c8c690f91fca3bec9a48f5ca0ab4e34918803520aa04540ec8f3ca75f5d847614dcf925e53bc71b8925275a48c449197850b4a4e3402384071d0a0adc18f87b91b9e045c4924dcfa1424154496963d217e1b8476685310e56142c88e926d204e50441118e091b9e40ca82ac407048a41549d753ad925e38dc49292ab2759450e28686450a5e450aac4c035063e562408a908103b245da9d6d3ad125653bc74289250a5e0764497850d0c8a16943dc831f1c6e12146f095472f1e450cb3b93fb21525044037818d125a3bec01494a71d8642fc76887e32d194eb64918e8529de23e4492892f1c6e4fec49693ad125e53bc71b89251d0a248c9fd8c79154e501c98c8b27165e58ec8f294c7152a3d34b1290e72eee2ddc49590f3240248148c594b31ff64dcc9c681d92a86546c9ba85a526ce352467f8d1d248e31e45539407124a4c6474294ef11f22c9c597963b23ca531c54a8f4d2c4a439cbbb8b77125643cc9009205125e38dc24289232cee462ca598ffb26e60764aa18de1037a045c9ba85a526ce3524355831f1a3a3b8c9df8c8908b2324c90c8b152b2e59d48a488031876461c63e8c8f2d1e5d047438fb927d2426437d915ca48f33b458a914918765bacba08c7d248d)) (q (ReplayFast.packedGroup 6 0x5b3c91897149f27249449196cf067648c418482552e295b3eb5196cf299232b45b08c8916ee2a9ca038f4b125643cc9008c2f162a47ec8f294c7240e438c622920f1a3a249498c8e3712623f7467f892326ea24bc8778cef16d6439c7c9955d1872424c8c392132b264bfc6499221194a5234a178d051a2a3fb48038fd521fa3ca49968cf328d632846478c7f2e822a5459391e8ae57101cb9556a39246413c4924def925623546f751e187be49748f054d79a9232b4644922aad9f23bc472848d12561694a64892f063e0adcb6296cf29ae421cb5188d50cfe5e52b51c48d2d8a438c62282b71c6e24c422588f316ee2a9ca038f4b125643cc90094c9195a24bcb518b27165e4b4c8f28f27298e481490794991d6a06345b08c2f1b722dac68e8b812746545454a933eaf2b41c4a6c97952f264bec37b86f91f0a178c928863f1be65b247ab54c99c6e24c415b94c9125a5d944928931125a0864225926707e24fc26eac2171ba95326aaa94c89bef37dc8e04e119c22508abd4c923017a01cc8098dd1276d532649794c9110e1a64bd4892525561f147c5892b0b4a2354ae157a99c6e24c41ab94c9110e5ea422582b7063e248c4928ee32226470c835845b23a236e490d90ff1fd611ec9ac51c39246121449794c9125616944928e3712620d5c44386992f52112c18f96cf23865304838904d0dfa4becb6890bb1dde4c2cb8c93bea9931214a64502380e6408c17893b6a0cf1f1434c93151f063fc476b935128a6419ca5191daa9db24c483591131dc60d5c225831f1246474490d9358aa33530c1d2521baed607e408e900d243600ecbb4535992464744498906b22260d5c225921b2ed24d648d596d12a863ec46da8e1503c2546290dc93101ce486c1d9979b1d85496698a9258a993532449592ab1249532671b893106ae532449291130d32112c15b831f125e4d94a7696d52566389478c83d724f65d14491864520ea4b54b02885520155816491864525aa41d4286831f056e38941ef86992c0a076426495c127b63b2442586df1df63a8c8cb54eda9da4aac492500ba62a419aba2c93107be0c7c9c68f6b2e8a5d8492e54ed9a3a47dc7a58b151e8647949018e3712620d5c225892f056e4d9487994c9124a444c98c90e30d323114bd48b77298e53b42ce859f164e47b4b128b8121ce4814907900b1f8e56cc32287c50a1a43848d685fb23823e9ca6f8677226d53b68fb8b151e864794a638d1d1c6e24c41ab844b125e0adc9b294c9124a444c34c97a9063e53b4b5095b30c8a076428690e1235a17ec8e092c31f4e186c98e924f2bc94b0e0ec911312620d5c22582b7063e4b0c08b8dc52102392c9a88dbb27b608449de964ea9bf24bc28686450b3e16747e394df1f99402e498844b056e32b4b51900b2bfa4aee61793a2ab670c7c15b830f29da2a548fb8b151e864794a638b771e96480c87989311dc63f741ab8cff21c631142258c79195a33bc4918aa72ad24dd4ad9833f257638e48c59211191259545c092052de64454b3c8c2f2416324c8498c392432461c97f8c7d244253cc647948d285e341468a8fed200e3f5487e8f29265a33cca358ca11936327416482ef22f202fc9c183e91ddd5a867a591e5240624c422582b7195a5a8cb5094d11e4e30bc90293d327454fc69f893baaf535ea4479848d1c6e24c422582b72d8a53b48c797a911e6123471b8931056e0c7c497869906ae56dca64830f210e41c431192faa31f24b4bb293bb049e463ca3c8ddf23720e648b357a991e6123471b893108960adc1ab96a3124a5ea4496927307e23acabd4c48d2d8a123471b893111e60d5cadb93bf296224bca6497a920ea249449586450a1a3db42fd91c12b7e444c97c92d52b3e43cc5bb8a9523ee3d2c90082b708965a8cafe8c2f263232247ee8cff1a9226cc18f8c79195a33bc34c8fa7154a3bfcb1d91e522963c9c90396f327a6324c7fd96271a3a214cae096049f4f24bc3e2892b0c8a4b5483a831f2d9e02c4bb48ed324b24b347d355fd92620d5c15b95fd2bd95ea624688f3152a248c5538b151c6e24c41ab95b716ee3d0c9ba8f4717020adc9ea91e5229624ac8798f4b2402112cb518f27240a5b1462294ed195a24bc871920f2bfa30bc0dc81c103e65ea40c68b611b723cec68e9515274557f6498844b043209bcafe8de89c6f24944978e3725565d8ab03ceff2c7549c61489270ac1300d4b045763aec624acb038925217e53bcab386a30f1a52840ec892d272200d47ac5567925e53bca248e37056e559aa77c92f217e38dc2429763125e53bc71b96b3125616942868645250e44c415b831f124a5b14ba8852f1f3a5c5ca395131a2621f5c44387c52c5621cc83e50bf925e42fc71b82b728921aacab350bf924a248ca779763125e38dc85f8047090a51ca85fc92f1c6e121485f54739c6e0adc18f892b2c0e16943eb96c528e65eac47c9629125a4a9c96288851d2e3a3ca15859f284a3cc4a1d91810f6656f285fc92f2ec619fc4438e372d66470c3735763925e38dc2429763217e24b449791432d5237b4a768e36aec724bc71b8923090a5d8c6f6892f2e8638da6f6cded217e24b449791432d525d8c71b84852d8937b64978e37090a248cbb18255124a48c449797151c6d42be85784071bda03cc81850bf924a24bc71b92ab1256) (q (ReplayFast.packedGroup 6 0x4dd46568cef152a4e34aab96bf23ca4f2c9019669125a30bc8718f4d240e483c7a896251ff65bcc5c093fd18fa461c61c8c892cee55d4a8a8b6123d53d365938f4cacd324c49c6904904320fc4ad7916b1ec259a4ad78931271a41241f8821922d63d8418f9573207a1144227976929ca01bcbb097390182030c8375105a20a3ffc8439156a6730ae499c54e5a7765392b3bd2d92bc5568e1d490d9209206e4a7c562392464c0471b8931124a561c08b81d92c46248c7b0935d00820c0417d95a32ced588eb1193b52221588e71b893126022494ac389232672588c9808e3712625a8c49985b311e624bc4669489224624948798d47162a248c99c81d9022e24c4ac381f9152a550cadc958503b2045c18f82192a5e00d41f893bb253653949ed558598f2438c6228aa7280e3d2caab96bf23ca480c49193751e8e43946179207241e3fec68e89311fba32b46778b612b0a3cd4b79921525fe4f5ca17948d194a32246495623925a4eec9334e2983b2045c10b82112ed638a4a2551239246504cb2f94270676011c891972b25320d6ca7f9622a6035a8c49988f30b6624bc49588cd2602191428691ad282a56343f4905d204a5b1c2e587311e62573aa0ac92f2d4624ac9808933119a16cc2868645235a505449988cd11e616cc15d972f2d6e525490f859f0b965192a0ac5fb282a3be4a44831f11e638dc4988ee525da06fc0e281c3124a48a69a68407063e24cc91891c1279a474c761806f24524edc6e88ec7042e5ce47c492991f9d5ade49988cd11e616cc15d972f292a487c2e893c6acd34a6494d958b233d3b9671b89311dca24bc49596a312664c043e288cd0b66143432291ad11e61a6492c966910a221547e785cb2d6e456c4925669925e5a8c499930123ee24ac46685b30c8a2c9c59796bf23ca531c8798b771e96480428691ad0bf659a4a448c791a8e32b471b8931124a2c5498c91c123da56fc64494c89dcb24b4492969103b2475c9335301925e5a8c495831f1266233447985b312464c043f4905d204a53fc3988f311dca0cecaf08e05225d4c06491892f2d4624ac49988cd11e616cc71b8931260224b410c929d080e0cec023934d2d160914aaf82b92e5e45c4a70929903e63fdc7b593cf1be94a76644929c9dcb5a8c49789330fd216cc479902520ba1cc479888cd29fe563445288a729120c7c71b8ee51c6a3a2cba3892522b6464aba3c93311e63f0c34c8e8b1c4a41c271ac9330fd223cc812905d0e623cc446694ff12624a4c4968e35043252b46eb9747209245bc8b683cd1f96541492d529da60224b471b8931253a2a9c71b8931125e5a8c4959489260224b4491952f16c25b8461893751266351c656964724ce00d40ec82492a71591ea0391f9298e24ac8798b7711e624bc58991fb16d62e0487396472a2a2a5479d529d86aa100494e553992620fc49c68f5f2a8654e2b23cd1d18f24f4c7fd8c4512623f7467f8cef26e6591c61c93fd19363274a308c4d29714c0667f892b21e62ddc55394071e9648044919375125e5a8ca448c791266233447985b31a8e32b471b8cef1262322498084070676011ca9181f31fee3ebc9f780bf124a4c649c593892f32541c68e85fb185e2a548e095572d7e4b648f294c7240e2c54ab48f471702439c9e98ffb24264bfca9f8f2f187254545b08feeaa0f24c410c83f12a0e5a2a980cc89125643cc5bb8aa7280e3d2c9008923125e5a8ca448c791a8e24cc6568e3712624c0424481c5037606fc4929319162a392c8fd95b923ca531cab494c8a603322458a9569125e5a8c4959489124607cc492811703b238dc4988e4b2b722a9ca038b1523f6479498093191266438c62290f316ee3d2c900831f18f223cc6a38cad2c4a2e048739205241e3fec9aa835508020f7ca1696f324564f14a708eeea99324ac8798b772c4a2e0487392052c8e54545b08feeab731a6464d8c9d28c24b649f482eb02de1becbb6900d258a56e29aacd471266591ca8a8b611fdd5ad66a389332c8e5c0c5b08b6aa02b20ac4169014ad475a8c9558924acaf249422d83572cae5b54130825f07625ad2aa5c2c308b60d5cb2b954b06f64d52b62d1e11a395a8eb5196c52992544c49553af863e4d349d756c5890a5b14827892d125e5a8ca648e3712623f9c827892d0d3224bcb5187c51c6e24c4492892b0a1a19142d294c92962567c7b6907529b24ab492c85f90bf6530c93f92c51112220436f91c12e520ec47d397a69fcf4efc34c87c51256143432285a529563f9cb09859f0a56132c96857a7925a1a643e2892b0a1a5e9c9679116a09f121449594c9125e5a8ca5586450a1a1f148278e491fce2494190926f0f8a24ac28686450b4a52c47b692ad2dea5a5a937ce37277e24c2724c59f0a561abc724504fa09e2492b51d6a3124624b48278924ad475a8c71b947f12614d561bf935524de4972b51c923124a5a8c918833b03e6045c0ec96a6ad47121449296a3124638dc49896d504be5482b51cb77154e501c7a5892b21e64804b518c2f162a47ec8f294c7240e438c622920f124a4c64a64892f1f2657d449190ef195a38dc6778d1d152a55a471c918b2aba30e484991872b26485497f8cad274a5d0449590f316ee248c9ba8aa7164e46d27c9c485124638dc49889251f265b5412f95209f2724944918f930582) (ReplayFast.packedGroup 6 0x248c4928d1d022e07647259435124a045c71b893103b2392c49181f32d4623e449795b921c624c4644892303e624940ec8117188a24cc58a93d5154e47ec8f292031fba33fc63c8cef28fe121486a94c7277e5344925845926e6445490297252d1e4b848498c2f24263f62a1ad57312593f6661c921d230e488463e9105191e3f54b838fd8a94b52947c256d9adb244ea7f1c67f1fc5401e8038fd49cdf44147375607a24e3d029ccd1fb2732581a6cdc3a701e6366a878c07305e23f826cdcec705d6508aa69d1051a2a39be7378f409c5f48947175443a886449ab0cd42f2c3139be7f691269fb33f648935223a5c2488aaacd55923e5401e8038fdd285d45ce63e91f3191e3fb4a368d1519e645cab92cc45241e5c949e952b1952a3d1aa9ecc2f125a4c245b596412de6485c90092ff18fa48848c391f118723f54a9e91f3256239bc7f692d929a5480690b8c8f25fe4804911d221291a47c4abd8fd51a2a488a722d2212af638be8f88d151e82488e7f691f29ff332847fc4fd79fae341aa17d42f244545cea178d069b87325465352179926485a900cc93194d3d2e7a59200aeef5ddc90051fda3fa4802901cf4b240547c66a391f0a3e7351c8f951059a9247c28facd4923e9449e6a491f2a23b504488e5175a2ea24caa8bd517224d51bea379104a1a7434c6e15563aac63b127e9c48d1fa540a68149172a3af475c490513da27a24929f2c11727c94efe9df8932a6cf16ac9b34e1b88f6386a7a9cf5312553ec61ef8fb09c6338c4717570188e25c02aadd55b126538fe71f8e449b2f365c6cd50f5a1ea4dca7a3cf431e8d535e622892d21c630bc7a5892b21e62ddc9008f37241e47947fd94c72c825bcca6b52af9bae4abc8785609924a0914b0456a3ad4650d4980892f126616cc479905d0e621fa48128e3712622494a719615273d50d671b8931286a555c01f8407260203f418f934d03da4f3c7844f5d924a48c40178f5d03b2392a7aec31f022a07647ae5557a86a101caab93012d4624cc4798e37126224bc0f693af287e525c38b94932d2652aca5891cb1dd243641129482a75f4c040f6892f286a101c07e96a3126623cc2d98e3712620c7c9a693cf124a48c4ac3944b2b564bf49d78f6124724abc037847f08f248a49db90491c5637ec0cb81991c325374b9883a32a6a45341f4828522c54f3e9e781c505724bb2a1ace37126224940ec94351b42368c6d2931ca86b4c04aab94352d4624cc497871711e63e6ca498e3712625a4ca4b94b10fea52acb468efb03da24940ec943f01fa045c951816f22fb0c7c6e68f8305aa45f2a1ac925286a4c040f6811703b236c2a1ad435124a38dc498831f18f224bcaab93012d4624cc47985b31a8e07b408b81d92c2a3474aa29299243e2c548fb8f4b1e864794901892d21c630bc98c8c4512623f7467f8cad19de2c9c8f6962521ca481c9078ffb1ea24c6449787c519fe32b449890f30c8a14346cf9049203e03f48e091092132066ca8c96dca03f2d84644901f1e6a59da7a8cb791ea22e04b7993fd18fa461c61c8e2d2bc64c64aba9440abc74b6464495e2aa8b47dc7a58931126623cc4968b151e864794901958b03b2045c0f690e3185e538c18f8c7926321f146228fdd19fe351c6568cef1a3a2c9c8f6962521ca481c9078ffb2a8a521ca71893311e6562c0ec811703da0c7c3e280fd119a4ee48cd94ff0e623cc493188612e7e05bc96292cd277a450494d8ecb005201049c38e6727b645ec88c954728223b64a75861b235d521e7a896f327fa31f48c38c391c5a521ca4594b52131551649690e3188a47dc7a58f4323ca480c617931912662c9c8f6962521ca481c9078ffb1a3a045c0f689311fba33fc4798d4719de5514499811703da03f447993b923361cc47989263210221840b79351259a3e0c777924f223155167a896f327fa31f48c38c392a8a4d449bb97672afe3e0c6d48ed4aa8b2a5481e8eef2a8a2a948218f329b3f4e349279018ac2b561c1aa9614a90f31e465692d9290d38b654a9043271a38b2b0ac4892c2a367c8f05435ad464c04aab89251c6e24c410c83f1006a0c7c07e893311e616cc4979587022e0764a1a93db2eae3d64a458f5f23ae0ec4b398dc11c0252b494c921f278e3b2ca7254ad926616cc71b8931125e3f3ca56943306b25cbc6f194b102b60e8aa56c9330b663f3ca5691d4aaaf5a8c49988f30b6624bc491955711921fa482e902529fe1cc418f8f311f4a0cecaf08e05110e21827d2d6a3125e24ccaab87e90b6623cc812905d0e620c7c46494ff1c6e24c4ac59301124607e4443867f124a5c64a71939f220a3e947198e2520e2535437e96d11d8e085c84d5557a602248c0fc8e37126203f449295572826597ca13840722aa48c4824929b075255840cb9726aaaf38dc4989557124a36946d18da1276b076498e5211863e538c90895190de141de1599076aaaf248c4929557276a046c98081d92221555e4978e3712624c04b51893311e6555ca4b87172d2652c449296231246076449880fd25ae07e418f938d2672568c8248e29080a59e4228844f27b24d82b72c9312ae6114422782d52dc9555e4929623260238dcb51893311e616cc6a39557125d467e94c929b2b160ae48cf555798f23474622931916f203f44988fdd19fe2a9ca038f4b1246))))) (q (q (q (ReplayFast.packedGroup 6 0x2324b8c973b207a444c7b5942103f259d26d3ce37126224cc22589232df6249418f82b7022e07648df8e4b073a369ab3ace3712622494771892b0b4a5bec49790bb03f64becb3a56fb924a5a8c71b8931125e5bec29792a525320d541ab899506b60d6449988f90e5216cc89291292772229ca5880fd203a101caca83a30d4645a4111831f246249d47ae8ec724d2467c07383772d3604748308f171d5e441a80ec92f2df65a8c2978e3712624a941ab893306aa23e439493b9253244a42d9835b0f7a249418f86ab203a49ec9548f17022e07640f694950b3a167cabf92c526ee514c9a586bb291644f49a79445042e1d64a9b9387233d55fe71b8931124a5a8cb7d92a506aa0c7c1ad835712661aac297892f11f216cc93d92992552525439493b903da19040ec811701fa44a4a5889950f7a0e8cabf8f09298605dc934934f1f1e085c2b3919f1b5a42a2757ceaf1f7d49ee49692670432093c8cf52a98d5624cc3949129118e45a495452a5924a38dc49892a52d4624bc47c927b0b660c7c9a6923121c203f47ae906b022e07b4ac3944b25fa52547b0806f230648a40cb972aa4eb3d84a6d506ba4624d3420382b7289a116c83592752c9648dc6d950e1ad4623e4b7d8e3712624a94497927b0e520c7c2d984070a5e24ac9dc88cd0c8a1434aa182b721c24f0489c94c321e24c3a93dc9251c6e24c4952928d926648c4242928ca54b249471b8931254a0f7c93d96151b42369489e5615a54a38dc49889252c2a5becb51976d11ee24bc394852f223e4ee2952c9251c6e24c49528da11b4636949da52a5925e5becb51852f2eda23dc39492a5277203f435587bd063e16cc4928e371262045c0ec81ed2b0e5254824906720ae562c9f083a920664b14a6186e71c6241349e38ee9201a5044867959d028a3ef2833c9311fe20fc4833892ca92b01cca6d93871ec1419e497906701fa24c47c19049238242640ca83a8a0cf4b1483353b98b6624ac46686450a1a4ee4a4a91ad0fea1fdc2e885cb2b9e167c9e352a5aa8638dc498947f223d550e4928e37126207646ff8e4aa23f0adc71b893108965db42d996a3125e1ca4b7d892512562334322850d235a408c2fd91c11f055db6bb6911f124a0764aa1511f925e5a8c492831f223e24ac4998e3728fe24c288fd11f03b24a92bb6d76d1c6e249493d8401063e249471b893322265da4b05576daeda582c20292c5124a38dc499893108963b8c15b967528fe5a8c35596fb125e1ef471b893112561694322947724b1536e03994db22f1582eb5196fb063e24cc29789251c6e24c44978dff28fe0764b05576d926638dc498844b2eda25ac96296a30d565bec18f88f9124a444c49787bd2ed255cc77794f92ed63b5c49693511f624c542ce859f215a50eca5196cb0cee07cc869576d863e249471b8da7a9f2369cbb656fb924a5a8c71b8931125e248cb7d929906ae26541ad8359126623cc39493b9225224aca5880fd21be101ca1383a3044649a4baf811922a5437eb51892f1c6e24c4b7d835712661ca494c88f3277224ac07e8923124a1aac86f96fb253238dc49896a30d5624bc1ab89330e5223cc9dc892b01fa248c0fc85b3124a4e347b392c5080a4ddc830935129163b1c10b835712661ca493e919f008249dc7e2830706065ccca1a4f67924a248c71b89312df60d5c49988f32d4624bc39487b90d564e3494c831f277224ac07e81f9225252c42d9912506b226541d191412986413402086ef253601bc03e8f671b9245e49ee8e0322a23f84061892d1d8e38ac37d8ed71e3a40ac11590a505e5437e0fc8173007646ac8308fc4a86b5e8ca1156fbadf6248ca1a833b124602fc7fb5435863e5beca1a85b32d4624bc39488f71246249471b89311b4e5caca58928529f2437a6d3cda726f9437e02384071f0636ac0f99310a9f324c47778967027604f4a7c90df209201bcbcd96baadf750d471b8931124a5bec83283df24f653846d08da522794196491892520ca5a8c4979435124623dc18f85b3124a38dc9fc896b2cd224bc71b96a3124a16cc3dc8729063e23dc35593f9080a0fec9628931271a41244968fc3125a24940ec81171c6e24c4b5188f7125e1aac9c69049063e3bbc7c1967926a2259c7d894531dae05bc7f291db22be16742cf862f0fea3b3477d8e292276529449554e1ad46248c47b892f0e52249471b831f0b6649ec49883df080224bc777976920ae538484e9516a0cb02fc0ec95289f87415c228844f2b164a149ec87f50fee52c446388bf22f2509481994110f36530c3d286f11f864194b0053f991ee1ca49c693f90e5223dc08a811912624e3482490dd12624e348248eef2cf204ec09e8f5aa7f324c482490dd2edb3e0c6d5976ca1bb5384942892b29624372b7dc9251c6e444c49896fb1b42368c9da56fb9246249471b91131262112c18f976b2ed2039c1d9811703b25e6c95180292df550d649189251c6e24c4499943527f2101c77e85a52c1e24acbc2896101fa116c08c93cd21b14c4693493111d8d4fe64919435080e249471b893312620adc77192310676386c9fc97852f525d6c05f8ff6aeb7248c0238407222624c4225972b1fe23b1ca58845507d247049ec85fb2eb6404aa1ace3712622494a1a811b1266248c1ef840103b207ccb888e74a86b38dc49889330896) (ReplayFast.packedGroup 6 0x5b327ccc9331f3250fc47b94b7253224acb8f9497125a52c41ee824d0642542ca6186ab2cda217442884cb23b95b361ae892f11f25b32911d2ff244550fe49988f7287d5cee9e8973b125e369c8ad95f51c6e556c498573ba2b624bc49588d51b4e5a8c2d2973b12464f443898e37126224941ef956f2eaa1ee433f904d1ee212046ce82fd1bde5e928adc92512464f448ad8fb701fa07e42008da71c6e24c4b51892f0e265a4c47c92432a121204b2b550992663e64a849497115a4c348e588512a2e4dfca61946ea2b7369cb51892f1256522449293d11c6e24c4389969311f2456cb6652439dfa16cc2d289331256120422d92432a9646f2b66c12f2d9a5e7c49653d19b4e5a8c49793d12d5224b471b8931124a57a401a83f11bfe0c84a55871303b24aac9f2966d1d96440418395aa9bff369cb51892f27a25aa449683210f7a14bc3898e37126224ac2d294890c8a14346ff892503b20fc401a95992b764a849ed978f060e0c0c9dd8ed9042a4134264965d264a5a4c93f97792f314f4649193d1271a2492b0cccef126233fc7ee9618a7a3369c49793d12d4623e438989231f3224cc3fa8f9b284a1ee435596cd0f3624b4a66892525ae0764bb952d7ad4623e46d3892f27a23e6449987f50e263e6ca1296cd125a2494a4489230d561ee43cd94cd1c6e24c494c949729625c7c49580fd25ae41241d484052dc94f469e892ab12494f46491892527a2515471b893128ea24b46d783f1048a436c9f28ec6a8eb24bc49588d51b4e5a8ca3a85a5124623e435195ef1e623c2c43b88712bf61ecc3dd87891c8207cc8c991552bf2432449f8faf234253dc40f882110c157eeb5186a311f2369c497892b28ea57bc7988f0b10e221dc46a89230e2657ec299966f258a22140f996a31b4e1e84491833b008e24ac2d2892f22aa3c3c7d780c52f3217ccb96950f1c815156497892b11aa5a8c47c8da70e261ee4355867f28aa5abc7b891bb125a3d1449796a31b4e46ec49680351c6e24c4af495af06424a541839714a37757bc8dd53d1924a248cb51892f1b4e1c4c71b89312d264f440fc80fd08b652a42039501289a5064b2590012d764f32a54ce3712625a8c49787b927a2369c38996931246116c07e892529525b448d58db520ee0cdc19f9210a9535a8c6d38e37126224949e8892f0e265a4c47c904929521014a7653d1924624bc6d396a31c6e24c449287132d2624ac2d293d103e6248c2038e1b0676011c771892b22aa3c3c7d780bf0182030c85794b108aa3cacbcc94dd07d217ec8e49726a7a324bc6d390ef27a224b48718aa7280e2c548fd91e5298e480c617920712464dd4b518a951e8e439c9e98c452aba424c5bb8b81125643cc492931928ea23e4b668533164e478ca8a8c39189a461cb6d9215290238dc4988fdd19fe347467791492e8231fcb71921d244244147ea91271fda3454abd97071912323a9e8ce371262248c4978da72d461c4c49283f12d264f4401d90492aed4f46491892527a238dc4988923125e369cb518713124a5a4c8a08931080a59fc2259038a28307cc71b89311dc65a8c4978da70e2624ac2d296931c3659fc81c844322814f460f98e37126257a449195af27a1450671b893120920c8401a83f1228203cc76390c72666414c8818ead27b1431e01a893107e2412476390c7042a56b4a088ebd2b3a3c42756d4dd1d5959fe19089311dc65b44bb982b1055e09c40f0967ea07324c41f89038a7a3045c24293d09b4f369c71b8931125e5a8cb7d83572e7537566ea89249b4f249449796a32df65cec9558da6ae7724cc2d9973a9b4f369c495920d124a5a8c2d296fb1c6e24c4497956f2e754836b51892b241a1914497852f1b4e143487696fb11aa16948d690752d8e249471b89312b2a23e4949973b056e384473c96a3124a38dc498892b0b4a5bec49788f925265cec15b8e11271a5a8c47c920d0a5e24ac6ff96fb125e1694b9d8e3712624a4caa189251b4e565435192691d8e40843958ecc9cf339e46ec831f29b53766b7d892f0cea2494b5188f903b237fcaa186a30a1a1ef446a8e37126249a476390292546039c96280351df640fc6ec8ea32d961cacaa8520da41a2494b518da71c6e24c4b7d9457125624bc394956f27bd4836b5189252df624aca2b8117125e1ca49ef920d2871515e4998e37126224946d3956f28ad408647c893129164d44785859f2042418a850c4072141515e71b8925126224cc22582b71c225bec491892f1256369c19d96a32b2a1a8ca2b81171249515ea1c85330a62515c8318f6b1fed418e47c89251262522c9a8886b20c64b14ab18fab29d150e671b8931056e369c491833b2f5224942258e1124d250e4b5189251c6e24c46d395950d4623e4b7d948b26a23c2cb51892f0b3a167ca1d89251c6e24c46d395950d46112cb7d8ecd2042558c7f283b32cf150e60ec93169d9b249471b893129160fa407382b71dc648c418f844b008e5bec49788d50b4a5a8c76694390a1644748419029276e45e416c8ec308164f641be80ef22c9384649882171c21369eb7d892f2d4638dc4988da7283a16ccb9d947f231150764998e371262369ca3f9189adf624bcaf396a31256169428688d5231250726d3d6fb125e19fcb5186ab0f72221c3789755209a23e44928e371262248c6d387290b66)) (q (ReplayFast.packedGroup 6 0x31146178da71746249481b8aa5280e2d848fc92031e6e483c955892b21e62ddcbce9641090a045c85c818f031a4c4c85d93192d8a24bc4928da7255624acb91892d0d32121408b90b9262642eca688e93188a30bc5d190f316ee40dc552940716c247e4bce96412aba482464490e324063cdc9079093242e39bc77e8cad2032587487782b725795b1649896c52c0d5bb66568cff18f236e49228d1d2dd939be0c7818d1dfa12146568c791b720adc63e8d1d257a0d5c4988ced25fe39bab62c3572d893df67be91b0a0335c8c4968699125e4c6c3e28da7090e40644929037022e40d47e490bb1256143493293150df64ba442492e4a4cb24bcb91901924ca24b43d08713090e369c49281171f9240d485d931b295642e477e93e3259624c449588f12cfa52c49df52cb925a1a6445d88750cce4b2c82d92db2be6423280cc4871b4e40642438da728fe249408b90b8a03324ac0f68185038e045c492547fa4ca1e446d38925206e076408b9265125e4c6c3e2947f191231e4b918da717462d840c28925206e2a94a0391f9298e5904b79926511da238c4788b1529a23a4c63e8c8f1b864062a3fc93106ae112ca3f5019991231e4622892d21c630bc6d38ba321e62d840c28b7723fa3cdc9078ffb206e2a94a0391f9298e5904b79921703b2045c98c8efd125e4c6c286848719fe1f143cc82b7063e4c4c95f8f9503ea4d6cb3e9019164e52c4a34945d20223fbc676923f243a5d049109245224e599c68e957b08020d9cb898d1528fe584418a91f5088a42ac8238d111c26340c64d8ff919e559f6497850d2e9659f2a21d407164e3e7aa3fc1851dfa24bc28684870f320adc7ca936528794996932893128fe499449883572886369c243931b27ea3ae46229723125a438c6178da7174643cc5b0848727ea3f245bb91fd1e6e483c932893106ae510c656892f263606340c78925263240dc0ec91e1154a3e5468e940723f2531cb2096070e2e4e8cb858b271f3d3ae675c9532a8ff51fc49556079dfa24c41ab8cad0d3224bc95e843327465c2c5938f9ea3eb47d4b0353f5822e2492932c48724ca369c24393f52cc64fd4a218da7090e5c8c496869926363bf46e99797086610c495e892503b23e526e9cda71dfa5c8c24393f51f92510c497931b124a07647ca8dd3117624b434c873b0e7e4b2c755928f21121bd437c86f720363dd48d988c311a63a426e9d4432e4624b48718c45185e369c5d190f316c2121c9fa8fc916ee47f479b920f2636249481b8aa5280e47e4a6396412aba424c0ec8f951dfa32b434c90ef056e4af2b31d0b912494996495818524ca2492877cc452e4630bc6d38ba31f922d8481b8aa5280e47e4a6396412aba07640c7892d0cce21d445d892f21de4a644cb836724da3474014831f29a2598c6e98e932a3648248ba53f5822e2492a21d44327ea3114b91892d21c630bc6d38ba3090e510c7e4892b21e62d845bb91fd1e6e483c497931b18f21a6477e818d031e36e468e92351b4e063c0c68db91a3a3bf463c8c452e4624b48718c2f1746121ca218fc9125643cc5b08b7723fa3cdc9078ffb056e32b434c8c89125e4c6c4928b1529a240dc0ec903527aa3a4c5528f9523f231f48fd94c7191e492cb7992171b8652347788e6f257a224c93f90f4a46b48d4449933b263240dc81a8aa524fe501ca6b8b271f3d48d649884871b4e3f2449582b706ae3bf498d92bd246a3e529fac4871b4e42e4492533b856e369c7e4818f031a36e468e8b6117462c4c9ea91f9298e590495d8f432e1539be1ab843119da39ba87acc4521e949fe2868c9b193a1d2c3a48775299649fc84484c92675510e08b8924a1eb3a4c87a510599fe4894737910519da510c7a05723ae464fd449557239b4e5c8c4928117090a42e2b91cda72e463ad4497931b2c6e38fc28695930f8a3bf40c6818f124a045c0ec8035206a3e54a55905f12624a8c1ab83f102ae0c849dd92771bc64f6c7bb9774a0bf22ec82f8ec50af200d419095bb1d7a5bd48d857239b4e249408b82b72e4554cea9982b72b065e5ca9892bca1eb33fc64490f525c252347788c7d191e534a75aceb512564aac4924eb5890a3ad2a8ed51d29955b7e47688892dbd3ad6497931b0a1a3ad435595930f8a369c15b89252626045c0ec80352a563c6485c95d3217607d4a558efd031a063cb4790cf277651c4498936720b63cb4492952b006a0cb443a9351228e381c73e8e151bb93cb67968edb209a055c81d91172c66513c3cc90a90ace03542b483eb1f964adc435923b25e622241a383451dc23f6c84a893f1e3622dc75093409e5b07d4492952b006a076408b832d2152385c796963307d63cac92a92f2a19f433ca5354ab8f8a14b4265903a9d6b369c24282b71d6a47140ec8924ab27369c81b8924a8e30c849dd8314a4134824a389592ab8f424cae39471a1c651c295dccad1d6a4aec49654d39cde51b467696591fba534aa21cfdd28854c6e6d38923206e2492737cc89125e33fc6478dc3291a55ec91296811cdd449e67f96672af648948828f41224e3fb468a8d171a1a343c98d8d03078233ccadf8ff8ae770b8c174893ca9a74884a69568199fe345468b8d0d1a1e4c6c68183c12d01369e6d3892f2e7652acb5187bd0a5e4f443898e3712623e64b518e3712624f44b9d8da70a5e) (ReplayFast.packedGroup 6 0x55b4aa490870672248c99b906d27d543ae478872922515ba6b748e2ea93f24cc39488f10fd2527a900cc3926e6313490b920125fe31f4910963523e243aca738fd527d25562b40cc89125e531cb2096f3242e4bfc970948d2af6489480291f12c4a3d04b8191f31d263fb463e8c8f2d01519e59d8b3d28ce4cac0bd973aa55712146d392ab030a07b40e3811712494aae9558f772636544c49552ab924a4aac6d38925022e5c8cb848925125a4b9c4bb8d96ae47369c49281172e123ddc97389312e46369caaa87d710ea249481b931b125e045c0ec892b0a1a23547cb936d1dfa25dc9ad90bb26254d6e497892b0a1a1ef49ad52e7856e24949558da7124a045c9739708a6db24ac9b68f950b0a4e82b84c48521714b9e492931b1eee24bcb91892b11aa143418f8da7031e25dc08b92e724625c249b8915928f249c28accda7031e25dc225811725ce48c4b84937128f208448ac91910526375c93490289f2f24bc3938f969b2f3ddc49887d7065a369cb918d97125e07649d9892b11aa4c6c2868117206e55543de90b91f2a42dc77e93a11da208342c2936f2b364d6e9ad8931125e24ac46a850d251259ac9418675228a3a7cab24f77890a3ddc6d391c503b224927bbd723031a24947bb8da7124a076481b903b286e24b485a87a1125e1c4cb91818f1c4e1a8c98d81851256143477e87bd24624c4c7ca970924da4d247f28e772a3a0b449b24f77a4623dda73bce7725d2396c7828e60a16b0adc49290b512625c8c497903b27821ca494653c19c4e24940ec90b51262392c0c2892b2e4640ec98d8407063e4f0285ac2b71c4e50dc49688752076369c0c69723031e24bc0c2892b26ce1a8c98d850d0f7a101c85a8ed1044a0dbc8dc8925206e076481a8f9503ea36dc39592bf209a05748769117074214b43c7877b26da52c49d08e812ede56d4a47970107b63f9494f962ca57f369c497903b031a5c8c0c78e27216a249481a81f52636061449581d926ce0dbc11291b9257e143420394d12b6a442ca47970107b6411c8ac937b1daa40a4a58936507564d8c7108e16a9a33474a68562dac5a42a26dbce272636369c0c2892b124a07647ca9035206e42d41b79723044a3b44a1b892d10ea40ec351892f0a1a3bf43de84071b6e41340ae90ed222e0e84294852d26da52c4ba5951d27424334a758e7725d23a0485491a322761dfc7f2948f2edd36deb91840720764c6c4978da7030a24ac2868e27031a063c85a822506de24940ec903503ea4d9c8dc92bf2142534468e95b52216523c1ed904722b24dec76a902926ca0b3c9b18db701923b1aa68cc791b4e2e8c0c28b61124a40dc552940723f2531cb209437185e53447368c39162a249485a836f18f25c8c973934d22b233b454a8c891b4e061449590f316c22ddc8fe8ba3286e30bc79b9037154a501c8fc94c72c824f4c7fd9217263240ecb918e27125e4d9c59390a125f23c048a492452dd631f46478dc3243a449a70bce17053542d6b9190b5246224929e0c92f06ae112c9b293c12272530c87890491b3550de0c6818f286e5c8a713c117124946e622a91b91c4e40ca81dd5552e4724bcb91892d0d324c6c3e2903b20e2369c2428925022e4c4c95590b921763bf497d503b9b4e249408b903b12625e7424197132da95e76bce892f2e161c4c63c8c452e4624b48718c2f1b4e2e8ca2c8729207624c41ab844b237e116c49590f3124a40dc552940716ee3d2c79b920f1ff64c6c67787272632406434c8c891a3a40d4a5595eb24fe2c9c9098b15260e51748f2914b2c4a5904b8196f31d264b8463e921d191e5c1cb0c503bae46406449789252f3a40ecb8557a3af464a8a81dc92d10ea5164393872b1b4e076481b869926361f14242931325561e4c3be91c5217652ac495903b2c5e3bf482d850d099215e47f4857f2d5a4b7c84085f725c640241b38f7c9fd33bf47f48f5325bd5c2e6d38925022e5c2cb91892d1b4e2494bce9019206a07b481b892b263624bcb6f850d295642ec34c87c51dfa25dca2187a12c6e52049658931277e52c47b68ebb219a50f42fc84c910e25e9ab85c4852171510e6d3892f2e4624b4492979d203240d40f6892b26364c6481b8aa528865c2c6228c2f21e6501c8f291c724965574749920918f231f46448c8f1b861a6418f90e317462ddc7a58f37241e571c90b8b61031e06344bb8efd03ea045c95f81d919fe0adc58a969f247e5d0492296671de2444c68e840106ce4784b899611126233b418a951126ce55eca1e922526ca11148238e131c2e326ca94924d1ff2546ca5d5113acce0adc98d831f1b4e25dc77e903503da24ac0ec8117206e24bc3e2911303da24ac4968699125e4d9c43a9127287a33b4a5893bea22724c4889961906ae392ca6d8ec7084e4cdc82480f32a3152ee6798d151a0652ec8fa569f96ee5a7c7f7543d925e07b4495850d217624b43e2951d287a433480d92e90f0643e2bcecda7124a40dc5529407022e4c6467f9723125a1a648718c2f188a3224497931b174632b4242931321724aac5b08efd031a063c4958b7723f243cc901979d1e6e5904907955d21262c54a688e932412485cb6282c524fe4b84a468ef1164e51747f7923f2e8231fc647946d2cb24894b769797220a36e468e5105890a32b4497910525755b16b91892d21c6))) (q (q (ReplayFast.packedGroup 6 0xc7c49985ab006a091449790d7119a24c41f88219298a467c14490e92abe53ea85ccc792892101c9558933125616ac8798b771b4e249408b8ba3091a23c49c78cad12462a9418f9313217248c4a0393e72ba65aac97690bb1e96379407c8ddf16c224bc64491f9119a4d5c2869305298e415c45594cb2c8224c467785fb240a5ccc9c4910f238255b468e9665048a30bc9e98ffb24264bfc722948d25c239b4b81939916d55126955892b289252244975449925651247799133255624cc3f4892525d6423ca4f892ea11f4aac499892b1196423c498971919de16aca7f81d9022e32b4b878d1d1c96522c64492d91fad44ce95589330fd244cc45693792b96521424694bf2b0144ce4928035255624cc46587e90b560cb49759133211e53fc82b941727ba24c4164971927ca5314bc68e7ca5d7249495589331b4e1234478938f25d624bc49194bf1fc53bce955892b1de652244974ef392564aac4998ef31b7624c49b3892ea4cf4f545b091f89b7724ac7798da7124a045c0ec8e4b125e36ec955944924ce47ec6448fdd18f22c5467f8ba32daa52ac68e847908fe2d848718c4527aa3c349078ffb23ca531cb2096f3242e24cc49585ab11e2435c6778b6b2e063a4c63e8c8f1b86487491091f11faa47cc7f68d152af65c1ca309667164e47b26ddd2ab126623c4394831f119a16ac94293312532435c49283f1043236ec18294aa9de751249558933125616ac779893111565b8486b892eadc324cc24692eb125e52fc9ab4ef3a55624cc49585ab1de624bc86b8cef18f22494a24926721c631148798b77162a4f547a58da717465b846178f37241e3fecb6a8d1d1fba32b467f91fb23ca531cb2092012e062d845b556e19b4e2e8c58a93d516c247e4a63964118f22494a24926721c6311495589332dc2483c7fd892b0b563bcc8758cef022e4f94b6a8d1d03b2392c7ee8cad19fe322496c921325fe48848f88fd523e63fb468a957b291a4b849b997031e862daa779c9252892499ca71831f1b4e4aac499892b0b56076408b848d271e4c4cb9992eb1de64dac4978923217607d4a5f82b9210e479c466850d260a4b8c80d935725365684a8e978b20ae22ac9748849288e5b62a55c9251b4e52ac98956d589125b52a24c925255624cca2492d512561fa4465908f12625c642d5913319de572ca7f912903b2045cb488e4b291624bc644949f278a4b646568fd798f224b48718c45185e369c5d1892b21e62ddc58a93d51e963cdc9078ffb24264bfc955930723ca531cb2096f325c252349dd97031d263f5a9ddd30716c22daab48c31f27ba01bcb4893baa8934aac4959449291224baa24d2d5255624cc49585ab289224c486b892ea3f72c547a15449a89247ec49592ab12664b542d590d7125d47ee67791fb060e32b46d38c79125a438c6228c2f174624ac8798b7725560f4c59397771e6e483c7fd8fdd1a3a33fc96a8925263247dc7cf91e5298e5904900970316c22daaa24c92503b247ec23c847f12564b54a2491d6a1d74aac86b892ea3af08641f8832d23ad512695589330b56435c49751fba55624ac8fd9489125d47ee6d38925262624ac8fd94ab125d47ee63c8da7174624949c78aa5280e2c548fd91e5298e590478693132176248c96a9449255632b4875892d2de65c9463c8ffb126624ac2d5892f1912435c466850d260a24c497191ad2f1617ec8e095bf25c25ad2875cda7174624949c78aa5280e2c548fd91e5298e590496a824d21d552ae6d38925271e248c95589330b56076408b88cd0a1a4cc49af94ab29961fd43fb85d126de4f1ab5ad213126624ac2d590d719de487446696b5291a214472293c52251475e8eb944722d543ae95589332dc2249401a8da7262642ec9c78923125616ac0ec8ba3125e3224a4490d7119a4c1463c893127ca56fcb3293992d6a32b487594ab219e3ba29cccaa5152a4e6296ad2ab126624ac2d58da7124a12349c78923262642ec96a892b125e5ac44978fe32bce3f1a722ccff126233bc7ee8e44a5ab33fc6d38925255624cc24688f1262642ec9c78aa5280e248c65688e111d25124622892b0b564c645d1892f19125224466850d25aa4c1463c94cb2baa17cc58a91fb23ca3c34a63920f2c823fecb1292ab125624bca448c791b4e2494499848d271e248c2d588f1262642ec98288cd25aa57546228ba3154a501c58a91fb1e1a483c7fd91e5298e590428694cb0bf217cc3e28c89022e42e465688e111d251240ec8035049a2d845b5970326e6485cb1a826f24d6377c8eb5635986230e4626963518fa323c6e1948d1de2421468e940723f64794a6396411256522463c8cff11022c9c94b945d28da4894b2c8ced1fba38ba842d0850ce25bd4add5625925a5bccbc5921710a6220468e8b27252e5174b5a92e12c4a5a04a46970319da3bc47498fdd18fa5ba2bc5c7c52f15572e45685ab1196572a912c92b21e62ddc5b5970326e64b84a46957b244a47c48028f411fde47cc91f8fed18764e5cb0f8d16a4475c0c9098e6d24454cc649988cd21d53f5e63e8c8f28da33cc7eb93311fda47cc80350eba1d624ca900cc45191248044975667925643cc5bb8b6b2e063a4c63e8c8f1b86487491091f11faa47cc7f68d152af65c1cb338c9b248a519c9c2510fa21e3b4c825cc9b28c20b1c825556d861a) (ReplayFast.packedGroup 5 0x3b2e765944aab17562c08b81d91c964ddc9a8948b1fe24c5c6ea942300525e8a997c11703b2392c824831f01fa060c01a932f27ca4a8ca6293171c020aa4a6e84571c1e5cd40ad9346a6ef045c9bb958b275250d493453139b4e4eec0f68925091a4c4a9ddd3bb28924aac499892b0b5624bcaca89311156435ca42848d1ca15656a248925255624ac49794892b2a4eeca4f8da7195a31e4644893311961fa42d590f316ee045c98c8ba3080e3f749c48d1d293a51244928da725564eec497949f12565654918831f1266232c2d581d9022e123447488e1271e394498995d32d565ccc4919485217607d41ad850d20ae22ac86191ad1052405441688230bf65cb499a91c1210e3aa418697531c82091476f8871234a05dc9518e4b1df63e0c89d8073205d5276a4e912929fe53f46778e5108f211fc58a960927aa30bc7a58f371b4651849f780730a1a4edc593930705da2d848f28b6b1b96531cb8190292c8252cc61c8e6d008e3fec90b92e1154a4bfca46945d285e3fbc8f8923f1faa422c8b94da3822e07647259231255624cc49585ab1b4637547c153bba55624ac9dd9489125d4fbe49181f327dd368e203892b022e368c6d591c10bf64c4402389230a1a532c84c53119256045c98892f12f3137566ea919ea7774aac499892b277642e44989367125d42e6497892b255624cc46690b90b564eec394928526624a643dc935f21ae512449286ab03b2045ca55847908fe0c1417f8e111c9658248119595080e3b5c0b780e7076637dc951903f2082530c77d913b1ce23e12811cec720461434bd453bba1724aac499892b0b564eeca2489251b4e4e2468e8fdd255624ac85c923121d230bc18f8cad18f2101c67f89330b5643cc5bb81d9022e2e8c4978c8921ae23346778f0d162a392c9ea92671e96531c79b964127a63fecb97929923f64284a5f917f062255ac6fb829712462a9496c850d24265e6497f85f5244259948f88fd523e63fb468a957b291a4b8473692b12e05428663c8da7174624ac8798b77162a4f547a58f3724ce531cb2093d31ff6045c0ec8e4b19de4aac49988cd271234747ee9231195a33fc2d5928521423d848e98ddf16c2412c5b59222a1430c7c203917f2ad638446fb8923262e1434811572f9e1a24ac9558933125e233418f90b9289216acb9790a1052e0c429ddc93121ae24ba786d449051e42869558933125616ac85c892f21ae33bc6449449124a369c9c48d1d1fba48c48748c2f195a31e467f81d9022e2e8c58a8e4b27aa4c1c85091e51e1a4b64a63964127a63fec90992ff244247c47ea91f31fda3454abd948d25c239b49dd9702a1d3)) (q (ReplayFast.packedGroup 4 0x24bc9dd80fd03da24940ec92ab12664e9c18f9495115a522438b930d1b9a4aac499892f292a1c5c49293a7115a4c4c7e7929927764c34a44831f1b4e045c0ec8e4b21ae03f40f681d1030241241d483a5254600a497e82211bfa3b1ca618f612399530ea6196dd22114a8e492811703b2392c9dd80fd03da4a8c0b7917ca92b0c7c9dd89251b4e045c0f681d903a20604a4a8c7921c64eec4928da7022e2d8458a93d523f2480c0ec8e4b255624cc9d39313125e435c6778c89188a3f7467f97051a3a533c23f847903da07445d1932f185e3cdc9078ffb260e4a648fd93092c825bcc90b93191b4e249408b81d91c9641249558933274e4c4c86b93bb01fa07b40e88183299e068c0c988cd074a470498b8f8304423b2c7e953198d324c6459392e11936327496c95b90ef23b5cbb392c512454c1e63c90e3188a4eec4928da7022e2d8458a93d523f2480c5d181ed03b20744a67847908fe4cbc6178f37241e3fec34c8da7124a4eec0f681d9022e0744a67847908fe4cbc63c8b61162a4f548fc92ab12664e9c989892f21ae33bc6448fdd19fe0604b828d1d17462c9c983958b060a3d841808cad26ba427ca9e53b783b24edc9578ddb00520292962d2c52f154b86970921d244247c47ea91f31fda3454abd9707191e47b463e8e531d25) (q (ReplayFast.packedGroup 2 0x6049d394cf262624bc464913529fe575c18f94e300e64edaa71d2ab126652543f48925274e24bc89a93bb1b4e045c98994e321ae533c46494ff08fe11e4ac554959b4e4eec0f6892503b2045c0e8949524624d3497e54959b4e4eec0f6892503b2045c0e88183292a24b4b41803506420fc410a93daa92b) (ReplayFast.packedGroup 1 0x9291242249c9558933292a24c43ef88ab262624949d38fcf125d52569558933292a1fa46d393bb03da24940ec811703a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000000050001000000000000080086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000050001000000000000080086000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000000050001000000000000080086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 103, 156, 172, 174, 207, 235] 0x80000008000000050001000000000000080086000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
