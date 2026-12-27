import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d61ec35863) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf05d9256)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12363f272)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xde19c27847)) (.fork (leaf 0xfa1d432855) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10a60d264)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124898)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19222424809)) (.fork (leaf 0xf61d439833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xc8589310)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x132e5e27c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x104a07) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114e2226a)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x148689288)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(conC h 1 (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x6d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf8dea25a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc157b2f4)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13c848)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c440871)) (.fork (leaf 0xee19c2b837) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10fe18268)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b3364)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14267d4f8)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xea1941a825)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122894)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x137e6827e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728e3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b62f26e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1298a2)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14d693524)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x87)) (.fork (leaf 0xe21b43282d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf45e1258)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbd5732e4)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xba16c2a853)) (.fork (leaf 0xf21dc33857) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10d613266)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xdb5af24a)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xd619431823) (leaf 0x142854)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e61ec39853) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x121812)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x134e624c2)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8c5)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11762744c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe65c5388)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfbdf03de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4d82302)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13d8ca)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x111e1c436)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe0dba24c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145683504)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1d439855) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x107607262)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x123896)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13a66d4d8)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb4561234)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11f637270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xecdd2254)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1478de)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xda1ac3282d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf25dd256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba56d236)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x125643274)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd95ab248)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e675282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xffdf83ee)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xca58d240)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x133e604be)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc5a8b3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13683c)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x128820)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14968b288)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x610a212422843084)) (.fork (leaf 0xde1ac2782f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce12423843) (leaf 0xfadee25c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f23c)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12ce52278)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1021e43a869) (leaf 0x15787e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x110e1a432)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xdf5b736c)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144681286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b41882d)) (.fork (leaf 0xf21d439865) (leaf 0x150870))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x105e04262)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd1d9c336)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x140850)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb255d2b8)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1388c0)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xeadce252)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14fe9828c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5d03a)) (.fork (leaf 0x1da1b43284d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12d82a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbf57723a)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x128e4a276)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x20238440861)) (.fork (leaf 0xee1cc2b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10e615266)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdc5b1360)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14167b4f4)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14227c1081f)) (.fork (leaf 0x1e61cc29833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xce595242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x136e6627e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a8d3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13783e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe75c738c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14c691520)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 12 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18620c21803)) (.fork (leaf 0x1021c437851) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12f82e)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc6d8623e)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x130e5a27a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14227c4e89b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x113e2026a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe2dbe24e)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x146685508)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xba15426845)) (.fork (leaf 0x1ea1d439865) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10960b264)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd5da4246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12163b272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d53a8)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1546a128e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x110a1f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf15db256)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb956b236)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a8c4)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xa213c2684b)) (.fork (leaf 0xfa1d42a835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ae0e264)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd85a9248)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13de74282)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e61d439863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb212422809) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x120890)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13365f4bc)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec578ab)) (leaf 0x1021f43685d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11562326a)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x148e8a288)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 7 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 62 [64, 54, 46] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x79072)) (.fork (leaf 0xde1ac3382f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x105145) (leaf 0x12e82c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x11e88c)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12be50278)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110619430)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xde19c17827)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd159b244)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13866927e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb155b2b4)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11c63126e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe9dcc252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1468dc)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0xfa1b43282d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf55e3258)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11d80a)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe16c2b853)) (.fork (leaf 0xee1cc33857) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10de14266)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdbdb035e)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x140e7a284)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e61cc31853) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xcd593242)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13f8ce)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c668cb)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe6dc638a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14be9051e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12620c09803)) (.fork (leaf 0x1021c43786d) (leaf 0x14c868))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfcdf225c)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11f88e)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12fe5827a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2dc4f897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1358ba)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12789e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x145e84506)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc1c837)) (.fork (leaf 0xea1cc32855) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1328b4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd4da2246)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5563234)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x139842)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xeddd4254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x15369f28e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x85)) (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12c8a8)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbc5712e0)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125e44274)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c2884f)) (.fork (leaf 0xf21dc39867) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10ce12266)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12581a)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13f677282)) (leaf 0x3d03e0780e91cc32054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf61cc31833) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcb58f240)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1346614c0)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba354668c5)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x116e2626c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe5dc4250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 7 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x640a813024043084)) (.fork (leaf 0xde19c2782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1021e434839) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11161b434)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xe05b924c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x144e82502)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x720dc1a833)) (.fork (leaf 0xf21d439835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd2d9e33a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x139e6c280)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb355f2bc)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e635270)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12a824)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x150e9a28c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x6704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf7de825a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc05792f0)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x129e4c276)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc32863)) (.fork (leaf 0xfe1dc33837) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x134838)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb2362)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141e7c4f6)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xda19416825)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1035ff3fc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcf597242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x10615d) (leaf 0x13766727e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8d3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11a62d26e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe7dc838e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14ce92522)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1322240c809)) (.fork (leaf 0x1e61dc3a873) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xc758730c)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e84c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da394568a5)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe35bf24e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1448d8)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xea1942a845)) (.fork (leaf 0x1ea1d439835) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x109e0c264)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12263d272)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12b826)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1488e0)) (leaf 0x1101f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10ea1b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf0dda256)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a844)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xee19c2b847)) (.fork (leaf 0xfa1d432835) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10a60d418)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd7da8248)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13d673282)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xda1341680d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f725e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x120810)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13365f27c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac568ab)) (leaf 0x1021f43d83d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e22442)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x148689510)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 40 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 62 [61, 64, 30] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 43 4 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x72064)) (.fork (leaf 0xde1ac3384f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf95eb25a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c8c8)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e440879)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x110619268)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12681c)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x142e7e284)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd0d9a244)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x137e684ce)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb0d5a2b2)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11be3026e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe95cb252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14685c)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x4f01e)) (.fork (leaf 0xe21b42682d) (leaf 0x14a864))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xf4de2258)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbdd742e6)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13b846)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xea1cc2a853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10d613424)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdbdb024a)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1428d4)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61ec39833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x121892)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13f84e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c678c7)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x117e2826c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe6dc6250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11620c05803)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfc5f13e0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11f80e)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12f65727a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3544e895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x2b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13583a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x12781e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x145e84286)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722d41c835)) (.fork (leaf 0xfa1d439835) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10760740c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd45a1246)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13ae6e280)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb4d62234)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11fe38270)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xed5d3254)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x152e9e28e)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x5)) (.fork (leaf 0xfa1b43582d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12c828)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbbd702de)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643484)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea1d432835) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10c611266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xd9dac248)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13ee76282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xea1541a815)) (.fork (leaf 0xf61cc31853) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1005f93f0)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcad8e240)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13466127c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1368bc)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1288a0)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f2fc)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12d653278)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1021e434859) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11161b268)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdfdb824c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x144e82286)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1622bc1882f)) (.fork (leaf 0xf21d439855) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x105e04406)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd259d338)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1408d0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb2d5e2ba)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11de34270)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xeb5cf252)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x15069928c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf75e725a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12964b276)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd219c32863)) (.fork (leaf 0xfe1dc33857) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e615428)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdcdb224a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x141e7c284)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7a0d416825)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff260)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xced96242)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x136e664ca)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8d3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x1021c436851) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12f8ae)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc758723e)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0xf61cc3585b) (leaf 0x2bb))) (.fork (.fork (leaf 0xae15429843) (leaf 0x113e2043e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x144858)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xda19426845)) (.fork (leaf 0xea1cc2a835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10960b414)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x10e18d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x121e3c272)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xeedd63aa)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x148860)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xda1ac3284d) (leaf 0x149862))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf1ddc256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb9d6c236)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124e42274)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xba16c2684b)) (.fork (leaf 0xea1942a835) (leaf 0x153876))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ae0e41a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd8daa248)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13de744e6)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e61d439833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf825e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc9d8c240)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133e6027c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac578ab)) (leaf 0x1021f43683d)) (.fork (.fork (leaf 0xe615429813) (leaf 0x115623444)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c1380)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x148e8a512)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 62 [64, 54, 30] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1bc3582f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12e8ac)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc2d7e23c)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c651278)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x106a0b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x110e1a268)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xdf5b724c)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1438d6)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x620bc1682b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x105603262)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1386694d0)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb1d5c2b6)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x138840)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea5cd252)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 38 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5702e)) (.fork (leaf 0xda1942682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61cc2d853)) (.fork (leaf 0xee1cc33837) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10de14426)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xdc5b124a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14167b284)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e61cc31833) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb613425843) (leaf 0x102dfe260)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcdd94242)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13666527e)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac668cb)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x118e2a26c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe75c7250)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c69128a)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14620c11803)) (.fork (leaf 0x1021c437869) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf23e2)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xc658523e)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13065927a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4f897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe25bd24e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x146685286)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x20230440841)) (.fork (leaf 0xea1cc32835) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x108e0a264)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13b66f280)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1398c2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee5d5254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x153ea028e)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x7)) (.fork (leaf 0x1da1b43584d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf3de0258)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbcd722e2)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x126645274)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb215c2a853)) (.fork (leaf 0xf21dc39857) (leaf 0x154878))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ce12422)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12589a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13f6774ec)) (leaf 0x1181e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61ec39863) (leaf 0x168eca592))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e6227c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668c5)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11762726c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe65c5250)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 7 (by decide))⟩,(bitC h 51 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de1bc3384f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfbdf025c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc4581300)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13d84a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1021e42c839) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x111e1c268)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b9370)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x145683286)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xea1cc1a833)) (.fork (leaf 0xfa1d439865) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x106e06262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x123816)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a66d280)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11a804)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11ee36270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12a8a4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf85e925a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc0d7a2f2)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a64d276)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee1cc33863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x185703604))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1348b8)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15a29416825)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x122814)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1376674cc)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728e3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11ae2e26e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x129822)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14d69328a)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15222414809)) (.fork (leaf 0xf61d439863) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfedf625e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc7d8830e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e8cc)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10317b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615429843) (leaf 0x114621440)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x147e88288)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbe15c27847)) (.fork (leaf 0xf21d432835) (leaf 0x152874))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x109e0c416)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x124818)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x141852)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x122e3e272)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12b8a6)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1566a5290)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c1e64e7f903a39f444082849cfb0a2440e4e7b9bae12c273cc0f10b86208a73bc5d1102939d622f88249ce71a4c738c6710d69347641183a5075a34741eb8dbc9cdf205c08184251c0139b608183c49cd7209430087e70f9939a6187830b1b79399e0a488169ccb1b8c36e8dbe9cc70e1c2334e61872e397e24b845a9cb71cbc72d4e5d85aa0b5c6dc4da99b521c4472dc7311b7d396624c808b0375395e43986169cab126422d4e538dea1be46dd4e5185a60b446dc4e4f8dae20726d4c81f0e1a36a43884e4d85860afc6dc4e4b858e0b146dc4e49851e0a546de4e4799623302701ce03160139167018afe9c87380c57e4e419c062bea71fce0315f137866f08a169c7b378450a4e3b9bc2284a71ccde1142138de6f08a0e9bd337a45044e359bd2281a719cde9140938c66f48a029c5f37a45004ded9bda27aa716cded13d138ae6f689e69c5337b44f24e279bda278a712cdeb1311388e6f589869c4337ac4c24e1f9bd6260a70ecdf712cd37c66f889569c3737c44aa4df39be625226f3cdf3128d37f649c8dfd1bce24aa70ccdfd124d385e408850c9c2b203427c4e13901e013a708c3571041383e10f8681104538363f385350c2d382e1668db89c1320742118e07846e0a02702c0c51025380e57a8dc715ed38060a288169af7204c0608ce9018d378e3b987751b7537764af89611bbf14dc03d881e9bdb277c6e289e09bd327f408289fe9bcb27b442f89ee9bc3282c6e68a0c9bdf158440c4dfb936602c44da4dff9bfe27144d989b51bea37fc6fc8deb138a37ec4bc8989133637fc4e389a3135937d64c68857131d37ee4da89b312de21444b84dff9bfe37ec6f5898b1bf225f46fa896d1be225746f78de11bca37a46f68ddf1bba32fc65e88ec9bbb377447d4ddf9bbe24226f6cded122537a66f489209bcb37944984de19bc225026f7cdef129d37ee6f58df91bee37c46f9899f134226344c7898912f225ec4b7897112d2255c4a48dfb1bce378c494892b124a24646bd89169bf724e44998935016a37ea6ffc9a3136137f66fe89151b82245a6fecde3123137ee2c788129bd725fc6e589809bf337dc6fa896a9bef37dc6fc8deb1bce378c49d893d126a24a44958925123235e448b4df99be6252a6fbcdf112b137d66fa8df31bde25326facdf112b537ce4a18dc9128937c64a88dc312a537be6f08deb127d37866f28de1125d37966f48de5123d37a66f68de9122137b66f68def197a32ec4754def9bba23e26f6cddf120d37ae6f08de7125937866f28de1123937966f48de5121d37a66f48deb197632e44744deb9bba23da6f4cddf1209379e6f08de3123537866f28de1121937966f28de7197232dc4734de79bba23d26f2cddf1205378e6f0890b1bc6379465a8cb311c537966ee88f09bc7377c47f4de19bc2378c65b8cb511c9378e6ee88f29bc324046efc80f11f9377640588ee9bb70024453800a9bb30024452800a9baf0024451800a9bab0024450800a9ba7002444c800a9ba3002443b800a9b9f001442080069b9b001441f80069b97001441e80069b93001441d80069b8f000441c80029b8b000441b80029b87000441a80029b83000441980029b7f2044406882c9b7b203c405882a9b77203440888289b73202c40788269b6f20040054db58ffe002a6d9c7c5001536c63e1800a9b5f1a440034dad8d1e001a6d5c68d000d36a634580069b4f1a240034da58cd6000a6d1c66900053686333800a9b3f171c0034d9d8b8a001a6cdc5bb000536662dc80029b2f154c0034d958aa2001a6c9c54f000d36462a680069b1f152c0034d8d8a46000a6c5c5210005362628e80069b0f146c0034d858a32001a6c1c517000d360628a80069aff144c0034d7d89d6000a6bdc4e9000535e627380029aef001c27280049aeb001c27180049ae7001c27080049ae3001c26f80049adf001c26e80049adb001c26d80049ad7000c26c80009ad3000c26b80009acf000c26a80009acb000c26980009ac7000c26880009ac30024267800a9abf132c0044d5d898e00226adc4c50011356626180089aaf12bc0044d55895a00226a9c4ab0011354625480089a9f10ec0044d4d887200226a5c4370011352621a80089a8f0e040044d4586fe00226a1c37d001135061bd80089a7f09340024d3d8496001269dc249000934e612380049a6f09140024d3584860012699c241000934c611f80049a5f08f40024d2d84760012695c205000134a610180009a4f08040004d2583fe0002691c1130009348608880049a3f043c0024d1d821a001268dc10b0009346608480049a2f041c0024d1581460012689c0a10009344604f80049a1f02740024d0d81360012685c0990009342604b80049a0f02540024d0581260012681c09100093406037800099ff01b40004cfd80d6000267dc069000133e6033800099ef018c0024cf580c20012679c05f000933c602e800499df016c0024ced80b20012675c057000933a602a800499cf014c0024ce5805e0002671c02d00013386015800099bf00a40004cdd804e000266dc025000133660028023000d335e0028021000d3356002801f000d334e002801d000d3346002801b000d333e0028019000d333600080170005332e00080150005332600080130005331e000801100053316000800f0005330e000800d0005) (ReplayFast.packedGroup 6 0x37744b14f759eea25ca7edc81b006e33dc13b4fd9811a3f5e0f981ba9fab1adc40d4fd398be10bc6304fd18cf61c527e7cb69052e2daa7b7cdc305863dba7e6ca9d0c462a7a7e5cbbb0e662ef27e4ca9d0c4a2a7a7e3cd7b1b7934d640d82751a6a09da7e2c5ef02de36fc7e1cdcf1b793f0656d8f9115b13efe5558aad153a2a7c548887515113ef65b486e516d53eee39e88309f7309e440d4fb7846e0f3a7dac10307993ece250808503753ec60e181bb079a341c78f4faf9e0614244094fad903e39a47d5c81f05720d441744f6b9cca3dac6df4fa9829a205a7d3c2b906893e961a28887067d3e8e411821b090e0e9272fc6f70df6397c4124fa19046085c1eb83a89f3f12840dd4f9d8f9e1bdc40f4f9b8392070a7ccc821069a0d841a44f978852046c2024f958b9a17546dd4f93900613ea7c8c8191f2207ec32f88169f23198c4094dfd8a92165a761cec3104937ee40d8d851b121aca6f5c32b0e66207a6fcc287103937de2f085e31b7537fe2168f3c9cf303bc73c88149c47208c1ea8e849c4b206c34a87a70d7937b64098e05109e032a6f4c30d061220ba6f0cb69054e2daa6f2cdd710a60bc42584f8b9f1637946f08de91c5a27ec6f68e251c4637fc6fb8df91bd6276c4e489dd131a268c6fd898f1396159c4b04dfb92ce25ec6fd898f131a272c4e4896f12e202bc2c288129bf726244bb8987133a26b46fd89c09c47388c4cb89a3135538964d18e25135a270c6ff89dc9bcb3df45114f8b946e28d47c58a251bca289a7c5ce2d13ee38d471e8df39efa2882716ce2d1be637c44e18f8b1c4a26ba6f9c9d91be226f44d989b513ae272c42c89c89be33e2c4d189aa9f1f38844c94f8b9c42388c4cc4e219c423e2c7c78df11be63e346fe4f8f9bba25927c5cf7512e93e367c68f8b102624cc28489349f1b20747c68f8b102624d428389329f1b205c49a804d12653e2e4998f0312693e265738dd115d13e1e5908dcf16453e165978f85165e2cc412e88209f0b206c7c28b2f1042099c5984f85903a1a645984f819f02204c5f8837917dd3e065f78ec717e13e0e7c18f811046315c3db8c549f07206c7c18f81104631543dc8c569f07205462a841d18ad3e0662a8f0f18ad3aa67548c811e6a31fa754c8231d5232047a18c7e9d533aa44124e1d994237646514f7f9952376c6554e259c4626747128f751bf225e2711ce231efe377470e4f7f9eea25da7beca190bca20627bdcb1504722c4a7bcc0f902a605327bbc81702ae00f47334f7592de023c4b84f739392272c2d985af1b7d3dc65b18b7716f22da45b58b5d111a2d4a7b7c07700e13db641287e30bf21f427b5c6770d793d9e6e382571ecd3da66d68dbe9ecf083c1034f658dfe14ac2924f638b0e15f27b0c2b50dca206a7afc6a31d693d7661a83e1186d3d6e40f8f5911b61c4a7acc70b103d3d5e15b82ad1b793d560e181bb010a36f40ea81d3105d3d4e2508f4d1ea3345c7a7c0851b793d3607d8f149e972eec5de8edb0e86207a7a4c8250f96236c3e84e0b8592382a7a3cd031a0e067a7a2c8c70f3d3d0e23c8f419e6a208a79fc461104934c617d8d3106013cf611b83c49e771dac3b68dba9e7320741b9804305013cde2e988189e6b1f9423e88249b1f204c2cd8d8f1e67169c6df4f3182e205cc6dc4f2f8c9207b440a4f2d9096068a795c81502363ca640a80e702a604ba793c1cb01ce0692792c17300e13c8e34f86a11b753c0e7818049102d3c864118409071e0e9278fc3d707b236f278ec81d050e0a2c4238ec71025355637886f31b7d355e6e78d571aaa093a78dc81f0e2223443894d8f9026166c6c785969e331c3440f4f178ef6208a78ac1cb0385345e0dd81c11a2e3c4e0e68dbc9e231cfc3a28dbe9e1f10643d7881a9e1b03a47424f0b90460f6407483a89e13208c1ec80e907553c1e11783d71e0b0f3c43283c89e07012c285881c9d4f12647534f018b6a16dc4184eff8a5615e2754cc7f19023aa43f4881e9dd3108c7744efd9032196430486409df71cec39b8dbe9df3172440c4ef7890e0b8277ac86302953b660198ed910293bce2ac86409de31a6c35a4eef850a2072776ca5314d13bae54e81d1153d3ba611b828c9dcf15bc2b58ebd1dcb22bc2d04ee38192204a770c715103d3b161c38ec49d371fcc74d4edf902e3a4c4328e669dbb3a3c35b4dd598d237546354edb97760c445de4ed98ba2206276bcdbf0cee1c5276ac2bd08bd3b4e410834311220cfa768cb8d17453b3e5fd8dd317f93b266458ec89d9b2084165833e9d97224c2314ea39d463252764cea319253ab6756881e9d8f1d941ba881c9d8b11d42324ec388ca21bc22d4ec18b3a22b42cf4ebf8ba2205275dc2211d753af62b5856f0b393aee33f88229d730d9440e4eb78aae149275ac34110413ace23d8eb182ea1182757c47b08c13ab6172887d05cd3aae61a83db186d3aa663f848919013a9e0ba84669d4b206c35a88d50d653a8e6478dd719213a8644b83469d3b3a744094e9f8c22183c6dd4e958e063a5274ec5971172166274dc7f710613a66306860b1b753a5e44a83409d2b1c046dd4e93829e205a748c33f10413a3e36f86e1106139ce739881a9d1b0d0c4104e8b8fe21fd44184e898d263a1e34386d29d0b0ea443e83aa9d0719ec3f0877a9b5336a440f4e818796)) (q (ReplayFast.packedGroup 6 0x42cc85a8bc2a16742bc8598baca15f42bc8588b98a15f3f048578b869f833dec7e08b709ef73e147bd8b5a9f0b3e147208e3b1c7e2c2a7c2cf85168939068558e41215a2b42855d0a921562aea854d0a721522a92853d0a3214e2a3a851d0a3214a29ea851ce27214629aa713ce2f1c4e2952717cf7d1c5e29027bece371efa28b27e2c5ed02d23f1275bc7030a52370c30185451d6d43de33286369d5320143fe4e1d900a14427c1c4a704493dd626080509c5b38b44dc8f751f06274271bce2d1c6e38744dd4dd59baa3aa285dd0bb1d5142fe6ea90bea1eb42ec85f50f398663112878cc31188943be6198c42a1db30c462150eb9822308a874cc111841439e5ef8de6a1cb2ee45e750e3976e2f3a870cbb91799437e5db8bcca1bb2e345d250db971e2e8a86ccb6516f5435e5b38b7aa1ab2d945be50d396ce2df2868ce29169d380e5628e02a19f2b1c70150cd95362aba865ca99155d432654d8ab0a18f29c454250c594e62a1a7c5cf8b14c138867c58a5e9c5b38b471089949c5b26444d44e479932391a715cc971c8d38d664c8c9c9c7b325c64e50c3a18629226f9d0c3148d3e2e8618f8b149538e671c8a2ea187430c6f98e3d1c6a38ac71689f8a18738e451950c19c7228c2723cc9b1c8d3a8e6468ea29d5331f475450bf98f63aa27efcc791fbd42f663b8fde9bab314c6ea50bb98a237527c6cc4f1f1942e66268f8c9c33312c70c4f81989238626f3cbed1bcd386e5f58e1a9d9f2fa47678f8117e93b3e7678c00a16f2efc85acba921672e54858cb83215f2db47e0cb571ef73e145a04e29962238a2718cb0f1c6138ce5868e329f0f2c2471d4f859c7e3e147c38b071ef62c5a7c3cf8716493e167c28b329c072b5c7014e4595aa3912721cad31c853e265678e409c7f42b471f8f89159a3f0456e4f899f122baa856cab721572a84854ca8b214f29dc852ca6721472944713ca3d1c5f3df45144e37939e3dd27becf831efa38dc71789f1139a389a7becf7d14353e0e4db8e1d9322269270fc9251c3d3dfe4918e1e9c8f391c7bf8e1d194d3dfe7bf8cae9c8f391c7c18e1d19493e0e7bf8cac9bab37546338f8318b937566ea8c709f1b3e346328f8318b53e366ea8c6e9c3338646318f8318b138666ea8c6c9bcf379c7c08bf89bcf3b3c6024e1b9c363e045fb4e1b9d9e300a6eecddd1f022fca6eececf17fd38a67148ddd1ef62c7a6eecf87165938a67c28b3a9c6338c47148f7b163938a67c38b2a9c633e1459c4e339c6638c47bd8b1a9c633e1c5944e339f0a2cda71dce3b1c663dec58c4e339f0e2c9a71dcf851669380e7018e3b1f822b9271dcf8915e539167228e3b1f822b8a71dcf8915e1390e7218e3b1f822b8271dcf8915dd39067208e3b1f822b7a71dcf8915d938e671c8e3b1c5627d47194e399efa287a7bacf751c7238c471489f29eeb3df450e4e1f9c3e3dd46ee8e1b1bce38647c64ec79d8e0de44094f9d88ee122c2438f9c9de73e447794f259b86021c7924fbb9b8a048407e80dc9e972eec5de8f4b1f7542866e185270a49427e41082cf06d23e926eccdd9100d3e9e41083511f4d3ede24a8fb6a13b37141c580e301b93d966e18f649e4f370c2ab8f649e5b072c0738f2d1e4d3c3641183d91e193c5607b8f149bb7376c4044ee79dce204a77fc55d1dfd426e6e18eb69d7b3af44095099904a1f8c3b787cc9cc339844125097939616b44e450958602220c1815093860a213c17f50918af622cc2c0508f9b9a0f6407c815301d20452846c8150256216c096508b904a118c44b845e9d0b3a1441150899b960292843c45b104942162328824a1070b8440f50819b8e19b283fc77d104541f6369881ca0f7376426450798692208283bc347104141d61a28820a0e7190440c50719b961552837c713103d41b6387881ea0d7371c10350698e22207a833cdc90a3d374e6e98766a0cb1af440d50638d76206a830c6db1039417e36c881ca0bb1b5440e505b874a208a82ccdc501b9415e171881ea0ab0b9440f505385d2207a828cdd30705413e173881ea09b370c038504b84ea206a6e0cdc1006141260a58816a08f09cc40d50459b9e093a821c3ad104541061d18822a07f0ea4411503d874e208a81dc3ab104540e66e68114a06f051c40b503582622052819c12b102940c66e48064a05f049c40a502d825a2052815c12f102937466e881fca0530a0c40e502784fa206a812c27b1035408e13b881aa0431dfc411501f8f02208a80ec6b31035406e3c18822a0331ad440d50179bb2201a80ac6b91035404e145881ca0230a0440e500f8fa22092806c7cb1049402e3bc8822a0131f4c41250078f9e2092802c7cd1049400e0618812a00303044094fff88ba20927fec59d10253fee6e185249ff316844094ff78b2e204a7fac59f102537d62cc88129be3166c4094f8f9bb613327eec3dd07c620ba715ce2b1fba274c4d189c9139627542d689b51372269c7c7898d1bde263a7eecfdd1be226d44d989a3134e37d47c74efb97763bec5de4ff3903223143204ff1825220527f7c4a1020637fa7f6c0a9014e36e27f5c6450a6a15f27f4c81701ee054c7494fe7902607cc02080c09fcb29342f58a4e9d073a0c4114fe3872236e27f0c0c710253e367c689369be337c44de4ea99d5232127efcea919053f766f889be9bbb) (ReplayFast.packedGroup 6 0x204c6b884ff1b1d4a0631986311b7d49fe92f9051105d49f683688cd20d149ee37e86ff1b7549e640f82b91cd23ab293bc315063a20ba93ac25704b636e2939c8250c121fe48064eb1904a1264758527185de0bc40dd4fa59f4a2082937c9cb0b5a2722936c98d0ab6263a8fcc81f17263b6c8fc526b8942040c0de52699032230477e5267988249966128c28a4c730d49218c36a4c346bc8d38e2f1dda389c7f28a3aa4bf0a44149882ea4bb39241169012a4b7040c7d4525996aa20745bb8b7924af3f3c5ae9255967a2d1a929cb7316ea3f3c59e90fca4a33a8c85e8ec924993e2e34986971b753a5e74b8e8ca4970d9415c82faa37b1e9c3cf4e21a34e38848de8a391efe492c7c551bd9be63e2a7bfd1eb1449387e603915d1811469e4f68e7913dd3f4e7e9881d18c2469c91051afa35e387c27a8f7ea35f20548d78e1f09ee3dfa8d7c81b1efe00e470f51bba376207c8d791bd1035493e5f2921517c5493664f8e46a49738e486152499fca289a923c23708460f126c5c7451eb136366c68d8b1fed491641284951d89490e3c587891b7d44ce0a99132a483023c2a482fea47f10c4212879ea47b08bc1859092a477208c2df86731e2d48e611b8365060948de41287f9200d48d6458857aa46716a42d58830a463207c70785351e3148be4598ee0a45b377c29a8eaca457204c6df85011b1d48a640985a50a7e3ff2913ced900763702912c4250809488e2a1909aa3a7206c41191d30f4e3b5c90552218f7e205a90fc79b201948763db8f0f1045486e40e921b102e040c82f90611f5e10c47004dd98f56376290dc81d0f7e141483e5219846641aa90bc7a71045485690a875506b2206a90ac751103d484e01a8dc09d3b204c2a48e9ca4233c7c740520f878a0f34117920d9a4236f2905c81b1cca36fc33c9064a4130a746de5207892e119a6edc7f51bb5481617782ed1e09480e7558c3ea40330a461d51ff949a059c52751fd81f20f6474051fb953a189c54f51f9973647de5d78bc49c5b268c71651f596e647ce5a38b5ca3e329342f88a4ea3df1e6c80251ed986a1e2c61b51eb949a056c52751e997760c845de51e7894a125c80351e5879222041e651e3983230a28f0c813011a40028efc4a3092a401a8eeca7514f9476e23b8466a3b31dcc8e751d7953a18a454f4f1197763c445de51d581da40ea6edc7bd1bb5364e7708d931e31474e41187690cf61e9c8c951d1846a0f128e7c671210147362188816a39712441ea83c8a393099412f8db8a38f207482e88d31c9d4716280905ca38729342f68a4ea38300f481b51bf984a3aac8768c2d187e46928decb031d762c128ddcb031c1e2c128d1c3d5234546e641187690f4e16fc74151b7903619ec71251b597662f228d9cbc917b546c61b68812a35f2c0c8bd8b049a97352c41751ad903a39946df868520c146ae60e91a9985a30fa6f5cdeb1b79469e62f843118c1469687a90b91d4642f471e8ec91c55468e1e9882ea34318846df519f904241d44448eb4a33b3f544669014a33714b47fd5199903639946df86791c49465e1e9841f079946562948ffaa3273c5c6ce901aa3233fe445b8df09daf206c3d3867b1b0f40646c390649b53207c6d48e5b0a663b5a8c7c8130b4a15047fe518d88f63ffa8c5c4091f2d462640f867b0fde3c628c3c81b09e61ed480c51858a8a3fea8c1c74b09e614d432685789e83122c7a051818942040c7ec517f8dda1ba4418517d8b4a14bc2be517b9c1e087440f51798f761e843cf5177837e218c0e05175a2763ea28b9c2390e560bea8b8c7bb0f461e7a819c8152066217481a516f903e086418590529d67209424c8eb29ec714ac7b1909a9e871f844128f4302ea3cfa8b6c17b02f24462797cf2f20e545ae0e580f7227945a62ec85d71b75459e047808d1fed459633786832101458e2e785cb1b7545861c583891b71457e6dc8f3122a945763bb83a11049456e7c8808f1fed45663b484951d85455e07080ff20b14556070811720b1454e08184a11fde417c82e823908620f128a8c1cd010a06fa8a7c8230fde19ec83f514d8a6216942be514b8ce642028a4c22f224d3dae7b5881aa28f05740b18e68a28b36e47988fbaa287046c79b8814a2833e44839513f902a055c01b908ca27b070c42981c49deb205c77a8e669e6b11ec79a90049fc70e3c7f1513b83de07d44175139904603b420b821b1f46226c8205137841a41aa89ac23520d53b167628824a26703a48154eb39d662092898c17f02fa36e2892c81b006a4492897c15302ae39a2896c0fd20b144ae1cf839d1b7144a640a841701da40be81788671fe1449e0a981571b79449640d821b082e412a891c47508cd3cd679a8489104544860f68efca23f205401b81572059447641287e10ed2401288dc5631ff54466134826b1b71445e3b787711b7544563b791138d0e4202707ce0f0cfa206a888cbc917963b6c5d7910f97222e6a70ccc391c31443660b8c2aa217305c6134ddd98162f9c6ee510997822f4a883d0af176144165cb8bb0a2072e5c5d5510196de2e1287fcf8516b143f65a18b589f0f2d0c5af4f899f123e1a87dcaa3157143e65518abea14b428c54650ad94f22a3271fca791525389e7138a689efb3df45224e3b94562912720cf7d147d42c65158a3ea16f42d485b8bd4a16b))) (q (q (ReplayFast.packedGroup 6 0x4022866d0cd21922a7454f8a9510ea2a229c1c8230fc63c5a6c8c57b1b2215e2719cf410fc24c32804c825200a232c804526d902626cc9368e2ca2eb205c1868309225e45d27e3c8131c160da46988fc6a53f208c81f902b1fe233c478f4de79bce4a7a874cde721d1390e7218e329be737cc52d50eba186297294fd29f21d54e0694f8c1e9c533b3c5e08bd8a16f387c8dd91af234e42da718ce31237638a45a8537f9c622d32950ce3116953b3e76792a09c372f7470d51cd885e20743e091cca6fb07b43288814a66335a4998519b9ace466a8dfcd6b0ee63c8c83691bf210145668ae9158a6c31d2c9b0537b85962082899d13310294a0e6b792829a4f349c69282d90609476634d91d8a42f083440d82130422485c83253798ab219542d48df0a2e7128c8b951158e0244529bbc5fd0a5a446a8abc11722ad3ed624b8fb4a6b709849ad530b873a4c2a9bac6e71eae1bbc6ee5305986a30dc7ae9304a4fb49f440f4ddb8eba376a8ced19d10353d9e1c482c9046a3d9a69ecd2f1a7a0f1a9b9d17b1016088a71dd0c11c754dc615d8306a6df204c0408fe0a6db0ae491c536b8cf61e9c80c53698fce401a9b3c7f9200d4d961cc839b1b714d8e2ff9004a6c314d49ae535f89e2418a9aec67b0fde1c5a9adc39924314d665ed8e1a9cd720943ba8e6aa6af01146e05237a46e20929aac7690fc2402291bc6f70fce17e491b52eb8dee4baa9a9c52b21354bae6f187e70bf24baa9a8c393072a36e28c3c67b230d3b8e4098fe1108a3b8a927d24f21d14d3e59f8b469ec34cbc7b0882ea69b38bc7138eed23d628e27d7cfaf0a0e205a9a5cd031a0e06829a4cc13221a310485f8ea3249a3b2485e8f8d187a30948855347978a4d169508bd71d9d4d0e3c28c36a68303442d68812a67f0bd45d3533d9a1e34540d0533b9a1634440d053398afa22a42bf53378c0e18146dd533593962724068926f1025499e6098c19185e43cc87a8ea3249a3b2485e926721714c966859324a667196440951b3976646cc70d4f6196d23d845b553319e7619d4840532f96d62da415082b1265b20747de881aa6572da47de826d10354ca65b4888d16d53d867b082a5103944268848e1ea64f2dac7e786a710354c96688819ea6472064329864320e54c8634a921d0f3d4c7e40a9035108640aa98ec5f70a8e46528cdce5323354c6e133825d103a1a6440d53199a7636f298bc19d1a1a068a92cca91154d46ae85c929f23553dc67b892589ef33de440b53159a264252989d2c1224d3c4e0e58f12a6230b0423d8466a61f0f1469983cca61b209424b817521154c2e162820d04a24862760cec110254c261cc9134a60f47ec8eb8dbea60b0f9c4175281953a4a0454f502390363ee443c9022a60705ac0b6882ea60302248264fdb9a6a3f6c6de52ff97924bf661f8bdb185a386c97dd29f18394be66ef819ea5ef21e482a52f58a6236fa979c42507894bc621283cca5df39e480552ed8c124bae3fc87d49c1f0c0443f82fea2f745ec707881aa5d308646de52e7a2c6206296fd2df10454b960468300a5c7191429a8578a5c3490c6e48dbca59b4b3440b52dfa0fe22f480d52dd9b920c6c6de52db81fe0f1296cc817007a07c474952d78fc61f5296ac1c3109a06fa969c817209221147d452d1a2f619d484152cf99e2339c8244d4f9a8a353c41752cd807a4b2e0f98e00a59333d4677902ca58f3fcc8398f911d254b160469002a58703a41ec83aea58338146829000a57f2d4c40e8b7316ea3ef459f90fca57b176c40b4daba0ca361c6d58dbea5772934527816902de36f295cc373256f023417d4f338b4a3cca95ac81b0436101c82552b3902637c445a8ff4a5630aec11a9136a55f34fc6de4faf809a3ebc40e52ad984a43b487a8ea3185a30fc85c90bd1d924932955c82307ae085c82052a99a22342c0cd520788ee481a953c81701f2054c8244ddd9b9a36fa873c7490ea620c2918c81f0fce48c28dfd17b103541b67078f8b210148be40f922f20d938e68d38a3b102e205451391eb1c72290c52b4fd39fa646fa8d2cfd3234942ee7e990baa49f493c8734e1f9c3e493c6ee4e199fa638627c0cfd31f013b3e9278ecea183469c8604f89a3763e227c2d1a7237646bc7c28b5e9c6746ec71950a9a34e46bc8548abe9c6346ec71850d1a37643426f9d1a71be54a968d38e389efb46bc8d38f7ca187469c86150afa35e46ec8d390af17553dee8d391bb235e3dea87fd1af234e46ec87f50a5a34e46bc85250a7a34e46bc85350b3a35e46ec8d390b29f8346bc8d391bb1f822e12720d1af234e3902855d1a7235e42aa951d1af234e42a455c4e27a34e46bc7134e2fa34e46bc7174e37a34e46bc71b4e2da34e46bc71650a3a34e46bc8518a92a18f388486350c59c424312883d1a7237646bc88350f59fa643d26eacfd31ba942fe7e990be9f1b3f4c7c650b99fa642e2875ce1f21d543a670f90e89c37493c70d4de7a49e2f846f352a19c3e303294fce1f181d4a762ae855f1b753aee3a990169c1f383c75d881ea5371274210836f03ee12e47c752998aba157c6f152978202416294acdb91c164a4e11a82faa523208c6de8f1f043240f2947cff119e240aa946c81f04360d4415c9082a517040c0e15289903e36ec93d86711e314a1e7758aaaa50b1e843d28830a507) (ReplayFast.packedGroup 6 0x3b427bed44f1ef942be9df944f28da430c85750ffa89e51b487f50a5a89e51b485250a7a89e51b485350b3a77e51b4a2790c321653f06a2793bf28da3f02720d44f1c8142aea27946d21554a8ea27946d2545389ea27946d1c4d38bea278e2e9c5b513c7164eeda8da3bb2851d46d289e428a863d46d218d3886a368e2114e22a1a883d3bf28da513c86191069d4751dc7514ec9a8ee3b22a56d3bf171152aea368a6ea95351b4536529fa77e2e2aa52c821272620bc1af9078a07f40fca52929ea94f3d0423b9004a94b0eec8a854a383d2055481554a18c2237daa4fc74b09ee15e2a4ecf23266146263a59188a93703b423b83aea93316242c5907ca92f3b947fe5085904a11a42479084a92b209484288711ffd524e2ac8f330b053a46409836d1d21524675a885520f1468630f91a0a0974854825548f9bde41ca6e0c0351b82204aa46c0351b814bbe076847720b535461b48ecc9a9740fc6a5905b1aa240fa7bdd46d277e513c7bd910128f23f02928d477217e49428add15d2449347e40a80e7263e347c0d15243a7d6372c9214f4d81f6072c7a6915b037d41fe73c907f11be4bba6aacdcb1aa9522e9f583c6a7b712849ed53838b7a4e0aa44c49109364ea2a43d0f91c85521641287e326c5520e89584669a37346c89e4cf59a4636f2674cce919ea3b7aa40c3711f1d51fe081913ca8fb1da48de547b81ea037c82c53ed81da4fb2a3ccb5326522d52a3bcc8709463222862d46d14de4312a3aca971f7d4e267328d55103a108c131823706ca404a8a3d147271237a2a39c57d115616028d8c8211bde15648d88ed29b13023c0418ff89bf7206c6fd8d8911ae418aa38c1e703c636f2a37c5df023a205a896c0e3225951b6531817714c94a1e5448a95250d51ae41282cb093250fe412943f210d51a68218861207d519e06b9002a8871264a21546586d2204aa31d2fb1859518687d8f88a8bf13d401c88149a333464691913ca8bb440c884545b8606214c182525994ea3bac53e9258a0eb208483b888b20e9516689380e92059515e24c8fd89f7703947dd5455a42a41e2a29d44f102626cc9378e2ea8a33c4c0e24e379c6e513e4c68def131d4f9653f8a9127c951369508b60a897207c3a585351eb14756411840923a9512634d869d1b75511e6dc944581160beaa21c38d0976476e16591daa883208c3d3901aa87f227479f543d8bf617f46dd543b9c92077c92f543981d6067a71bce371c5a49bc4da52dba25608dc96d5437806e33ac81654359cf203b478b54339046085c7d08861208550c62bf857d267200e49be8ff0a7270d3c9c9541b8106506a6eec31b0e7e3772a14c8231b7a086468e52b789424ada974d2e91cd250a46de542f846e128495c542d861e020c84a542b903219147f954299e3e4112a13cec720b9509640c85ff1fe5508e5b48f5716d550860469414a83f390c5538abca83b2da49ba8b6aa1b743e487d8e431f124dfc5a490d71ee2436aa0dc3212129506668f8dbca82f0af49d0541585f6223c17e5413806a36e2a08d1f926894e86734923d0602020c6de50db9716436c5cf90df1766493c5e493a12559503e071905a9a1f420c6879052a813207c29a94089d9f430c76791a7237646bc85a8bd89c87430c72150b7a18642da7c4d0c31f1139168618e44a19f430c8674e03a186380a7bdd0c31ef543fe86190fe9f83430c7e0540d9046121c076940ba082226c82d5409903e1f9c78c54078fae48ca827c81f1b7a39a410a904ea80b16fc79954038942021417f4ddd9bba36f29e3d21d278e206aa00c82322c23c7c74253ff844e41aa6e0c0a9008237029fec46b08e24ea29fdc2371f6e34641e24cfd99fa33fc0dd53f982060f42680ccfd1a020bea9fbc3051a120bea9fac4950946403a9f9c35105720d2a9f8c74b09e615e27b8cb631ee14fbe41180eb07b240ea926cb9b176a439492790ed21ea3a8c9268ec9217a42e461f8c2d25f64d645e491111f962e9a8eecaab1f7e3f348ee53ed890e06729f5c3e907d636f29f4ca4d0be6293a9f3cb690dde2daa9f2ceeb154d4b861f592e0a7c711cc83d53e1881e487440d53df96d22dac6f09208a7bb373c6df52e187d24b829edc10325e54f660e781c9105d4f5e8e693aca7ab14f485053d3839603ec96a53d196d235545b553cf903a10b40239010a79b10b440e53cb885a4eb29e4d39520194f1e787841d10461ea440a53c5811a0da417d53c38b6213c42bb50c395964df456450eba1d6430c9e08a42a187430c52d53c1949a293c51d886b14714efe5c0939516fd4ef62ac8812a7773d0421e900ea77305c41cd9296a76f176c40c53b590da066a79acf35090e4ece3b48822a7631a1c2818dbaa75f08a483553ad892e39b29d5c5630aca36ea9d4c15902aa20ba99ec52b1ff54cee6de8f1300f24cec99e934b21114e9e461879ea74b204c1b48d7aa74737fc216823711360f1a9d0d35925f54e3e41082b906ca4e3a9cfca271c76205452b8a5923d628e4858539d9c22206a9cdc82106da4724769538f9042094c9c753998cb215647fe4f03978a2f1c7e58ba722053ebe7d78f0310254e5e6ef8580a72b0b3c410539386aa20ba9c8cf331ff14e3e1a89078a71b49ec998538b8346212c0d2538982be059473453879e8240229c2c81f209e212c82950c98fc2)) (q (ReplayFast.packedGroup 6 0x206440a881b082e4c6434f8df70a5615745e8931b144e4a9487590c52956268c71b939f29522a0c86688210596125420d8d49167e311cabc8bd126361a8434f8a27254a43ac86294ab134638dc9cf94a9150643341658495102a206c20b8c130836352459f8c4707820ec461a8c250bb617846fb881714764a746e1842d23d610ac858912b16a63bb4aab948d219e204c4d990d12aa249bc5448eeb27ca429456190f91c8a390c9508b4716c23dc45ae90d3253e437455990fb1f124afca56951718ea52842278f272a12023ca5281ef037555e689a957915124a1c77590cf21a255ec216886523d610ac8c08b531026514c5598eed15824f947228abd2542390c5b08b4721a63dc45ae929f21ba54ec04793771ff629d430890ad18ea3b5487d8b911f122e7c95f94ad184a55b2abbc79f22ba366c3b4876b0bb6178c6fb929d184a31d440b8a3b156610b443291eb2162380c5a995571dda43445608e4525422d8486995771b860b2c24a93372aa24cf4409808f06d20bec11a957d02f249d46e0557da2ae49d4abc557795123bac0ba945727ca3b54a8c8abd172243ec7218ed117a23e245a390fd1ee22d745ba9576aa7754ec0df835f27b155ee2ed8816aaf337dc2ed881722ae37066e195511b8236e2949c4951b7239449495319903220742169318aaef52b494f8ba12ad94c662ed881699ef4fdc67b9318aaeb295ca545573a4ea44d2a23ce0b288d55c68ae83b120123d04820556f877a0edca3450c9904a1da4864556d98262e9c5d990e5249e208c5cd9111175e4d64609924d25f630d461b91ed24ce0facab5d2dd268d4bbe411838725dd55a61699552aacf038494b5565978a4bec9a292669dab11ec76a4fc59f8a293aa22c2d32889558e20b949aaac3545caafcb732959428629d90a0aabb0aa49ec5557a54a43aca558a83250e51d499b8a7f2aae556e8588eecaab305e40bd8db8aaaf38b4a5f89b4a6374c6c4105555862620baaa9c08905f546763a5919caaa3181ca5f554f90da06f2aa6c3691fda3e92aa5cab3157955260cf885b0341551e7768a7eaa8b46f43cf93c720b5550e8bb95419a623c4aa9dc81b22ee0c040e481cf2a764f62a9fd393204d54f640989b324de428aa9dd3931a8a409aa9cceed215954de15c8f4f9cd23d3aa9acbbb177a47a46ee55339e064d12a5bc53f296d54c67c0952f9fbe3b22a96cb4916b937763a28ddcaa572dcca568b9aaa532da414e8b6aa4a7494ca5654bd8fc252f2a93c67b2881549601a908caa4751c46e79306aa43176c40c5515a5f631d4a8a5517974e2e84a8b4f4f860a0c041158f4eaa3f1f843ea551d957a390aa8dc07320994abe18293f7255d54664d18813136649bc852551797664394888924f26b243b497d9515985a30fca89d0b924a1544606d882eaa1f3e4409a81f11e5e20bc81a80db09ee15fa813d027103533ce40a815719e64232a86d45f212141ae118906aaa17123c6a98304aa131264a8481cf1d3e45dc0478f64aa13123c2368f3eaa0f4fdc72453e383d64f8a8fad1f52959409e813884320494d46411847701da105c9a8905aa15742ac7c455059046105c9775503814e022480051a9a1da4bec8d491a4aa034f1c977519d9cca4672a7fc4f11fa93a5e74b8820a1b730d49218c369e072e745d78f0321b62f12a7ec17d225953ee0bc91549c3b387427e54f99b7653de2a29376a9eb19ec3d387ef1e2d53ce87f8f7b22023f3c59e52efa5de208aa78d0fd220153be9df8822a6c720943f39362a9db174440c52239d32488aa75c8130ebe15247fe50c3a18642cc5d38fcb221145ae8b58f50a9d302046de54e781ca4162a72c7d9200d538e5b4917f16d5538627785a7212151a6a3488229cab0b2c72a54df8cf63d62a6bc60729ad531651c94c5102d53766c2857ca9b720641fc83f307fa0ffc1fd85db244a205a8facb55103a206c59f8fcf23e953667919112a9af151c99e54d59d8e0da491454c59c825312a69ce5b0a623c6a748c5591d213a3690a8e8ca22719d43b59112a9a319d488954cf9f1a49428c4c535231153363a5867b2031532e2958545223553268f48dbd298f2eec18d8bbca96705e4a5954c59dda4924a36525396aa20745a48b5d24a5530e3a58e65236d48a6914922aa98335c491552dd97762ef48f492dd1e2152fe2959222a97b19ec78c4d8b8a62362a6d3cda720c14ee607093b8a97719d488a504ba09651cc40d54b9a6fa191c68f54b79aea35cc7998ff9115e48a2a38ca9d28e22a7a941cf33250613fca5ac8b71ff152ce0709058a9630b2c761518d904a0b048c6519da33a13c47b554af81f640e29dfc0ed277d412e848945f28e6412c2be52898e964a2299cd3390afe13dc7f850b58c02180c94451a7a1fe44028d7cbbb062e2ef28ddcd810aed418640e8e4f115e418270fc5f724454d363738dbea89f442486190db9db62e4285ed0bd1d9135466a88820a77f3d043f0905aa8ef51dc9df8eab188e38fc8568aa721b54936a3b924ca8db51b4a27934ca69351dc9a44ecfa77e51b4a278ecea16f4efca27946d216d430e9df944f28da430c70f91bb235e469c85a8bd2a4cf51dc93352ada8ee4ab2930d46d289e49827e9d4771fa54696a3b91a4a2034efc8804f85a8da513c8618f84a153513ca3690a8a1bb4efc86e4ed1a77e) (ReplayFast.packedGroup 6 0xe1c41187a70f3e1a5440e842d0bb6205aaa9c3692aa555465dd8bbd062e0c7c417556f857237a484a54b1904a1254a585545857237a41824da79b5a369a74cc7731d3252fc6f15387a70e5512ab6cc47184a55b2a80d1bd2a021e7aabbd15d26330e1c8de88229f3707bc7cd4d5190423fb46a8539f9582391275cceb91d993d3640d88191e9a4e7c410931910463d9cabb88151e9a4c64a068b91103620844118f6701da3aac612956f182a4e7c6398819167e289c95290eb2956431462385db28de178c40b8a3b1c72447c216886523d610aca5194a916a6268c5418e37219a2f448588eed14fe51d486790d12aa22a249f28ac31c8a4a845b090d31da240fc0bb91512a963c7c7219041168e120c23f8f7116ba3d84ab0557790260da4abb4f0b9026208c7b383692aef205441180ed0bb651bc40b841f10ca10ac89f94a32aee46040bb903eaaef208c076956f104a1824ab895771e1651a482d8dbd0772120c041927705f9558694f9560a07f205441180ed2ade4efcabb915d1e16416c81f8dbd03064542aa8c8250c12554298cd39f18e620947a68819167e206c51392a521d652ac8628815223a432498c8177094217fc54485db28de204c4d9926d14ea3bac8658817147638e45598a81085a21948f5913f216252a47018b5322a23bb4943925921a242b45608abd21f639147218f8925422d1c87e8f8716c23dc45ba90d3253e52b486e916524de2f445d08ba71766439488893591bce20548f58b3f144e311c95689a327023deca995165986a4fac61b503f902a208c076956f1fe240fc01a8f30a633447486481770bb6460440b53bf904603b44129005294e4efc1d89040aaef208c7d083d722ba529c8205551a23a208c41295512ae2378c9df9004a73f205440d8f4d10424f8c40c91cd25de4e7c2ed8e39295228ec2f1946f2aee10b440e842b10ca107c24a8c4726320d7ca928dc70ed6459433a93310f3e45e461287a52a862cfc51392a521d64314a558a83219a20548f5836924da42c47768a7f28ea433c8688bd11026156493789b31d8e0b2c40d913f085a2d4c40e92ef092a2e9c32c94d51ade37348f691fb29922acc5608e4525422d848698d4914ea38fc5538abd1c862d1c7b88b5d253e437486f95791f1243ec4d190a6aa8705d49ec917728fe0bc40458135227642342368e7b006a0ec48af53199042206440a8f4d25de4e7c2f1946f2aee10ac432842d083e125440d9319102a206c9f182cb0bb638e4a548a3b0bc651bc5a9881d25de12546238bd12a86371c3b591650cea4cc411c82fb27ee0c145598fc1017602e476f81552aaa449a7e0c815103644fc165849527ee526c6098c250ab2289c95290eb218a52ac54190cd16a620748f592ef167e49b48588eed14fe51d486790d1158239149508b6121a63f0424a82cb05f6023c18293f70ab2205440d93e3227e19647728dcd1b7a4abc18c83131e0a4ea41cf908d006a511a7e0ca891dd64f9455e8e43168e3dc45ae929f21ba44fc40a91eb144e546487d8f89257e52b47e08dcd02a63ca4799908d26fa54327e0c30527ee36f49578e69063630d491795170fc231d2aa1c55924de289c95290eb218a52ac2ed8e3929522a0c866881b102a51bc89f8a3b0bc647ac24a8b3f174e311c6fb95572aa2433c54490d11dd605d48c091512a8626cc936949b011e42c4609933d26ee3bb474f8a7524b22acc63a90ad15862af487d8e451c863e249508b4721fa2d847b88b5d21a64a7c5ba90dd295a2e845d990e52222493c9ac92fb24ce4d1478189a31f814c6640993191b8e4cc411c95692a76523484d94fb1b714c666f285e128de21946fb929d1b8654ec98c4d498bea19148395579a99208e44098b53103a2e9c87e92bf295a2e845d9911126b2379c8769579248239a45c88b9b175e2f149a29381185a30fc85c925118ea1f846a45579902619642ac8ba727323fdc2d585a90d862dac8808f03268a4e046168c3f2172494463a87e11d3618243ea4d49a45e0c846ee552586d2204c2ac835f0bc610ac20f84951bee55440ba93d922ee51fc04782f122764cf42368e7b1d3e0ec48454de582ea4602a9dc86504b649d484d94faaaab0c64aaa4ee5a4523ccc772539faaee10b440e842b10ca107c24a8f4d1032206c40a931b0d3e2084165939f06d20d7c409904b02ea4f8ca9d93d9011651fc09a913b08da37941d8913522be04f4a9253e389660d549f1504baaa237da87fd12b2619426e24a83bf2ad244aa9cfcb3f144e4a9487590c5295620547a6931b2aee10b440e8821134638dc9cf94a91506433440d88191566380c86882cb17a21a8434f8b5323d621949778495188e176ca3785e11bee28ec89f929d0a56555c8588ac11dda39149508b6121a64c645448eeb02ea515c9f291512a86204c4d98abd2936023c93793772136390c6098a750c763a7c5a390ff209631d47b88b5d16ea16942d3929f295a498c86e8c252a2d4c666e184952aa2181c409933d291a023c89594fb252955de40c85db102d526e1c38f1f29353d3640c881b102a47349e3841710463d3440a946f2aed3d36412911d0ed2184430785db0f3e3c8c9e6d3cd102d4f4e9e98f4caaef208424a88151036105c41193c710322cfc51392a521d652ac86291cd188e268c71b939f29522a0c866957702ea)))) (q (q (q (ReplayFast.packedGroup 6 0x46fa836cd691ad641b26fdc385023610249124f0b9e162062a7ec39529f94f8e20d93e29c3f14a470f5189a312207aa48d491104141fe83f88229b0b36146fd51d98dfa47629bcd3791025384e7d78e129e073c0c8fc4f89a5f6499a87dd0fb1f11390e7f68e432735523612d948c9e4b01dc7925555859655327e0c17d02fe49d2a8dc07d2a3555e608c81171b714a8e9518f88a91b0464a46554387e20fbc6de508980f24222a99cc752a253a360ba818d03853a860dd8d07038538467088ea11d194f965539486a70f4e1c9f24e43810e3dbaaaed55d1e254be66a3937d10b64be42bc5283902635c494150a9a152390a837c8230f4e19ec78b5063a0c6235c80e4d479e5a11ec99d4d8f893245aa838c54120e152d64098f33296a363aa92ceed1c7d43ee8528eeb21f5558661d8d7ba1723f7a8fbd1f71c3538e671c94a8aa1f0d7c89d54ad96ea52b293bc7a70bc2178ca2492769e17156432c8d48a8af12541658813278a08d41b4808d28ae05f40bf8fed1fce4a52a4ec5e3293a37da850c8251bc64d8a7e9d2fb1fa537768ae838726c54e1e9bb8aa6aae3205c51d91eb1ef533de67b8304aadb208415c835120ed4b1e3d5864f1d75337693a9212a3b708bc8495507846e541a956c36901760bea6a5c9cb01ae2722764c76923793f7e6ea8f811d463f7c71a8ec91c8d44b61af882ea087208c821885d20794c0e9818dbca09719548394e4f847237347328e4ea4db2724a88c0d92a21473e2f08df72892473a75cc69526363ae2a3bcdcd27bd4dde7e68a88a18b43147c455179346289c40a8813136649bca3654fd822e53f281fc1f320014f3654e8a9f2502076c0eb8fc2a0834e0461655019bde1564a328fa49c2f3ebc70b50c5aa7243eaaa5cb3f103620745aa8fcf29e14d365b48b6b27ce4d32a6ed4dd0af1379640b8a3b23d6429a95fca27102a205c51d91eb2ab54ca6a569329257d3d367a688191bca52cc4118eab182a2054aa588211dd6289c95290eb218a2a2486594ab0bb651bc2f18817147638e421691eb295220745a98a83250e3ef48678ab31582391471890d92a021dcc6f18c251d3e41040ba886d18e64f344328823102a105c7b3913f207d4f3659e92a116c22ddc94f90dd279a3ef495290eb29562a0c9438ac11c8a4a845b08b77253e2a246238bd12a2e52b45b98b5d168e390c55e93e524b23bb49bb90b1011e51dc93653cd90260234a3b5041903237942f195010ee63a7c8208f4d2966208c2ed88172a9612847838c251bc610b440e8fbd16a63bac51392a521d6431454490cb295638e4a548a83250e433c5598ac11c8a38c486c881501da4f34825842b23d6219420f8a3b0bc251bc7558c1510422e9c623912d23023e6c8a8881324da20bc89393ab21620d7c8d78bd11dda4f9455e8e4326fe2d845bb929f21ba437c9278d4b07723c7caa28b91255a0d7c6e18865102a03b48ed833d067644d46dc8cdd19be4b1c81a51dba3b60ce49138e0aa3b712841dc82fb011e3c9a956cb9f17662f249ac92fb255a476c6394d4b904603b460a9469207a105c23b8b3d18e62d1c6a5547783e649aa6a5d517277f2d74aaf52c7a6fa4b1aa80c8151e9a20646f294b32082412c2ed8817085a207434a842b10ca178ca37882301da552c41084a1239a54049909469277e528c6a583b907ae05dc74f835f225a45446e38f1f224e511c76c908ca083552c7758a27254a43ac8628a89219652ac40c85db1c7252a45419287219e3d3440b842d103a3ef4215881523d6107c51d946f1bca52cc41180ed182a2e9c8e6915d07620e1c9b19321208231cc53a9259281a4efca51848308fe29f45618b9102ee20bc7229181156646bc718926d21622f4477694769bcb20547a6954b10322084412817518ea3bac51392a521d6431454490cb094252ac8e685db102e28ec71c842d23d63794a54881d16a649b454192870d2a3ef485890cf17a23bb49f28ac31c8a38c486c9319261a3b5423b8b9115663b4455e8e4326fe2d845bb929f173e55b4a568b7316ba2d247c4951921f54c668ae9318aa9720642ed8815102e552c30485e3239a3d34a59882301da55c4216881d0d2a4e1c6f1882109423c1c3c9842b10ca107ca37904b279a1d2c94c8ddd1d3214ac99e90a1059622544098f0b011e46746e6950f05923fb40b89154aa1f204c771950f1af636f40669560a097208c07684150906416aab0c0cf105d4f36411847f07aa40f2ab8c823239a45741c395712642176c9e64f0b9046205420b8f0aa5b33bac5534ddd8bc612843b98df70f2651bc2ed860925323a64a3288231e0e4284216881d0d2a219420f80ed1d3214ac99e8813011e0bec84a83b928d240f420b84151e8211fc243919d24fa35bca0d83171bba449c96c882ea96747343b491bd0bb61a549e65387aa024e1aaa5c8191e9a2094aa594b3102a51bc4128f4d1032552cab08477261a2082a59d4b1104155864128f4d1032552c40a91cd10461e9c33d95611042176c40b842d10ca2074a5986950f3e1dac6fb8dc30bc64cdc20f84b30596357c3a5855d209614ac99e95251026023c9498ee3212a01046a3900103e220bcab7831f20dd49de79d879eaac31e9c8e6882105960cf489a85db102e10b4432881d0d2a1e7c3b585e31bee4cdca598fed297e204aaa5d1cd22ba) (ReplayFast.packedGroup 6 0x1b9c95093072b2b2a9c72255439396272406b9542aae755cc6dc526d9c5a3c2c4da5543a66a550c93655938ee637da9a5d2a12695387670e8e16ab2335bc2df91a0ab1f1e9c34a879eab1b13c42d3857aa5c7157c9714d498ab23522ac5c8130cb248a2a25c8d9289556265bb929e9d931a547645587a8c23f34a82544fa15e513aac2c825070e125473a55839f7a2cfa835c25f20d5560640e8b531f7a53c2abfd29d1a91370640d874b09da3a92abecf231b4641f28cec81b0d2a4672abdc81d16aa3f3c9df55099c9a54fa90cc25f24315286a8d8db8a9df1f84a774e478a561f8433d874b1e320ae433d87e11eca14ac04794bd1c8e1c5a87cc40901da121c1d754fb8e965022723c31121293a8e7518e46a13747a488452e585964b92a9dc5431fed42a60ba9310a4db49b44e55377a90e4ddc85452e586d24b926c9cd931b563b82941cd6f25054c0e18d93029c372f1470d4d419e06386a86ed37f16c14c065e38e1aa8ef51dc9e84e519ca24c02715c5310e621c5a9dcc11f27714dd65aa881d16924cf45ae8b3d1f9e557a972c49925c9536ea6d9374a34317d48d086169c7b38f4715544589325112ab2c52b1e314b8e3a584ed25c546368c6889f1d5d469644f8ffe9ee31daca6852d99c5a42c29a5cb611f7f2ddca555517858254fe1a89490a9772f448844eaf85823aba98cd4611f0d4dd6abb9375263220629bacf4d102a4dd440c94bb1032207421685db102d4c66a5991cd10421d2c33d92770bb614ac40b842d02ea207434a9319231a444e7198f18a97752ec3f0876925da125c410881b27c605d42f085e30bb637dc94e8e9f102e3d9420f842b10ca3e6c889808f22ee206c0e7955d2a7d52ee34f94baa6eb206459f8a27254a43ac71089a31c6e38ec9ba945329522a0c866951714fe2a5c7df90d110423d347e58c472aee20549a58387076230946098c3525b210b42ed8816a5b320745a98bd10bb6205c51d91eb2a7a4b6472292a116c2434c7b894d729b13dc65448eeb2a32521c5a38f7116ba4a7c8d294ad21fa2acca30534b904255dca5851a598ea5434870924f21da469461f8c2d25f64d645e48bb517360b2c7598b90a503557ca5693e721fa4a04a30537590424dd41ce839f103655dc40a934b0bb620629a5c817291a3974aa65375aaee52c4410530386420c5c981557787f655da880cc1b1852310485c8dd51d46391ca978f81187630f475595639826442a96acb3d2679357e15e8de90601353653a8a7d1c7e4b627ebc68723b1532e5da8bc89fcf3fb47f3533d9f0e557ca568fbd16aa43f2ab0cc292ac13f7e61d8fdeaad30e1c23b930caaef2084abb8823070e55a440c91cd1e9a2054977847720860edc1dd933d103210b42ed8816a67b207499085e30bb6205c99e94d71bc64c3299ec175261a378c94c87c9267a532c0478fd7102555deab495771031541653a90a71dd65182abbc8210e9619eca5991cd24ee176c2958817085a207434a95772a09496623d930caa0b4c34719847b1e31555e246846d211555a60ba956910323d34aab85db102a205c40d842d103a541440d88210bb6205c432842d103a496424b833d0666409c6a684b31abe557496a5505902653dca6c9504a4b351bca6b8f0b1bee53644098dc71046029c0548db9070e105c84e80e30882416aaabd569156620646f78b3f10363d347e58c471abe289c95290eb1c42205453a95051502433471a85e30bb6205c51d8865085a47ac20f8a43103a2d4caba882129b212cc19e833317a235a4a6b9557204e2a249cf849702ea3bacaae925925423e6c8bb92d5038654745b0808f102626cc7c88b4721a64cf43af926f1c5a3dc45ae8e9f231e4afc94f9563215a304ca3090fd295a5434870924f22022dac7b0937508da4d2c42d8f46a203304c63a9101173a2ed45e489a326b2441cab2555da7b20abcaae543ba876077492f54d98bc253646fb5569aad2125c41088970966206c40c8f4d1abe2054a82817521ba35042ed88189a83205c432841f1f3617842f1946f22263504a9d93d9105e1da48bb92d50386375c04788131f221d7c2ac8ddb1ffa16a42d59285247e1a7c7918e9f2679444e98d825b04ae444c6fb8dc32256457aa9dc49710ca05d47cd841f103635049ec882f22ee070c2368143261a484c045912a9a83206c1a790771a82409a86ec819103a10b42ed8816aad320647a694d710362054a82956921ba1a7c6fb55699032207421685db102d535e2ae94d6a1bb17848898df7253a535aab1c3872ac611dc1db908aaa0b208c1c395049f8b3f145264e31987e544e61a92e1186d499e9c09267185a3aac61f90f32a253b3641083651d99486616a92189c23384441052db9992331496d4eb99d722082a5bd4b71025488e6b48d6324454e366b28d6b2719433e8678e309c07380c71850d1a19e434271ace0321a13a8e7518e349c7b3a8c71e529fa53e4372a86d29f174152ae94f8b9e9be737cca5550eba1d652aa722cac31c8952a652c94a89dcb0b2ca80554daa9a20828ced19d10353a466f78e90a16b232485a556782e2559aa5ed4bd103d540ea8188129dab3b544124d499a922062a68c6f529a150dea1b8814a947528c40a544382ea510a9ccd39910254e6e18784a105720d940428237060d4cc66b29330a337358c8cd51bf9ad2)) (q (ReplayFast.packedGroup 6 0x574e7c895d29f770e447dd4df59bea204a963c7df258d55a6ab48824a4330e7490c54d78df2535aa7bc6f929ed37ae6f58bbaa24b206c1a89124a25b44b4aa2566d80f24bdab35ccd3199e4aeab34ccd919aa4aeab33cf910cb206eab32c81f042a0c2c9c24d4f9a9e40c299cc57d26fa4ce27e9c823182a3f4ab31c08f252939b68e684a11cd9598640981f319fd597e2508f06aa8355040e3565d9cd2516a906d03b241a40aab2dd01319da404267fc813011a4e9267dccfb19fe55227d1c82301da3e8ab2cc7692909595e66f8db89f47105c7d1502fa05e205296ad2d510355746ae88824acab08b473e56539b9a3beaaadd55b1039501e3ed9406aab7541c11b9012a98b5314aad52e78a564b9aadfd5bf104950667d48ceb283139f640e8e7d1092404ab28c81f04363bdab27c823090e208c1088f20ac9b30ec63994cea3170e348c5564b8e061c046fb8818ac933e5440a56478dc6419ab22c353069a4ea2686cd0d1a0606f2684cd151a1206f2b21c353069a468ab20c219208536463578e650d5a3642b1fc1cb02a640e29f6c1cb211d4ed60768487276a4fb2b16c1cd2c5943e61c28dbd1e3e086487c563dac2a125c8544deb977a47a46f5563b90263ccc6df85411fe958e608d8814ac03191ca5c9600a41b4a3c906563784c62072b1acdf7103158ce01f8e66ac6337dc40c4e8590460e148d18e84a0f712d483d562f80f2067ab16c07903354ebe10593aea85322ac80a4f6da01e3db47a09428ac57207c23d82c1210535266a48818ac5305d47cd4ceb9f5233ac700562790ce40dab12c079061e41529b3d367104957de40e842d008e57dc9e75367a6ce23849395509aa122082b11cc7324cd382640e83651c11588611693caac3f01e4aa450e5976a439492790ed21ea3a8c85e90b9187e30b497d93591db62f22b0ecf4108f6403ab0dc81d1d8e3c744248e7caab728e440b8815144a3f94aad56198d821afab0bc7350e7220c2b0ac4bb1041584e7378fa919d6483ab08cfcb1725571eae38dbcac1f08249d74d1d904636f410b8d1c9c33442c70c4f81a70e5472ad7d52f221a56bc7c0560d978e4d1296bc5ff25ad569e0e595a69a2f4bdc8418d371b7a333c6848d16aabb072c0e6955d05560acc6de55f580f257d4aa453d985324f62b05c0451de9582640b811b084a48f47bb9607902e449c6de80f925a5581608181f3038d580e8938fa8ac0344fc6de5303863e4c0aaffc15301ee3ea2a07d40f104557960a98157224e08bcaf255fd8236177440b55fb902e046c21495ceabf307a40d14f21904603b479055c9ab922092afbc8852051344e6898d0506014bde40f92f720ad57d640f8d1525ee57ca8eeca7d250e2a5c8ee55f39a2a343482b539d8e9a4e72af8c4a1060d4ade70592b6abdf3c7ca57cdbd1e2652ba787cf0f0f5a40aaaf6c81d046e0d949e78089239157ae37e86ff1bed57a61b293b3846e4fdaa93d52710454abe9578f1f27664fd2af3c813010642546899002abcb4abc78255e3a66a352c6de55e182ae339c84653879c6e4304521957514fe428c9c38eecabbf08d41cc93da9d0710349f08e831035577611a92b6abb730fc928d0b924a157667f68f24abaf17f47fd4f6b902e3ea498791269fff209423b83871ffd38ae3a58e2aa9a330d461b91ed07d64b727c5cf8b29a137867988f131bc1367678b901b1b3a3daa9afc6e326bd524e6b884f129254dde8539376a5472a24951503f9026021c81f55d58432449aadac74b1dfd47fe41183851e3e4752ac0cb3d2b0141be8ae838720dd392e6618e4b00ee413295dca4d149e4aec40a8fe5102e47fcada55d3811e164c8004ff1902a4df40768ff0a56b206c1a892b4aba3182480655cf82ae00fc77a4dd98c961f6c6ec55cda2c23c12702c8131e3e468c01e81f101a638128d8c82104c646c26a6ca7515123bac8575267984a499a776ce372182290caba90b11dda353453a90a71dd6521aae5d449266236eaab1cf8d2402558c61e55c9892e39d2ae3cf1f045a0f3aae2c0eb07b240f2697c8250fc234ba7cfc1031f3d34be88b9004a4130a9c9044eef9dde34bc8084edd90361a5476e55c3808a0a32ae0c089037556fe74f9004a0d70b2483555bd8116566aa1dc28f052a50eaab0d2fb178a30b49a28c3f18325582addc22d078d378603f9176aa533c4c14f93d8a7cf022c9f3543bab5250ea9bad55f26ea54a46f0947128c1534e8f694d324c53be677c8a3a9b531f9c6d4518790361d2c8c3881a9f7705c47dd4df59fea22ec6fa4cf79a4233daadcc74b09e63a929b3c8250c124d9aadbd5971b72011473755b582c236f2696cd391a5956ce01f8eee9a5b34b41e35369904a17fc9b455b182ba20ba9aad355104956be7558c3aab5b36f4724803f051956ae0f98e6ea40330947559200a9f3394ca7c55978246565aad4c1e503c236f2932d2651875569e07b81c6ab4b3c4c0e355a383e6566aad0c17922ad4fee24a93faa6874d0c61a4f839f060d72acfcd371e253e265ce8c131e062ebc9a28bcb26b243a47c4548189265202acecfaf008e3fdaacdc497020606ea945c49725153e5e2068f969bfb19646fe5599824205e407f94e6a5b7125496d51e581f20f648f25597824236e2983c76925d94f9e7899176a1ab2d4c40e90d921aa2da45b593e716c2) (ReplayFast.packedGroup 6 0x28e47f2953aadf747749cf4ef18f4e19cc77856f98946112480650938b561d6c7fa4d37999e335c99d566d9cd259b46de54c5a98a42b2a40c43329015b5eb6b88169a67190c3258830ab1b208c3a5867b229a56348c98dbea7074e0c4115653aca637aa9d6c8171f6a4eb4699928aac2f585c5dd50d7882e174440a55a1873e5682869d0d321ae51e45b05417892a505a9ffc22727fe34dc84950b19c6e42c2b7bc5492deb1d7c2d156f382065b4ab78c6450a6a1fbcac851d7896612dc41754ffa9fe206a8fdc81b23f6475ca7f520b85964f12a7fce6529fe482a965c81702064b2a7ead35f0dc613c47ea5313826e4c4ab77c187030a40baa9dca432ae94eae40993ab2a7636eab76cab3273d408681088229a73207c6de8e69045e414c69c8f04a41f33ac9078fa8add7335c66c8cd3104611d4b455167860a0bfc7639166add34ee46dc5433a8663c4ab73c8190cb241ca96dc42d25b54a1641185bf1b3e18bc3169285203d5b9654a8aaa9a57207411b84951a0234aa808c81d16a63ef49df5245904a0af49224d2b873e44ac6958cdf2021597615c965cadc729d477590aaa98335b4a6056e181e63a4ab6fc5350b054e767d7931b046e0d9421686cd20213aee3258ebaa98335bca604eed9476205c40a8a271dd95b1e79996c69f070214893537390461f84a934d439a864dcc7c1939cadbb0ae416582cf2192207ab6dcd3f2b595b662518499201d5b5e07b81532d515a8640f82b906a25992683c20d2ae5395672a8824a517040c675928b2b36341cb5052df8206566c0dd84a3201941fe83f92df20364f1c81756c78c8a5b1a9e7c81d04664f3ab69d6d3102d5b562b8856d1e355b4e2168e00a2ab03f48aa56d189da5332b67cbbb064e2ef2ad9c81d1c9210b4ad9925cad9b39241168df8a0e314c483856cb9a5641e2a66d4cd10353ff640985ab0eb23ff2a43cfaf239a17a47005021a03622fc81050a5a14a3baca434d09902e5aa46849126a323464440956c9842a409ab4dd69b1049585eb0b8bbc9ddb47ac776553786ca54da9ddc4a327753396a0c913c9a5734ac6728db8a267205420b913310294bde40f8e6925ed44ce899912f1cd200dc8194e718e9639c2b63c52f28e5519e409803d28cd5b1640b81572066339c76f56c388ea398ab60c163105d46163819184ad7f1dd46f18e9523095af67a084752cdd346e07b8d1aac67205c0ab96329f57086c7d5506b842241aab5dc81f057245ba838c5a50e6241c2a6ac36529aa2072a18d4312672206ab5cc81b102a191c27995b50e9639cc8b156b789da4daa7d8c1031f613e5e2ed88171f2e174440a56b5a2f6086c80d529781ca4a5ab59c81d1b7a48241168f1ca4cf4d649a28de724cd5ac62ec8dbaad5f174440c4fd5919e3f5295fd0f322014a06aaf928116d549b693692beac2730b487795daab2f205c08184252bbe0214acb96129e43208c1078f20a883128494a55ab902e048c02095aaa7d73c7c9f594409bfb204c3af8dfc9cc712547314e6d8f7e205c11a8e6cad5b208c1c391a32075448e1609122ad5703fc74055b9ab72206a760cec1102d5aa640b8fa910923a4a682cd052d4f34440de569b8ed25a6a77dcefb1b9237aab52c82106d255b2b51c22f06160bfab50d41901f236f2a34c82304320f5ca345485a22e5212b4fce9525d95a7624a82bd247934be41286fd1a5d4e96409808927495a6e3f1966ea09b01d403e904cad333c34b2056978abe157488b5695903a0dcc11b93cea38b207437191c4ad2751bc8e688c72b9d48461c29210ad23209423a83872b91497692e8dbcad1f34148bb554faa9e06ea940d55f25021b9c5b4568daabe2e6c8724f3fa68a3b6c5e25089810a4222a8fc7f92a3d3dc634f8f70a34b20948d28f3eaa3f1bdc3b4951ead17208c1c39641904636f478f9640a02f1d2c3f587b30c96405a6c7c1751b1d5a262ff864522815a1e3b98d631bc55a162509446a9cf4584a734f638dfe3d8ab41c825072e12eca58568190461024786567d897259f283ac52928e5496e40b842524b550a640d942920c951966f7855928ca41d2b3fc58128e6517ea2f881aacfb0d9c7c7546da44e36e2704c82524f64d8a912c11b244958deb1b8e08a98b38dca62562f890e58ba930d26128da2052b3dc82327de21ecae24f379fe641cc40b8f91008e380479b811d102955364108e0b2a9959e62ac85310e96169427986470b053e7623b8f9d104937ce6f98a4d21d64a945138a2510d2293ab3bc4a30ff54e7640f939d06b54e1e6f780aa9c2b206ca2f8e149c8f1bfc72356018c8a58026cecd871b3937866658de0a6ef4ddc77655b7ab6e205aab9ce0b2ae5481e0ba9206ac7b0e5cb1e4e279c4e4e1aa5cc64529713e067138f80aceb37dc40c54939ade524a9bad3751039534ea69881eaaff55fc40c55919aee5642aaad555104159266b596489ac7358c6fb5625ac4a207a741c4091d0556aead58816ab9f573c40b4e4b82f6392aaffd5ff102d5786af088149fe3191c7f84dd98ea637629afd35f10355716ae288229bfb37f44095599873e56627cbc2551f2d3abe7578824a31b46344125517aa2e2082a7dd4fb103d59ce2ed8818ace3176c40c5557aaae209292cd2591049421e1cf817d252d3b2e4128ecb210d59be412900f11ba4012aa2c7d31049))) (q (q (ReplayFast.packedGroup 6 0x5d668569539266a3f129fcc42527f151463399114a9d353a4a2854bd8e9652f2ba3c81508124a3a84bc8131366425cba35757902a046c206913ea65b30d43c38c36a04710348115423974e3c0a9d9c49527654d364128e9526cd4f469e8934d10363f3c40e53dfa7be508c9965755904a1c0493955fdab1251e494f5143a286205c2e495fd1029412e2ac864320955bf671b96fd144d55b6ab68820a84308dc250837328415d4e96c9538a873072ca1c5751839a587a994ca3926515d3e7df94ab28f351e45ae4df99bf222248144cf199e2339c81b574d903e1bfcab24fb990360a3c10b8fb8ae9712641658300ae93206425097290bb6205aba3d547249238eaba2d1cd0f7e205c0f981032e8700f4b7f53cf903a333466591c9279d50ce0e68f1f28655d06323881508123fc2b9fc6cb0d924192b9ed1271b7a33bc84653c1811a4604436926aa8bf13dca2f53a38572207c16582cf02064e8c25090c9223a05dc7ec53a39046040c25093a2a9535bfc40a4e379c6e55d4a5493c121615cee2ed8818a49b2e4440f8c2524993c267848d1cadff5bfc40b5739902a105c8465737902e380477a81f52e135c248935735aa4a3baca0f4efba68a3bec5e2572d902626cc9378e40a4db55d47bf8e2ca2df0d94669822b2cb955b61b282532ad94bcea9c8f7f21594b1640981f3258954a60ab81532a6d476e89391db2667449c18983192751568e89895a2a28f205c8a392d29dab209424a8ed49e6f3cdc9999072a7b34f641518f12a7b34f64a944d25a14a4a1a7c4d4f11f11399e40b8fa91cce03e401e8e689a5334a469292f3041a34a440d94b3078949e640f82b924f245bc6858dbcae6340ec43d903c9c072a247758a912b295bee07090869f173e2c6dd5289a512207a716ce2d2aea52a49e092d8a6535cbc52194a92dfa289c96c544ba896207a7f2ce3b2a8e289c7f293291449512e33d87ef28964622863d0c72df55cce71f90a5219a4a1cb994f7dae5e3df2a55cb79295554365bc950ca53f2de494f50d396ee54329bfd37f21a547d69bf8b62a5434a848694d2fa5422d8a722caa91c895476554951c9be737cc5414e219be63882875d0eb150142968758a829c7f43ac7105261a4c238fa856d261215938ee9308a7e9c6f38dc71d50c19c6e4302716ce2d1c7552867f694a0acdb59b440f4d079996341a945d28b102d389e71390a4ab2f022cacb525da4ba2072a73c865103a381c07f91c8a26b332c89a531382764c4ab62d6c51029332666494e69bc3333c6f053779c4e4dda7c7c3771f1d537ea6f881ea127424c40954e5a9ca20929afd35f103534de66a8d369ce339c440d529782e24a5ab61c2bd2d8535a66b48d2ea40f0e1c9035375a6ea47d2b2cd6591049427608b909ca7ab1be49ea4f25814e3c92b24c5d11031525ea4b88129de33bc440d4df19f5e3e4405e8df0ae171bfcb855707ae0e205a7fccf91011e02ec7fc5351998e4d428aac17122a9358e6b28d629acf359cb245727947637cc71c97271566380c9cf973124da5cb298ec70326395bee86696faae674e7c70156fbadf6380ab98ca83250d5cbe71690c0ae5b2a0c53f9474ae570e5c91256e595123bacb72572982064e8ab93ce2115064332b92ce9524e55c8e704881eaa5f20646a4c6591a9158e62e896389e8f4ee4a2055af9026020c6899002abdb207496d95ec9bab1bfc37e8df710314a8e69e8d2d208d3ae622b95bd225534ae6958eb8ab0f3bf43ad8d32a26b44ac89a4fb39f66449a84ec0ff2139429e8539586ab03560440d4fd396a62d7440e92812af62cf28d9cc1521c2493c8d98fd29e4b0b0c792503f90260db481f4e4b9992392a8ddcd7f2375561eac392a29d6b113c22a8eb4a07f204c023903ea0c7418c40d4f8f83f2124c25b8f8e9f874cd46a58fc31ee5480e4118c151832480c85c8dd52b5e3a8a992d3251e8e3b8ab52d31b0d2a5a9440d4ee59dca208270cce192a5d589e40f82b92cc948862f18818a7af4f5c9105719902e10b4081971903e6011cb1351c1902e07cc8e054df8fde537aaa2c8250dee1fe4aa25721974e47e279ec4951e795c7e40d84f11b0a15dab8ec8190ab249a2994d1eb102d55eeabd93292abd42260e6830f2111364e8c98d929c57394c71556e9abbe5ba2a50ce0b29415c6e40980831a263b8aae4c82508ee0e1c0ba95c8a1fb11ecb0a839708cd52b6aaf94ad28f243f2a40c1f529015c6640b8047085a4b2ab8bcdd51c795c562168e06ae2708cc9e55711904a1c0c9b3570f8ba22062ac2c82508ee56129a8c82319964d42b86c82302f655649a8c20f26a15c2e30694bea6bf1d2c9af4ef7903e01dc77b556f83f255baaecc2692bb24462b84c32906464ea283dc48503d60d4c83d502384b212ec202517fa2fe3a3c81153db84724f6ab83c11b19b2335466884252c0d491e9b29246a46b48d42bf514f904616f48a74fe190260da47f056a79cd236f41178304a6df204c9b780812d4d5c1641286f726d15c0ea468db8ae0347343df881703e6568c08180b92dff589c7005613a5f6584a89ed13d1e2653be14d93d89c0f20741b28e06a0d31dcc7ca536ba6d6206ab7ac5052de9456e08d915b08121da441155c189461fe4ae04f5b903e3d6c834917b29dd53963f994e4a79f20741b693cea237184488d56fd902e) (ReplayFast.packedGroup 6 0x179c410881306d2540484f881f1a160ae476f912f0c7e35f42f09149250318740469095263a3a546f195d0a293204c04692c502061284af88d05229154062e888149a173ebc6858f912a0141ae1c9906aaa03208440983692a065a52a73c81306d2540ca7393cf2af15a56b4a881c9a17174440a8821213e3ebc7c8953f0bce4b0640f882308ea1254b7592c1023a3b7a960c81306d2207c15c9127225e055c0a980832bce4d0496090032ed637bc685823920ea415cb3a8701237d52a6a7694b3295154fe84f881f17a2179c7d7881b167e4e3c40e8b532a7e1654a8096492502207c41082b91d66205440d86591042207c1a882b91f22040cb7f842b083e04747f48edf02aa503c238846b088e5294ade96fb24e94a06639969b174e1964544881523d626cc51d972f148649b451392d92a8e2a447108df3219a3494868881f1db62e4c7c881032dfe10946238ab31b564e7c9bf8b471da249e45ae90df17662f2493397212a324a02a07c157103e44bc82992f7042a34348935501a13e206cb248823102a105c40f821b281954fe84f881f103620842f38f911f5e204c1b4953f2a06095c12d92751f22204c1b49503103e0d4415c95010202503c9e096652eca388ca7695e7102a449c08e8e929c471f8c98e93070e0259d2a07c82304364584a768815023a435cb7f80e3281e447c76f8e2308561204a00977d2751427e84f874b2a9a22ec2c48feaaa9b427c3a5853510423e443228faf10260da4a81954d1dca5b7c8c18eb12306427c3a58faf2a9a1e9c772867b0fde208440983690c8a1da47f5977520025bc4a8f86191c8e38342de9449299a36546bc9360a003204c7c893c09d632094165849528e63ac4b789001015244ac761500190260da46f690010b5e4664af64eb190263e449e05695ad2a4b6c8e455f7a25652c29b0d27b26c1460e7d78f911042427caa687a71dca460c40a881306d2540cafb948d0d2a3ac42f38f911f5e1da491f81032dfd3ac641282cb092a44ac7614ee590423e4440983691bde4782aa6c821104655347d78f910bce208484f88231dca2054758881306d2540c3a587e71fd64d04ae984952ed2449c08e8edeaba7574c05492e322c204742f08edf24f65b4c89355d390260da4ae98f6525c6378c2f08e08aa9b20941658495070e3b0a9a0c81301064d048014eb19042204c1b48f911bde4782af2c08320064d04a394ee59042204c1b4909f1f223ebc8c18def23c1427e4108f911f5e206c84f8ee50cb25b7440983692a063e9405494ed102a5794412849522563b0a772d09f1042179c7c88faf02063b9433088bb0b121644b2488152dfe10b440e85010a063ac4b2484a110363c9caa688150a6a191420b80ed2cfe40bc0c6818528fd5536aa687ef0ed25dd4216881d020614d43228dd529b645ecb3f90911c2a13f475496771b6a3a3483f5677acee3dc46fb554d9ad237da758c82505963ac2772cf912782204a70ecd791c39579632c87ef0bce3e447d7951f0ed2579c9fa811d1afa178476f8e0922565792758c82502ea3ac4bc1c19528fd427e40d88210bce3e443228faf10463d9c84f84172f06196440983691dca5234a8191612a9a55e40718edf1f42449c0419003268242446bc8d7f1c2e143c7c996af1c295e0e84f91eb1f5e179c40d88232f0620847b38a3b1f222a2408184a12e525bfc40e842b083e5b842ca88bb0b12164428189b32e5e290caba8d2529da42148f589b32e5e290caba8a2725b2551c5488e211be6433459f90d124de1284411972916a6311c5e888211e4e1f9c6f189a31fd654647138e4526fe2d1c86e95fd2f0a208c1659206af0b31cc850966f0e0e1c145d38b91177a5e12842c82528d60b2c1c3817f1f824214a4a957908de3b7c0aa94a4af0b49e48d956e18942040c7b3881306d25234a8192c51b724584abc8d0519d25b84b2f8dbca13f53b440a4ee59bde157c2ae8ee5213e4282bc1c82104b237ecb248814a4f347d4ba74dab9566584a9c3ccfd270d36566ca8daaa5934b2493c56e182a65b82a9fc821057254fa97fd0ed25fd5b4e8ef8f06a9cf2074a7396d2adbf36046bf96deabef207411b95f69c3b35fc70e548982a6055ca4493a0af031964750577f9afe1602bbec8130106033c1b190029a1b1264686577b903e086c23a90529c3b387470a5779903a08dc1b995f6aeef195cae98041102d43fe87f88249ea3128c78a8f5099df0da44105097a12e339c6778819258a176c40b54518d26514284bd097199e20546699127102e176c40c5097902a51bc81a54ab9366268c99494ab24de47ac93695471c76390451385c914754ca69949096aeeb37543ea50979472205c4d989a324de390484b54ab934649bc7be50c595123bac8624efb9df6306292bcfbf24ae52aa97fd2ff24a15dce54896139dd6507a926cc2521a649345d98edb21c22f2492793592c255dc653a9734aedf55ec96a576da0a6415c6ef92150c8a15e26d4cda9103d5dae73482b9060d3a0640b810309420e14acb954ea90b521441250599b7244ac82c813f1d015da61c38f06ad1f3444b475767a66a4aea83ac64520e94af621692bcadbf1914b6f5765904a55648c65763a23237eabb0c0891edd3c6690a83511e315d7e5a48f86a02b35fc80a575da2124afe9c08c2d257d5d6e1e3889f0795)) (q (ReplayFast.packedGroup 6 0x58d2811c425072e408a935c6cd0da21e7a710ce2115213c168589546a02b360c80a54f9870e448a765d15d0ed23b2a811c11b20455a361da912ca4db10b4936535fa6be19c494e577ba91a3972a07ce5d240d5c56b8a881caea7205451291f12ea555be0f8956e9b1f5c6c6de52138fce1bdc38b57218bc238229e6d5cf2cb93fa6a929612a4db1264a948ef4ad8f35d4b6351e1902607cc8f0577395125dca710ce3b1efe551ab97c9b31c5a204c93794532e5e3494bc191eb144a38ec70156d982ee41ca6bed7831f9a5652bc1d5471c05462e13184bb2315542631e909ea07f204c7f6903f1b71332e6668ccb24ea5422a43d17b043650a2700d55f2a1936a640f86f71b513ece2018e6eab8f378cb9251e5a3ca571a89bc257226d400e86e9256aeff2d1c93c56c197762ef4b29832f064e5b02bb9d5472ee536066c0977ea13f39dc08e909f200619647d988210bce3e447d781032de639bc7009487103a52ccac7882522ba4c340ba9782a13f592440a811d1f223ecc80188bb0cb2164484f8d7d103e3b6c5c988250ed21f8cb6c969b174e31cc2f38a3b1c4216544d9972f148649b46f990cd1a4a2cfc8688a8917a23ebc08196f31dbe39bc40e8b53188e17442808815144e47ac7f4815725b24f34aa38a912b2a4a8476890df1b562d1c93c8b5d17662f2493397212abe4f7c042954e9afb2094b2c8f650dfa37da84fc5e714763884801859513665cbc521926d1be6433432c8d25167e4344559939f2542174451392d9151220548f59547152236ac5a391f52bfa206c2f38821213e400c2e88a3b0b2a26cc51392d90cb22a2440a91eb2e5e290c9369547152236ac7c88faf023a3fa46928ab3273e17846be84bb188e12dc25982cb1f662f4461281032a7e3b7c40e8b5302aa055c2808b5d21b6484c6c7881f17260d448979279281e5dec221846b182631d47b0968c9b1f055c24c8d8f2666449c11783051ee253e26c7ccd71b1d484e0aa8103093212dc259833706be0cd49d492131e0a02140ec926a9e0b449c1178fdd1e0a113472c912aa0073ebc7d990032d36596441287690fc6403c2f3882110260da47c882cf094656bc2e888152d2a207c91e9127023a3b7ab4ac6fd0dfe37da801d003103e174440a811d0c7e427c41084b709760b2c7d78f9110260da4a818fb30bce1914b4a8edf225e452432d8e1d0f4e1a549a085291bee49dc6e386730d8e521ca1480ff2e054d067d784b3096e056440f912f10260da4165914902a6055c0aa84952a065a5425d864528e636049a091271b9e08bc23d8ded092a0b2c0548333225634e26f6cded01b616bca888fdd1b7e375c782959122ba1fb48b88f009c3b20540a98157103e0b2c7d78f9110260da42f3881b1c3a0d44a6c8ddf209e4bdcbbe93fca9b33ebc2c093412cca449a801cd7d213e208425b84b31f5e3e447d985e70ba2205408e82cb10260da4a819695092a3b7c80194d92bce476a801d3c1102553662f094d71ca653627d9cbd10bce28ec4118c151f66400c2ca926f0cb226cc544972f148649b46928feb17263ab463985d115665c9c40a8a27273e47ac08e92d92a8e2a446d5937f1da2179c51d8595136647ac40f8b931f223ebc61297291d5639bc40e8b53188e3ef486e8fbf21ca2e6caaf8b5d1692268c87d4ead9fd6400c32c85e710423e447d785d1102a04747564feba00616247d988bb0e963faa801c8211f5e3e4440983691f66208c84f85e72006179c410881306d23ecc7c88faf29ce174440a95e5103e0ae431f8d7d0bc2047476f912f2292207c15c881306d23e449609280a007209425984b7092a0e1c783900310460e1c24a8f0710260da47c8874b0c7e174440a811d1dbe449c9a08feaa007207c23a85d1102a047476f815902aa449c897977d0106475c8d190031a2239eaaf2c5d1102a208440983691f66208c2f38f910c8a3ebc29a87e70c7e35f42f0811d24f63b7c6ee91df1e0e57948934fb390463ecc40e972989425ca27d9c8211f664b1428185e70b22427c7d78ce89f67208c41282cb2b9133a632c881b10463e44b248815082e33a4081881509423c9c6f185e1023a382476f84532ed23eca674c81f04365032b70c8131e3e035470252c59046208440d85e71f5e174440a811d10263e441b491e10152023496295032dc2040c67496af102a45848aa915f1c1651046e382352be24fb4734881f29ae37da84fc821213e207c15c92451d6554fe081842d2dfd4916922953f1cee179c7c88faf023a040c73794a8a48b179c922881d1f5e3e442e88815023a5bca922d09f103e208c922909f172654042ca89b32e5e19642f38a3b148649b4692882315664e7c7d78f91103e54fc45d85d12e4e2a2451392d9102a47acaa38a911b564dfc768811d1fd217842818fbd0d2a208415c8edb17a2040cb798edf1cde3804a438b53225e311c21590dd1f7e343463991b3174e121c75b8e9527625a1c6fb906d21021e7c358976c9d5b3fa40818edf1c0210ac686c157103e44bc081882305725bac6de80851a1a49ac75681d92c8957de99a93deaa033ebca808821104a3e4440983692a06478405495f6aa032084a7395012a7e179c7d786950ed239dc3d38f91247e040cb7f55019046427c40f95012489539e7d78f910bce539c2e88814aa03540408e8faf1f22) (q (ReplayFast.packedGroup 6 0x38e48f58ab32ee6268c9378a8921f62d245ae94ab254a42949438e0321ba55eca868bb317925c9c9bf95fd21be178c2f084a119ce449cbb48e0923f2413a673c8150bb604742ff94410ab219148a0882119de3b7c673973899bb17fca2085590c8a450467788210572128408191e119ba333c66a8085061e564484a8ec71b1a422266eca27254a176c71c90a5102a47ac51d89a32162551ca3a85ff2882156432291411c7e433408e85e119de20841a882b90942040c5a9881d23c2337420b93c70826106c4118c131c3e1da421594b3247e2cfc98d96a51ebe3c8c8688bd120ee54f46e18ec706be35f4b0192a12a265074b2c96fb1d6a114c9588f0b1b7249c491392851ea93376a208815023a178c2ed85e1104233bc2ff8cdd10461f8c3b4920f2546449c10a8f4d2d414a8e66e8823102a4a8c01b9165006a289c9528e3f0bb638e485290cd23d628ec4d190b12a8e51d42ff91e1103a33bca2088210bc2178c08e87e30ed2483ca598b3f21a2473460985590c8a45041a882b90942040c76f947b102a00d401b8a27254a38fc2ed8e39214a43348f58a3b134642c4aa3947529662cfc86887690bfe51042ac86452282178c2f0882119de3b6c6128ba71f4e0da4a9e8d7d25424bf41788e69094244dc22b95a6a26f0bc417682b90942040c89b92052262348c0e352fd9c122e4c5e88ed121be493c87692fd17922ecc6d5977e9f4f205401b8cef1cd204742ed85ff2882156432291411dbe00d4215882106a20ae425081031f4e41dc12b93c505e652729e2c81509424f14a238e1301be3dd498f9087097e356425e547ba8f63b1c1b4953d1afa4a849428dbd1a363b1c3b487e30bfe51042ac86452282178c2f08cef0942040c5a9881d23c234a49959167200a2f44b2c957d1bed346e68d83690572459c11a839d226d346e70493849e9b49ec7a651679d8e1284081881d2262459c11c82f720fa599c7cf869f2755459e89885590942040c8b382ff0cb2022c68d8d1920b14a1641187690fc615643228351057217fc6e7822f2d46459c0478661212637d479985bf250a3834b32547ba8b6425411a822f077e0ee40458dbd1b72037ca3d81a720714a8e66e88230bfe47846779441104217842ed85e3102a04743f18769241e52cc8e683512546055c0a991271fb608bc10a931b2cba411c7638f5720b94a8e40a811d2119483e2ac864522820ae440a84a10206483c7d492a3224e00d4b5196a1011644ac7044cdd8bfe51042ac86452282205408e85db104233bc25081032682337476f973919cf0ae440a8ce7006a3c7c9df95cd045e4fb46de55cd89420bfc04595cca77f20549f68e68ae73205408e973899bb0ae425091270272597cb51838b011633748b04d8d8b5a4acc6825659aa8e178c2f08c47174e31ccb2c8e091b1a2e4c32c8ed11c062acca269773277d580e2d285391be9387e25081031f5233ac7bc8155224e08bc1e38e1f2cb94a8e411835105723ea4675912f224e08bc10a92a3078e4fac33d9384a6834d04b014e1f87c60d9c89653a1817e4e82a20c5d1102602340f98cef0206205441082b906d2425489794411046387c2ed881310422054a468cef057202341b49095225e577425081f30206047476f803d2939387e40d94b30bb604747d4549d9e625502a20ccef102a208440992c3857202341b49095225e12849e281f30206176c08e8edf1f5200f4215841f077e0ee4ac880e9211e074c6f48481082a4b0c81d821b2966206aa04cc7324cd33be2e8881d19de207c41085350c8a17fc3f388230ed25dd440a84a1020647842f085db0bc6047493d8e0923124decb7d881b281202341b4948d22e651046e1949ca813204c2ac968928121564b4485ff0942040c70f9353011e553aa04cdf7293a3c8c6e38675047245e491794091e3236dc3a787471bba022c04292751b7200d469a93c7247e536480d4ddd902615648b98ec726f220c474d86612db23e7a69ac8151a6a4232a6ccceb291533be67785db103e536440a86450bfe04742ac9141010a37740478f270dfa37da6eec81f102a03b425081031bba597c90791271e9a3b7c8bd94fb1036105ca1b95eea9b317fc2ac8645228212840818f0b2a9d568e04684a12b4608d49054cef902607cc41093c10c8a204c1b4808d03e6205440f87e7094217fc677977529b21874698948f27da33fc6c756ab87165aaaabfd12f20e63e4408e8e66a8db4724a364cef90264a643b98775102a207c4108cef0fce17fcabf96751b863d9437f808f0c36477c9b495a1252a02a4bbb504f988e31cc5e89266a9b30b2c1679008a93b1784a4e557b96922d74abd4f01827e47f46de509f904611dc9f751a7ab06469a8f0c5ff23c2427c322855920e5564615c8369274134e604283009bdb207c10d82b922664e129dfcb47277e493297ecc4718e649445e892fca68308bc1eb83c69cdb0e2473657039ece5c0a70ec823102a105cb98911f1e3d45260448e4aa3c3204c7d785ff213e19144108369291e47829e8ccd919ae4f7a6b6cd6d1ade4f426bbcd751aee4f42b4acccf19a24f7aad7cfbf2b065dfaaa2d1172a895a6e41285ff2d354f769ee92baa01f2cf496a8f872a19508ea119344a03b207c5c98edb28b934d669a91269aff3e4476f4d839b0635fc80e51a9a6b231d48d456359b8e) (ReplayFast.packedGroup 6 0x47c49f493dcad8f15646b996c6aecb4ae44128499102a3624410836505963fbc96d842d046e040c91c95e9073a5114a23975b2af2011469f91270bb63bd2888cba722215a764108355096641e2888d11128f22eca905cba721c6437c5d98edb17225dfaa3cd0d328f254329afc81b0e964d7ca6e5467a25e4b4a952c2cb104136262e88d891826208c51392a515662d4c40e92b918ea20946238ba728ce207c5c98edb2416206c59e8fbd0bb628ec71c972721b23b4486f969d1a923494bb2939f17a2576ab4ed467103e3b6c5d38b9316a62074905881b1f7a362441185db2e4e436476890df144e4a9471c90a514762cf4609881523d62acc95c8825093231d46238813136a0234b4e92d91346578caa38bd128ea4e7caed520ba8ce207c76d8b931042289c952881523d62acc5a992b918ea20946238ba72416176c6a4926f147638e4b938a891a4a568cbb2939f13664dfc9618ed11766437c5e489a321f655ec8fc8bd124cd482ea33881f1db62e4c0818c252572209441082cb1b12304c51392a5102a47ac559849918ea311c5d38813136a02341b4920b25ca5a7471689a32a4250b489795e3214a28ecb9390b12a8e51d49cf937f25863b445d990df179243a45e8935925f630b48799251187e30d48b283b92381519e32288211b12208c40e92b9104a14d43f79467144e268c71b8d8910461fbc29a8645104220548f58ab3257220945a98c75188e39e42ed8d4924de59cc51d97271512568c9cf976513664dfc86e90fb169257f45e88f88a8cf206c34a87a70e9619ec97190650dba519c2ac914d2b1a53fc3b585bf287a402c6cf8616a8cf040c16584991026519c0f9808d06d205d4aa04f89974e2d245ae957b2a1a2ecc8718c13222243a42ac8535184a19144118f8925fe2cfc926874b292645f49314e7982060b2c40a84991026515c0f9808d06d252342fa95dd2262581472b8e79031a425ca4e5765902a47ac5139764ab475234ad14f899826493c5a38b5d174e55eca868bb31f124bfe60988232d2a35b486d92feace74a9471b90a528ea59cc51d8f04aecb5dcc0ba92d9230226ca7f3c813011a0da47f3546790260da404681f32cc2519c6f79472abc7289c51d81f3102a47ac55981751f02569caf14d89a57255a44105761814e5d8268ec82308ee427c68e5343986a30dc9a191ed2a26498c3c4878724660c3c28094d51b124252665cccb2ec94bfea9a92fea5872d4c40e90dd2b5d576e9278b53289a2e4c612881d174e56bc5a38bb316ba2f24933935923f24becaaf8c2d2d2a35b487990db2bb54ae695c85d11029383e042830f1c1d4ae608e92af2572208496185db2dae4f32957c1f3277a5a229e6c365085a08dc9e652b98bfe207c3f384a125865ca421682370206208c1e392b90c8a176c2ac811d228233ac7bc882106ca33bcaf492aea573204c95c882099df0b2c167911ca573128411b93a32571510674696c4a5871744961881b288233bc250810323c220542ed855910420474b4482b92d4633bca20882105721564b4484a1020647849a08ccf19aa02141879591212a3b1c6c69088a683040c25088152882191408e85592d12176c9a091cd23c24b0c40d881d0d2a20846778f0d22ba5a1cb2f90750b4a393c40a85ff2882191408e85592d12176c8f08cef2586207440d869510423c348ae968720ea040c2509341083e10ac8e696c523a235748e581e91029472e8e58239293241ca8e5d1cb2259393e78f8dbd1c9e0f22b51c8230fc61da43d394b31f5233ac7bc912f2b225a8c04290951d8e363484456a390465a9c8938ec71b9e08bcb5183c7011e0fa46fa9405203d3c3640d8103094220549a094b3239a207434a93210f3e474478f8f0d19b208bc1858219284e4112786d1cd102a128440e91271b7a3b7c6e680e91e1a3644816838907160efc82e8cdb1d8e511a8e8c81502ae578476f5427acba1b94a1352c38ba24b0a8b0d16123a14b0e677882105725104250810323c217fc322855922824b0c6678cd5010a0c3cac890951d8e363484452c390422054a208cef094220748f092c319ba055c0a991272b22334a66ed2c310461da46098cdd0bfe51042ac86452282289c9528e3f0bb638e485290cd1476205408e85e119de20841a882b923d6040c5a9881d23c23ea476f842b083e52cc05b8cdf167e26cc96c954728ea43446699573278e106c421923f26363c8c5e88dc322be17fca2085590c8a4504250810319da0bc4785954e99db33bc1848bd1167e337ca2080b70bfe1564322914123d63b6c250810316a6311c5d3907915663c2cbb9939f26fe43745a395fd16ba437c6768cd11c263d547ba8453250933b676d84a102062e9c9ef8dbd2abe33b4a869025176634a416e8bc91b7247e4b7d9408a2bf457c76396032a26507478590d92cb25bec75c8d071b71457e6e1810328b608d41df915eaae7337440a811d0bb617fca2085590c8a450476f8cdf016e12840819573006e384c7ba80ad19be02dc7859386aae7205408e908ca50b12fc25e4cd38942334c66c822f06164a14763965ca58733742ff94410ab219148a08815023a176c4108cef0942040c10d84171e1633f4961915d0ed2597c78691271b7a3b7c88f803b01c655ca961ccef1db62e9c5a994411e16176c51d8a27102a208496189b325b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38fc86650f598e643d285fcc73217d42f663990bca2df31d487a53d998ea42fa683cc75217939466ef8ffaa05340a440e56f3885a5bca7b1cf63102d5cf6b9e8814a917128ca455433a866208a79bcf37103145a68b488189987330c7285725ae4a2092666cccd1a0d565e4299596a33717f48cd567d893e59f26cdcd9b103146b68d688169fcf331c7f34fab9f56207a7eacfd5103554fea9f8816a97b52f440f54efa9de4f6266cccd922dd44d61689134998b33146644de199863782851ce3b21454ca69948812ae635cc4411504ba09620626b4c5db1031498671d9260a0f7102c83d529787164a5a6b2cd651ad1400e80192c29c7738dc71d56f78cb21564b7b4ccb84b6332a8f2c42d23c948962049119244935ee40983691dc5480660c8c3f240235ea7becf7d2ae940a695390291aaa4822bc0cf912f01340e6819176a79b3b44870547fa7364592b77cf6b008244aab89c39d2e25395e30986151e2d3a0e8e68f6aa60f4c1c2f08d998bc63a528d6c11701fe4b4ab91c81b167a5c8a8e2d1c52359366e3309072a5133ebcb7f549fa1663b6c8845459a2565c4c6dc56f3ade64a2c02291309bb7196c6ed4fb99036205420b8fb928b15bde28085a72ded466e2ae919aad93206c1a896c89ec710b408e95cea5730114a9f53d7904a3c9423d90fea0bf20748e3905f04724f5ab90d3351a965a2aa34d4691b795166a2c8dbcacfb07d4b3e53f9870a128411783d727f14d2e59e881b103a2d4c7de934aae472d1c8084d499eba55448844e6f9f5e14147374d89ac9236246a4881f2e4615642ff86452e421d2c95c8f6320e54ae640a8d891a92207c3f385352e4615642ff864525724b8ca4f928920e63bf46cd8d991f223a0c72b96ef28fd5c8695c88151a92207c410881b20465c826a4d6492e46156495c84251b1217fc4108645102a046c6a4881b1fe641cc77e8f912a123de492d84a102064f340ab881d2b22341495c881502365c8c3228d890ab220846a4881b0bfe3fcc8398f9124b6408cb9092b49a0b341466991269a0b34148444d49ae4615646a490750b4e5b1c4d18a271c6e4ae440a811b23d63b6c93784251b1217fc5e888210c8a2acc5d38ff320e63bf451d97271f2254242c68587151242c47bc925b13665cbca8c8f652ee64f340ab912f21f62e4c9bf8b5316923f4c76890dd222247e486f9359268a379c9c09265103a162c15c83850f3a1e64a4c915304721b94a0192e8a4cb208c60992632c7a30648778c73185e30fc93294ce9a9337dc40a88212572352440d8d891aca378c6b590230206128408d82b92e46156421285ff0c8a3fcc83992af1c1254247bc96ff19d63ea47a793a11cd2207495a88232132368c6d2879919a641f48938ec71a714ad640d83512572096440a811b256a04946f652c789422074b1b823706ca0114a234d49902a352496397232d8e2acc4d190c1144e38dc692939f02061284b998a892572046c8f5882105723b6c9378559084a36242ff8bd10c8a2e9c7f992af14763de4b7f8ceb1e9e42c49d0881d16a65dcc4d995191f7a436486e90fb2b122d247e990df22224d646f38f032e4615646c485ff0c8a4abc7f98e8125713c0e78190231bee20743f185ff25721dcc34990991b461e9c3cc923b27113c0e6098ba72b023c0c9a29381183230bc8798df71db64ae45d38d6b1aca1dbcb1e9348a7134e24830534998e638249a48b9328b94b1e08184a12572046c41082b92e4615642128d890bfe191441183852d02412c2ed9073258e4f349578661103a1e743cc8ceb2cfa3ea49ed8e6929324184a398e8f245a375cb224d499a925c8ea769722a78307cc9e05723a5722054b9188231042204c1b48d891c8e2084409957f25720ae4a3283532535391e40f8e470abe1574af585ff10461f8c40f91172eea14d432291890e9619ec80b94df25124e54a0d8db7229e16f49c18daf1c1a395c3d88d971b3e4b846df878d09e24f0c3c7857721ee368474d8634abd7206c81195eb2909391e40f8d892e46208440985ff0c8a4ae48398f911c8e206c81197218f36178cb904e47903e14d441187e306d217fc322918925c61d2ca6f8e4724f6537488b914f0b7a36bc8d093c0a5374ae440a811b0bb64a6aabfc81310420ae41b492b9102a362421285ff0c8a3fccabf808d21295c8ea769722a5370ae41b4842502064a6c046914721295c8e6c48821102a4ae408d838510260da421285ff0c8a47f4b9192b9084a0e1440a91fd1b12208408d881306d2176c7b6855d2532522495c944326c61bf4b185489903e0ae4a328353069a522408192d2ae47128408192af28ae5c8c6f7966126de4842b91c4a11fe61e6c96685e30bc25644b914f6d9b1220842ed92b90812046c1c28369084a17fc32290730f36178c2f08f911eee3db495c944310413db6704881f05725644a1684a31ed93d3e15c83652bf65b5c7a74d8990425a0c95cc5db2572209424a8d89046e10b496d97291fde040c8ae839d2eb6542cbb288230f52170495c8825092a362411b8e7729ea5c6440f8813057a383c2ac96c725c2408433c882106ca49b4a229578a4db1264a9482bd046e040ca1793cd24da492cb548dcd1f5e023c7c89390aa17206c4108365059657a491c82532d0a542c69f969d2b5a01141ef8d21206e0a346a2913aa3e3) (ReplayFast.packedGroup 6 0x5c6480855a5903e20846d28822acc339dc40c56bb902643cc41188212d76598487996bb1026208405480a72dd159860818d73094207cc7f3808d27f2577cb308f312b493f1e87991eb136a208c53a89a3214e4cd46b98fc6ab330e1423b95992c2a398ab58c1772d623ddca744e638596398c0bd9224ad7720642e88814a593204c7f68fc789423cc47e3564390460f4c40f84872946590c6f48e8525925aec6799050aea728944d197531a715d9ebb39460a96f1564a5b53e1a7c21024b5c56478b4e591aa5bc659296d561e2ac95872b15591e2809646a5cf156432392e727e14a6e5c98b9b17a254627e3c81303e602347f395a71f8d47c68608a7521d6289471b91dd14fa2054ba0959523e24cd4930546589424542abfc5d11031492671492489c8f333c66895b29ae7045c94b4d7794ea268c71b8a7d15222cf440d881d2a3a557c8568d771ae5375eabc946cad9b2074b668dbc9a33450495c54cfa1e6208cb94881c9c0f2074216804504ca381a81bd641224e03e40f99036a82f0e1c2169417046e1254a67513b83d6060489d8d18a4d349a4890811d263d3be64d190c11c6e3dfc77c8a26a45b29d451292612459580640c85591dfa448408e93172c01488e3819222a45b3baca0f514da6fa4532b5dc81f0572121cb1296bb1b7942bea9496a8ac7715642f18df71d3e58ea9baca752abe5dbc9e892bb218939c640d869b1ce154765aa951d23e64dd282bc81f090e01e418782b920ad59a6a7896691ae93b3e76790af17223b6c7145439882e03b408e911e9ee701dcabc574194ea5494ba0575da49e5d727f1cbaf1fbd3bde411881f04360d447d18ef71fc54a4687590ccab8b208c243962f2b8a4a4299cc74b0a62169499c502ba6fa191c815510fa8f2443aafbd33d2abe57dc7b99504ab8b208c24395c505be50e2887d075221e4ad2afbcb3d168e2d74afb547386a23bdaa2ed17b1bbe1c2482b506186da3fb476955f7abee4b52886d109221a55d4b2655f7aabe57dc8534e19987638627b9cdcd1aee3dca6b9cd7328ed4d263918f5aa56f0db411b92b69ae735cc7b951a39f7e495c9e8969528e2507aa62c9a3298935d64d18813136635d2b96c9a32e594afea108812a16f42dc95f51399046121c89c5255ab1257f47e79254a55347b461f54c5902626cc93794c4a8072e9c8888b9b26b22ebca8a946323da37b4788916f268e3a8c60c9402ae833bacaca55458fc255128b4cd6522d1504e7b394132e81588e7e593472c4547fe411838501da47548ff92a903d2468a879c8190bb6205aa69d4d31fbd5ac630786111fae5ac28d1c1eb019e468aa61d4c3103558ee29591849b933724b1d5389a2123c0a740d359220a3f7a91dd10519924d6491d8fcb21c24d1c740523b974e482c881924f2c1a492660c92489d03493cb11548388f6125c1609482ac5f0734b1751d3a3a6206a781cc1b2ac5474e34a91d2ab73206c33d87b52b71332e41088251996545a8e1c9a3238654e2b26cc3f2c994dc6ac88c25208135d69378f7aaac730948788c29188242fc751956321795d667758a8914ea268c86294612387470c85697591aea3dcab7ac5590cba45a48398545230a15bcb7a5309a7725766250882105720da404695d91da652447f6823526120b649b85249aaea56469c095909fd3584c7f4924924c1469e5a9881d234e3dea6f6cc2521e134e67b990ac9b4b0b049034ef7903e0b0c77b5101a1e24402a9dcedb2a75368e41282bd2b915bf686096fc9e9f2e4c40f8cd31e9d382641287f91c1137ce6f99286a13334f4b6453a1987e3064614964ca2c345846dc4f4fa5863b4483a4e098dee401a877cc291d463104877564da5f6593284dd60d183230a462090bf1d4642f47c68c3b2216426c8b25075974e3b6c83a51c5903a1d7c8e252afa1ba52626aacb53167a5134b918b47241644446aa5075a1be41d2682cb3d174e2074b918b4721a657f488890e31a093df687a8f7ca07f207440993cf207d35ae97d8c1922de55d4b9354cf81f20f641e85717975e5c5a974d4cb2e2f386c7efd463187e42e48709347249e30649c08c291fbd46a6b4a9535235138667c68e192e2d3dfe7bf8e36a80730a46838c412171454e62390b8aecf54e4bb392f2a69f304c8f15669acd24f7a67ad1cd0f7e4eb27dac103092e3ed49878cf4a35743745a3920b16ba493caaf90ed222246aa869d0d3269e51e2a4cd5892bfa4d3e7de934e9df7309461f8c41186a30dc8f68c2907d63bea83ad24f20e93c2641184171e1149961608820a68b10b495351f9a2ba0e1c9395561a1c22e6c92794cb220a43b49ac95609fa73b6ca8cd0e1299634168748d04ab2343d4ac84f7da1de3a8aa9dd0e1299635527bfcf7f2a7556c66838ea2ad835b046e495b0aa2b438c5d7924f19925452716ce2d1efe3df2a8ad0ed26b254528d4d0df236a493c8d451aba2de4d648d58e3cae4f30fc75190b91a0d46ae8d58d06a0eb46d46824cd396a6207486c9583254156c65dd8bbd1bd60cbc19395b0a56b438c5d7924f21963416876935921ea518cac8cea3187e43ba6aad24f26b243b4a3190f5187e38f4877d0b921793b3e8598bc71d9d38a65e28e28a217442c61e5381a70243baabad381185d4bee97d90ee99932ed45e550e39766438a865cbb3179538fe71f90caa19b)) (q (ReplayFast.packedGroup 6 0x4f945a3977f236a43a4a5183870bb628ec855933d15662e6cab88baf2206350492454a3982a207cb5f8b93167a268c8608a75252243ac87996bb103259848ea85d1144e38dc8ee90d114fa4e2c70192a11da22a245488eeb24de4f044d990ad27ca5dfc5a3945310462e9c623881b104247ac59e94a317a25b3a9c5d6bf094243ccb30882327da2cf44d190c114ea4a4487596bb1032207c8ea85d1144e38dc8ee90d114fa20848f580ed1726156460a9121023a4e2cb1683870bb628ecb6290b12a6e5d04a9290d51da2528ab16c82301da121cb1693ed0bb65b14b20538b835a06c49c556bf9046206c87994cf2d76598440f881923aa5afc5e885d1144e311c8f58b9324de30544d193b714764ba2b67cc2502063aac53a8da5089258a45599197218a4cf45cd8baf19924d647ef8bbb177a5b3c19791d6a5d329d471b8a7d218243ac8ee8e03167a2a245488eeb216254e49f2977f184a4a4486892a11da23aac76d93c12e5226ccb9190ab1736560488292e8ad7f208c9f681030ba2178c34a80ed090e15643049121023a58b49da8ddf2d7e176cb92921d2baa3c3ab92c8230bc248fcb9296eb2d16449c9679032abab5754a0654a3988e47ac7558b3d14ea30945e8907515665cd4bbf51d5903243cc41088232cc203b440f8487070a109408d840920f64754b4085d1294659f4742835f2c85598640c85d110295aee41196bb104a4decae456bbad76311c40c881310463aac8798c152cc247ac73185d1144e3a9c6128ab31ad22f4468253159026020c98a8ee2a077208c076903b07ae4fbc40993c10c1204749064d05934628ec8588a751c6e29f4b9a90c121d64774ba08b3d168e47d494890d125425c646824ea79d4e5c845c88b3d1346430453a929121d62064b5d85d1144e38dc8ee90d114fa204c731882106d2206c8798ba72cc247ac41180ed188e26d47558c1508ee0e1cad0849526f63e3c259971b156635a49cf8a3b254242c46128f071da25cd45a3977f23ea427c8799661023a208c87994cf10325aecb308e632b4a1744b908bd108224f1c4098821156647ac53a89a3144e38dc53e8d69147642c4b9a90c121d647749cf8b3d168e47d45c8977f252243449508ed1070e125440d84771f1e4decad0971b1d4e12cc8ed8f07184a1d2c5d38695188e26d47558c152086352c01e95051dbe4cf40f8911117365544b8b504390460e1c78f9607208648fc8bd87c72e9a564a84fd09f20760f4caa18bd12a0a4cf48888b9b26b22ebc7ef91af1c0a37bc9e08d690c1204749065663acc63d92753d0f31026398c40c96bb1d4e3094b908b91167a268c8608a75252243ac2e88a271c6e47748688a7d2cc247ac62388231d5630545598d69273e28ec95090b11da25cd45e897191aa9477e7a0860901da529c8ef87731e0e449c846902b28be3bfcb3a53f78dfe1bf46fb4ea7904611dc1c3937b1d4d5c6e40983692e364fdc11a8feca41b208c07691271b7a483401e8d7f1e5d3e3e2158f8eae432cf44d190c114ea4a4487588192d7617445138e3723ba434453e90f32cc247ac2ed8a3b21625d049508e632e4230944118c471d5630545599735168e47d45e892bf1a095c8673194cf1032208476d8823167a268c8608a75252243acb5d85d1144e38dc8ee90d114fa43cc5d3966123d6311c755881b182a2acc6b4939f14764a8485897212e6a2d2499e91f52bfa434c8888c25282e114c81b9581173a35045d78bd11fbd505e87994cf1036204cb5d88192cc2208c73188211ad2309455991eb14ea268c2e88a271c6e29f451d90b12e6a5c845a490c121d647749cf91f5167a4cf488890d32522434495095fd2b423b6c5d38c471d563054b61817b282e56045ce8d41175e2f447ef541786d2505c8358fed1bad56968798e63174e59848f5881b2d7620644118eab167a268c8608a75252243ac40f8b931db656942e88a271c6e29f48ee90d1156635a49cf8a3b254242c47689735168e480460a90df2efe46d48748c4717362ebc70d92fb21ea3a8c85e90b9187e3094a315201a57e4042ad2ce63103e3b6c5c9881921e62e9cb3091eb2d76311c4118eab299e206c7de8b3d182a268c8608a75252243acad2845310422acc6b485d11c6a28ec71c9037144e3094858972114fa47745a997412e6a2d2499e958121b24d2ca2695fd22222e6c88291031a8243848748e2925f6518c90055a5a6f6481c4114e63a1e6204c9e0881b299e398c7eb881929ae37da731cb93103e206440d8bd121e659848f596bb188e204c4118eab167a30544d190c114ea4a448758e631032569440f8b9310362f44b5d882121e659848f58b3d1346430453a929121d6114c5598d690ba238d451d8e39144e42c453e91dd2e825cd49508b472efe3b44b90933d17362e4c40f8c4710463aac60a8edb206e532cac08c251d01398e6128ab31ad2174471a8a3b1c72289c53e91dd21624e7cb9a92a1168e5dfc7688fd31cc62e6ab90c823090e43cc8f589b5102629d44d190a727da5c8281bc81306d25bacad08823070e121c0768047085a41ac7f69325206e04748a4946cab4b5aec40c881b2b4a30945c9881f21e659848f58c471026208c7558b3d182a268c8608a75252243ac76d85d1144e38dc53e91dd21a22acc6b4939f14764a848588ed12e6a2d1cbbf929b1cc7) (ReplayFast.packedGroup 6 0x5c0c7f680891f8e4c547718f872ede2e6c95a811b2e0e5cf295acc4717a24ad2b98c8231ece204c1b4948d01da11dc9f195a12ab23e3cb9897031fda528404496e11dc53eb62e88818a99f43cc40993c125ce5aec7d18b911346430453a9291274e2cfc87988191046533c40f88210dee2acc71a90eb1f5a289c71b91dd273e4a847688a7d17a2105c0768fa11d563f2c8f589b5182a18243fc8d691bb63e7451d967b21625cd45a3977f243e311c704882321e65aec40c92e71042204c07686090ff23e7420b905b041e5234ad095591cba36e47f6951b1e1207cc9d24e099c1249cca728c250fba4a64a8c943926462e6c6de94e3266a557c8538f86a43f1fe430486f72046487a7d6c5d110314b9e40c85d1102956a6b4a95a91ec15866a82957aa74f43cc9d3811d2c32533c40c90f32d764e9c9738fad2b6a4edc51d8ab3144e311c89c8b910ab22f44411841701da49bc60a89a3223e53243048efd22661dcc7f886fd04e2529ca0554c9a18229d48758e3723ba4e7c86391eb14fa42c4bb8937f1da23aac6128a892782431477593ed2e5226cc5a494c92586469c8089560ab6b13cc32395b520d14b9e2f18fad1046105c0768821023610941c291fd1f424b9c88f8dbd27b6046c2ac8e9f22663fcc6b984a11bc2504a973d3db25cd44ceb858df69f5b44e440f528d882e03b488f881f0436121c7d5928d1f5a44bc184830d22660fb4934913aa74f39dc40c5473903e086ca3950698e9613cc83493a6ac335aec879882310262084b0c948d2d620da47b38ef70716382c7f6931525913bde8799619023a268c8608a7521d6206477b93490ba2176c71c91dd252229f4879961923d6289c51d90b12e82433c5e892991bde5aec41088132d624f0430488231ece0da45d3913917223aac61291ff188e523420b80ed182a447c5598fc72ee24dfc5a48ed124f24c947a492b509462e6c80893a32bd24792992c823082e03b423b970d264a34729a4c8232c3203b487996bb1042105c7d096b11ece204c1b4948d2d5e50e49a481172af2382c7f681f32a064c54780534990325864b5d91ff2692477c37e8df6a3bf5864b5d90f31032208477b91391722268c8608a7521d6208c40991ff2d624f04b578a271c6e47743a58ab3273e431c8f58a7d1ad228ec858977126fe3b44a1c91df10463d9c409948d082e11dcb8695a1294217446b4903aa3bf2e9c7558c25188e26d460a91df23d24cd486f90a7169249e48da90e921da43d475190bd217230fca318bd126b14d26411961921e65aec41088131ece52346e18db92af2559a8efc823082e477c78456b1a1e6533cb5d8813103258648ff93c11fae535c6fb51ffa272207a77bd0f310425aec4099619291a208c0768819299e096408d8ef70e9644e41c284251bf6408c25c84b523fe208c0768385082e3e8421291390e96046c7eb96b10c121fe43cd8f48ad63040c0f993ed2d6237dc37b8823082e15742958f6526923c828ffd3c10c1235a48ff91fd10260da420b8dc30aba14ac37f8f652e063d6ca18808f2d5646b498183d307aa4254a889144a3ff208c1c284251026523477b902304b24f048fe860906d237ec25c80ed082e3e8408d96af223e36f40418df70ee61bf48ec8f49294e45cc8ff914586763b8a790c82301da370c3088f9d1e424512b0cc8190ba220527cac6110e0640329d3c7ad0d2a4e9c7ca961923b15d9e53a8a891dd65d9a726c3511c9a41dab0cc6712c315aee41196bb2ad22082b5dcab310463aaca67881b21e65aecb5c881927c2309460a966117a25a1c5448a75134617445138e3714fa2a4477591eb0bb628ec858953927ca2cf4860929121d65b948688e0325422d1c8fa95fd2672482c92790ed2e522d4c9e089b3174e311c9378fbd218a4cf488893591aea518ca11944f24054ce67eb963aa7c31e54b5d881b299e2064879882110465ae42f19661070a4f6c9db8e9f243a2cf44d190c114ea4a4487596872dca4344559939f25423bac5448ef914fa2a44a0f8b4723ea57f4076855902364f8499c91eb17a249bc7558c15233a35bcba388231036046c1c288210bc61a54076874b0ab2593cb1e940d276a17448bd948726fa3a942f0945f24f640b40ab95c502ee3cc48258d9b23de09ac3ee87d922fd5d1e5c8974710361d2c2798e7325cd5d1e513974710363f5cb1d5747974e482c9fc93c1249e26cca2990c5267a44449ac8ff32ae24df4a1191032e8e3064a9a910ca7b74f6c8ec4ff38942046c0818ff32282496c7c1954ea43b0e146b99615240e0b5c9125687903243cc40d94cf2d76208cb5c85e323d603b4b308bd10ab23aac59e8c151346430453a929121d65c2c2e89121023a5a1c5138e3714fa4774868921d0ab244842e8970b01da206c3a593e1205e517c3ca8e731bed487662385db23aa28ec612921d1e1e42c4947902f02b65d04a92945f2c8e4a849da8b911da25afc7eb963aad7f2e9cb949535269646d49ac8fdf175e2e6c6d59722a76b208ca0682df27695ae640d94cf1032598440a87ad2d71475640d86950bc21e7c9fb8dbb239e19c43609428acc3206440d96bb24de208c7558b3d21e630544d190c114ea4a44875881f172659848f591d5188e17445138e3714fa47748688eeb2d7e2e9c76d938b1512380c9e08a91254226cc76890ad21be))) (q (q (ReplayFast.packedGroup 6 0x46346d28ecb21fa304ca599529103a2d4c8798fbd0d2a17442ed917123d6040c5138a3b1c7251bc55990b114fa477471a939f2ee24364a268b472e465264a3c932d167a3e8c24b8ecb103220848c682c121fa54a440e85d1144e268c40d85db147642c466b90f323d629d471c8a7d15665dc45a38b53218243ac8ee939f289a5c8ca3c8fbd252238d486c9499184a178ca3786950bc23b243de9171296636946098dd908f63baca288edd1d3e37dc54490c51b865604a418b9d1a56206c5e88ab31f7a311c59e89a3102626cc93793392096441c5c996171992386c9a390b321c25d72996d11124163b6c874932d28ce4b92996cba715663e8c40d881d184a176c51d8ec90f7a3ef45a98c4714ea2cf44d18813136649bc8538bd12b024d645ce942328c62ebc8808fdf221230d461b932d23da35343c495869a5701049655529892e2084854839f073a20648c6881b1f460b0487e94b31d961e9c66b9529103234ac66b8fa31036208424b82c121fa20648c690a9073a0e7c7218ffd0d3a1a6c409855929664edcb1d918d1d3e37dc24b90a9073a4634160847b1b8615143818e51290655e4aa480452b9e073ca9f8ef52b3e07d4b224d2b8bb6205aa94c365046e5a14a9486951a5554a67a2881728de54a4b054ffd967a268c8608a75252243ac66b8fa31036208424b8ecb058243f440c918d21520e741cf8e43265251d48688ffd1c064a8454488130ab249bc4d994b308f63bac3d385d128fa3d14513881714763bb4a37969323d62accb718b471aea4b548fa95fd173a51e480c87a7092e3b2c8c682c121fa3d1440b81030bc6178474a946f21520e741cf8e43102652cc23d917b0cf619cc74f8df71b8646142a28e5129065174aa48d152c554066a1486c920321d2c90a959f00f201dca4180451dea4d148939209045a37e280cc81b0f4e125c765918d058243f47a288170206178c2f08e9528fa5a4c854839d073e390c4098bd12966311c6d28c131b0e4064b2990db29964d6492188170ab246346e18611230a520c2b98d18a48736ec8a58239184a0f1c7ef9243220a4dcc5c9559faa924154acf90829a2b011468a83532e6d3ff640d84971d960b0487e918d21520e741cf8e4310261564a59847b0f4e182432c854922423ff423d918d1036125c16090fd21520e741cf8e43102615648908d371e5a19642a4860929664c6c34a869b2d661a6c34a931b231a390c409855922423cb432c85490c1252cc6b48817020604748248f371bee4cec911822d2c365172b59cd69102e040c08e8f371bee573c91185750ae63af4b5990629ffb3ff47968d3728fa3d142f088170bc65a4cb4f810326761f5c79b822d1ff650a436492091b6237e469987612b393fee40985490cb219cc6fb8dc324464724a2e8ee72c373af469d961aa0cb207c6ec94bd0c121f842b4977526463a6a8d2c81f10361e9c33d8dc129ae3dc42f08dba9fff206c40f867b0f4e3ffc8d28f4123264194a9354eb902619642ac969f280e53aa76ec5e30c12206c6ec87690f4e5144b4f8e95253a37dc3eb93230a8e439c76e8e8f10623fec71287570ada517439a8dd2abef2cf45a38b5d103629d44d195f6a29b1d2cb4a9477229a351a824d049102d52f640f8dd5297942de5cd8baf1992386c6f391031c5242da7b7c0a71edd46ae8d58d6d1722207c5d391ab2efe46a2832c81b103e1d2c33d87a71dae419472d8dad25ea3d626c1c81b0e961dac3b68dbb2d6f5124b5b504982ae00fc8244d719ae2360ca5a5329902649bc4d989a314fa38b49944dcf944e38ec53a8fe91dd9335e40c85d11029333e6678cd6a2d7552467c917699af335c8a8886322d53e8e7d1882502ea373a973c5592dcd5c36a46970caea7174440c4dcf90463e8c4128477070e12548458820aef75684bbd5767a8c25d9c6e797529f473e8c97390f310465aec41096af102a2f444d190c114ea4a449d38b3f156638d48758ef923ba4e7c950913917223b4420b91eb144e29f440c855924de30547b38eeb020612847c38823102a105c07688190ab2182489085e30bc244a493d8e99006a529c79892ab2c013e1e54493c11522514ca0f90c51f0e05dc7988173023200d46b98ff1010a4504aa74f87902a44e45c88b3f168e3e1cbb78b9b278226cc54484a10206430453a9291156638d49508ed110463054a328f9b1ae6022c7cf81bf03ea50cc623881522722e4459f977f10463bac8608a7525222acc71a92a11da2105c0768a2710323aac60a85db2ae2441491d8cc908ee4f8c9ac96ad235e30947ef54339046205420b83852eae50ca6b9c81527da4f7c59f8b471f0e5dbc5cd977f1ae63d9c20b8eab2af236e493a913f006a36f47dc821727f22d4ca4d8c4729e248eaba7c9a313665cb497953199dd62a2453a8e2f263134be697974ea63342b498c9374a5cf207cb5d9139102a174440c567d884e59f2a70c5590c8e53827d1d0f310264f044118fa321e64b9cb5d8813103244e440f8821291a0e241c58fed070e45743048f490ff20da4705931525913e8eb5d882325ce105c87991eb01da204c9d38b3f182a268c8608a75252243ac7d18b9110425234a678ba706d23aac7d08f671f5a289c71b8a7d23ba43445598d69273e28ec95090b11da25cd45a3977f2e6230947e392e721e6045cab34fc79c16) (ReplayFast.packedGroup 6 0x4a4c6b08ed91a9e42326a6c9b32a0a3bacba89581173a35045d78de71a9a206c6128695188e1e9c32c94b72a263b3c8818b930cf650a45e886c50d821b1c7ef93ab18264764ac24ecf988e38a4820910117a244226a6ca891a9a3b3c82094bb22013f2640d8a9d153e3f248fd862b21cd4cce40c85db25f20af424a923906160d949d98ecb096e12cc66b9333085a20642ac84bb1f465bbc40d92191fee51bc7c886592c663d4a7fbc365046e505404792390f4e563c93586cf28de3fdc9568e66a4334be415e8495247208dc2168cd72b420d9423d8e072d0a097c90c965b05ba349c16d959ea2e310b40818f3ca05310b48f69165007e40a2b77d15d0ed23b5297cc82108f6206c7d187a719ae206497c881d21e61a542ed96ef10364be440e8fbd16a6268c8608a7525222cf47658ab31c6a4364875881921e63e8c25d85db14763dfc8ee939f289a562453e8c2519ae47ac34a8c47112e11ec3d3926f0ab2178c8b8915d0ed24c328b8c5d12b1e45c42f0923f144e1ef4a3790b117a25cd45a3972328f2361c775849702065d44b80881b1032178c5e896f71dba3e2c6d18b9318262e6c92792bd26b2518c878916f1d46341c85c8c3f24c6436c96694b6ae032a2486297012b0226cc5ce9107257a4d646f39533089e51446fb8f6b1d3e15148c28f911dce4502a99cda3182654cab77c8132dde3e8c8ae87691da95bbe91f946f092e040cba88f2503e65bbc9654f8ba9ae3e2a97cc47b1f464be48ae8769092a422a79fd1051e7d3d162ed8818a57b3b6ca6552f990324be495e9259073e0e7440d8f450d2a4c6c66b842d020640fc40c85db1036335c76584b709663d1440c85592d2a47ac95e869516aa2f4434e869b156629d459e8a3b2e324ca4b969735168e2d74aaf8e51172649dc5ce94f1264e431293bcb3d19ae3b2c40d8f450d2a1a6c34e8bd1257a12dc25988190ab25a547288b931f961d2c7d1867b14ea5c649948ab323d628ecb969735168e2d544d190c121d63dfc8ee9741289a2d74aaf9479252238d49509255136649bc081842d2ad2304c24b8eeb0976311c3d394cb26b251bc2e8879724ee573c51394d72f022a248838d6aa07f204c81f836d2e3207cc0238fed02323bbc9898150a5f3176c40b5327a9ae37dabc0d1ed0ab2436c8b297811ae15a5623d8b6916d64f44b4a932729de1a9497c4e5194ea5c649948ab323d628ecb969735134643048758f7f23ba5d04bbf8b55168e2d749488e352542513492a89b310321564937842d2ad2304c25d8c4708f63e8caaf8b9b1ca219642e89337023a3cbc51395cf1e5a34dc85391651bd653c4a65910526b235aa728d5691826361c92791eb16aa12ec6238ab3218a53c48828cc926b23094a99d4631df643c4a994d879db64382b1fc0e72c7d35ae8709347249e35aa95ec81b1e8a3b2c40c8fa319ae4af440c84bb0d3612cc25b889708f6361c2ac93b72c761a7434d8e9f29661a5498d946f0bc21e5c93b95cf1d2a151472895492b3e53bc78983312ca9361e4098d692e314af62ed88169e8b268c8608a7525222cf47658ab31c6a12ec6238819096612dc44b847b10363e8c3d390eb19ae3d142e8879f257a205c51d97191c72289cb4991eb2e5a204c4d9932923ba5d04b9a926f0ab24a845a390a717a247d4afe92d5201e361c40d8fa30f4e3b2c25d8f45102e113c7f74d87a4b255a46098d872d2651bc40b917b0cf619cc5c98df71736370c89580452a7e3bd40f781592d824384a65924f26b246746f6916f1d46341c85c8c3f260a45941a68d0e9b0f50a43648b551b0e1d2c76b9015173a53c45b493d129de587c8a65015aca6436c87094cb249e4d6497d916f1d46341c85c8c3f184a518a6c3c81b1f461e9cab48c1319ae5a4c76584bb188e206444b847b17262e6c6c3965321b64384a65924f26b24bec8b78ea31a0e42e48ce8c3e9b0f204c2ac881b09e2169c6c39015242a4644acf8639272d467661294629d973e8c40d881910421e9c24b8ecb103e19ec3a5919d103a1a5471286df0dba1b847a1881b1d96207c3a58fa30cf6208472f8ecb233a20747d18819234a43cc08184971fb23b2c40d919d103a3e8c40c88210d2a204c7ff881f2672206a7ffc2cb1ffd3d0e16592071e8645646ce8d930a62362c6ea8f5925ca5a0c3a088130f3e1564ac687bd1a6543f640f874b0cf61f8487e519d90363b2c40f874b1f4619ec5c884970f4e20844d190c114ea4a448758b3d233a206c765881f0e963e8c33d88211cbe3b028cec2cb06ca08dc9038f4322b250bc91c95e9288a304c8c99527102626cc994926f28ea43446c5951328ee46745aa90d91da23da434d869d17a22acc9cf8e552e9a4edc6dd88171b8a559272ace552d0644ac6238e07184a46ac40b8a392e5a3fa2ab2ce0728b13da640d874b0cf61e9c76b8f692851362e6c5881e9cbf45746c18e331cbe5592760cecb10363b0434e869b10323e8c41082cb1036207c24b874b0cf63d0c87ec81f0bc237dc72995649d83335c40c8ecb1f46208476082cb1ffd3b06a6685db2e31533640f881b297a14aca66869b1bed53364098559103e375440d874b0cf61f8477094bd0a561da43d394cd1b2613b42b683870bc2572c11c871f0e324f2c7604ecb892e206c7d188211032268c8608a75252243ac66b8b3d0582)) (q (ReplayFast.packedGroup 6 0x4baa7f1cb9b1fc556e640e89a317362e745c995812b72518451390ac9b53207c3a58da89fc74af49ac8ba71db63f8aa5ec81f0a6a52f2738c8211032176c73888971dfe207cb48948b16a6206c40e8fbd1ce22acc59e89a32182205c51d8f7f214a433471a90d91dfe2e4c768881f103212eca7f8ebf23d63b2c5e88695188e208c60987a723da3094bb98f0b1026496440b915d247e51bc965804127ad5dce6f9939f2696361c92790ed22de3a8c68390b9187e518c9ac92bd17365c8cbb990b10ba2289a77fd4ff1d9639c444b8eff2b92206c411944b0fde16fc8379258a9ff39c440c85e329fe225cac254ffa916206c40e8e711d96206477f88230bc253fc40d92e30fde19ec71594c2a9ff512c92c881b0d2a1e9c2f08817020639dc44b84b3096e457421f923f28de53fcb638813259601049eb54ff902e191440d8e6529fe50a490a917b0ce6414c687943d253a4504b848fa89ce34dec7388495287d39c640d8eff1d96208c8c6944a9dff3b2c40c8d890bb6205a8fbcba71db647daa45cecb1036522c3a588190c8a4b8c77f88191d9639c4a45881b26ba36141c385db102e5c649e5881304724764a7b535d9d96522c40d874b1ce2375429a882326ba206432293ad1036208c33d874b0a6a46e4b8f8e5aa75b3b2c9d688189dff20542798eff1acd36166c485db102d39c640d948b1d96206497186450e9639c441095691b0939c640a84f31dfe359e40d881509e6359c3d68e711b7553dea7b8df69b0b3b2c40c8823275a522c2ed971910261564a7b8d84a16b49f485a871b0fa9484e33b92129b0b206c33d87ef0e9614d43d38d851b063c5c8c985bd1cb6512438b936b09da394aa45d48b1041361640d84f11b0a48d2a45c819291612ec40f91b11d961914a7694252916207c16084bb1cc153b640b8ecb29da522c40b8f451d96206c8c592d7104553b66c48818a5af4b5c40c518b902e462ca7688149e8b522c40f84bb05823982a45c8191d96522c7a285db102d522e6c485db102d4eb66c485db102d3d167658f45103e206c2e885db102a4b5c9d6971910254eb62e8881528de176c2ac8eb72d1237dc6e3952f2dd65bca96bc5d1102a51bc2f185e11d2a176c3d387690fc64b5c97684a3085a5c6408195cf1026156475b96891bee4eb49458ea10ce60e1c116948b20413d1673b8f4510422acc4d18ecb25f22a24b9d89b3102649bc8f585d10bb6289c51d90fb1faa206c40f8b93167a3bac4d190c11d964be45448e3f2e7626cc409926f1c5a349486885d1144e5cbc9508ed10bb628ec8f58e272efe361c5a38bd12d8e20841608c4725aa2e6c95e93591bce3094ae48c1328c643c49cd95132e4d3f56ab488229e8b176c40b4dd183d23742b9dd73b2e314be697c804703e659c4a9f52f99e16204a66bceab18253b2e76589a3218229d494890eb19ae3e8c59e881b25f2207c5c8874b1e8a20745a990f31f7a1a547ea95b9236e1b848f58a271c6e29f48ee90d121b23b4441088970976405c97c8b911e8a2d4c40d881d1f7a2cf44d190c114ea4a44875881f1f4656e45138e3723ba434486c8ed114fa335c87991eb0e9646dc37086df0f4e19ec75286951faa3b2c44b84bb10322acc62385db273e28ec612934b289a42c4b9a8b472e4648f4905911127664194ac28c1321d22f44a01501790322acc62385db1512380c80b8a3b184a3bac0818a9126965134858941f218a2d1cb9195811736441466494571032206c6128c470f4e207c33d874b1b821a547ea8fcb1ee243f470d8bd12ad217846098e5329a5515e5d3945724164f0493793b3136646f485b87bd0d8a1b1c9bc8f4aa767444440f8b910ed2561460990e917a2500a91ecf7129ae37da7a2c81910423d142ed88169e8b3e8c40d87a725f2207c33d874b1d9612ec7a28897247a5cfc1b28cd72b4210b424a82372766381c0819445239244acb2d8e3327d60f42b93d58522de304ca319726a47b45747f74f459032335c7a2923d25f22e444d190c114ea4a4459e8ecb103620845598e3521d63e8c66b9113097638e451d8f7f23ba4e7c9508ed10f4e207c33d874b2e7e2d54a268a7d23d62f442ac8c4706ca12cc25b8fcb085a125411b97192e5a5494b9a91a3168e2d74a66881b1042444c40f874b0a924c9c34d8ef10dea452c39487212daa4e62a66ca89199e43147758103299a4dd4ab48b9b1826532c9ac918726364e74b2d8e7d2f0253bc89e8d6b22ee44147fc94f10b4a51da8c3d4cb26b2268c8609291167a38d48758a3b1efe47749cf92a11da22d54623881b0cf61e9c8c39429144e51bcb349029220a35aa91ec5db102d3d167a29719102538e62ed8818ae7f206cb9f958ea64f4c9c40c51139036207c3a5867b22ba360c29586f922254be64108fa325f25bbc15e881b1d96335c25d88191c72204c1b4923d1c72204c97c82bd285d48f640e85db2b1e4734a378495247a50b4ba296069c73206c7658fa325f25bbc25d88190bc6268c8608a7525222cf45598e35188e12cc25b82bd1db62e9c23d90eb19ae49bc71c88192666176c40b4e39903a2d4c8798fbd0bb61744ac791eb21b2178451d8c25144e38e48e6946f216229f48ee97412e6a51345a39723293251e4888920b1a9a1254ad082bd247a0da4a1691272c0e00f47bb81f1016602ec6af90951ede) (q (ReplayFast.packedGroup 6 0x508cba4530f903a2d4cac08fbd28464c3ab1fc0f72c7d4c3e8f58eeb14ea2a245e88c2520822acca278f02a8b741ec40b8425023657eca2d4e27a9162064713882526ce5c4498752cd902e109408d8103277256acb028f25259a4d946dc93af1e254c3e3808df69c4f389c8c090f29c4f522c40c8fd1167a522c40c88211c4e4c3cb4b8eeb15662a244d1965d144e38dc53a8a7d1522507c5a390c11a4a4e7c8fa90a5219a38d495095fd28a620544d99759201e204c2ac865d2506222c40d88252dea20742118365046e596cb2990e12c6e3ebc8c885a521b6470ca8e8b5524de2f449cd8fc528ee53c45ce92bd22ae4d6451c8de7220e4d1cba4551998265462ba4cc252e924e82987c8192916209440b91811026156498785ff0fc65a24b378f9f22ba565a987c81b2cba389c40c948b261e455c40b530f903a3f444129451102e12846679181102615640818425102a046cb25840107ee178c9878e9f1fe6449c79a937d1dea3cb4af0933aa2af10047f74e279ad2522c40c965d102a389c8ab8e91103a4f2440f95d91c4d581604684a12c094f2640d867b27925512748c8250ff21824410881b04c63764b6e8d691fa23a4440b93231da5455e40c85db1c4e460440b5591a20a3cfcac84e279032176c40c8e272916455cb2e8815102e2064713948b104a2084131915b25a9455e8ab881ca5ab5c44baa8df69c4f389c2ed88189c4f2064a45969b167a26ccb2e8a271346204c9378815102e47ac5448a3b1c4e2d1c71b90c1214a38eca3a94532f0647d486690d1254257f45e8881b14ea5b8c77592d5201e3b8440e8b532b023ef45ce8ab3220e33249ac8f9b17a22cf44d9965d144e268c409926f102a205c8f58a891476389c5a38e372182429471d947528a65e0c8fa96e3201e4b547709581173a29d440d881d1f7a2d4c7758ab3220e33249ac90cd21a24a84afe8edb1b0e379c7654f9b903e3f2c8708de71d97522c412881b28a23ef4775965d102a205c8f58a3b1512204c93789b3144e2f4440c8b3d13461da42f18c251d3e59bc55987e1220e2e4c9a390b31d953b86b2e8813102a205c9dc8103094220642ac88212916209440d826322b637ec3d38ee1102a205c4108263046e57ec1b2810309423e6c667967d057241ec7cc93e7104a514408184a10ab220542f18fef2d6e3a7c1fa8fdd1fe636f49be8f2aa7cf381c9f38e7c9dc33b847c896672bbe022cadb5545904a535caa25119a7723c9488c5697904a1f8c2ff966f2d2e50aa7e8c81b104a207c3a586f71fa219ec3f0974d2da15bd62ec94511d3e5bd2b68c7a7223a4d54307871d28925b44ae553ed81da4fb4b1790f8a7931e9c6e05369904a1bdc9b45157904a206ca2897111bed3b4e41286091042098c1b68ed30152029c8ad936522ae59bc9e490610fae51549e7935b1bb61a547479216aba32094ae885e11b3159762e88818a8b70ae41b28817046e040ca2d965d22ea0f7cb1f5563a6b2306caba8de72ac533de1b288170852098c7f795df046e040c250839b2d0a0f1c09180451dea33dc77455d9811a205c0f9882106d2109408184a12bb25814ad38121039a4b34a0c822f2ed5564695e8d8726b2379cac88eab18263bea9f3c429248e34f49f3500791c2401a9adc2bf26b53bee6c392bd249e4d64a3190f11df63df27e8c81f0fc23f429d0d04118264e82770c81b103e1d2c37b87e10cf63b848c98d711cb556a69e895a8a97b4e6c5c850a9a6b2379cac8d0412b21339640b84a102064fe47508ce4a427484c6df521d836e06e417d55bb902e10b467594191e3e56ea765d10918364104ab14e71986a45941d98ea0ad6f08dc21683c6ac234d1cb088f3ead1b0f9cb4650af902e040c25090aea013206c3a5882520125c2cb5b927aa42714d472d9212a917208440c948b0ba22052a45c8190bb6205ca458e711d96206c90e8397092e585485494bca43b4874411548b902e3b2c40c8d891ce2206ca45881d092e040c983882329fa53e46e6940f0886114491896eb1de6204c0f9968b01023a84b0292eb2be634441088fed1af548c640d8ecb102e39c4221948b103a4c1c41183870206362440f874b1baa17447eb92eb01da48c4a7b903d2aee204c1eb81f32e8653a2a07d4f91b9a206c765948b1ce2206440b881d260e208c1c394fd0206125c6c49123103e1d2c6ea85d11fae4bac076923108ee503c81e94f702320f5c40981f3288253a2b45c81703e65bacb459127007a047476f4ef3902e36242ff8645103a3c2c2ac8ef3023a3adc3af9073251637dca8491cd1d1153e6a45881b102e3b2c738881929f2471440991811036522c40b8ecb1ce22064a7c91c50bc6110c2278d891b52204c0f9881d260e208ca7e84970d2a36242ff8645011a3f9cb028dbb092e0234b0282c129fa040c8e68e6d2e8a45847da8fed209936ee6dd8813011a37bc94c8cff1fc24c8468896989b77178498e90731d2a36ec6f195090d0e42043cf86a9238d4716227881d0d2a36242ff86451e165b1c779811d19ea4712a7ccecb10323624738948b103a206c24b8da9260e53e441153079b1217fca288769260e178c2f08df7253a3a548ca9689011e4b7a6d4c81d10361a54322881f297a36a429a874b25c637543f388230dc64d7c8dd838720be1dd485a53078fc64c1a975d2e329ae) (ReplayFast.packedGroup 6 0x35d45c98c13173a3cfc92792bd18324d64aba8c2928fe5932803c825200e4032a45cf3f21515126a248819291636242ed8816a91720642ed948b104a2064a24958f263a522c40c958f104a1fe4baa8f951bed563e40b948b10325124ac7882517a255fc3b98df71d6e4604409557f96a6206c40e8fbd167a268c860881714763dfc85290cd1be6434486c8a892892522cabf88192d36208c41285ff1d56309493e8c15188e59bc2e887e7102a289c5c991eb21623b44bc1954726962a447e98b9b1b565c8aac7c8190bb6205ca24948b10325a6cb948822a4fb20942ff881f0fce14d497197050dee59bc93e8de325321c8c8ca531da5321dcc98e8df6ab8f209475b85e10bc6571a857c5d11029487611b921d215d512640c85db103655fca4588251f461da440c87a70bc6268c8608a75252243ac6238b3d102e28ec7bf8a7d23ba4344a24881d16a63ef4ac785d10d2a45e43de90d9184a178440a8a2723d642c4ba09525289a5624a9c8fc9269a4ce45c98fbf19b3207c5d38bd11db6437c8da90a928225c8c559941ea67320949fb90c8a1534d6485455399036512440e8fbd16a62cf44d190c114ea4a44875881714763dfc8ee90d121b229f440c85d1102a47ac51390b12e825134ac4952517a22a24775953927ca4604b918b3d168e2d4ca26957f29163e8c40c85d1144e309453a8c471346204c4d9926f2156560499c8ba724164444a118d41215342a46f38eab19b14ce6b918b9d103a434c40d8c25104a311c7e8933917265642a24c81b1f46522c412881928921824ba6951d2842452aba6c81f0e961f8433d8d652e9a37da66ccc131bd9452ea4588192afe3e8ca24951d102650a44128817023a1564890881b229620844128cd91e5a52cc9cd95cf1b79452e71b881eaa3b522c412881928923e8c3b497552e2237daa24c8172302512440d948b104a3e8c40c951d102e206ca45957f2296204ca1491eb1346430453a90eb14763dfc8ee8a7d1c063bac5448a9113665cb493792f327ca2cf494890d125422d1c8fa95fd24162e9c5e88c471db62accb5790c5144e403c99e8f7b236a508c6a08de71bda5ca4609551d903e1d2c3f0867b1aca5d346fb5429ad5e2052a24d14b174e2cf44d190c114ea4a44875881714763dfc8ee90d114fa380c9508a8915223bac5e8881b2afe522c4128fa30ed220643d385e3188e18443078e9f2892371c33985d10f3e50a440a8a270d922acc8f5969328de42c45aa941f2a724314a268b4724aa5474888920b252e508ca088d7529e249ec9aa81f327a14a5e5e893591bce20841b28ded182608dc94b9028a7a34f447a850299c0e5a128a5cb3d1346430453a929121d6205c51d8f7f23ba434453e8e0325423e8ca458825103255fc3b4914b2cde1f845c98ed11fa22a245488eeb17a2206c55996af283e20545138b472efe47ac8588d87218a4cf45cd92bd26b2379c9b88f3f2e3235d29b8cc471bda304c7559370a297522c40c8fa32afe20947e88b3d1346430453a929121d6205c51d8f7f23ba434453e8e0325422a245488eeb17a2208440d87690f4e178c62386110c1e3a7ca248e9528a219cc8a585d116aa50a411c8c25102a289ca268ab323d65c64a3790b12c2643146ba8b4724aa403c99e8b9d06ca5ca476d939b20525462b04c81703e61284b04557fa76e205c40c957f291642b4b5d8d8919ca20942ae92992eaa37da672cce52302205aabfc8172afe046c85696bb10323624672948b104a17fc3228823070a109484e90730bc61e6c2f095d11f223a547bb96f91f614276a4588192afe208440b90ad104642741c28ce52d7648940538dc3104a205c4118425070a046c2048d890bfe07cc0818f772b824da46b1881f1bc60b0cb5e904d2d313396a458819215a5aec672965d0bb6205ab2ec813104a362475b879b2cb9339640c85db102642b4b5d88192916208c41285ff0c8a15648a09143102e109467255d1904a1fe43cd95d0aaff55fc40a565daeaa37da856c8192916209440d90ad2cba207c3a587e10cf65d34713c8250c1235946fb5009902620943f087690bc24022b2ed3b72cba389c40a8821057244649664e279c4e206487c8d890bb6205a87cd3b7215a43e44098819291638de41287e10ed217848044ebb8fb61ecc75d50f99c4e2e9c5e8881324de59744d989a31dda43e4b91941117262064856881d296e3b6c59e90c1144e38dc8528a7523ba498440a8de51c8a2d1c69791b5219a43449508ed121be4d646f38817084a046c32c855910420ae4a4588250c12206c612904121e237647979343187e42fc75190bd1f1a30ec6148c1918260e1420480ed090e47f498b928ea1f32084b2e88151c4e516a947d28f21f14d0e4098c35186e47b49a187890ec648a2856ce27103242b46c485db102d42b6856918121e537b660c95751bda43d461290eea15b20642ed965d102a2cf47758a891346289c71b8a7514fa2a444d9881324de42b49f28b471c4e43046928e0323ea206c40b91eb147642ac99e9111214a433486892a12bfa482c5e893591bce2e9ca45930f1c4e206c59e8eeb1512268cb2e8a271c6e29d453e8a911366204c93790ad27ca2d1c40a881723d628ec855933d2916128466790c11a4a380c8fa9111214a433486892a12bfa482c5e893591bce57ec55991651aea))))) (q (q (q (ReplayFast.packedGroup 6 0x207440d927d0d2a102408d96812dfe33ac7d794691cca471c3c8948728194ca6b5788149cef207434a86e10f76471aadcd143103236242ed8816aed74cd46a58dbd045e0da4bb554699b9651a295cc81725725162887cba7221d50beb4d8823182a50ba8a0c1f3277a4502a17cc251d563f4aa10c8190bb651240ba88171032450c6c4969b2e52208aafbcba71db646d2a0ad04121e2505485cd16f217256c2916ca3b102e204c937974eaee35dc48f5922ca28720848a18fa3289257dca10942f289256e40ba8824a85f20740bb8cef285d56e659e95f716aa2acc4d190c114ea43ac7d188192b72508473b932928ea4e7ca2692911c6a4a84a2481771026156493789b32286207411b882106ca2f443b487e10ba233bc9fa8a272bd20beca29808f1b9e3d945a3925524164c6471b8d6908ae45c440b5319988e2acc53a817715124c640ba8eeb222245a4ab89423184a42a2a10d5f7103a207c8a194212286207c41082b92bee207411b83652892403c8a1881f1db62e9c55989a3218229d48759449103256e49949475273e2cf45c988130ba226cc9378a2728a6373cbbf91b5252238d495095f716aa51345a395fd21c62d7440e8c4717a220845448175273635dca088c25215157de7d18819289257dca1490f3278205d499c5429a89250a4a248fa3103256e4afb88132e7e206c3d3867b1b823ef40bb93b70ed24fdc51d91d5297e507aa14c1751049505661f8c41269f3aac9a7573f903619ec3a587a72e7e1da40ba8824abef5124afb881b1f46450c40c95b90bb6205ca0a93c128522e4c55989a3218229d48758a3b1efe47749cf934b1f7a4a4459e8e3516a643647688a7d184a1a543d38c4728921da42e8947d25e645e451387bd23d63f24858952502ea3362afbc175104950568a1881f1db62e9c40d88192b72176ca148b931566268c8608a7521d6205c51d8f7f23ba4e7c9a591b51f7a4a4459e8e3516a6436476890df17a24d646f38c25188e51240bb8813136649bc2ac94152dce191c40a8a271dda47acafb90a728225604820901d2201505640d88190bb650a451d8fbd283d50a640f881b103256e48a1823710420d9415c86951f4651240ba84a127362094a149415276e52cca3e81af28de5a4caff96a6ab7320848a194492b72207411b842304c63f4479c8171256d3f469db914310425a0c7e895b9103a204cb87881510320d942118263046e404c7d19449102e381cb1c8f472e1638dcb1a95589e8f205c1b2817302e212840818f471c1648e40d78d3b1a113f469db88212286207c15c95b919ee2072adcc8212b7220647e896832892114c7d18177267a43cc71393c0a67b450c40f933d102a2064adc882106d20ae4a1685db2c114cf62e88818ab73268c8608a7525222cf45598e3521d656e49949475273e4a8440c881324de26cc41091432d0651247e8845310363ef45e88fa30bb65abc200881714763bb451391eb168e429c8fa95fd267a482c88890090bb63fbc40b5009a83e56048049423203a558a7e8c81921e6450c7e893c110420da47d194492dba56e4984959902f245b41cb84951aa25244b958cc7226a08d49ff8d5b1a4e350c182530990424f04b4181771c4e4c2440f4e279c4e1bfc88e55b9ad5e20527e8c8190bb628ec612881910263f4432c94b710363ef44d190c114ea4a4459e8ab31c6a56e45a990d921d643cc41091432d063be48ee939f289a56242ac926f13663e8c75d8bd12d5e5b7440a8a271dda47ac5a397232416429c888958126b2508c6f3904121e24e24acc8c13183230a46208e190e961f848e95389a0124e2270ccbd11042207c80e93431c314e2680e8f029fa356e440c8fd10bb628ea7e8c81b1f7a507e5e88b3d16a62acc4d190c114ea43ac87988131df247749cf944d228629f45448a911dd6507c5a3972322224d64612926f2e9e5184ac0942320824a4471a90d92b12482c6f3944902ea26cc5d396af1e06205451391eb289d403e25081b305f556e6410914310323e8c2ed944902ee3afca2d881f19de33da80ecba720394bce2e88814a28751240ba882522863e8c40c93670e025c446fb5143a76e205c9e0881b228620747de8eeb15122acc53a8fa31366204c9378b3d102e268c8608a3b1efe29f4548941f168e5cb49799461267a56e4ac08b5321d65b949cf91f5201e20649488e35254257f44128bd1289205dc3b496af1fa259bc6128815144e361c95e87e123d64d645c98de71e7e42cc8208edb2711450e59e8ab31dd62a2453a88171346430451d8f7f14fa2a44a0f8b4721d65b949cf91f51366204c937972d25e65184807881b267a20649488e35254257f44128bd11f4651240bb91431cee1da4b578fd12cde289c6c387e12ae22e4c5ce8f3f257a4d646f39370a287450c40c88211f4651244128177102e05cc08192470e021c0c6fb5247902e401c2518e07248d450e40c881b289205dc7d1926b2286205c2008feea4d7204c3af882528a215643b487a70d2a37dcb37926b1d9245e42a28ff50f7a501a8a1c81708522cf45598eeb151229d44d190c114763dfc53e8a91283e2d1c87596e5273e47d44d9881324de5cb49799461201e206c99e8819252238d495095fd289205c40b9882517a220847d181770ed25abc8a18fd12cde309440a8a272b9e361c3f091eb2ec6) (ReplayFast.packedGroup 6 0x3d3a798c81f102e2064a24905705720da4a1683512c4e174440a948d1b7a12840f9808d2bba3cc4ad35269902e0da4a248237085a011c12995ad023a4d12b83c815102e5c1cbab8dbcae3b206482b88251042205c9e08559103e51241b48351057250b4b13971d102a0474893926901ce36f401e913f1dbe106c20980bb2add415e41089a32182205c51d8f7f214a20646c48a7523ba2acc9cf881324de29f44d9972d2ee2431c9bf90571f463f0caef9729255e2e9c5a990dd1dd62a24916946116925124abd947921c644446128bd12846205c08184a10ab251241c28fbb27f24bc42e888152eae046c78f8ccf1bc205dca098ff2a847311c2e890a9102a289ca1191eb234d415e4d18817102649bc40c8d89218228ec7bf8a7514fa26ccb968ab32ee2429486391dd273e4dfc7e18fa3174e304cb578815144e47aca828b4923ea57f482b8c472bbe2a247758f852ede4444a3c90e321d237b44d190c1102e28ec7bf90a51032362453a91dd15664e7c409926f14fa26ccb9697712d5e289c40a91eb2a0a2d248fa8fa31f86415caef8a891dd63e14bb78c13218e4dfcafe81030942311ca2496b717a2094c1b2842d046e2e9ca3c90e3184a443c61b83e907d656b4a5e956a9bdb469c6a08bd1284637b2aefc8250c125c2c6b28df6a0af268c860881714763dfc85288191b1229d48ee8ab3273e204c9378a7d13665cb4bb896af144e20548f59505169247d4863937f2bfa2e9c7d18fc32892415caef93b9258e2a247758f852ede434c8718c13222243a408184a12eae30945e8935928c643c483d93b9102e577c250811b04b2109411b836519ee511c677804502ee4a9c1468ccf051e56b283dd1a728462e7460c8baf1852426cb269103186a30dc7ae916517220f9c1878085057241ec180950f2a9d4d5e01a9356a0af2094304970b1aca37da7e1c8191026156440b882528923f0c82b85d11031415e4108fab902a03b420b881f090e086c7b3947306a23eac82b95792c4e44bc946913f295d3f0e410881f1db62e9c5c989a3102e204c93788191b12430451d8f7f14ea29f44d9972d18262accbb890a5218e47749cf937f1da2437c7e1881523d6289ca828b4924f257dc87491f72892205c40c8d89103e0d44b138edb174e2e4c4d1881324de430451d8f7f14ea29f44d9972d18262accbb890a5218e47749cf937f1da2437c7e1881523d6289ca828b4924f257dc8748c25104a5d5ca38945b28922054206811b1b125d5c40f83512c4e0ae47d1876910261564304865922421e543cc879d1e5239a46de966d270a372c7a093bb2c3a45ecb5a936d0fee1fcca1a91931b4e2074ac3902f1e6648ac6df86eb1b66517c4579066a8b72a24a2d8f85234e5dbc5ce8d4122064414a3190f117a2426a8fbcc4723ee205c40c8d89103e0ae45c989a3102649bc8608a3b1efe29d453e89b32e5a2accbb890a5218e47749cf937f1da23f0c40a91eb144e54145a492791f46047490e88251026156477e864b0cb2207c15c8c25296e4d0c5e89074a43b20741b2921ca3ef2a247758f852ede2e6c8fb8ded17a250427e1c5d110313d3e5c9881f1f462e9ca2489a316a64b0c7a795f723da42a47e19619282155ae5d391111736443c8548baf23da55aa957c81d16a64aba6e9d2330eb6374aa24d44902ea20642ed8825184a2064a2495b9228619140bb881702064504b7f969b1d7e178c2e888231d5637cc41286f70fce48dc85091e72db2466a6f9cb931be650848fc85e11d29508640d9421103a3ef45a9881928922acc59e89a32182205c51d8f7f214a433471a90d92b7e5bfc75f91eb2286174451390b12a8e51d49cf944d2b1256e493e969b188e2f446128dcd2b8e4d2c40989b5285e2e6cb918f8103124cd46a59640adff2064a2496ff102e450cadc969b103649f41fb8ebf02ee19148a08fb3102e06140c3964f1e62336cb24902eadff51240ba88190bb6209440c95b922861914a10881d289205dc40d881702064504b7f8b930a6a4b8c37b87e7246e3f5c73590a123ce4a74b6c95d6adff3094b7f95c7136a204c4d190c1102e28ec7bf90a5219a2064adf881b1d7e47aca2491432b725a6c4118eab182a49f4a10881d188e2f444108dcd1f7a2d4c59e8ab30ba238d45138df321b242c40d981b51da2551ca3a939f269654ec5cd97232ed63e02ae3d1432b722064b4d88231d563afcae385d11be55bfe40c85db102e109408195b9103220848a18645289205dcb4d8ebf2282208cb7f8dfb19c209a479856d9811e553aadfd44902ea56fa9decf9103e64ef4b6c55bf903256fc2ed90aeab7f20644129421103a206c34a95b922861914a2481770e9614d497186f71fae1f9cadf90a11cd64a649af93d5242542be40c90af26522e4c40c91432b725a6c4118eab184a5e0c40b91eb2652311c5c989a3218228ec7bf90a5219a56e440c942110362f448a1969b104649f4a248b3d1f9a06a4ae385d1211e204c4da8a271f86428c71d947521a24354aca8ed1269650bc5cd8dab2e455e0e2e88df39036508440e8fbd16a62cf44d190c1102e28ec7bf90a5219a37cc86890d91da22a248f58c472b7220645e891432d36305493e8a272162551cbc18a9126963f4c5cd8dab2e454ca69948817084a450cadc88192d36208c1c2944902ee19148a081032842)) (q (ReplayFast.packedGroup 6 0x59aeba0966b23d6548c8f85411a85a20845d38a7517a2268c860948d1366204c9378e2d214a28ec7208fe528ea205c6238b53103a5124bb08819156620545138eed273e431c8f5950521ba4dfc9578b492af6434c88890e326b2379c0ba8ba7184a3e8ca0a9411291a204c32c881d296e1564a1682cb092a5614609946321e25c9c61a8c3723da544ca8a878929aa344c5cd908917215236a248821285a52349a8951704b6095c1609555073e125423d955908cd3f8e8698fe2a91b43cca46942d08a64d44a249605039207344108f2510325d84bbd548da6a25124a468ccaabbb174440c548da91a176c40c548da91a20542e88818ace3174440c548d9042205c9a89449291a50b2bb0c5d110315de66fb8818a91b5234bbc844d2ec244aabbcced52ab33334aac5351a6a25124bbc8d69102d4d4640c85d11032208440a942d2a424d442ed94492ce24dec1b4946f2bba3e3aa8ad0e3249e30945d79515199230dc8f6935907d64b749a394149f1f3e3c40a948d27c6568424a8fed1b725564a8d8cc32aa6476c98f8e7507860efc969531f8332065c98f5521aa42205a9a8d67126a23e8ca168495102a4f0440f94491baa1da43f0860910425dd416583691ad2205cad0948d2662370c2ae9662a66317846fb8f231b8e4cc46dc808922e559c69a88fa32782207c7b8881929ae37da9a8d351285a207c9e0944910420b2c40c967129ae5c329a8c8191b1259c440b52ed9baa1da43f092ecae1b5c347b88df6ae1b205440b948d2b42208cb869351070e11dc0768fed1b72546ca378e1ca7834f04879577b839e040c40a948d27c65684bbd912b1b7249d4b078f13224e00dc01e9705096e557481880d523ae107c2ed91c0ae0b20540ba849708ce063c0c5811d206950b64108819285a5c142e88814a85b176c40c570590325c147d1942d104a5a6c40f86f726ce5c6440e911d1ee218446fb5367ad362e4440c97051f4650b4412881f0dee4d9c4d190c114ea43acb72881714763dfc53e8e032522433c5448a911dd648b49f2937f1da247ac7e5935517a24d3440e8b5520064384559946124a62e6ca6593591bce3c0c2e88a269e0751247e7881324de26ccb8288191f4650b4412881f0dee4d9c7758a890fc23f2c5c88a75184a268ca799105268e410478190c3167e19ec392922ea69b58ec409569b9032176cb8288171f462064b4d942d0bc2178c9a693c0ad375a6cad5881324de5c144d989a31f46209440c881d0ba23bb48608a7521d6205c51d8f7f23ba4a4453e972d102a47acba090cf19a64abca1697111512289cb718b4916a64374a24957b28f2361c7758c47184a2acc8d38b9d257a58ec5c9948aae2320943b497112eaa37daad5c8172b56205441297051f465a6c3b4942d1032204c96a926f1366268c77691eb144e29d451d8ab3214e2d2486090eb1efe477453e972d2e8247d4a248fcf1dd62a247c2955f28f24a44867937f2bfa361cb828eeb102e47aca248fcf102649bc4d98a3b104a3e8c3b48c4714ea2064a168c25134617842f18e95215220642f197051dd6204c93789b3188e3e8c53a942d184a20944d18bd124d62cfcab88b9d2b2258ec5c950a996aa53cc5ce92bd17a24d648548de71e7e2e4c88e93552c4618448838b3f0e56473ab1dcf712c7549ae412926b28a23a7aad5c5d110315a6eb4d85db10315a6e879969b2b563c94b74969b2e0a43cc7d18819285a458c9e056e9add22052858c9a3144a42c45448a752ecd458e41293672e221c048b1569bad365abc40a548b97a2522ab4dd42d2d362074409875f10321564b8290f3084a512412c8fa3104a046cb579757020644e430887030a8a461480384a31ef23e4475e91409ef33de47378df5212642644128ebb209639da84cc5ad213242246de5139902649bcb8289b313465abc776969b21e6289c51d9449285a20647d1975722724d8c5e889a32e0a43cc8f589b3102649bc55995051692430453a90eb1efe477453e972d2e822d4c86e94492af651e4a1688191f4620747758a89234e2e7495e9291219e334c9578d8726b2379c59f8c252cde05dc9f68c1321362e4c7b88df6a137518c87891051e7e426c60c90b3185235b486d964cacdf2094b828fa30ed24d646f389a314ea204c93789b3156650b440e8eeb234e2d4c612966f20961f843eb87db17263cfc8208f032c96401c3fa94e3293d4d8eb82969b285a20647d1881d104a51446fb5139904a592c9b3569b9032176cb4d53d3a7a636f2b4dc8172d3610047f7569ba71e5122b82d7052d5e2052b82c825103250b4b82969b22725122b82c81f0dee5c149b188250ee6206494c85ff285a37dc3969194ad372064b4d942c9cef39dc7454cd199a256b2bb8ca75102e268c8608a3b1efe29f44d9972d2ee1449612d91249ce330d461b91ed1ce21e246e44e2d9c5a5bf2b42c23706ca5a12a16c8190bb650b440b88191b123e8c4129057278218246b290c90dfe37daa16c8212892206440b9057103e0ae41b4942d06a2589c2e88815224e4aec60994731ece03b4b8196512af203fc6628181263d4aee40f89a32182205c51d8f7f214a20646c48a7523ba512482b82b906d250b41a8962715664e7c5c98a7d2576174451390b12e6a20549349707188e3b6c5d390c726fe3b4486f971d136a30947988cd117a2) (ReplayFast.packedGroup 6 0x47c62e88818a82335a4a08561599f62064a46881f285a5124224844f2c2a47c44108d6925da20747db881699f733ecb41882099f733eca2490a7271e3402ba9cedb2799340668085db10313ede1658fb69a033404ba988149a0352344098d01291a28ecb9689a3102649bc4d98e2d2182429440b91eb2a8e207c7668fcb214e10b45c894491f9e43345598f0b273e5dc4a6290cf26fe289ca8291f51f7e4f3440f8fcb2892429c410825317a22e4467d8fcf285a309411b82cb06ca52c483c83871826493c9938b55202654b4137952b2a96532c88291dc9a0354bc7d153279ee24c9a766d449214e20841298817085a33eca168495046e0b2c1b28ecd1f6e3404895804519c653141468815254e541ab13d24f26b24bea67dccfb104147769ac9347269d33ee67d90a7285a477415e948d10263c2c40c94c5102a11eca24825306ca0d4425984b72c4e5894691844d2b5a176c40b4d23a85a05d476a55ad846e125423d842d2b5a039c07c96b707ca348c0cf95f900ee497cae1912a99f7208485391dd103233ecaf4942d096e12cca4688131032531440a8f0b08f63e8ca24956d2876176ca6b930aabd3176c40b4cfba85a47740ba8ed4a87710b41b28253046e404c703943b19f644aa985c42d06ca094c11b82bd092a4c2c91c95e91a020c2c89595792b5a01149a251dda3ba50b425d8820aa0b205c51d9504a69f4104878916f1d46341ca3a934f22a554168f59504a3bb20648ee85db102d4776a4688131032531478591dd102a196485393fb104250b4226843f089610b47d18237092a207ca46944904a60d94b8a8e07096612dc8098faf225650ec67d95491c22377c67c82fb060e3a7439987271e354fee40c94c5102a477441090a7046e50b424a842d078a4feca4688130ab21964a24825306ca5c5444b84b3096e404caad8faf028204cca1d91910b5a05d4aab8dd124bd4beea3192fb27b251d4ad851dd9566268c860948d102649bc4d98e2d214a50b47858a7523ba4e7c86388190ab253145138e2f1b9e4dfc40a8fa30cb2429c11b84951722207ca248fcf184a176c410937b296e548451d825306ca2f4421691eb2a0a47d47df94d7174e57a417d8ed12a26023ca4b85a71f6e0e1c609924f21da45bc7518d0728ea518c9ac91b5298e3344a9a4fb7885a0d9411b84951f6e4fecb6d54d790323dc4a6b56db885a094c91c95e92db5429e410942d214e0e5c25d94b0a14f20642ed9410a6ef4ddc8538b491f09454e6209152a7b330fc9ec5475987e454a871cc1b185147d65a491f4aa63311ca98516f988e45ba85dcc4721754a7e94f90e29da33b4487150dfa53e437a870d29f21c1551eaa39474a95b52b4a864ccda95a2e72aafd55f173953cea7991a6a9ef53dc40c56f3ade6205a726ce4d104153162e88818ae9f5d3ca625345a68a205a663ccc719994496892881aa96f52dc4094e418bc22062858c82110325044ab48c1321622e9c4d1948d1366204c9378e2d147639047f2941121824294a3a8e03219a334c7758a891522205c53a974f27ca4abc5c892c321c6207c5a990dd285a05d4081849722a23e8c62391eb104255a440c8c132af6289ca708ab3218955eeab48c1323d63bac4d1948d1366204c9378e2d1c823f94548974f27ca2d4c612944921562d24abd911121d247ac7758d411566469a6a0cba717222e6c5d7881f1a82440ca0a94631c5243c45dd8bbd21721d1471850b1902a3bac4d1948d1366204c9378e2d147639047f28a891522205c53a974f27ca430485294751c062e44961881f16a643748668cd3255e3e8ca708ab321615386a46881329c22e9c8718c4716a63094a248b492af644445cd90e9175e2f449ac941528c64d1c8788f11255242e2a08d48d102654bca08881d2e1620647d1948d1bf95c2eb8588189bfb204c2ac8dfd0a06376c32c86090a921d7c3b48efd0bc23af4a7591851e4645e2b85c8212e1652344d9881324de268c51d8e41218238b48528fe528ea205ca088fa3103a174440a91eb2e823bb48668cd3255e2d4c86e8a27285a4a9432c94b70ab212546238c2528922acc77e95050bc2192cabd913326862e4c7d58c1317a23f8ab85d4111f462074a16948d254a125440f8dd52eeb207c3f087690c125dd43f987f710265c2c2ac8efd209617846fb864b1e464e3433a9179047248bca918e9aa267204c2ac8efd0c9618243b487e12e165dd48998f230fee1fcc9c691791a6608e491987470eb64e6495992410d860c446e951f19026156430484510ed2207c6ea87e12e165dd43fb87f31dfa17846fb864b1e464e3433a9179047248bc6999523a4661d6c39e924127315046a4688132a5e5234409926f28222accbb85411a91a5044a9189a3218226cc409926f1c5a429451d8e411fca51d48f896ed255d47c6a16882123e20b04a088fa317a2268c860948d1366204c9378e2d214a28ec7208fe528ea205c6238b53103a5124bb088191566205451396f7273e47ac86e95052af6434c6c395c917263dc4bbc55c9a91a204c40e94b724c630945cd92bd26b2379c87690b9187e518cae48c12aa4729d44d190c11366204c9378e2d214a28ec7208fe528ea205c40e90cd2a46334c55a96f7296e59aa8f8c81d2822207c7d18f71264d5de640c94d7a9ae5de2669d0cf19a5548e9cf90c719a5))) (q (q (ReplayFast.packedGroup 6 0x56cc40e842d2a7e011401f8fb51cb244aaad9c8150ba22062910c8192ee21914a4688130ab2208440b8103285a125ca248eb70bfe5a24b248e4120e648846fb88152a123a5408e95b308b2115c22393bd103a1d7c7b88f230d0e207c8df907d06a2343c74155b390325dc4a4688130ab23904b2488151d6e37dc9769689104250b4a248497102e040c75081c32c5206540c98f152b663dc4791881f24ca44541a892d0ad53125c40b81031d42070c410881d085a094c7b196a92dae5bcc724822d2c4234b492e815502b2355c227839f08aa0dac9c9919eaee34bb44d1948d102649bc4d98e2d21822accb9990a5250e4e7c40c855917a2208440b8103147650b424b8a89184a512453a977102ea3bacba7937f28c247d46d2881f17223f2cb3891eb1fba55a460995a11f22495c3af95af2982463c9e69263249e43b48b78ea31a0e51d4a31935929964544a0e952b26ee17445135257a85a4bb44108fdd2ad2304c40b967123d6369440f8fcb1722268c860948d102649bc4d98e2d214a4a1c559939f2ee22a2451d8a752e9e3baca3091f52e664dfc0ba881917a2040c24b8c25289220745aa8fcf24ae54b49e6952b249e532c9ac9463269e43c49a3916f220a3a8ca79954b1a0e454451396792a2651d2ad0c8172b423f2c0ba8103092e30940e18ea11e2a07449ef90711f7e544c9e6924f21da45bcb1d8817299654acade952d25722d4ab1dd35928c651d46838ea29fbb2064b388da5103e523440988171fba07d4b1d92ed102e5124410942d27c605d40818497103a094c7f7915106ca111492f4fdd902e50b4b388da5103e523440992ed092e040cb14817510322084a2481c31d423c54b1d95b3a7c6205c081881d085a094ca9f95b3007e09fc1b0836b1fba3c4ab38c8190ba220526d2c9a321825234409926f136638b485292ed250e2acc9cf9771151228ec53a974f1dd651848fa973326fe205ca168497020658a40ba88190ab22f444108c25289211ec6d284b3096e59c48f59751231a289c9bb8e4d103a469c3af925917a229d4a4689b313464bb47758ab314762a24409926f102e59c48f5942d231a289c9bb90c11c5a4294943939f2ee25d3ca3091f51c9a2074a24817508f65d4440c85590ebe55747c8918f283a38048d3955f257a4d64a89973326fe3094b1d946f17265d4c79f8de720824e04a3a90bb1d4654c461d91e31826086c20b911ea4b34964ab48c131ce23e448c79513283a41da738c8170206070c73895a920ef3804aaf92bd26b2518ca3a8d071d4642ec876924f1db6438288fc0ed223e526aaaecda5285a113c40b96712b424bb40ba847b2ea2208425b84b328920d4440c8103092e070caae9077285a4bb40ba88172b422084a2481031cb249d283bd07728de33f47b594b32d92409c893820d2cae3b7a83bd2ed102e50b441081752b3651241a882c105f241da726d42d25da05d423d96712ea220846d284b7096651241a88817092e040cb14948d102620642ac842d2e26094c72690ff285a205c6d28103092e113c6ff50ffa1fe0cdc92f875f28de3bd469e822d2eb60a341f183dd1a7e37c42d6927ea4bf56cc92f963ea1ff11ec0ba849721fe45ac0d58e4aa4bf568424b81032c5205d4ad981cb07ca45ac92f9459008a39fa8c6c5d1103139360ba88170206125c0e195a12c52208421682532a7e4ae4022803f19fa3934789836104fe3f767ee975aace359c440a4da5a85a11ec4d190c1291a204c93789b31c5a4294976928715664e7cbb88a89147629d4ba78eeb28c247d4b99937f02ea20642ac8bd11042205c61294491b4a4634609929f1f22174440a8a2723d65d449bb933f271e512299fc81d234e1d7c8c79513283a3804aaf92bd1db64d648709463249e51d487690bb1c7a54c461d91e31e7e58ec5c9529fa85a4bb424b882102ea4c441cf8da5182651241a882c113464304a46881324de26cc71690a5250e2acc9cf9771151228ec53a974f1dd651848fa973326fe20642ac8bd1102e040c612959b1d423c549ef85d1102a289c8f593771c02467c40e91a70ebe39c4aaf929f267e0be4ade96caa53f4af49ac946328ea4a7c5d7924f21da42ec71e9531187658448f14e71902e040c61a8e7107624a228cfc8170206125c95c8cfd233d4cfe99f82f91f4940d608e9034a77b191440b817d02fe17449de92b9102943fe12990ff2af24d5aae7cde7269d570e92f95c29deb205c893842d1dea573c7d793d2a5db4bb44104e219c5a38826b4d53121763a8a66bd0e322a642ec71e95311876335c88552eda8924bb4a1691f1102a408c6b48816a5db4bb4a169615058233eca46881328922064a9794111ad219642ac86090ba24b9c7d18253102e20549be847b085a04747db85491bfa040c8248f3d08ae57d468f96cd1c92497413f8f1d2b393cf621681031e793ede40b82531f6d4bb6a4688132a5e3e8cb0a8cfb285a512440c94111ad217449768253102e20547dbcfb706ca113c98593f2ac2b523440996152a5e3e8ab73cc3b2a615a0e85d95311c795856a16944910325854b4196e7072e3e5ab73c81f2d0633ec40c8609291a204c2ac87e1285a3754a248d690ba21da497696e7102e20543ea811d104210b42518fb705960d94129844508ae5dd4a5c955aad0750b4a248821282247c440a902321e5) (ReplayFast.packedGroup 6 0x51d4aa890bb2212438c75150b1a16210b4b89825324724b6c1b282372d6e5a146a995c2a40f52349768a891476204c9378a752e9e268c4d988172e5a388477593e5285a125c081962910425dc4a2492071032174440a8a2723d64f8c855948119ad481e976942d10425dc4165920718263b6c24b8b9113464304a46881324de26cc71690a5250e433440b8a8914765cb47108eeb2b2a433c53a974f27ca4dfc08196291c0e2e9c5e894492dce47ac40c93e30ba2289c85591f52b5e3b44927948128c62acc8d356e7902a174440c50e3a1c65b9a8f1cc2523c6454c61d8d492215335e5a9952ca8c72e4440f8c252abe440c5d7960d2196478c9ac946321e2454c66b8c3b29a24422a40c8210596040c24b8253247252041b282372d6e354cb6d83df29493b6e4d190c1291a204c93789b31c5a42949769287219a205c5448a3b2e5a38847759595219e29d4ba793e526fe50b424b81032c5205d441097711c0e2e9c5e88c251db63abc25984b7103217445598815144e51848f591f526ee437c70095f726b2379c76a942d25da05d4a2488171d5e206441085d1102a12dc259847b06a2125c66781032c520b2c2278cc71f6e304c8cb821b082e37a4175949b1ee644fa7dbcc2517a25dc476d8ba7285a4bb440b88211c0e52345448a3b102649bc53a974f1dd62acca3089b31346512440c85d1144e20548f593771f6e469caaf8baf268e5cb471090c11c5a4294943959527ca47d470095f726b2410486690cf26fe437c6f391e322a650b46128bd12ee2268ca4689b3102649bc40b92ed151228ecb968e21218238b485292871dd6565453a974f27ca3abca24882102ea5bbc40c8e070ba220547db8b53144e47ac55991a7174e51849bb955f175e47d476d90cd219e4dfc86f924f203a37549a391e3096e12cc24b8ccf020658a461d910b186a30dc7ae93052a260f9c8968de9265e0d7c29882392e96513c0478b3f2236473a76ad5691daa304cb4692faa03b3b6c9a391e3174e2e4c80e90032206442cafb930128c6454e87891531ad13abebb88edb104251241a889a321825234409926f136638b485292ed250e433440b8a8914765cb47108eeb2b2a433c53a974f27ca4dfca168497020658a40ba8e07174e2f446128eaf271e5b0c9888b531826437440c85d1102a289c9f18ab323d642ac9bb91a721be493cade81f52abe2ebc9a391e32d1a43b461d968328ea518c9ac95f71c033804ac194acad1b30d461b8f5d2d19557eaaf9583199956f641093e3073a0e7c0ba82cb102e040c24b81c32b7a3ae40e792752af241e474b836706be337c9d48e929c0f2074703971325b65a12bb8d42d02ea5dc29ded3bd28595dc640c97710c8a523440985592b423e4483985fd28963d8ca46881310321564ad08f9128961d7c8c794c124c65dc432290730bfa205c97681f503de268c93789b31c5a43045599733214a4a1c9cf8a8914765cb471095b323d6584c9bf922117a22084a168497184a512416083512d22304c7df84b32bba289c6fb90fb1ee247d45c9941d28962064bb88645291a204c2ac95a11f2241cc2fe942d104237dc7b88b931346430493789b31c5a4294976928715664e7c40b8a8914765cb471095b323d6584caee8a2721f647d42f18f3b24420b04b488c130ebe463ca6092632e664dfc5e88c2528923f3cba9975f167e1e9c3398e56a83b2d4ca969753283a3d84235832d03b2340c82a4f63903e3dc46fb4fbfa44250b441084971d5d512e97689a3291a204c93789b31c5a43045599733214a4a1c9cf8817151228ecb968e212b6647acb09937f24422064bb88bd1184a512440e8b551f9e43742e88a2721f654b4700944b289220747e792ed134652344d9881324de205c5448a3b2e5a388455995b323d6584c8608e2d214a4a1c9cf8b5521ba2064a1685592b423e44bb8864510423efc2e88a2721f654b470090730bfa178c79d8f63112e12cc0fa81ef2e664dfc9108bd10206125c612969118263f2c1a8930522ca0d8414883252d1e41427e5d75317263f2c3f790e1249e43b48b78ea31a0e51d4a319359257a557caa5939b2d6e5b1c9709526a897207c5c8944b1f9654acaa590e1299644149ac93472b9d5d4e700952b2ea64af4b134fbfa5da268ca4689b3102649bc40b8a8914765cb47108ab32c26430471690a5250e4e7c5aa90dd289220747e795a11f225ccc9bf922110325dc4322855917a220846128fbf28924e3c40e4fbf903e2e44a258fcb0a6a3efc9e68b3f23e654aca6593591bce51ac878916f1c7a341ca3a8c35186e47b486d87891b0252d2a35c82128c651ac60950dba892207412990db06ca391aad0d2ed13465234409926f136638b48608ab32e664294943939f102e2a2451d972d1c4256cc8f5961326fe48845e88821285a577451390fb23ea56849768817285a5dc4a9f959b011e20647da919b1ee237da7dac8172b664bb4a16977110423ed4aee9449112e0d44081849703863a3478a81950322064c68b803702ae40d2ad0c81f172256827dad48d102650b49768817134649bc4d98e2d21822accb9990a5250e4e7c5448a3b2e5a3884ad991eb2c264dfc9108bd110423ed451390fb23ea3964a1692211042125c7574e59903e2e44ad0d569182656827dac5d1103154fea1692ed092e205c0818ea10386)) (q (ReplayFast.packedGroup 3 0x40c24b948d102651240ba88190ab25a247d88e8d2c9233c48945123a85a0e1c4108817092e5234409944905820d448918ec510323f049de8eb72c92156483c881d0bc617846fb88152d1204747638de31d2a3c8c6e386872102486c89886ab22495dc640b97711c0e362440c4e07a85a4bb440b88212ee2381c1658ba717a2268ca4689b3102649bc5448a3b2e5a38840818497218238b48529287219a512453a8eeb2c525d3caca93e5219e4dfc76d8b91240e12cc25b8819156651848fa95af1da242c4612844f0ba237fc40a8a2716a647aca9694f32abe440c5d7960d21964d646f3904121e2478c6098eab232e) (q (ReplayFast.packedGroup 2 0x2064322948d102615641c392ed102e040c24b94491d6e114cb248e410bfe5a246fb881520e6070c7508dc728de5424b5495bb19ea1d7c7918e86a2475dc441188212ad25dc44118fa32246207c7d8942d1baa208c7d1948d1026512440c964929ee435c40a8687237e4bba7d8c81d102e10b4a16838725da) (ReplayFast.packedGroup 1 0x285a47c440a542d904250b4bb89449204643cabb8d7710bb62062bb8c8172ee23e8c8918d891031448ebb88fa31042448c4119569285a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000080020000000000000800080000004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000080020000000000000800080000004a0000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000080020000000000000800080000004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 87, 103, 157, 171, 218, 230, 235, 250] 0x4000840040000000000080020000000000000800080000004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
