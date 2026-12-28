import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be35c4f897)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfadee25c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc4d82302)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12ce52278)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb4561234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4b81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105e04406)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x123896)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13a66d280)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668ad)) (.fork (leaf 0x14224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x109145) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13683c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1005f93f0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x121812)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13466127c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12c828)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbd5732e4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x125643274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x20238440861)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1338b6)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1428d4)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe2dbe37a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc578a7)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x113e2026a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12f82e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc8589310)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeedd63aa)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb8569236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12163b272)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10960b414)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124898)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc8250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x122894)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13766727e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x5b036)) (.fork (leaf 0x1b22644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2b44e88d)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdd5b3364)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1438d6)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12781e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f636c5d89b)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc6d8623e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d8ca)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xed5d3254)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb6565234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11f637270)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be2844f81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x132834)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd5da4246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x102a03) (leaf 0x13b66f280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a228448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11762744c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xce595242)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13f8ce)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x4e01c)) (.fork (leaf 0x1722644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbf57723a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x126e46274)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023c440871)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10d613266)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdc5b1360)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e2226a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xff5f725e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xca58d240)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12363f272)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xde1ac2784b)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd95ab248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13ee76282)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe95cb252)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb255d2b8)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x131832)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x72064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf8dea25a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f23c)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13c848)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e895)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10fe18268)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdf5b724c)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x145e84286)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe0dba24c)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14227c4e89b)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11161b434)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11f88e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12de54278)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a8a4)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb5563234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11e635270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x106e06262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd4da2246)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13ae6e280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x116e2626c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1308b0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xcd593242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x134e6227c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x125e44274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xea1cc32863)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ce12266)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdbdb035e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x141e7c284)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11462126a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfedf625e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x120890)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13e84c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb956b236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12263d272)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbe15c27847)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x109e0c416)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb214424809) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb155b2b4)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd159b244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de825a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x129e4c276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3345688d)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12689c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da394568a5)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1358ba)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc758730c)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12fe5827a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d5254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x139842)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x108e0a264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd65a5348)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x114a27)) (.fork (leaf 0x340580a012223846010) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe75c7250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x102dfe260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xcf597242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a175) (leaf 0x136e6627e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x5602c)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf5de4258)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13b8c6)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023f44087d)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdcdb2362)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142e7e284)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe45c1380)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11562326a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xffdf825e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xcb58f240)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x133e6027c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbc5712e0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a8c4)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xee1cc2b853)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12581a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f6774ec)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11c63126e)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x105603262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x140850)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12e82c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc3d802fe)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12be50278)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3545a895)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdfdb824c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x146685286)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c5b897)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11f80e)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d653278)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12a824)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb4d62234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11de34270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x106605262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd45a1246)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0x16224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668c5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1368bc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x130830)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x121892)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1346614c0)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x85)) (.fork (leaf 0x16e27c4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12c8a8)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbdd742e6)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x125643484)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xda1ac32863)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10c611266)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x113e2043e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x120810)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb8d6a236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121e3c272)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xba15426845)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd0d9a244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x5d03a)) (.fork (leaf 0x1722844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf75e725a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12964b276)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e88d)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12681c)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x144e82286)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12789e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d4568a5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13583a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc758723e)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb6d66234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11fe38270)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe6dc638a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1025fd3f8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xced96242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13666527e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x4f01e)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13b846)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023e440879)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb224a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e22442)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xff5f73ec)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcad8e240)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbbd702de)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x13a844)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb215c2a853)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd9dac248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f677282)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe9dcc252)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb2d5e2ba)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11be3026e)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1318b2)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd259d338)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1386694d0)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x73066)) (.fork (leaf 0x13e2744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc357f2fc)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13c8c8)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3544e895)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x110619268)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x145e84506)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba372)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be36c4f89b)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfbdf025c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc658523e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xecdd2254)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb5d64234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ee36270)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f81f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x107607262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd55a3246)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e23bc738af)) (.fork (leaf 0x16228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe65c5388)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11762726c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xcdd94242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x134e624c2)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x126645274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xde1ac33863)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12422)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe3dc024e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc568ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114621440)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfedf63ea)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc9d8c240)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x132e5e27c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb9d6c236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x122e3e272)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde19c27847)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd8daa248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13e675282)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb1d5c2b6)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e003fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd1d9c244)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf85e925a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a64d276)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1348b8)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdedb624c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x145683504)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3945a8a5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11361f26a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc7d8830e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee5d53a8)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb7d68236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1398c2)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10960b264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124818)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x12e25449883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe75c738c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x5a034)) (.fork (leaf 0x1722644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d82a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x128649276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023fc4087f)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdd5b324a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x142e7e4fa)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x115623444)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xffdf83ee)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcbd9031e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbcd722e2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x124e42274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b23542c855)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x133836)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12589a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x15226444809) (leaf 0x142854)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a804)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x138840)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x105e04262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123816)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1408d0)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x79072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12c651278)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc4f897)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdfdb836e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x146685508)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32921b9c1ed19450db6404880711150cce199887486d7200443d4369835a06cc37f4357887a0d5a0c5c18b03221bfa10ec21d0d7621e21b3c11f03910d96454886a86c7176c2874361909a0d820f6cc9f03da32821b0c5330c250d7e24384b0867f21cc0cd81d6835321fc43887010e0606a41ac861d028607041a0833e86bb19c4437435b90420d0443c4359826e052c0e4435790da0d4428985190382072436d86a50e010d46436856d122e15aa1a7c8690cd608fa1a5c1db10e5075e0eb8872869321d413788d704d509be1378874868707b41e3433f8d5a21e211fc8690f6212342584239847e08e40df40818102113443b4241848a090219ec2e305be070a19dc4b510d10cde3df87c311150c6e3b0831a864b1eac3d1888a864321ec42286c110221ff218dc76503910c4e25c8868848309040df407d80fa17f2078c443088e03c443b430d8b62244c2d542fb868e21ec1a0835710f220fc17d41238242048c0e142fb8d6a202c3f142f98e361c740e042f785360a640df41ab90ee1cb40d5873081e321a418c808101e10a3e148828f037d0bb66608cd0846708cc5ac42e984662d5a173c23316a90b361198b52859708cc5a84103820629b2163c10314d50b160818a688583040c53342bf820629920a0c14114bd0af60a08a5c8577050452d42b982822962159c14114ad07fe0ff8a40855b07fc51f42a783fe28f2151c1ff14750a860ff8a38853f002c518429d845a276214bc22d13ad0a0611689d484f308b44e94277842226da10dc21b134d09d610d89a4843f087c4cc422f843e265a105c989045e082c4bd4271845e25da136c867082909a6435809704cb0cc40894261852e06fa12fc5290b5d097643c86b310161f9212dc6b310161b6212cc1cd08821c8421a4255822e21aa11acb6b16da08a6114887484672d340008b4e8443290c2908a44842b188431186250c4e072438987151115084e03d8074841f26bc4d88203889621ba0ffca35039e28da0a0ca5314aa14d429b8871028221ea0fcca43117e29120fbca6f14e205760ae855510d9040e53081d514c5033e24780cf10e502ae5108a1f13e622e44fa400b8016286c505400b846602ac11689db0456273411089bd043626b408181f903fe080c10781f70016333c666893c8017002c4a541f783ee2562107c21312c5080e107897083ff080c4c041f983f22642081c215133d02ae116822b0422086c10f89ef13e227744ef89d91392272c4df89b9134e2664081820b03fe25e44bd897512d202ac4b341039312260c081886a846708b41158211140a281c4f989f5046227ac4ec89cb136e26bc45289b0846327d44f989dd1166277a117c22f12ca072c4b3422f83fe25a2116c9cf03a62742115c211044226ea108c22b045a084410581ff131626344c2897912f625d44b480a912cd08b610f899a8457086c4d442218442087c10a899c8443086c4d5421f9326000c4ca421b934207344d1421583f208444c741f9840607e44bf4203841e080c4b7420f8426083c4b04213842608546668ccb127508560058948842707dc4ab421183f2082c4be41f9840607e44b64203841e080c4af420f841e08446658cc9127108460058946841f07dc4aa420b83f207fc4b541f9840607e44ae42038406082c6648cc7126d082e0058944840707dc4a941ff83f2256c0ff8203198a330c4994203801625020ffc1f7129d07e60fc81ff198e331449a41ff8016250a0fcc95103ef21944a6400b90c224fa004c00911de002a0f9c00911da002a0f6c00911d6002a0f5c00911d2002a0f4c00911c2002a003c00911a2002a002c0051136001a0eac0051132001a0e9c005112e001a001c005112a001a000c0011126000a0e7c0011122000a0e6c001111e000a0e5c001111a000a0e4c86710c6221a0e1c86510c222120e0c86310ce220a0dfc86110ca22020ddc7d1001506de3e7800a836b1b5c00341b38daa001a0d7c6d3000d06b6368800683571b3c00341a98d9a001a0d3c6cb000d0656364800683231b1c003418b8d8a001a0c3c69f000506062a5800682ab151c003414d8a8a001a0a5c543000d052629f8006828f143400141458a16000a0a1c509000504ee23b8006827311d4003413788e6001a099c471000d047e2378006822311b4003410f88d6001a086c469000d042e2338006821310c400141078852001a082c427000d0406212800681fb108c00340f78842001a077c41f000d03b620e800681bf106c00340dd8832001a06dc3f1000503661f7800281af0fac00140c387d2000a055c3e7000502a61f28002814f001c1f18004814b001c1f080048147001c1ef80048143001c1ee8004813f001c1ed8004813b001c1ec80048137000c1eb800080f3000c1ea800080e7000c1e9800080e3000c1e8800080df000c1e7800080db0f14004406b87860022034c33b0011019e117800480cb08b4002406382920012028c1470009011e0998000806b02ac002403381520012018c0a7000900be0518004805b0284002402b80de0002014c0690009009e0328004804b00ac0004023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8be0b08a7483ef09e41f681f704ea08bc1388414880f148c437434d880e012c4344345869a21ec1a287d710f112de63c829f18f50fd66008c0305260fd221dc87302b609da21ac1cd087610d21f1c86d0b6e0f8a25ac1cd015e024403a43a7868221fa01fc1cf007d0e764038809074e0e7212dc00504b50da61a3887e854f06b40d982a706d112ce25085dd04b112c616c88a905a5045e08b811a815b074c05644af8c3621c2256c61710e112ae300886e895317fc43744a78c3221c2252c61510e1127e2ba886c85870b0c43b400180021a8a24ec7e310f1126e3fe887a8933201443d44978ffe21ea24ac0050db1124e3fd887a8797200c43d41f383e60f2a248c4b110d1123e25988688907196443944818caa21ca23fc73310ed11f6397887685930b2443b447b83aa153223cc1cd00e903d607a886881e703cc4344477839600da11bc005046d05fe0bf886c82f305e4436417b82f621b20bec17d10d90dc61b8887c88eb073c28741bd837a21c2239c7e510f111c63f3887888df15c4436446d8ae621b2235c56d10d911a63f4887888cf07cc42e426784ce21d2004c00910bd119632d887288c717f443744618fbe21e208ac11510d5044e089886a83bb077443941df83be21ca0edc1db10e511760e6843488b7197443944578cae21ca205c65310e50f3600483cc854f24a4382428190f220841ea83c28097012c205886c843f0a9c1408a291442287c22b8281145202ac515886b1416283c4fc821f13ba033c4ef445790d2049443542818502282a22ac8730caa246c32c417782ee21b2227c247049a06fa063c0cb018e06fa226c8690cce112419d444b8f2a24a43cd4433954616ec552443180120f3208cc11910d5097e2d9825e882b10544c342818502284a1f9c3f3192910be1f98c9283ef07dc4d943ed87da270a216c871012e08240dc442b90ee1adc3dc872c885321bc312860084f72ef413d8bbe884f2bd43148af6884b30043b38c0288471c243838821081221b402588688843093c1248796883f17240c981c9083b00140e1441b9666081c598441996062c1457a8af715d2233c57043f58ed6222a1c8c61310e10a7e1c8887485071d8c3af888a840f1a2c439820710d509de43981e50351076643981e503b208c60d281a3037d08b629985a6845703dc08386fe84230d0443c420f83960fd20ffc86f0c0a243c30041f98a2e17f20a0c8710a56188c30b411d8e421c7c0e0410390d60954454811c81f30b8416e888881ab2ef41418bbe801707e420c81030282086c52881ff04ee083c0058211045608b45188a33046203e44ef89dd1442287c4d789b101aa129443440f9936e272c14f89dd143e26fc07c886a853f27644e389d713da28045058a16841f083c4f3829f015627f213bc29f015609dc5008a19001628ca20cc16114f507e65478a8d083229f40fc8a7e8833086c52682bd058e0ab60b08a7884370ab420c82811432086c13b8a02883328bc1408a1314150a0610d89ff13fa08c410fc20b13c5086e105820f13d1082e14084190836086c10f84150415106e0fb89b488330fb44e2441590d6260c0308984800f2cfc0038b4088272de40028b7a88232e1c1278b88881f309c1998c2887f30fe443c8c73104631c21fccc7106f631ca1f9c87f19220e94647429d996207cc65942979972002465d4277841e27b414e83ed04562722107c297041e07dc13b420f87da271a0fbc9af10de26c4107808110d10586537816114de07dc439855b14e105864368a7102c221f20dcc1b910e10fc628f85fc87df21c429986830c350fb64df809913810fae50f8a210a0213ec0e443e987f212c21f3c6dd0f620fec38043e58f62101436d870087c70ffc2ba43e18c0621ba1efc8790fca24943f343dd8e5621da1edc5fb10dd0f6604781c28527300460180290ee621da130c29304c10e961d283d510f10e7e1cf887e80cf0b3c03382d487af15bc436415d82ba156c43943d5908221ba1e9c4b710d10f4605c80bd037d0f3e1aa8353037d0dfe1ba837f11110f2638887170391093e43e824f10e90f1e43b8731124a1cca1e2c72d10ed0f0e3f08878874f13f427f888a873b203440488071016072427b84f911150e6662e880f18bd0e5e3b7877503910e563ce89090f3d0dee1bd887c871b21cc100814f03b50186030887486bb140c282888a804f178c2f080258db60702011cc9707823262010c0270042008c012835d023509ae135887486cb2aa455f411b823621aa1aec86b066221d21adc8730aa219721abc34710f907ae39a8876826f21a409b811f095d06a60ec8872807f1454287403d90fa238c1b8403b990207ac641403991960762014cc0105ca300a012c03b10da00940a2887e804b009401d886d007221a401e803f0006072c1ae8869005221ba0c5c69304a9050e143839e822f21ac453811680531ec42218356804b008c012803910d200f41b287b1007621b40138029007e000c01081cb04aa0e34438869310ea0d24135887b105621fc1ae84b1095e051404c887b10e214cc3d88351090e050c0e086db035221f20a2c35b10f9050e4388143028a18740c5835881330264435439397b62fb21c6c8a710d50e1e61881e918650dce64d837286fb21ac100811686f31874438437790ea0e3c135418b83160da41b541ed83da)) (q (ReplayFast.packedGroup 6 0x21e2304c409080a11dc0ac886c8297118c0a584aa8c0b011423b4089811201da0d3c1a70925180e43981e502b60d2a300cbd70b232fac5fc85908bff09f40e145fd8b6607222fdc6a70001082e4378625088e082a117cbe517ea3012105c86f0952242c25540ab841602ac11745f9853a012c0fb45f7973a2ec20c6caa3031a2a92178cc0105e2300a2f8c86b012e044a076c22d0a6603b22f6caa30b922a922f3cacb15a5179611482d88b9f21c429384af02aa16ba1cbc10d039106666008397180504ce0f581330789065e0cb8199037d17360fa834a8b972a8c2e08aa4843b2d6c10e8b5c84a730741298c1e8b8f2d6c35c8b5c8b8b048c07940ed81da16ba2c8c4e509fe139c60a84e9059a16422d8c6210b61170e35b854d8a3a2034230413190e2188c2a6412f9442287c0978131038505360a683e08b7721ac10081128b63189c44545ab97f2302203bc07708f11676439820102ce075a2cac05d017d0cfe0fd833e8b2711ac07e846c8b2313b461f85890b1f31242c5cc5518c1162620782e903da10bc1568373058d154e31281c88a9f153c2a981c08b0b2b4c574457d888e1cda2bcc62508b2129a2bac86908021c0c2ad810711f20f4a2b9c43d08b915c61e1814d08d10fde43981d711860772107c3f7041d15be43885270c4612ba0a4c181029212ba2b6c6b702031c0408087088ad721dc35b883f078915a620288210e01159e43487b7080a21a422486710921159643c86b70a3e0a021d4c843075221da2b1c877088e13e22adc1070202123a2abc463023e0f822aac8790a1a14da215c877107e10aa1adc66506b50db63d387b506d9153629584ae8a9719942a4c5510cbd151e14f83708a8b0fec10745438abe15740e0415782ae06fa2a0c329016a0bf229fc5590aae070229ec3fd041d14ee43b8441107e13e21eac0c707a914e643c883f0d6e127201fc557007d13e643b86b709f114de43c846908e21acc29ac51d039106b623881ad0785149628e84a88a471f4c3ea81c08a2b1ab4000451182ce054c436866502ba116a287c379122a129a286c80b101a0722285c20310d102fe02080bf02a211da284c1a1033e06fa0c4c18503120cf2283c1850312070a281c0cd07ab0ca417e43a987aa0ea443c431d808605a423b4253863a1ee443b425184a2094c0df44ff9812302c01484fd97ea2f7c5f244f990ee1ea41e244f790e61544332846489eb21cc2af84a3081513ce43480f5114603ca278cbe317ed13165f18bf289832f045ea44bf800e2eb225ecb99175910465cc8bb285970b2c20844b995f62c4220fcafb162d106e15f8ae4882f2b3c5724415959e2baa159c2b3157d05860b08a9a88272a0c54d42b982c22a5213aca83152908d611a841b178508d60038413175d001e11a82750572001c5b14235846a2e6a13ac3f904ea130459443f987e612fc58943f387da12f457e43ed857e12e457342bf857e105456842bf85660fe456042b385420afc55542a182c20acc54b4213839a004c147821282c30a840b08a84806f003c00681cb00b608e401b436386661f2a03ac1cd017201ec0cc8074867317040c7841e839f15743ea81cf0a5e145c1b142ed905a105a042c3390109082e10584c4845f082c507822f07da289a150c20b05420bb4508403b80760fca207c40f07e513be62d8c6489db316463244eb98823132274cc411895139e60c82e689cb2ffc60744e397fa303a270cbff1819137e5fe8c0c89bb2f6c5f744db97ba2fb226ccbb91799135e5dd8bcc89ab2eec5e744d3858a2e92119cb1d0465134658f8232899f2bcc58344cd95e22c1a265caf3161113265638ada8017002c55b44c780162ad2262ca0f0541082e262820b13c913164f089fa852f32a414b42c7994e0a5a15ecca919590ab66538cac8437086c54f427184362a72005c21b00162a8210fc271150d086e26282ad058e0af410f821b149d13161388a8a898709c4544429799560a5a0f6cc9d03d90fce64683f2885f322c217403b98de00ea207cc6d00750ba663582e885cf309417342cd98460b321c3cc21070e103c6154387870e30d220dcbab082708d45cb42c596d20b12160cb6705810aee5b282ba88232d8415c4235800e10442098b5f046a2dba209c41316f910462088b8a84672cbc11942a3965a0a8a13ccb2b04f10b2e5938274800f13041658007164a106c59a4007800e2d0a260cb0f097f2be425ecae309732b3420acabd07f32a9c15fca930567058454042a1944a08ba0b0c3ed02c20afc1598a4714460a820b0c16114e50fb650682ed93c227da0fbc97503ed0a764b981f6852f0bb414b829d196d0a5e14b8cbe85db0bb41f6829d19690fb614b8cbc807700ec63f83f918ed00ee01d8c8685d30ba463e83f918e90ba601d8c8485cf0b9c2078c2e85cf0e1c61c42cd859a103c61642cd870e30da162c2c5059a08d45bb42cd88262e12162c41117250b0616082c5046a2dd2162c41317050b062088b9085770aec160823516e50b062098b80857710445c742b985720aec11a8b708577104c5bf42b988222e32119c2330572106c59e42b9800e2d2a151c2e90546106c59d42a3800e2d2213cc2e704f2106c59c4279800e2d1a13ac2cd04ea106c59b4275800e2d12138c271058a087c52582ba84e3058453b422f845e0b0415c82a31491) (q (ReplayFast.packedGroup 6 0x1db614f838907951da617e830f060622223b0c6dd041d1d5e0af86148e9f1a3c109474d90f2127449184708e970264114875b06620b3a2efc5df10dd1cd643a805f065a099a21fc43f08b91cce066886a831b29fc209886d155a2abc0c68a9104e900e6439803906951a5e08e86968e630a1c363869710ed0cfe19f88728e5f052c0e4472d909e0edc24944eb8d56047400044e9850e03e416b44cf980a301c2128bf10989132e43685b30a3611b2030c06110d51216185888883bf21cc0d488b503bd0b9e26784cb15ea2bdc5768ae1119e2b7a088c48f02221242130c011002e09841128327059d0b0617382c085770b9c274427984f20aea138c27115610b1610d8ab285831214275421d858208741628ba68e570b045d1472985822e82166cc1705991b6606886d88cef02dc4354673816e21aa0f7c67310de19dc0f788688ce721b4339886e869302dc435426b869209aa36bc09f0dad1b2635f86c88df71edc37d461581621852323c64710f90c76122831c8427003410943ab87520eaa309c0590c251a7634e8872874b0e941cf40838102218404144138596104a34fc5d70d3d1c7610381fb0bb31764438471b90d6046c45a81148e2f17f424f4715818a11e2389c6830a86197a382c3cf10fd1bee22486f68df3100438346f78d6e20fc39b46f3868e21ea376cc1505991b5e36b887880bb017423b46e38a5a175436a46d981a606fa36bc50d0a3a127236ac51708e9125e43d880b0d82125a35cc86f0d72118a34fc4410d3d1b4e19682fc819f031406481be816f02dc0678868823321ac08c88a10235130e26184e88c2702c40a886128da30a8432c8365031a2a4232bc7ad0f350e1e32b8c13070d1b3e3d48420824f049c435437d90d6017c1be45fd8b6e17f2366c5e30bc20702365ca21143e049c43546c98a461aa4000427f977e2ef413f88748d8f1c8c14388768d8b1b8c5df45f98bf2009636e8024894f129c48884ac87530ea443746bb890e10f42eb869e8d7324741ed46a790e22b7c21386a595d22bfa325c86d080a192a351c2e90b1f12142c7460f8c1e21da1b0c36110e11a86392872703811a7e393845f08b91066582841915be2ba234ec1df1162075a34dc50d07951a6606484768d2f1eb43cb4695818a1a4a290caf50c662bda09ac1350a4221b2349c09308f11a3e05780b1037d0c5618a88888d1b30246308c1518aa0b34345c485189119a604b82d288cf19a440f84668d0f02641694685894612840e04681822622bc08a44b1845212c2169c2d511aa0b4a2f2c6c30bc919fe02f83768cdb19b443c467b8452089c33cc87b0932244c24b4675812e0b52337c6670a17112424840818102142a263c4c710e509ae135826f053e08a4249466d893a243423446638ede0722300c6c3000117e624687b10f2d164636d851489ef081c34184f710e112de25b887289ef025c0dc44f58aa211b21a7c869080a0d3a263c68309e912de34184f6880f025c08a4135826a101c43c40b7816e21aa0d7c709020206bc0e4419d898e0674438419390e60304301418f850a0304193861682f32a8c552818f0326070a0bbc331012e0b3a031c17700c605e215cc34110fd0ace43c86ad05010a760ea81c88443088454888690bf227d415c83650c4e0aca129c29d04a612dc5e58bd9178a18022c4c29d04a612dc2c844e7853a1622261c25309cd0e1e12983868597088426141f7843a0b2a003c221043a07dc0038bb28577087415d43f3844207dc1f98b168583087416044d3843a134a138c22104e1087e110821e82c307dc11081608437088410d44bf83ee088410e84be883708840fb841a87db08840fb83ec846b07dc110821d046a2f5232ec1f704420ae21fcc22103ee0fe232dc1f704420fcc5884659844207dc15942a1844207dc15040ab844207dc05542bf844207dc15f8aea8993002c264440f853a103a01dc29d00750ba614e82e889d712dc27544e9896e13a2166c25305990b9e1298c1b05cd195e25b8c3c890b12dc61f4165890a12240e0416382c605940df43ff82ba21b40ad887c82db05b40b781be87c710645648ad287af21b41f183ff0b6e0f5a319c6350c66072232ac86f0ba618940ff465390d60cc408c82550126016c0df465190da07940ad8176893f21b424f83d7921a0f5a307c7ad0c1d0206040886e845f21dc5f08029045d192e338846a8c37317430d8c5e8c9307dc11082a108660d92323c38102b6239c1b846458dba1ea43cb463f975221d45e48bcb0c7709ec5d88639972a2e72317cbc5178e09ec5ca84bc8c5b07b421783730c5d1766252891d0721131e2ec886e8017088426386391522171c316800a8c7309c400545c7831a29f225bc87d068a30ea110ca43096e290c52285c7044221ba2e3c13510d912de43c840714890a7625b887c83ef07dc2fc886908120a7210ec5c7043a21da129cc1f183a094c318c7bd10d118be65782968c5b087c10d462b8166056430a4627886629fa30ec877088e1dd41ee405380a6008423b461b903620640e446199442049450f41a7834e0f2a30bc30905f915e62bc88708c2b016c309c04108ed0b2643c81c90a6e1acc0d987088407080c22482c88c2323e4247460f88920f12292c86f0c4614921f0c86f0c4614741f0437b90460dea306c86d1042147c1a8437b86f6) (ReplayFast.packedGroup 6 0x7dc25c81c795ea2bdc29081c7038a1072430c1e303c1217e0fb81d3105e12e241ec19b02850c762ea831c851727cc53f883d06ca0014145485d8bda0d9242dc0c3092103de07b849084ef21cc1e8827690b321cc060827690a72ec4228468d8466134c346485183aa070a421cb190545120e2e986670905008e644802290832ab4404483d93e621a453f886d06ca19242e583ea90730a6c41c45d786722a92228cbc5102510d6104826884e7114421a403584ea0d92017c02f006a0b4a12cc5d704b108de13982369073024c167483382721cda09fc13f085914ae295880d0a3a188c23d462d9792137c40284c317d213b45fc862c90630d9456a482f86ca105a16cc33d05b11e066008c0305e21e02416c253104b2e7c5d847818eea1e02411c4170511206e5e2881317c909f65de827d177d2066286836a84df21d4111827304dd074e5518aa502f2074c2e0468d97e22bb42f38b1905461ca45748aff09ae2ed458a8bc904f220145ce84dd1762094a316c68d09810f663458c890c590e5e1cb887a85b30b6416a822307b1205e58a82788dab0d9456a8ae88d03089416741b9812e06e2316cc5518c20ba4316412d825a22221fcc3f903ed162e276868b0b161302267c4010e0510be5f38bf5099e10bc602431d8a621b5208cc08d0231010e02c80b1063900de02180368247025c340406380c6048a3b0c40d0ec112fe25f8235058a1afe13d8b948d571aac30045fb8baa175c0e043f190de20fc1f8446395ea118c57b40098d120022296c6bf0bf511d62968474902b21cc3da878890071adc1ee4731852a1cc23f8c51f0d71098e246833f10d5045e13181168cbb2a4432e40f781ee0cea3e0c44903f320fc0fc465d8cba1f023efc4491005173e23181c285d730041758c02872f173c1f781a7072e0e423e0c3650c4e1922317cba910ea2e7c5d8862e8d6b21e435a87e28b93105c0bc83648b8317042e481c8809f2bd457f40218042013a368c48b07f61242307c19506d51736357860e895318a425444db90e6078c2e6442f80522f7a07ec0dd01fa16a21b9c42f06e50a2e3f887de80470a2c01184da8c931fc43e086d084a70a2c011825284431f043f882208b131fc43e0864889cf008c2c444c18046139a162c28b0981001e3f887c1058a001a1f9c7c10fe20fca26ec28b09b90e4e145839282c31f040b044bf8f821fc425f441b8f821fc420d43ed8f821fc41f6465d8f8219721fcc7c10fe20fe232dc7c10fe2196a32cc7c10fe21962150c7c1054102ae3e080aa86cb1fc41b242bf8fe21f0415f44c98fe21322005c7f100162b1c56e41ed804607b21b9c02306e5204e1458bd690231fc456248098fe22b0a402c28b17b1200e3db856a809f013c23b41ab83560d62400c87b0a52203424245538c46154a3ffc045006d022e04581148ffb01140658036846b1fc414587c1175208d2316c023007618b23fdc417083f107c13c432f865e0f323fcc6b70f3d008e01187f910f6325c4278c988047008c43847f9992e0efc64c47f795de10623f9c4430cff0d640c043138cfe21d20c0c33b11e60c4a0a6c1810299118e31481c710e10d66231835909551fc655c819d15750f8e4388ae115da0f8a388cbbd0e222efa3dcc7b910fd1fbe09481148fd708940df47e98d1631523f3c34110fd1f9605280a10a1a0d0443c4325864a07aa3f1c879101611a20abc15f02ad0d363d68736851312e40fb404d869a01344364075812a0a2403a47e190e607ec06783f683670b5c45682d8832306440d986788fbf1f04219886d02f21b2c36847d995ea071457b47d7838e2b2457b8ad30d491f4643981fb019a0fda3e7c1fb02b6079405981e08f9706540da86788f931f044358a0b0c320a823e3c37b06e11f160e086a100011e9e3d387c193ba277c05b886a8bbf2b5457485b8833b06742ef887282870ee40a147bf8e522ed23dec8770f6e11241ee47bb961a193458547b991ca0e7a3dac5db0bba070223ec87707ba24b423e47ab8f3621f23d3c0ab14151e8e1fd86dd0f621c1a3d0c34110f91e7e43b87a903d51dfe36c83270efd1e6e0ad86e787020dc231bc1ef0c6e077a372c6e50dce1242242c36b124e0f2a180c30109091e06175876f0f011e5602580490e0d1e26439866708a91e1e04b82d08f0b1484397c27915fe2c52168c2cf11b60b42214c4290e5d1e0e172873684f30b1413c41f7858a07da151c2c50545134616284d084670b1411944bf858a12fa11ac2c50469171643480630b891e0614e81c283e70e8c0f940278dba009a3bfc305050a0bf22c7c38f0079136e5ce8bb70efa13545ec84db17d2137c5fc84c3181213b4376858f09cd1df65db863e8ef721ac02f85ba8bcf2c0c20c84270bcd040e435805f02050d161a2887c8ef318cc43745ff90e21a0c36681c10a5a0de22e8caa30ba22a922dccb011592105a25bc87b092624c424d435b8ba621cc34184b712120d6a06acbbd177e03542ff45b5868e21f209ac13510dd0cde2da85b9066d06e643881fb037a01440dc4519977a0f245df431f8a32188c2d9847a862b0c7c18a42c5964607bc590421b858a086c3bb8a988437086c558477795462a944648a9085172f4c5e8828b0e4621da2a2c4890a891dce43c851f0d6e1dc6230893107851cce341873310e5042608481470381)))) (q (q (ReplayFast.packedGroup 6 0x225c0e78533050e09640e085230a2a0d0c2f246ab89660702348c53301da16bc2de81c88c1f28841ae8a1e84a72ec412945cf888a1d9439b45c98fa61aaa29ac869020e12343d4887d053e1b7436d8875071221ec43785310df618bc0e7866f0382100425984ad10d60a1c3cf44ad90f60c6c3a1874711310bae6218c4f1752094c4468bb10dda2e7c604828905e20bac2e4434390e20efc1a1872c8953183c0e444198efe223a1a1c2290722026416b422b90d2100411583d2804f0d84291887b0db621c41b080270d0614cc42685431129041e43e810706860e2443a43438686236443a434390d621a4437844910fa227c436887302b61ea4066841910da21a444f848b090e0d0c43a441986a612a443a829f10de0e1443485310716173c1a0834510be0a343178343095a1e7a083c87d020e236443a410798222c3453f821f0436002c5488a990f4e09d41e08ad905ce21f4634829f10da041c43e886d10d221cc323829f10ea0e141c5886f0a62173c4354107972a0af443788e711262bbc20c8843020e2e54394834106aa0d4c4368ba9176a1354348889d10d5041e435829f068a0d4c47383550682041c5ca8b0d15de10644218729182221cc06788810d4e205c5ce8bb709aa2272254c8730396196c118853486870d0443d852310be21c42998873019a056c26d886910de14c414684490c5e20fc35b829f070a0e2c36985cf060e0adc17f8889095a0ebc258836b0002203c1e181c106861f6c2ea84a8895b21ec43486fb0d6e1f743af8601103a207c256489f90da0a7c43a838507120e2c4358869049e1b743c8887310ea1e8443d886f0a620a34224862f107e1b6c0ad87a90d6e217c06688710da6136c2998307060a0bfc444834506a60d54348879f075e0f0c258881f0dd212dc1b583d310960e7233ac3b90ce9041e43d886908921bec43987a90d6e1d7c3ee8601110e207440f840110d61c1c067810711020f4c24584ac913b2ea443d83990682310c627835506a62c3443980cf159222044388adf0d4e109c40b8b9d0c7e2ec426e8c8904a51a4636d86dd10f621a437d88730ebe1f7440e881f095a066c3f0886a895b21ec438884d0a661aec25b81c10e8612b42ec86910b611e7e198825910e20ee4334425990f614cc12c809905a60b5c1df879e8fbb1adc41f854d10d20f9c22487a90eca06bc18d86db080208ac1e1848707a50f0e0e085230a2e0f0a2e7c87b06aa0d4c1a2887302b6033c0ac84db11020f3c11888710fba077c29981e70662024c07a85cf09d1226e11881e503c104fe43883b9033e04fa20ac41507e5226629484b6823721ac057811a912f21ec438817d109a14cc3a984b68d5f128c25086850a461abc30046078ba6154c30342a5854a0aac16a489581da0e5a163c0ed01a71b0c2a140d181a2034c1e742ad855a0b1a449cac915a51f7643d88710a6621cc41f884d085e21ac2498875019e05640ec823110d2077c1fb84490f5a07bc38e86b90e861f7439b489190e6174c341845a89cf1b0425b404f89ce013a433c379120615ba2dfc6a7102d16f62de85bf1115217643487b707f619ba411c23b0da5204643785db0cce1f020a7c0ab141504b60f2814f025920260558274900b2f243bf47df812211e23e7c86f0bb607e2279c86f1592109c411442b972a16e207ac28701f20b52079c0f501e613cc040842a8237024c08d479f845212da3a7cbfb181116e62088813175212f223fc7a90f3e23f423f44e795c221c442e84e70b71175e2eb8aa28b832a8c2e08aa488f7147423d46c9959208d2275c013002a1d3a268c6db013613aa03cc07300f21b2210ec4d1043908ce119821c89a7134426942bd8466134a0f6c1ed05790ab60f682ac89bb201426e479b900a2faa3bfc80517d109c613888108437086c40842a396360a8a1e0caaf10110efe1df887b109e0f04438467f8cfe21a236bc23b0efd1b4616988748d630f3c43f4483890621ca339c6b110ed196e368886884c719cc131463783361f3a0a1c14310fd178e3cd887c8bc30d1c43e45a981461b5a18ec7d5063900de05880368a631f7c43b4485833a18da0c0c18110d110be242887a86b70d6c439403f8bc21f54298803e84db0184136422f885e08ba084c0db021105660ac85a883ef219c0fb445f861210aa1b0c8710bc6117c3418360841f103410741f983f221ba093c65b03ed022e43581270115212658588168d9b1b341b0417d90e22134341817c8fff1a0c2e9865e8013212400445df95fe107a1f9c7ff0bbd09e61f982788cdf19bc43444ad90e214c42ea84ac911f137c5fc84c318121bb4446cc4f10f621e462183990b15221e400888586361bea441c3650829220643981fb03360fda433cac90cb5217e439819b0fa105f629985d882f705f444e817a831b06344044813978e204a429cb9d10a51ffe4328afe8faf043c39b462f8fbe237c37d44e786ca00143eb817884fb28840948a1e84a718fc402887517e2139c12988130e2209f442f862e89cf2fc427347b9866220e2358c6b10ede1e7a2d4c0c90ffd04b610081e0825704ac09641d590fe0a543dc4105820a037c2d440d583aa035221ac43510d521962138ae090c701ec34945cf84521cb2091c12310d514d60f781a8838b07142e743df8a6a0f7a42ecae115fe16e442e85208973) (ReplayFast.packedGroup 6 0x21e40e786b70d0a0474012885d039602a4121886b0e020cc4059837b068a0d4c1e7839704621a54049811b109e0384071806701ca1712034c87d10e213cc43d806910de21b4439815b034e24b443f87a110f20d4c18e811d0396090c1e7823103520314435424383de0794220865a845f21c443d853301da05261c88149095d036e059860280d321f4439887f034e2c342798a7f043e2a4454c8adf10e2086c005886d10de2b242138ad7099a2bb45818843043a322403482070af621ac5058aa50156210413a8ad306ca1a9c14b8817173e1cac3be8bb709aa13740c980db10ea05641e740db90e60ffc06d419390e6069406283f681b731a438c8bf1125a081c4378b950b721e6c5fc84e509fe1e8443c8c43057622343768c110e66064c1a5886903de11242be40d18cb60472035c8791886094a034cc8910e621fc0d3872307fe13cc38c892d01b601a4068824310d501a64358b0d10e221bc2138adf14fe087c10d8ac915ae2bb45818843172a1ca4634800b099a087443983ff10f620ac2998a91153221b419480cd09b621d41c583850f4209243698879107e1adc03483bf175201ac5da84d50f4e09d41e08ad30d4e205c5ce863f1762137411783450b5108be6218b9517e21464228879b17f2139427f82bb111a0b3411782c5097a0a5c1b28aa3154a17b419c8199011a301415284fc81b721ac0d387210e3e1c64496887310fe1c8c1ff84f310da14a443a87a102b221e41a98355079e08c434a827703be02040f781f90382036c42d424386aa0d4c121887310da0ca428184db10ea0e2c1c287fd060208c40df83af073e024c03682d480d721c4312844706f2026408782a507b901a643987a110f20e4425b809904521d2c16b806b00d222240f3839b03bd15f632d81f9023914a66088c69191221c4437842715be29fc10f821b15922b5c5768b03001613345868843043a2a4454c886d172a1e8443c8c4304a609d43d3425390f60e64438886f084e2b7c5768b0310861ca45648c4f07822b4c3538817173a1df45db84d509ba2ea41294149821a052228ac90908c913ce43a838910f912d6103873307ed12b656986a6834f21f4214887e82930f2c0d3814903910a5e56f84f310e107b60f68296893708c4096445f90e6199c246889088831124434442980020d0443c4027804e21ba1e3c8710d06174c020436f851216e2109c2950425008e394802286cf0fec29142eb883e219413c42d185460872109c3290ce904ce09981af03d5000643e8001071e21d20f0cc05059904b6059812c82ab20744038468820f08bc1664091816a1b4a000c8750002041c43e886d11b20554435835506a61d5c34783cf03420244109415590da21f4083800110de23643d4856b010221ac3ab815503420f3a0aac35506a61d5c34784aa82971cac5da40ff980e0b3206ac0d50a3103ce0d084b4804f1124333814a8003041c43e886d10de000401380f310fa0e2443a40f390d60a7c07986b70f5220fc43885d30d0621ec29980ff10ea0ca405a829510e221ec14f88d90da6185c22f808106de14ec0e786830c2a0d141a083cf095616a4049839b05a60b3c3398229039214d42af80ec81e721c443d8533109a05f43ad84b6808321c4293862310cd009e000810710fa21b4435887302b621640d281a304a20f1c43a400190d621f4437836701e6041c436802710ea0a7c3d484ad11b20dbc22083310d6e1ea441f887110f614cc34185d301fe073c30a8515068a0f3c1cd81cd01260b44114800106d614d434285430a51009e3d4886f10e20d9c43d80f31912073c608842715be29fc10f821b15922b5c5768b03001613340838a91153221f414f886d17be14c42b587a704ea0f0456986a705460874020887b004e1abc0aa404190e2109c56f887511b20dbc5d4887517e231a443d839905d6185424d80b303ca02040f0842900810bae58588170e562ed426a863f07261dfc5fc84e50682310c26182ea8a53083c286451586a60d541e7868f0126084a220c28710f6073c41f87a90d6e1b7436d8685038211043c1879e895b009c44b839489570d541e784a585ee1a4a24dc1a5079d10a614d869481e721f408380f281ff21c422386250fae0de2079c86d10ea2364435887302b61854059835303b1010605981e502b60f3c020847701fe03ca1e3c87302b61854059835303b10d9e43e838910e909663b2857c82ab21c4341887b0a661ea4013884d04b20e5425b855f041e1d4c360873b0b5e12941e3815506cd0966438868310f614cc3d48027109a0e542e484b70ea61b320dac90306f1041e3d486b710fa0a7c4348107091a0964437883f0a621bec317885d089a19bc1468139080206d44088429071221d2214c87b0a1a10a443d86fb110e12b4259852288530ee421481950a6a12cc04c86d08853072429484a8836b21a43d48107091a21bc33784010df621743338449107e21f414f88710ba610a42558195036a145443d853306d6126c291860b096514d62918591038114561c48874895321ec1a283410b5212a21a1c0c70da5009e36e802710f509664348107091a1ea443e8535072a21bc29886fb0c5e217412c887506660e2443d81cf0686172439f86aa86870a1c33a886a84b31ea41ca8869091a2174317853110fa21d443886830ba60ccc14f838910f6)) (q (ReplayFast.packedGroup 6 0x118c31a83388e03248c38144758a9e11d234fc51f0d3d163e11e858e8dcf0d1c43d46d3850e0cf416d46d1840e1a0c13488708c0b057c1228604821b12bc08683908d9b0d0443e45ad90da1014306411580de009408a440d881a16b2195c1fd07160caa13bc27710f519b60cd84ad90de2b24256401788d219b41bd801710d90d2e103868306951abe350856c8d3b21c4426822e8ae721c456f84270ff50be617c888488630cd4218455992461c1a29ec86f08861952096c87f091a21ac434812d034a21d426883ce8a5f31a434e888c80d71ea403544c197ca2fec27284c309da14bc2604387870e00a460241c3849215ca08ac5590a7900b643583b9012e08240338115005a070a355c81102391a961df83b7096d1a7e436853f08d51a761a3887c8d2721f41bc852910d915ce1468090835721dc434848d0f5a199c22481ab0899060e104805f03050ebe2b981c0872f0ebc1cb465d833e068422746598f4e19722c4c5890c9221b2311c61910d5181e0f78667035109c61388aa30436087c53f8a7d118e2a92254c34709510a0e141887685d70bac43743c3878621e213cc2790b2b196430342438f52090a129c0a704a515b63e984908a9b0d5443e429f853e21ca1bcc37910f905560aa8878894f153443c400990520022205c4a710e10a462058872815f0a4431140ad849e15b203bc0af00ed01fe03f80ac836b21c40da84ae8227081c08944f389e621da125c24b0b291346126875688f301cc26842cd859a063200cc01b003205e200ec01f003a05e204ac0950d2611e20d9c33d036511fe23f88768d270abc16a45af8a1a07243608678886f10dc2d741ab81ee06aa32ec65d006917a62f585e9030119ce0a9886c891f21d4124838f0e69102e22b891f08150cee333848f06761004221850c8c6301ec34a43d790da19ac2a883d68c5f0d5443e462380f603ca300c86b066204522b6c22904cd158643885b10ba6051a297cc6118aa1a2c37680291811005e0a983708023005c00882f707720b3a285c84108660632275c15b0ac221ca01aca9110da29f42198034807f0d041a3803f10f11246356860087e70fcc4374087889e142a03bc08700ed0ed62b681c88713024c27543258d1e184c43181be85070a0c192423981ca0e242978492829b155c0a681c882ef0ee40bb4215876a1c3410a403383de0794248402d806600b416a4163837e08e40b1805c8c2b2b4c1f18aef0bcd023600e8019011a0cf416a460b90de19c43f8412190d211243d6833a815b0b8c04681210159181e3d382cb1532210456a82bf07e621ba301c405104215da048c309012111762ee845c8b9f1edc2e7437586ea0dc22f2c24f0e0d1116434844510660cea2e4c10b028d0bae1f682ea823321ac0908118824f2b84093417b82f621b22d7c45308b915f61a3887c8a7721dc390853a86230c44318417982f210cc43641138132044a216c871027a10b21eac28507a915ee201849e8a5321bc43f8341068e21ec26bc4d710f10ed62d8870f04290c4e294831286570cac1da84308a530194133403f807e21ea28ac0b108ed143e1c984de8a171d5c0df432f90fe0d1c43d886f068221e441f832e88db199428f846c89fb111c30344f38e3220d43b187f889af20fc19744a188920fc2197c87910421dca0a7c3bb065d022e435808b029d096638c8258805f00bc0e1449982ce1454288448989421a7a242c6db0f691206435805f0412048a220cc6905d1105625184a10a690ffe0128568872f0ecc444437982a61b9a180c7a9004a1e7216bcad30d4a205a166c41308662102091c86b0662048a130c86b00be0ee421a809704c2031a162c32705f90a965648ad3082a21ba14fc667091a120214bcaff054509de24c891506d5094e04f851d0c0d069e434848910b9053e09481c2828f143c43840d190d21edc06841098802123a072c29f10f9038e43489f50f91018e031887d071e21d2070c92b0f79035e5e484dc81870a24213886e816f21bc20d8427051101a6496885b0239018e031887100d2174c437406b8d6e1c02034c86d10fa21cc0ad8063033a069c438892d00d6081c1fb869d10d621bc05b886900d217541fd811c80d7069c49680c310fa018c279887b105621c4436822d00d604742ea886e80d702a406b806b10d5030e03181a710da21f4496871f0212051c08e80c310d601ae439815b10de01a6439819d03be12140f2850b10d1018e43e806b09e621ec4158069034e21d413d887110de109c56f8a7f043e086c5648ad715da2c0c00584cd18d23224390871f0a861c645f88683189e21ec5488a9900c62c2c071845f029e210c608886913ea09d410e83c115a61a9c40b872b09ae03841a0887e81c321e46218399175221ac5058bb50c32196431f829709ba20b2031c86d070221c4341887b0e421c7c2a1822d00c203b443f8719125a1c8c299815b0f4221e41a281cf072e1a1408e884f039602a41e7886b0cde024c198804903ca019c031811a80d7069c279887b105601a40708b0b152229fc390871f0a8621bc0a7827510e21a0c0718c11172a109c56f821f04362b2456b8aed16062a6400584cd09a61c644368b9518d23224035834110fd038e3c6878b0815038643788710d0621ec390871f0a8608b403080ed10fe1c6449687230a6621b40ad88750f42) (q (ReplayFast.packedGroup 6 0x92443e42a586ea21f212fc34110f9095e39b887c848b1b0c3b9423386ca21ca0c0c18110d108861028430831b20ec233411580e2045206dc0db10e50516064824502de0082078c3d310d101ee18b838280bb027c3b540358c7e03c44368a7d043e086c02e877d0fae2b6403d80f100ba21b453e821f0efa1e9c01a82a480f70b44564861480bb21f40b3805d0b1e21d202ec0f1044221f40b3886d0c82193c43f88790a3e2084235807b10fa21d411e805d0c5d01ee43a886d10f2208443e81670c9a1904327823d06ae0cbc1c7805d068a0f3c43d887706e201ec1d4886f0a3e164c340847080f70c6403d8257058503c611981e500920884320864f0c8621fc43e818d01e221f411e887481e3191c2f1814510f60d141a080e504be0a2c43c80f10c6e21aa078c87b10e203b407881c8831b06340558a0a831b21f41198a9104e221fc0c687d715b22b2430a82d1095a18dc43542338e8621d2110c22104661d0c43a42338bce27d43d382cb043629f416687d710d6282c30c85890c960a9416842218f4e0b2c10d8a911532142c3eb8ad90466179c4fa87a70596086c5488a990a161f5c43f886b0442192c56a82d10d4e0fcc15f863710f908ce585823310862b2430a42bf952221b453e843310d6282c30c82be8bcf21fc43e85e710da101431a834110f1179e24687df10fe21f433385e710d618dc43885d303f9179e53f821f043621f43ef887f10d6282c31b80ab10e22b7c339818d0bce12b416845778aa217f42bb47ef8db61c942b647df891a2c2c3ef8a0b01560b2c10d87d715b208cc4218ac90c291f7e3338a0b01560b2c0c6877d0aa21ffc3ef88708d3f21b4332869e8e030b9c380403983ca00e23efc48110e91f7642182328e031c0411947db81560b2a325cad915aa1fda2e8c87115be109c18f446388c600642e8864a8faf002c56c82e68bcf2b6457685e68fa721ac505861902c119ce56f887100161334173842715962b5a24fc5290ce50fb63db83fb0065030e1f680c2861b1ec4246872c82af0e040ab4127893e037418640c38186049a20ec6cb04fa10741f54385803e0e1221ac86b00be10d23e4c83f100511ae025804908d51f161a3887e88cb1194484845a8d3721a42028110891f1a6c43d422590d621d4247805f086a089406346c78d8e21fa289c87f052a0e7a23ac1c10a2611d2007c00f00260f3c43f44bd90262ea425e4045837e01140b147bd8f4e06323dcc6ad03811eae31f82c48f3f21a4221834e8f2f14cc379461190d2123433743d38c220f4a29cc8790a2e14e2317c5290c5e0a3c43b41dd83de19940ee4779865a033414682fc8ed7029c3bc46d398021dac6014197832e1f7a1e6cba910ea135426c86bf0e510e1600d82230da50dd61c2837486ef21dc214420d841a0f32032c875091e0924196805f00ca0dda133c875044a099a01cc15b0071055e0ab83708f0708c421d4267848e099a3beca9108661dc2380c615108509de13b887a8d03155c286465983ea2182324c659082d18fe43f887d06a60d54067886a88332f845d4872b09aa2ed41c9863f18861062318c3b9050e0b6220cc87717c200a420c462d802214222b9c6c30f890886505886b10d21864110438383ce0e0c0f944e7850e06fc118863089ab13545d48bb4890721ec42684e70c3d108e0df82f70d0100461988097044a004213ac7a704e9094e3338449107e094a1b2c48d09050c4e39484d9176a0e4c3164047808e21ec1a3887c85af21dc08e853080030474000428b90f21acc405847282a31c042114047808e21e41a0887c808f21f443580470efa21b4268887481f721c4570819b15922c2c16b404f809e205a023c77d10fa011c1268874808f282c055818d10d629fc436857313e619244348a1f14421404437877d039619b40e78345008e0a2c13a8a9109f621f41a0850d0f06070421e887510d2199c0558a7f051609d4548805910da05444f9838f06e208fc1bd840908e611dc35980fb06260d923c1c50d02a200343c1838f10e91e0e43a844f06e20dec35684728efb1e9c0c6861306a621f23b9c2290f7221d232ac39d067503c607886548cdb21cc586866d102d184e118877310910d960558a7f10da074c1b282751522184c43489f30c921b2c13e885107d51dce28484ac8ee32a64420467990860a8c3368b0a88e711cc43c457390de2b2415288170ae6066c58541b9837221c22a4c345068e19e20fec6830a9107c60f881fd11111af63b888788d5303942f141eb90ee1c640f545278d7a1aa43e2431f95da2c0a142c527063d06ce14281b28ecb0f9c29147638f5a1d7e22484ba8eaf1d5c43e47438e8621f23abc23d0f551d0e1c7823d06f11cde11e85e284ef143413b46ab868e21fa0d5c87710de21a435581aa8e6b199c3d885510a3e10141a78603022210f42fe86b307fd064643d86c10f96064412d41818cce060220fc41f10d91cce333853c8c3f07242a984590c3d1abe0e080250d5d146e28d860281f703ec5058a1f0b1111ce234890f08e51cb63cc892f0f2d15de28f85768e1f2b24175470786f61552325c7d9083a14820c0c443030114fe436853f1042147c325405590d601543f7441f880a11aa13cc5891592105c3d382cd054a21bc20f827908c6148400281788c6b21b4332860c86732a945518af515ee) (ReplayFast.packedGroup 6 0x49638c888481bf037c1a3887c81bf123443f887510d60cc411288710ba6037c3db873510f6168c333806110fa1444294838f10da099c136874310f2094c1808125096602642cb84650c7e1dea092c87910fa21ac19880610392143417680250ae61f1c1a28355049a06fc12880a9034e049408d43018e6621c2128c11d083d02fe1e78251017d0bb643c87d50a71089643a8225090109b612f887e844b21f4112887501be069c1a487b7089a1cd422485a30cce0184435843504da0cc431f82ed080e1f34282859708ca0a442ed85dd10ae03441b183008693037c43d87dd04be21fa112c00f0449037e06f887e830321c42e986250b9206020b5c8830c8d037e43a80df0ba621c41a4887b01be21dc0ce85d310e221f43f3828707720e7c43a83450752168c030859710f2174c43883b9033a21ac21a8481012e0cc4104842d0c7e101c1c2829101161fe40b5432588321c443c2416b8bd21d32084c15d02a60f0206fc48d0b46199c06f863f0b2e116a06fc8750af21d0c5ca887b10fa1d94030886b068221e41cc8c4315be21c42138a0b0fb6104c26685a30a22313c2d68a7f0156105c2e884d301be042405386b310161c440b58be115be21c42138a0b0fb6104c26684170ba2134c5d484d9072621d4435833118d20e3c3e383550492113c60880930b762c2c421853d19121efc250416b868a11ca084c76510ea0184435833110e221ec2d186670aa6051c04c85bb0b2e116a06fc8750e8621e41c780610662099c63488710f6221dc143866701be100408484cf0976093c21e854d0c2e0c94608816b1912011c33c8bf1083116b643c887b104216b41a2828a8b5b208420288710cce1ccc2bb457990fa0d0433385ad10f1133e26789230af11d9643a85a30cce10d431f859708c91c9625e8be48df32a640d9413190e2213409845b18b6206d2248c6db0e4a12422bcc0ef0df115ce43c87b1099e072435987650515133e07784ce82d721ec42685d30b4604c42bc887d10f2199c0b588750ae60e3c3d887c7068a0a2c0e480ef08021c0c0e780248ff3215442b87b1091a19522bdc09f014615522b9c7430a7e0d1404d80730d5a1b6c2b94349869210d21fecae10af50c4e1fe850b10860c4a349c69310f90c161828427052d13d6436858d09e90c16418830485f320bc25c40279022009c17c47f18dfa19ba3efc45109a91f763d8848d10f21cd435b883f0e321bec18d83450b511e9e20d85de860b2b8457487a7054508ee182823b068513760a584dc88c71cbc23186468faf2e74260457b906215ea3e4c83111051ece39982768d270e3c34944c188ea1a020d7c139035d128625084c08f4f2b2441744c190ee2f8426043c1878221b229ec667159214f456985190b7e214a1e0c51f07811e6e1a0887c8d8f1b1c3ce829510fd04963d6848d0cce0494308473581be037439a46038a3e180a084c0df021114be2708c0909861bb4297472b8d761caa3c3c34710fd1dfe1a2836a8eef18fc5854165941602ac5648ad315d221bc43582790bbe09f40e3407180e201cc0b2477386820d1c40c88788ec70a341828822824b04943b144dd900a18ec26e457b95d2191a265c86d1042132c2fe857b039110962128bf117e91dae103868303791d7e2e88acb0c291cde5ce846a8e6b199c3af462f80c218ba399c73310dd1cae0e086a10d861642394c2070d06075a387c86b0402040a384c1a502d91c065cf84108d4f0c141ea469f8f660c143ce424b8a52092c43644eb87e620bc36585d682bb0574275886c8d3b19cc25643bd87061df453f4227844e0ef419887868b132a442c4468189ba19ce5d48bb08cd70fcc144426990d6016c134452d868221fa20fc0250a5a07020d4c1ef0cca06a2029c16f00a5084628f8210878321b4410841e87070e0c42083c10eee09d2325c6230185191e564886f0e5e119c2138ae1105d190e1d4839e836721042e380aa80370c9c00d82230365101e4358209080d18be02f85a68c170094186447d888e043c3d482c287d321b4410860a82cb059433583e888db11b443643fd882e0f8a19ac6710b5908361fe860c82770cd4106411f823e04ec23e460b87fa1a7a132c05f04c9179e35b87a90e1110fe243843e872321c434183908b2b21bc224883f0c15163e5748296806b163c54880350b12282a01ac0350b1e2a445858431159213222c9c1cf05ad163e43a80350e8621b42c9887d10fe21d43a18a7d0b1e02ac5048043047a0e3c3498877015e0f3a2c9c35b10e102ae055884107821ddc404458f90ea1d0c53e821f006a2c2c20b8ac9099102ee05d83ce8b131f6c54c83c10efa29fc40440e190ee1adc41f80e10a61132626487008a4f104c20b82e70ba21f72285c413082e0b9c1f187dc82c31f6c0b044dd97961dfa26acbcb0f3512b65e584dc89432f243cd44998e56135223ac72b176d11c639484d488d71ca45db42a396020a8a233cb01102d09c61388ad6886309c456c400b84e2002a10dc21b15ad105e10d8ad88827086c00543f38b12105a1e9c58915a90e0e3d3841285971e9c16540ab8156104a1bac73510d10cee19d886886cb149c0e0432f8b2a1c3a18cc69d10f505ae0b5849882af055c43e4197801a065a18bc5fb08e90bae2ca82ea85a3128443742cd879e21fa161c7c910ed063e124818e857f))))) (q (q (q (ReplayFast.packedGroup 6 0x24643f802d10da21f41a9886b0122126c2688874812300b443e887b10fe21ac1a98355016a033c4348667005a21ac10085d310fa21d421a826500be026404982cd089e182411f8683012102d643e80bb10fe174c434866710fa0d0443c802d10da0f84399812d016902ee1c78874816b21d443487b106a60d5443580cf04020d041a281670e1e099402f8093059a113c30487c700ee0892056c0590c0902462fa8146808b21ac1328093008901060498264805b0104016848110e90106020835b10e1010643e887f068e0102045c855025d001606f800480cb21e435b883f0f8e00ac25383b4808300b40208871090221d2020c065182200b4585808b10ee2f84048887518d229fc10f8a0b0156105c4368c890e8612045ca85270ba2210c238839300821f5c2df8ac915a5024612f887e8117022c05d8874811721d453f8a0b015600b4585848104da022c2df8ac915a5022e634887918862c2c53f821f0826282c055841705ce2e5415e802d09021744421847110d6109c0328c110c3232245ce84750d3a029c261888d0dda027c215828915920c044fa8253175214f2032c87d005a21ac43f8295012221f4045887f10f6019443e824910e9019643c883f10fa00b435b829510d6150405a8329023221b40a9887500ca0e3c2a6805f0a0e1f1c05f86bd023604d407580e902fd024643b809110e9022e1a0887e80e321e441f86b50a1a0f7a016c02d10f621fc1a3887c805b00b443a405585a201c43da403d84fa023c0e3402d90d221f4016848d080a0e9c43c81cf06ea1d0c31a402d90d221fc43e838f091a199c585886d14fe054c1c1802d04be21e43fc803d10fe1d0c12f8185050e21c456483b910f20e645ca8c6919120b2c5f8886b027e017c19882090cea089c04b8c11080e062416f8183027a0374045800302420c4a01ec86910da21fc016825f10f21fe453f83831616117c43585990a6621fc434866704be0614143803d044e05dc114877e807b0cc402f887d02a621fc12f88790b0214ac2cc86830a6621a43338743030a073c1658413082e0b9c5ca82bd0f620e3c24685d10302210c238805517c20e4c056887d0492304443f8743172a097c6448ac915a616fc3eb803c815b00ac2da87c703920d142ba80ad06d5015643487b1089220fc06886b701ee12a437d402d90d212343c4819d10fa21fc2e988710772176c2ee80250e620e7c1d487b10cce0d0401688790bba21a42f4833b01e20d9c3a6402d90e221ac01683310412025c02a411590d212341a787b1022a10f43dc83fe830b21e443488770a62112417680d0805b21c4435805f066200b209fc86b027e098204fcbf1013d00b643583b9005a10b40ce845482f70efc343409f89fe027c5fc40a797e2138c26f8bf900522f7c3eb409f8ce61352047ca210a02287a044c08f05c60b4a03bc50101e1017657b805d15e9018604e809f0a31010e05280a70a310016002887e8083310c5f88029111d00f66218bf100522fe4297402b8f8e00f41a2828a800b21a4002848110e90016030817b000a21ec438884d0b3e16940be875b096d00160218b95000a282c4fa886905961f4c0d984170ba219e40158be110ea21f443584d100821f5c20982e7043a11c41c9887702f6097c6218c6917e20a1c01484df17f202446048c110dda0aec644888c80c321b4332851f104213d2020c87d06a6184a015c17b10ea21f40a98005071e0674044804113ea0b2c50588690fa606cc20b85d108260b9c0028679043a010c5ca847110ea21f42948047173a11d434e887102f6322453f87a902a60e3c044825f10d613442138adf0c3231a40308331005601dc60881850496099c153402b90d60cc44fa82cb141621a43e981b3082e174420982e70cf208745ca8471173a11d434e86b7107e21ec43e815304be0e3c634806117be1f5c0c28c1104920a542a687c7068a0e6c05f85550056187416a42a784622c2c564866a84972e54215841109a906165f88bf909ca21ec6218871098622343768c090b1a14ac0cc417b868e21f2021c87d10ea21a4002887110d6010c3a1886d06b604c643e81a5079d044e0988113028104be3d7818c81df114c21c845c81bb0a1c19e82d281b31bb4644858a817721f411e8692800b21f400240898d6e1ea406e4005800a21a443a848080ef0a1c1258309017500164fa82cb08262b7c4388427099a0d8c35b883f054e21ec1cc8c4f10d221d45d4838f0a52127c4368a7f0706105c06c87a919120374002836310d221d4294886d078221aa002c34506820d4c1aa8c430b5203bc28681c90a321c1c00b849d18d21d0c0028249049a113c09a8b9518220bdc0bd81850a0e04bc03b808914121ddc1e9868c81df21c42e986b7107e11f408f886b028e1a3c39440dd81de037419287430dfd0f061aa8353069103661b1887510e2174c153887b008203bc06e852910da127c1c786b7107e1ea424483450682124406c83258e8617943e340d98786036438543138826086c17382bd15c22ea4621887700522f84627861515a60c4c4218ae906490d8e1b1886d0cca208428f84f486c721d443b886906a60d5443583498712021a020c8710b46167c2d2804109050c0656f887107e60d6c53f40bb849202ec16242a78d5621f2112c1c9054e14da048c249012105363a681ad0299) (ReplayFast.packedGroup 6 0x7414b882f00450636585823310862b842388ae90726063406c41b38f8a21ec0e78869091a199c3d8860b0bba10f4393845d086e03dc22587550ea614342a4418d8fae05ac19c872e830f0d8c434404190fa010415c88788083282c4358adf059621bc438842702ca2e540c38b0d057a21f4439886906561ec46088be110ee0cd40ad81df159207bc0f181e704361744421847107260ae46218041049e1b7436d8357054a31a45d4887b189e1efc1cc828701562fc41048bbf04fe1b1437086df072e0c9432183c2808321a4437887710fa0cac0c382b918862f8456f82cb10e2109c0b28b95161a0af44358ac90436174442184710726282c60880410cee122c243859d03b62b4c2df8b9d0fae0c2426180290d5621ec62783990a4631a408180d90dda2fc418987ef17ca0c5c0c640ab90f614cc4f982cb084e05945ca82bd08e20e4c43486bb109a148c24b831714fe02ac5ce87d717620c2426181030dda0c4c5f285b908a20a2415383f2831b0b9c2dc404190d221bc43b887d0656061c15c8c4317c22b7c1658871084e05945ca8b0d057a21ac564821b0ba2210c238839310e61ec4608872d17e200a4355887b189e0e6463480d90fae16fc56981db0b3a010406482cc830f21c443788690656123433387b110fa21dc11987ff0c7e15743d08879031a0dcc14381b30d561e5c126842110f621ac16684ab039a024c2a18187070e0ec20d9c87710d221bc1958871091a199c3ff855d06e60a1c3d882330ba607f443687a110f2063443e815d0c7e0d5c152887b0a6621ac32c8331068a0dfc2fc85430d5a061c1c3839f0366190c1d08155044221c429986830ba603d4444809903d20e44425856087630e7c15782d2870f21a41df86a50a9220a432a437f90d21ec40e68325079e016c30443738d76182a1afc4c317ca040c18986ec865721f4437886906be21ac1b9887d06fe21a4437833510d60d7c43e824910ee0a341b38387065618fc3bc815b04c20c1c0f8438790ee21f41af886b042621a4437836910f6073c24686670f621e242ee80250fde1abc2a183fb0a8a1d8422b81110b3614342d08345085d0dfe3f3887886e71f4419a87e710f107c615281f0842709241098011001e050c15483d483e722241bf81f286cf0e841d8839e83e307c4430888883e70c1c0f381f286c710042ba855b0ab10d7e438887d049221dc146886f10d20ae443c833510d608cc0ad80cd0ef20a9432c8261060e0e5c1cf83a1111208861c58220846721cc3418232866b0cd4436433d81d604f219dc3a10aaa22241c587c6865321c4333848d039e0d843ff855f0d5d0c96434843d06bd026e04d871f0bf10c8e2788386862700a43a7430980521382179c5ab03c20bca180c87d02b61964152839685eb16cc28d42f38576040a176c873019e0cfa011c5df00450b8e2358680822b026408a426186460b8a104c87717c200a410440ab81562b4c4f9886915d21cbc233805d04c101064358201018a0102134c0c904d10ba610d816285cf0b2414442e385fe0bf2094c86b00ae04a430042df819a1d8a164ca9110da29fc13a8264854f288450f86cb09f60352136c0d70d3a09ec31c410390f6313c0814265905e189c132426784fa030a132c9f310d220bc2e583f309d602941f5426187d60fca0edc2cb077907661a9835510e60f440ec41b387460e7a0cbc2610705040e3f483990365039e0a58b9d014e2ec4261845109da027c0cb404d90fa0164439886b016608042ce81a502ce076c43a886b040202cc08180e7009a0f3a11bc23705e60bd444441b389da06ca02cc05910f204b443e42618b8e1dc2112c13f055901865fa8061103502ee05585c70175082626f8805098616ac27686ed07b1036626f85ab098603620d9c14f18c206cc1564197829e1bb40cb82ac83670ba409f41978d4604fa0c2cc470309062634584ee830b1a2c62b418397f6302a0bfcbf909c505a65fc8c0a82cb104c266400b801613320b1c41305cd058600582e6829f3224207403b991200ea09fcc8906e504f61a28772827719942bb4091813a0242006c00d094904be1c5814e825b0d0443f406f8ce2180a00fc06f07d1006e00f801a823703140cb411988ca21ca029c24d00a50456390843e82270eec09d40eb82ba151a074c4dd10e9037e1c183d2817f21c442681128177058442040b58ae20b22056c2b30f69024605284fc80b321f443a848100b101de43885d30b61016600280590fde073c342887f10e20f1c1b0817d109a150c0e084590ec2072428686c10a91016643d834710fd013602f8169049a1452025c87115be109c2c7404590d21eb4308403f90d2100403b400590fa00141a3887e805b023c0b24005800a00b443e887f10e20d4c1aa886b019e10d443a400590fa21fc1a08091005a21e400286650a3e21d41a9835510d6033c100834110f2208402282650126058c0268350800b21fc048887b10fa0d0426b8879005a001401f81150cca21ac025887f10fa0d0443c802d10f60014048803f022a21ac1aa84d710ee0d4c27384d110e9012e43a835510ee0d4c2738059068221e40b3824d0a2a012c3064091805a21f4436812d0ba621ec43f834110f20d4c1aa834502ce21ac10080cf012202b444d8231095621a4040866703fe21a433387b1047e03dc37e828b0aa5)) (q (ReplayFast.packedGroup 6 0x35403c887d004621a408880e1051a0da443d81cf049221ac19687b1091a0d541a98343018e215442b878b0fde03441a283b90286025c15482b505b612ac33d81cb0eba1ed41d7414188120c92084c87902120e3c0154017871e005a088c87510de008c43e80790222084c435411190d221e43c5853081a31954434407990ea21e443780d510d221f40118111091a0d5c43d88710d0606043cb83350f620a34124866710d61e3c3c5818701a2057443d848d04920724015807901ca150c21e845d068a0502068c45f0a060c1c068414190f61434247836b077e1d2a088c86910de008c3c5853082030c9401240d590fa0d0406a886f10d20cd443c40d590fa0d0443e886b10e6035444080c9018a0f3a06ac879161a0b2c43e886b1592086c439815b0046077c0f7886f10d221c456f85d10066210c06a8c69022221ec4268533141605040c6886f00462c3443e886b10e6056c0ef81ef10e22b7c434887900660b2c564821b0ba2210c06a8c69022221ec505814110ea14cc42687b10f1e12d412481870bb2116428683450322123c3b68553039220a43e384af0a5615ec2ea857f107604020c6c35506a6033c1fb871d182221e45d4887510f61fbc62188690f621d443ac87490f3a1bec36e8be10155050643c8ba910ea21ec3f788690d76310c56487930916304435785fb01561f045f04111868e21f2080c87910d21ec414585330e560fec245820f01e21c0c0888553073a06ec2aa81c908f620dc2de40d5961a2e54165887d10d62b2417482bd10de086c2e8884308e221a4439815b03be21e44388033084e2b7c6218bf1068e00a443d8c4f0732282c63480d503b62b4c2df8b9d08ea1a74080886910de21cc43e815b004621ac0ef887910e200cc0148bf1161a2e541658ac905d20af410d85d1108611c406a81db15a616fc5ce84750d3a137c6348a0b068e109c56f81e703de1ec43c9878f030e0504437887910d21ec4439887d02b6008c43581df03de1e4c3c781870f1621c401981e7107e1adc43a844501a105065f087d700a62fd45f288750b720344144869b0591040660880d90fae092c5f082890b2a0b2206ac87d10e621ac2ce80c9018a0f3a068c0cd050e0924130824902b60a9414686ab10f60ae432c8301073e190c1a2833a816b0c241af409b85120ce40fb409590e21164312840a80cb213429986830c3d014e62182f310f1010656486148047008c43a403383de21dc298844904861c7c08e85fb03f1008e011886f0082069c434805300ca025401983b903a902562da887b004621e435b886f107e014c02081a710d2199c3db8449047e12341a281cf08021e242d485dd012a21a40d3871f102902562228251039101962468789102a177404d40538f42008c437804100ca008c43c886f0082069c43480530065019643481a708921edc333848d01ee08fc43c86b7107e16d443d81cf0d2e04741a286e9088a1552029c3b9052a144c43e8369057e21ec3d582b70b250106437804110d20cd443c834110f90106019887310d607ec440819301920f3c43e403380661e8443c403390de008c43487b7089200cc38c86f70d6e20fc43886bb10fa010401180330e321adc434886f107e173c43886bb10fa112415c805305721adc41f87b7091a1e44439856900ca04041a280b480a7159c43685b5046621ec0ad87ef065221ac0ef806507da0f0a020c0530d7619dc246848b10e60cd40ad86070d72145c357804080a71cb432286570d9e1b6c01285b50e7a1cfc39d85fb10f60504291831d04720c6c0ae87c7045501061a3887a8067008c4378053008221c443e88690b6a21ec11980330cce069c0e7863f0d2e093c012837f10d500ce434886f004621c443e804100a6159c4368c1114fe1edc2da82330f42310c0ad887b0732313c6348b9515be0b2c21381650706105c3af84d3107e1124586884308e221ac0ef8ac903de0fb40198ad30d7216fc28b8b9d0d2e11d434e86c51752039a029c04118222fc4438887d10de008c41f8adf0596109c0b2886908922e5433b848d091621cc586886b14160af42ce81db066a105c3af815b10862b242ca860708e22b4c16486b90b7e0a2428b8b9d08560b5c23a869d013e00a415c84df0dda1aac62182c118d2040a020c87110fa008c4378869049201042b3886d0466056c152805310de21a4020856710da056c14a824910d6140c066865904c20c1c15b8397073d0196436815b04921f1c031405382b621bc41f8869089214c41aa83530db2181c35c851701a1010614a86ab10f6092419386b710e21edc2248677091a1e443c682fd10e621ac2b4856b0dee0adc43682b900c60e7c1fb815b00ca0efc3cb810f0e39008e43e805310fa0104434886f066a008c1aa83530fc221aa029c7e710f1008e43b887d00821f1443d88690f6221bc333848d039e0a1c3f383b90c860d1401186dd0db600943da843d064a03dc372867f0dd21f8a011c86f10d20cac246887710fa01043e2887b039e0dd453f838303662b245698c1117e20a1c3f38c43077202240028a9104ea0b2c20b8615172a058c2698023159221ec6348399066a313c5f08b95084e1ccc06a85d711060a5c238839304122ea43df402395c22ba45f08c4f066a0e646348029031a18fc0a186670f621e640c38333012a1ac40298631038e) (q (ReplayFast.packedGroup 6 0x136c23c8397096100861ab887e803721f400d834110fd006e00d803f10e621e4434886d080a21bc33387b101a20c9429f401b90fe0d0401f8b0b172a0b2c011887f17c2006c0108ac905d20af44348873091a21bc333819d08aa19742da887b0436215c42a8c6910f2310c3f781cf14160dd40aa810114fe011c1c18b9d0c2a210c23887d70726010c5708089007e006c43f802300420684055815f079d02ae434801b10fe00fc439886f0cce008c010865d0b6a21ec43c886b039e067c0d087b106a60f3c06381cb00b611dc0a086ae8113304405a85b90032054c43c887b10de27cc434838f02120dc41a2852103921c1c1448801106e0fcc413860e803329fc50589f315220b2400c84b8808721cc22f86bb0a850086439886910de21c422f86bb0abe15742a1825f0d42009443c856d068e21ea00dc03f16162e54165886f10e600140ed841702c60af443f887700522fc46348be10046010442184710726137c1a088791886006c124824d048e304430984c30fae05ac37683470205006e43f886f007e21cc00288690cce008c24685b5189e21ec43b802917e22f845858b950596076c20b8163057a0a1c020884308e20e4c26f886b152231a443c8c430732073c080837514fe011c13a8b9d0fae014c06c8bf518222f942dc801b10de21cc002802306622c2c010862d0362032c02d85f080432e54011887910d2123443785b510f6073c1ba8047173a16e42138289152229fc13a8adf14162b24132401b90e22b84466862d00360224564815f019600840bc82f8807f21fc01f8043068221e2021c86f066a21a201fc87f0f42310c43c815b008621bc011887f03360b2c564821b0ba2068c0d2844f15be21c45f08877033a21a43d886bb10d60d141a38353079e21ec06781cb00b61a6430487ef109a14cc5d481c1062e282c04a8497039e1ef46348b0d0cf202ac608832d04d602fc1e481c902a21e4401f82550e36026438e404390fe0d04434886f10f20cd40ad8c4310f221fc43b8287004621a43d8802917e22e541658ac905d221bc0cd821b0ba2134c4388427034606942278adf17c205ec1cc8c69054a0d5c627886b068a0e6c1a983cf019e072c505814701ca0e3c1c581db0cf211c41c984df008612342438b0d0cda136c5ce87d701b2014c6088bf50ef21e345f283070b7203e414484b102160b22021c86f0046066c1658ac9043617440ed86790346069422783cf06a6033c434805b0c120e6c19888710f2e056c14387b1172a03c402186830696062c26d81e7007e13ec07c84b10279010e0d18353019e0694227815b079e00841cd8345189e21e41cc8c43050e066c438819d020a03740a480a500860a2c423884b027a207c410881d175212c4023835d01ce0b741708653182207d40f94147941621a402d860900421a64198802306ae31a443b802917e22e541658ac905d221bc0cd821b0ba2134c438842715be2f841b8802b02ea05c40b98a7f008e1ef4551834b173a19e423a82e308e209b426f805317ea2f942dc8147091a2c341c682e6828f282c4378023033621c42138adf159206744f9886901e20374047803f07f20df4548410b8b220c5a06ec8710aa6051c04c810b053a03720bdc5b510f505ae5f880290b55050e3e38062816b21dc5f080b4825f0c8c0c2411384f217b419740d58716044a01ec9f307062b4c5748869052e0a8c01e83f2805b282c57089f304ea2b24417887110d200b417540d190421ab41f24023804621fa00cca0b10d60064133407981be2ba2025c33103720b62011c023068221f2011c86f004621e428e80d510fa0d1c43d880d031a012c1a2874c80970a1c1d483a502860efc43885d30d0615ba011c023068221f2011c0d5004624244378879009601e443d81cf02aa21a44378879009603543338023121201e443d81cf020204bc0e486c110f21acc43780d510d21ec4011890910ae2154068887d0cce0d142a4828b02d610f4393832508ba1bbc3a3849482d721e443783450516207436080d510d21ec4011890910ae2154068887d0a9221141df835306aa1acc43581cf0fde038433386af0a86072c32d87a3051e06fc040870d074a046c445849d0cfa17ac08c41558fde21a43d886670886196c3da86a1086e1aba080c8690f6210040808186825f21ec43c885710aa21a43d888710ba6213435d81cf07de04bc01286af042a248c1fd8702825f21c435d85d3039e1abc1f782150f4501e61a3887c809721d45ca82cb10de035400281db082e058c011807910f221a443e834710f60634143804109a600a45488909039e0dd453f827507320cd46278bf1188631a4608804b0772050c1b3808907462b241aa8ad310d605dc04b866904460ac415782dd02f22f84441830508e20e4c06c87d702d62c2c3bb81fb02b61c54097844f03e1012e43780d5004601e443e8347121231a442b8855068a21ec00288710d06060428c8b950596076c20b816310f20634143804109a600a41cc8c4f17e2310c608815500962b24569415582aa11c45f0839301b220145d487be82ab21ec4388683030221e40c688690f6203440e786670892069c41f86b70cde113408e80f702aa11a43748395069a07240db82e50f9605ec2b0418d90d221dc0d3859280f321f41a08078822321a404e80a50fe501e643a887910de) (ReplayFast.packedGroup 6 0xcc411d808d1822175c3e48647093200045f0850f098613b404782ad027e027c3f486ed0b562ea4074402d90de174c34180bf002e21a443b883f008a06ac054855f08be1aa41164019802e21f443a823d10da21cc0ad801900f6178c152835306aa0e2c435833102b2033c1e784db012603d200cc86d10fa21cc0ad801710ea08f443b85e306a60d5443582ed00c5001e00b887d10ea08f413d800710ee00a41438be110e20ee45708a7f10da0b2c564821b03b61854174886f17e202fc2da8c4f10d6282c01680d5002219a401e82dd05c2087424c850f01062c2c00c83a7009e026c43c8c43182220141cc80e48107005c43e823d0c7e056c0cd807b03e1013e43e8017001e1a9a018c65901e900b65708ac914160b240ed858514fe21b4548886f0bbe0ce4016400790ea001c14d8299050e1c8c07c400790d2030c00b886d10fa21d411e8871000e06841a98341079e055c43c81cb10220002003c87510e20ee41cf8007056219a4435400793e6076c1658ac90436039c58584c90c2a210c5488a7f04ea21b44378ae10b0a013c24c887110d202fc43e801710ea0d0443c8399188616d462787ad01861234224866701ee113413d8bf117be001c1dc886910de0e7c43e8017047a0d041aa83530f5a12342268381064e21ac06a81770cd2031c1a1806d06160eac1d680850202057c25580310105040643582a506e204ac08b4007982221ac50580190136201404484c309da023c156813f013e1fa437685ab02d2300c17881990f022fd409c85d700ba001a07cc87d10da005c11e815706ed001e13e800681cf030c434887d10de21b400b8875068221e4408848d0f5a19bc3ab83fb0001030e436887510fa21cc438819b06aa030c43540e582d602ee26186ed0175037e055816081bb09c40b040ab815610c2053c0a7086102ee3f48189017503663e4864680131f0c00440d793e6076c570887110d2161439784670fb2107432440c590e6069406281d6804307ec01040d195921f22066c50d0509010e438819b050e0ee4021401d952209d40ed83fd0b962a444f9827503b62b84434804f07fa007403c40cb8e021c92061c0110fc102fe43d887f068e21f205dc09f0076089200dc2a100360ff41978b0d000a2a42038c02900e102d637682c109da023c05a82ac800f001c40d40b58fd2027c09f400785d6030c5cf800681570b2c0cb81da814f16243ed86f88077318401d409f98c2110204dcb9f08e9023e634814e8113035c0bf4073872605fa038c4ad09c101a606f87f680cb20c43fb4053897a1352025c4bf10e9010e02588708027174c032400d8026003200fc073003d005600a811a807f21dc41f871f0b99007600e841c80670d1c43d402b802e21a43db87f08047086411b401b8176076a00bc01710e9006650582c9152229fc43689f310d20064047809a802f21fc00b802310de006c434886d0ce206741688879068221f200bc87f04be005a013c15d08bd005e015801b10de005c0d388690cce11243db8023033a21e424680f7107e009a015c87f04be005c43788690cce008c0ce848d10fe006c22487b701ee069c43c883f005623342da867f03561f3c43d8287023a1bec172819505a6045429a402b803621e435b886f107e310c5ca802310d2112400b834f0056001443f8047173a199c0ce848d08aa31a443e87b701ee113416581db082e058c58582bd10e21d7c22f879704a6210c2ae806908e211d437d84450d3a186c28c80330392065443e878f0b6a09240d7887b06f60cf2019cc110b6a313c5d480e6805700ac3d0887e805721bc434801b08921edc00b8667091a03dc226802303a2069c0ce8879107e1adc43e887f034a068c1ab811106b21f3c227887b0a1a00ac08e86fb0336039441f88710f2e12a200bc02310e6005c0cd887e804309a4435401790e621f40ad88690036005c437887100461aec43f81a503461e841ab844f10f221ec41f86b70fde16540a183e70785005e00b85ed10d2023c586886f13e60b2c011887f1592086c2e888430036008443d87a109ae011c5ca8b9d08ea2b7c438842702ca0af4238869d014e29fc621887918d22fc44358a0b07e60a24215809f057600cc1a28b95004621fc00d886f004221ec43987a109ae011c5ce8b0d13e60b2c564821b0ba2210c23a8871084e29fc4348017011e2b7c3db844914160fcc144824b10d6059415e84710d3a21e41cc86b710fa056c0d181a5089e0a946218c69189e2fc401480d9182200fc0a18487045500ce4398ac910de21c42138adf161a2e544f988690066040c3768107182208d4066838d1521005e1a2801b10e221bc434844910e621fc3d08879107e008c0ce852503322c341658ac904361744421802110f6135c0238b95173a11d456f842702ca0af4238869d014e1adc0d181a510fa113c6348bf10086006c438886f10d21124439887f0f4221e441f8023033a14940cc8b0d05962b2410d85d11086008443d84d7008e2e545ce847515be109c0b282bd08e21a741cc86b710fa056c0d181a5089e0a946218c69189e2fc44358a0b002e0a2412580d91822050c01f80710e42121c139404397be13040298bf514162f941b7801794fe21e44f9886905920fcc00b880b07d500fe14388790d6e20fc26b887302b6050c3bc80cd07ce0f0c15582ff060e)))) (q (q (ReplayFast.packedGroup 6 0xe6426b8be101061f5c62780308187020c43d409b813601340e4805d1042147c1a2825c813721fc43e834710f5026643b84d70b6a21ea04ac87108b2029404e85330fde2134009886b0e3a025405980db033a17ec0ee820c810b208428f843b0c1a11bc0ae81a881070d1c43e407b8e5e19b421d803c80df20fc3d486b704b1018e00f86ae80bf21ac30c8a0b161a1b2202ec87d068221fa02ac34110fd013e43f887d009e0d1c43d404f90d6282c02a887717c2013c5f8887f10fa01346088347188610cc6278027172a21c456f842700522a4405385890ebe0e6400584d310fa0174001887510e2009c30c887f084e2b7c548835306aa139c2688a7d066a00f44fa87a680bb2b7c14b8ac90b090156027887f10fa135c373404f90fa0d0443f404d90f204b443e40459086000e2388002807b1624548886d14fa10cc40486d4804f013443f40238e9e10940c14019825e027a00ac87f10fa0d04437801510d20cd443c401590fa005c43a823d002a0e3c1bc401590fa056c1a9835510d6033c00b887502b208c432c83cf003201ec4f982cb1592086c43780450ba22b7c16f8c11000221a400a86bb084e02fc4268347068a08f413d8c4310f2009c5f082e91522076c29986a90b0a282c24b8257054a2ea44008493085e0a5c1c583eb04521b0c407821d079a192401185df03a603a40a5805514fe0c5c2a7804f007a14340c984590e390156437842710fa0d1c62780bf0732009c5f08019159227cc1fc882500e2206c18980b4809f02742fe840c808b21f41a9835510d6033c00080bf002a21341a3834510f2066c2998497008a1674027887d008a21d41c78017047a0de2027c86d10d20f5c01e4045800202fc00a834510fa0d1c43c887510d614cc1a98355019e21a443786bb002e08f419a8001017e213424b80170d52220440084930d060b1c009403d90de000405f88690e66033400940038a1e1f5c0014015802a21a4437833510f100b6065870100790056438819b10fa0d541a98875017e21e400c886f0002005c434815b10d60bb40168159039e0f3c14781cd002a02043d8865b0d5d00c65d480308087203414240318bee00c201ec31300e202d2018c07110360c4c05a402790fe009c437886910f221f4018815b02ba21b42248671107e08441ed87ad05f6101409b8716806321bc43c883f10d621a4224801910fa00f40188671042216541f883db10e206740fd8263024221d404b8331077204a41c281c5037900f643e8017047a21d2018c87d002e21b41c080010e320dc4214402d83de199c0ef4027868221f200cc87f10fa00641a08878803321a400080e110dd0006000887e800f300460182930da60fd43ba876f104e1a42002c6670e250006000834110f900064378869000e19c443e8001000a21cc0b3801710f2147c00c8027034a068c120886b10ea017c41081310d3210241a8402790de21f4000800510e6059c4358201018a167406483ce8033000400b874310e9001e00b886d00021d0c43a40038b5602d2000c87d00020d0443c400190de00040018869000e21d41ad81a510fa005c1e7886b02b20cd2003c2cb1592086c0ed861505d221bc0018427000e2b7c2c28297043a0004434859510ee00a45f080bf07320d6c5f8887d002e00641db8c4f05720d141a98355188621d45d483cd0dae143c60880b50b5603a43978b0d080a2084145879f027500664378003000221a42ca8877050e147c1ad867110fa005c32186b9010221ac34a88750d62056419a400780060004434859510ee0a1c437851f06b619c443e80170772066c32186b9010221d41aa886b0662025c34a842302b20cd2001c87d004e0b2c564821b03b618540018b0b10861324000887310d221bc438867117e221f405f80170732001c1438029074e310c43a802d033a067c168886b14162f8400882270476313c60880190932143c26184ed011e0ab409f809f0fd21bb42d58ba901d100b64388001000621cc0038287077221f4434886f074e147c2a880bf0c860d141a784430e9a202c2fe806e804f0d0443c401983b603ec02e80d6800f21bc434867110ee00fc3d6844900a9000e43e801910e2066c1dc886f10d20004338887d002e001c14387e710ea21ac04b81fb008606f40a2800301021a541e740038006066c43783b9050e190c1a2851f07b618cc41081ac80330d0443c4007800221f41a0886f10ee135c05f400190de21f405f801710d221b41c080070a6621d411e8001077e0ee41db8019091a1a0c2e983ef021a188401380bf000e14cc00083b9077e21bc00c85d3072202641d9801710fa21d411e886d0c7e056c35487a107360a9443c86a5005a08a403d886b0662196427440278466117c42a885704be03ac1a288790796123c1ce836d01fa03c200cc00107660ee400b887d10ea08f405f80070a6621b4439815b0d521e842f1839b054a21e4352822910d60cc40ac81df079e078c0f3809309d221dc031400190fa00041a088788003005c43e8875047a02fc003886910de2a4453f827510da0e041658ac90436076c30a8bf1073200640e787330b6a313c016828700520004436800710fa005c43a823d003200b431f815b0bc601ec152838b06a621ac1988159079e08c4049803080032c2c013845f0992210c1d383710abe310c1a9835510d6) (q (ReplayFast.packedGroup 6 0x1f9c43c887f0336084403a883d068a0d4c1aa803902da0a041e881a90dea1832002c01910ea00141a0887e800b21fc01b887f068e21e44108c4317c221dc43f834506a60d5414583d1005a00a401388710006109c56f8433161a21fc6088a9117e2001453e821f0efa02ac13a875f0a4e1b54421872f0932143c03d85ab175203a201bc34710f500b643880430006025402e886b003708c43848036800b0014435401990fe000c00d801910fe135c2be887a803721b40ad887503b205644354019868221fa002c1590f05000e43e887f000614b4002801910ee135c2be887a800b21b431b886a800700b400c8871008a21e429d80030db600942a183450dc5000e43f805510ea006443b804510f21adc013802d10fe0134436883f010614ec027871f0a8621c453f8c430ba6109c56f8bdf00362e5454881cf07320474342820f000a21ac505819913ea038c30c8589014e01a4037829718221c645f8800b1416029c435861900d2134c43f827900060d1c6274055868e21ea027c63f003221dc43c883f09f2020443584d106a608c4255404d89ae1b9a022c7a110fd00c65ef88770b5605a40308198805b21fc43e887510d600b40ad84d103b100b600c8877005a21b41a084d6805b21fc43e834710f5006643e804f005a01e402a80450032006c43c804d0fde073c342808b10da007c2a8866510421a843da809b08da00c4225854b09960cdc2c1832080ab21ec03c887c806321b400f846d0cca1ed42c3865e805b006c0228019005a00c402a887c806321c442685d307de14cc00483610d060f1c43c87ef0116073c2a180250d5e1a143ff872d041e17cc2f787a5002601dc359881d0d7900b643d887f068e21f200cc01900aa21f200cc87510fa00640268879010a21fc43e80190732310c608886d09ae2f8401680b9017a0f3a016ca7d004e2a4413a821f10da10cc3b88b0d005a2b2406c402d804e2a445ca8a7d10da10cc58680df057a087c3b880ab04ea0194421847100f2313c39b87d7005a00c443f80af067e05bc1e740319412009c19a89f510da10cc53e8a911592192a00cc86b10fe0064268815b03b1006658680271522021450580a70b121d7c4218b9510fe2b7c438842710d602cc018873700160af4238861910f20e64621801b182221b453e83350866135c4fa80b717c21c0402980cb00e20c4c26186ed0312023c0f6813f00be0062042c87d10f60d1c43f404f8fce21f2022c04510f21f9c43e404590fe011443e804f0c6e21aa027c287010a011443e834503360ee432187e707322fc45ca8c11004e2a444368a7d0866135c28f8821043e1dc45f086bd0156037c13a86ad00ca134c410851f0866310c321887d00ea00a45ca87c50d62013c0688c4f039602f40b7809d060a06a40a680030bf61ed458683fc810b21ec43e8079868e21fa037c0790c4e1b52035c6490c450116435804510ea21f4268887f00d606941e7406b90fa134443f83890e090116013887d182221fc035886b14161864037886d08662a4453e821f0ee22b7c19a89f504ea1b5443884270836177c218875f060a21f45ca800b09a600a45f883990f0e313c02283a710f9011662184d7008901be1a3887a80d721f41d38878807300e405e86b0809b21fc31b886a8037006c026886d10fa21fc31b886a809b21fc035804d00de21dc35b883f010721f412f8345068e16a443d406b90fe01ac43a407b90f6313c1cc80b480d7006c43e825f009a01bc435807b0c822154326864f10ae020c436815b10e2009c0f280b3069613443cb88770d6e1ea441f853b039e0094035837b06a60f3c118800d010201f40ff8135042a1e543284083868e21ea035c53b004a21dc35b87a9107e21c409985e700d6047410a80a9095e169c3f687f508e501ee436887d09a2056c0ec406f90fe21d400d886d10fa0d4c1aa806f069221aa037c86d10fa0694043886a808b2f8400140318b122c3403d401b8062006c051887d009a208428f887f009e21dc41f86b701061af43734031803616cc02688710a5621f4373887e803700c443e804d1822021400d887f068221f200dcc43003601bc43b8be10f8a21ec3f78098803721f40268c1101422fc462180a5013a1484311887f033621f428f802708662e54548883d0f8a01d4014834506a60d541e783a9056621ec6278ac90aca05b41e881cb073209c406e8be10352155c32687bb0bf600e419f82bd15c229f419a8a09063e27d400d8044814321dc26b86ab10f5026e350809a813321f443f819b0f8a21ec1cc8c4f014a027429086230a3e2e540138a91107a01d41a98355079e0ea4564816d07a2072c13880dd0352155c32687bb0bf600e419f82bd15c229f419a8a09063e27d408988430932026204dc0ef0d5d02160188085009902662198b95152229f419a803d101227d423181f70e6e1f5c016408590fe21f402788770106135c379408390fe0d0443e405d904207242fe840302760214059886a809f21fc0cd88210a3e20f43e287e7068a0d4c1aa83a910f615540d683d1080616dc09d8084806321fc02e8099009e21fc43e804d006202541a3887a8063017443f8027152221c42138adf001621f40268821172a304428c886b141602cc2c480a70ebe134c04d80a1080616dc09d8b0d010a19b4421849901862e5439b8c4310fe) (ReplayFast.packedGroup 6 0x21a41a081cf1212199c43585b5005e00143d8828b0dfa1bac378823f064a0d9412d81cb0e720b9439e828f0d3e0e5410182170011002e20083250075001e434887f066a001a004c28d0475001e43e834110f1001600085af017d000e43e8003068221e2001c341000621cc02c800d10e2076c2138adf161600143978ac90b0900164358ac91416000c4398059001a21c41ad8009001621d40098857068e313c5ef8a7f043e2c2c29d800f13ea076c2938a9101561744421849917e221dc00c8ba901d201cc1cc8c4301161a0c2e9842715be0044035855f05120464002866100462fd4003802680330d1c43d4013800621cc00688710ba6131c5058ac90023000c4398059001a002c008861910e20d6c53f821f161614ec00789f503b6149c54880ab0ba2210c24c887517be002456f806b007a109c1448c4310ee20fc35b853b17be2fc454880730026073c1cc8523175209442d48005104a17040188bf500960aec26280ff0312023c156813f013e1fa41a38c4e802716d443d401190ee20fc35b853b0f52047c2b184470e3e0b0c08785fe801f21cc22f803f0a85002e005834110f1002e435834100060034438835b10da21d4268800b008e0e241e7400b801a0024143800f10ea0cc400881c31822000c439805910e20d6c43684d11752002c017835307360d22005c33118860e640148bf110e20d6c53f8a91084e2b7c0058b0b159209c42e88843043a12640a58347079e313c41c8037044600b40bc8289105e09d2008c00310e621c42e9808d00fe0efc31483ee801f0d1c43d400990fa000c439800d001e00241a08878801321c434185d30a6606d41b0817d00120f1c04581cf0fde00ec10a80250a861a1410780130d821d2412d400f90fa0d1c43d400d90fa21ac12f8875001e000c439800d0aa221b4268855d0abe0ee443c8019023a004429d85430de614d412283ce8033000c439800d0aa221b443a84d110ee02bc1e740118c5a0a1c010400d868200cc02084d710da0044006829b053221d41aa80868023010401984d710da000c4398879039e007c29d83b900320a442518685023a14d443a824509a20f3a006c0410066135c436800310e6003c00f8879039e242443a84d10c5a004429d8025107e1adc3d483b902ee19a41a28355079e08a430e85a90d1e003423c808103820b0c1078662803f0064001801f007221d200fc2870772007c019404190ee0a1c1dc8019000600cc00f8875007302bc26883ce803f21cc4368665023206742ee87e7073e21e400f851f0a4602b2007c00f068221e2007c041007221dc38c86b708fe1d043a2809707721d9c3d4856b010214ec0018873039e00ec43a8415004a072c19886c7001e03cc3f582da80830d1c43d4039815e00e443a84d1079d00ee0e786ae8073000c439886d0aa2006433281190bba176c3f3887900c61bca016c825007500660018873040e21d401c80110772025c19880190246142402b84f70ed60144016829b079d00e601c834110f100f65d480e8804f0aec0134039807221dc38c87a90066000c43986890cfa246c0e787ef011613cc29d86b7107e1a14357802503d60a0c107831b100e207428e86cd08c100ee3ef86bf00a500e6057887500320f3a01bc5ab0dda1fa404f813f055a00ec27684c300e218ec044403590e60c3414f86dd0909009e27681e1004d00be1aa887c8013215c00440278fd2023c04f813f0559008643f809707720b4c158839e8037201440d8071062602ea00cc00310e6016c05886d0800b209406586bf1035000e43e800502b6000c060887504920a940c78877064e21fc14a87a1058a21e41878311060620fc35b886b0c560d4c1e782311136024c0068659040a02041cb8769078a0f7438c82ef05a50016436800510ea000c43e818f10ee21fc1a084d6800b21ec2f0887e8007000c43f834710f9000e435887d10fe000c00d8875015e00844354003800621d4435801b000a21c4013887b02fa11644268683078e21f443f875b005e00dc022887910da154433280390fca1522001c87d10ea21ac00d887f005e0084002800310fe21ac43a801b005e01144368027086629f443d803710f2310c50585891522029c020802917e200d4608887115be109c01e829717520f340218be10a1e01ec19a816b13ea03a400c85de80430084358404590fa13441e7403790fe0d0443e401b90fa006c43f803710da18dc435403790fa21dc296803709ae21ea021c51f0cca154441f887d0d06024402182fb007307242fe8126806f21fc1a3887c803721f443f8347003621b443d887709ae21fc1a0887c803721f44358037000621fc00288710ba621dc013801b09120d1c01c401b90fe0d1c43b801b006d00e6438868310f614cc4268875047a1aa41a284b701a60c6200dc871004e21ec29980b3107e056c001838110fe01240f280050d06174c00d80b3107e000c1c0887f009200142e985510c7a194409a887502b20d4c16682310071006e43a823d02b20cc415287570d520d141a98355059a0e2c31780ed045e006c17b809304de0efc32c839f05aa0b3c0368229062a1ecc13b820b0b8900e603e800c806f21fc1a08878800b001443e402f834a0e22016c067005d00664358a0b0c32106a002c87f00060014436815b10ea07640ac886a800b006443b80050006))) (q (ReplayFast.packedGroup 3 0x20fc00080bf0056170c092400790fe21f41a08878800b00545f088690cce000405f8005000e157c3d8800a800f21a405f89090cce00043d887610015001605f88690cce001c00b887f0b6a21f41c0823d000200142af834501d6097c40081c90f620a2c01d86fd0649001605f850d14162c2c42b885510d6001c00b8743152202ac0ed82cb10d2117c57083e30a16210c002800d10d2199c17a400d94fe007424c8345000e005c43f87430b96147443e8341188602fc1cc85b5189e2a44017827b000227cc4348801104e0d4c5d480090296304400d882503ee1d3441b860e800b0d1405f800103921b0443e887f002e) (q (ReplayFast.packedGroup 2 0x21a424680050fde2052003c015000a21a443f800110d600d400b887d005e0d4c0044005800a00544394005800a02fc4848007039e21a43338443000202fc3d8865b0135001643f80050f3621e2002c005000203844344005801a2424003800510fe21f41a0800a801b0054439400b90d2112433387ad01ee) (ReplayFast.packedGroup 1 0x43f886f000621d4000801510e5000643f887d00020d0443c400190d200140708000800b001c00a800110fe1e6c43c80bf0abe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000000080004000000004000008008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000000080004000000004000008008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000000080004000000004000008008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 99, 122, 158, 175, 205, 206, 219, 234, 242] 0x4040008006000000080004000000004000008008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
