import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125e44486))) (.fork (.fork (leaf 0x10213d) (leaf 0x11d88a)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x106a0b) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ce12422)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcdd94242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1422741081d)) (.fork (leaf 0x1762744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x101dfc260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac678cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762744c)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf03de)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe0dba372)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac568ab)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c268)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd55a3246)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10760740c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11ee36270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1da1b43284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf8dea25a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba3544e895)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1348b8)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd1d9c244)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x103e003fe)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x13a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe95cb252)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11ae2e26e)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23a473869)) (.fork (leaf 0x10a16f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc9d8c240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722844c889) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba354668c5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x114e2226a)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x141852))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x13e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb9d6c236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x122e3e272)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12d8aa)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3345688d)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7e0dc17827)) (.fork (leaf 0x11719b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x102dfe3fa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc8250)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x118e2a26c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc7d8830e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f82e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x20220430841) (leaf 0x144858))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe2dbe37a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x113e2026a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc39857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124818)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba16c2684b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x4e01c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb7d68236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1398c2)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15222414809)) (.fork (leaf 0x16a2744a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfadee25c)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394568a5)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a268)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x105147) (leaf 0x123816)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x105e04406)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xeb5cf252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x138840)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239464869)) (.fork (leaf 0x1021c434851) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf83ee)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1288a0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678c7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13683c)) (leaf 0x1141dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c828)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124e42274)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da39462865)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0x12223c46889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf5de4258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e434859) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x17a2b44e88d)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10d613424)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xced96242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xda19416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c7250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728e3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2844e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe25bd24e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac578ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13583a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4346)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2844f81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1328b4)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7)) (.fork (leaf 0x19a2744680d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11fe38270)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12222408809)) (.fork (leaf 0x16626c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12e82c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021f43a85d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x14227c4e89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x110619268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x105603262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xea5cd252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11be3026e)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c64869)) (.fork (leaf 0x1021c437869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcad8e240)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe45c1380)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3946a8c5)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11562326a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6604c)) (.fork (leaf 0x19e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13a844)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1b43282d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e80c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x11620c05803)) (.fork (leaf 0x16224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf7de825a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12681c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de33c5788f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10e615428)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744d81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1035ff3fc)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19626c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x129822)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1378be)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120810)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13a2540e815)) (.fork (leaf 0x1422644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17e2ec5b8b3)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11462126a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd7da8248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x5702e)) (.fork (leaf 0x11218d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x121e3c272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11f80e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e638c59873)) (.fork (leaf 0x1021fc3783f) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe05b9370)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b268)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd45a1246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x106e06262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2744888d) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a8a4)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11de34270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63b4758cb)) (.fork (leaf 0xf61dc3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x121892)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130830)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe65c5250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c668cb)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x116e2626c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10c611266)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x73066)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf3de0258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x125643484)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da394628a5)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf55e3258)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43a869) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613266)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac718ab)) (.fork (leaf 0xf61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xce595242)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1025fd260)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x117e2826c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12789e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c436)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x132834)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x85)) (.fork (leaf 0x15a2744680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x18620c21803)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf95eb25a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63d479873)) (.fork (leaf 0x102a03) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3545a895)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10fe18268)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd1d9c336)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x131832)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b62f26e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c43786d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca13424845) (leaf 0xca58d240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668c5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x114e22442)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x15e2444788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf15db256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12363f272)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc157b2f4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be33c4f88f)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10e615266)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x122894)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde19c17827)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10215d) (leaf 0x1035ff260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc838e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f63cc758e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13783e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc8589310)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x420740c815)) (.fork (leaf 0x16e2644b893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe35bf24e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17a2ec5a8b3)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x113e2043e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10960b414)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x10f18d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12b826)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12163b272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfb5ef25c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x109147) (leaf 0x123896)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x20230440841)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x106605262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12a824)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1388c0)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239454869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x121812)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1005f93f0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1368bc)) (leaf 0x1181dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1338b6)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c8a8)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x125643274)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc05792f0)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x14224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d82a)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x114a27)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3344e88d)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15a29416825)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x153876))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c738c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11862926c)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc758730c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2744a815) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf23e2)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x20220438841) (leaf 0x146685508))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe2dbe24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x102175) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd65a5348)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee19c2b847)) (.fork (leaf 0x13e26c4781f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x108e0a264)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x87)) (.fork (leaf 0x19a2b44680d) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee5d53a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11b806)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x139842)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1322240c809)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12e8ac)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110619430)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x101147) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x105e04262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f4768dd)) (.fork (leaf 0x19a2744688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeadce252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11c63126e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021c437851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcb58f240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xffdf825e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x128820)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x115623444)) (leaf 0x3b83f0700dd1b43304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf25dd256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13a8c4)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xda1942682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11e88c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12620c09803)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf85e925a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12689c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17a2d44e895)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x134838)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd159b244)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x154878))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x103e00260)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1298a2)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11a62d26e)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c72869)) (.fork (leaf 0x10616f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120890)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe3dc024e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc5d8b3)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x114621440)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x5a034)) (.fork (leaf 0x11518d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf05d9256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb956b236)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12263d272)) (leaf 0x3c43c8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 5 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f88e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e634c59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b434)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1cc32855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd4da2246)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xda19426845)) (.fork (leaf 0x17e2844f88f) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x107607262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11e635270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac658ab)) (.fork (leaf 0xf61d439833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x112a23)) (.fork (leaf 0x19226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5388)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac668cb)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762726c)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ce12266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x79072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf45e1258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x125e44274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169e3ca84348ab7156c47445a591e211dc2cfc08503b1166e4768619133a184a2cbc0ff020210ca2cac8f108f202240ec445191662294228459388f211222c7c75d0ec210722c5c33911d10e5e47b876f072e1dca2c4c2bd058210ca2c0cd711b0112ee25d8bf28aff12ec5f8457b89762fba2bcc4bb17d9157e25d8bea8937126c582454189362c0a29ac49b160114ce24d8afe8a63126c57e414b82962bda297c14b15e914b60a58af28a4f052c578451b82962bba0a6c14d15b1145e0a68ad68a2b053456a4513829a2b4a288c14d15a1143e0058ac88a1b12cc539450b896629c2284c4b314dd141e2598a6c8a0b129452844ab89562902274c4ab147d12b62568a32896b12b451844a1944612d42508a14899b12d450844cb91c61b22264c8e70b55131e47184e884ab239412a404b91ca012a262c33b11f108ee11d88fa8987022c1af80f08983167430b44bf8c3a16442fd44bd980e1b9460444bb97ce00045f444b995b6166456e419d833a23b2012c0f1004a03da257c06f00d112a63f487eb0839015e47a828f00ae0a5a253ca491496128e29388ee829b2b3422c8ace82972bac5768149829216942d388f1029a23f20a4c8ed0292052c47885a911f9127656d894715b9126e57c846915f512662a088f284c32ae455b8a8d12822a3a070c0e11545002e0058ab31546125400584b109662acc1308a6314e62a1400584b3094a2acc1308ab515362a745468a8f150229c425c8a60892b29dc49f8a7884c32a8c52c893314b5002e25d8261096629d42588a67095e295c2558a470936126424e84a3094e12540058d7f1afa275a005c00b13c9125624a89f2894f129c4fe44a38946282a24ec49d1435126624c8a2a893712a451c4261896612c425284ab095a2a245458a7714f229cc5318a6514b2294c5208a33097a128424d8a13142a283c5018261140112f651180e5143912ee25984b1094a2a7c5508a8d151e12dc5428a7314ca12e65288a49125a292a25bca8f151a29dc49d8a78896b12d44ff8437140112d624d8a02896729a422e8a6a896312942578a54894b12c425984a50942126c5128a27143e284c50a8a0f1406097c50044b3895a28d2258c4ab148512be25784ad095228da257c4ab148912b65168003145d12ae51d8439147912a624c84a51451126624e849914311276251849d1411128e25384a313f5129e25384a91afa35ec4ea44a98016278a253c49513e1129624c84a1142d126624e8499140d1276251849d13f1128e25184a51af635e44e944a580162782251c49513dd128624c849b1409126624e849913ed127624e84a11af235dc4e844a18016277a24ec49513d9126e24c89f5093612746ba8d731399127600589da893712544f444998932126c6bb8d75139d126e00589dc893327ac24ac8e513cd002e47089d8801300244c1800a890f00244c0800a890b00244bf800a890700244be800a88df00244b9800a800f00244ad800a800b001448d800688d3001448c800688bb001448b80068007001448a800680030004489800288b300044888002887300044878002886f00044868002886b239c4718906886723944708904883b238c4738902881723844728900880f236c005440191ae002a1fdc8d500150fd6460800a87e7224400543f1911e002a1f7c88d00150f7e445800a87bb222400543db8f9e002a1eac7cd00150ebe3778006872f1bac003438b8dd2001a1b8c6e7000d0dbe357800286db1aac001436b8d52000a1b4c6a700050d9e2df800686ab16f4003434f8b76001a1a6c5b9000d0d2e2db8006869316d400343418b66001a19fc5b1000d0c5e2c58002861f1624001430d8a66001a185c531000d0b96297800685b714b400342d78a2a000a16ac513000d0b4e28880068577143c003426d8a16001a135c507000d09a6282800684cf132c00142658992000a131c4c700050986262800284bf130c001425d800e13040024243800e12fc0024239800e12f40024231800e12ec002422b800e12e40024223800e12dc0024221800612d4000421f800612cc000421d800612c4000421b800612bc0004219800612b40004217800612ac0004215801212a400542138012129c00541938012129400541898012128c005418380121284005416d893a00220b5c49b001105a624c800882cf1254004415b890e00220acc4850011055e241800882ab10e40044153886e00220a8c4350011053e219800882730dc4004412f86de0022095c36d001104a61b58008824f0d9c004412584da0012091c26b00090486134800481df099400240e984c20012073c25f0009038e111800081bf088400040db843e0002067c2190011032e10b80088193085400440b984260022051c15b000902860aa8004813f054c002409d82a2001204dc14f000902660958000812f02840024095813e0012049c09d0009024604d8004811f02640024067812e0012032c09500090186049800480bf0244002405d811e001202dc0650001016602f800480af0174002405580b60012029c0590009014602b8004804b014c002402380a20012010c0250001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x204c2848aa3092a20bc40980ab095a2a5453d85070faa129c27484b50fd613345068921141d20be40988e9151e2a4c05584ac892b2a345498495095902ae53b80ab14f105d60ba88ea905b02d4059840a905723a434185250b6120a6476813b0356069a413c209008203c2310cb3d0c422cfa267c4370df613fc26744c191da1874260482590fa207e42889bf10911fae3f58a208a131424555446188c2351240ac4611a85204e2848aac894f129c52647d58faa2972408c27704f62204424480f91e2022c10481d8901b212442686f10e36133a308c61111d9202e20f841512112026694887f1a55201e62d82c318b9201622e85230f4e14da401cb8f0cbe2e42400cca90f2e32aa3ffc02508651ff631781c3086a1fee00284328ff32f341088bca8fef2e745cf8b8f17222e0c4ac8b7a8feb316c3a88c5c8f3f1e7c48547f3887a0b9a18ec8f9063a24e41934293852623d234ec251078517760a383c08bab23d414b891f0525174647881e103b20f0403087308b9323dc19882e2834b06944764143828a050c478869511d916ae19189690639152e440850f8a062122285c7930f1e242a282c75f096f16ac47f44b391f608cc1e5839e896323ec11b845f07351296478808b08f6076224ec70109b21cb224dc5c90ba21072108c8f304221a7447643bd91da168c30742f38bc2178c20e414d877a23f20a5c4230771038e21b84ce81c317742ea841c81330264071840a81bb03d449880fa816f0bdc1798908801712743f9849b029612ac574814d0a16141400584a5096212cc5648ab7159629dc25b80dd14f229dc55c8ab71492292c05b854b11d103765288a6501c229dc55b80dd14b103865398a6114e22a1c54d80e1155d14162828a810a1e098454b450b8a1e09842858a9b1562002c56547f38bca2c4a24ecb27164a1fcc58a849d162d1fce2558ae50a5e150428bc5e5162112ae28b87f30a122ac4255850b15391fce563850915562a8c5628ab912862ada284c4ab15322a5c25b84ad894229f2255c4a10a0a2a0a250c5090fe61fd425584ad0fd612823fac4a7149d1fce3ea8a5e8fd728740248a1e8fbf2f640038bda8fbb30540028c168fb7308c3ed8c23184a09ec47c47db91ea1bf461247d999aa0d8466946a391f634842088d2288c323ec3518d4108c234fa351c6a311fd1f5e6b084871ac514366b480091ad5142e2828a870a1a1f542588a628a0b142c3eb84a70a091f5e3ea8a60894f29244778a4b094e01cc47445e5960e23cc2f28b08897b302425e88fd04a6301a0ecc1d911e11f5652c808d14b51f4e55b8ab90b0615f421a47d198aa31a46358c5b18ba313c4b78c468f9f13542a947cd886a1e6e22e84328f33167430a4791800209d411682248ddf21444e0884a867723a419d83310dde16c21f1cd0d07c6343a166c2cd0ea223d23c4c8ed0c260d0416a84348cc7199c33186188edb1db447b46558caa23ba3c0c1c512110d06476860f0682184a333c6670cd616d23bbc2cf058e10ca3b7c8f50826015a3b2c08308651d8e5c78b910cde23ba3aacca919560bec3d288f6899323b4307861302920d0426441e383c623c2230c46111f51d4e22788fe8e970b9c07482ea877309441dc45f78bee23aa39ec6f911f20ce447a45cf8b9e23ca39cc57108691cde47a829700ae23ec1d1839b02460284219473381ce10ca2acc55911d1140e381870508390126281804911d91cc61e583cd08651cbe3b788f688ab117c1bc84548e571e843d384348383000c0e0815300c51c3e3d0879f0f4e10d4314c62912151046208886911e9183e30788ec8e1b23ec1e68133073d1c2e47d83cd02660e82384c8f511ee0e5c3b7823b09951c1e47e8249079618d61e1894b077907ce5c781f3172118ce31a863312151bd66a3847f1a911a8e69f8d410d46229c47b46f39292068a378c7e50fc61072377c52111ed1bb65a18b568dd71ddc47b46e98dc6220c2ff46b786e61ada373c3e912111b9647681a712960682370cd31090634ca17dcca905f632aa36ccd0d1a1e20d441b84348dab082407d46c9886a1aec3bb46c7925e03d2362cc7d19251a9e2e288810df21a9a237ccdd08de337a35ccd4b0d711b0618e88f88d7f0de422546bd91fa1b741b586ae8cc319846aa46b98cc2354a16fc2df11ed1ade22f84528d5f207c47e46ad91d61a24356423d847a23ea356c5cd11d617dc1a585f48d57117c22642e1863e23e216fc2df12c20b82354c88110991a9e42789cb10991a9668683cf1a1d1a8e69f84631a811a1e3a2898d0e8519866a784851aa1192e43386f90b9a213231dc9af0cf918b62e288f30d121a6429d88d10cf91896248884d0b9a23ca0d3c1a711d9186e18e88f88c331d2c3a6890a8c1b1b9447e4321864223e2304c39f12c20e82303c8f90f6a0c7a300cb8f03d22e422ffc73d137a1cea2d4c5a911ed17ee1df8967078117ce43385c50bd322042f3c6f91099122624284888a5323ac34485cd0a51176e22688fe8a5323ac27088670be909ce139826f081501ce039852911ed171e47d839b074602841e584328b7f051c1dc45bd91e204ec0f145a191da168430745bb85f20bd421941a1834223b22dcc6610b6916de39f89b90e8516d63a78749086916ce383887b0e7516c62ab88e88b5711dc22445a78f22169a2d4c3970ee6) (ReplayFast.packedGroup 6 0x31e464684e90a4e30fc6298c6918f6323c4488ca3112e32cc44c8cc1114614cc3ec8ced0cc233dc2978d050a1a344435c855710291b3e3678c9e907f321c64f47fd990e32623fccc6118e912f625e8c4a8fb730dc62547d5986e3142289c7d50a25133626687da8fd71f543ed47df972a2ea23e6cb95175d1f2e2f28b7e8f4b2da45bf479f96d22e122d7c5af16ad14462888b348f332c6c59a47338a222cba370cb1b165d1b46367884119351b3e367883f19111b3e2af87f918ed157e28387eb18c5141e25e87df189912f625e84cd0a0e157c5fe44bd897a30e2266c6cd099a1e945e046cd8d461e7c5d546a38d421e645cb46a18bca1ccc5c045e58bca1b845b545e58b5e1a8c5ac45af8a6217945a245318a2214c459844af887212ba288c51b0a222c722c3c2cf0eae1d6c16387cc8b03189c0de87fc8a931a842a444ef8f9613ba2bfc7cb0da115e644386ce892722fc366448191a616ba1b2c8d30b0d096e1b2825a809f0d94027425989020962233c49308cd0806249820083ef124c0fb4077892601da250c4a11089129e2508aa7094e160455f451b8942146c2bf8aa888c315e423047d98fb21182454cd0b1a2d229e6848d16914b342c68a48a39a123452450ccef19f922666778cfa912f331429a4895994e32e2449cca5197122466538cb6911f329465b488d98fa3252445cc7f1925222662b8c6c90ff3164636486f98b231ba436c52d188512ee5da84ba90d72edc25d4869971a2e82430cb8b1741217e5c68ba290bb2d7c5ba485796c22dda005c00b16a121460058b4e908b2a9c28d44a1908a128453f484594f62a52286cd590a1915066ab850c8a5f35646ae45179aae3572055c0ab167112d60558b36801702ac0058b3a895712d458f40ab908a145c2a0852f015612ac5734845896a2c8a421c4b5164114366ad850c8cc3353433044619a7a118240acd3b102915e668f85788fb334742bc45579a36155a29accd10a6914ce667853288df333423787d919ad11be2378ce09083321441fcc730ff3317c3f5cc490fbf12f461a452d980a14b2293cc030a4d144e60085128fbb2ffc28947db97f6141a25ec55f0fb61f745fc84bd18151f763ee8c188fb71f6c61344bb979212ea274cbc709d1138e5e284e28faf2f0c27147d5977e13322afc7a50abe1f545de87f9179d1f563ef8bdc8f4b2e9c3cfcb930f332df4399cb670dc32d54351cb410bcb2cb4298c5111631146e55e84a68a2316042f285310a362b7c55d85108bcb17945854581954a15fe53d8a90852f283c14b457b941a0a5a286c57b0a1a1f5c6b3450d8a1a35ba2bdc5810af61f5c6b2457b8a1a35b22bcc5791a5e1a8c69345798dc234da2abc5571a5a1a8c69245578dc234d229ac5350fb2336a29ac46f19c914ce29987d919b114ce2378ce28a5b14b429984bd182514ce3ee8c208a5b1f6c61745278a4e14b425e8c108a5b1f7460f45278fb630b2289c5130a4e12f460745278fba3072289c7db1855141e2838513097a3032289c7dd1835141e3ed8c28897712ec28387f917ad141e3ef8be489d315fc27487f917a913a63ef8be289c715ec27187f917a5138e3ef8be0899b15e426687f917a113363ef8bde896b12d429a80ab15c614b225ac5e5161d129e25385330a4e144c57044a78bca2c3214bc5070faa129c27484b5099a1faa146c4e3006a23a2112cccb098a332206ac00111ea0a5c02b87330449034e47a88e900660354069828d12561dda148c05311ea040402c811111d20a4426285568c531e4c3c786290b4d1c3e3d2870e8eab32a465587550f3d1a76476861d0f310dde43385e6825b23f423a869c814b11641bb8131025901a621c80a5010a01a2355c6ab11fd1f1621c808900d11e8e21c806f00d119ae47c87c501520c92312c48f0c4912fe25f88ea85db0bac4b382ec8aab23a42aa89910ab5057623483cd027a06ac099815c8a6f148c22e866b0f4614da226c44d11fd1b1e36380f88c13182447d463b8c7623ca309c61311d9112622488fe88a7114c47f46158c2a23b230bc61711d917f62fe88ea85bb0b7447b46b180021ac240dc81b11f9208e41188fc903b207447e4821890a231240cc81911f9125e41088fc890f121c24b40d781ae23a2193c32711f120f619288f890770c8c47c45538aa623a22a8c55111d120e62aa88e8905f117429b47758eea23da3b8c77111ed16b60a488e70b59204e00082248ee71dcc47b47358e6a23d21cdc39b11f51cb622c812c85c70b8c47b467d887201a22fcc0d311d117d606a88e881b30364474428f851e23d2013c437004d068e0d188ec89070a3447a43a3874623ea1ccc39911f50e7e1cf88fa873b0e7447d43a1874223ea1ddc3bb11f90f0e1e188fc87830f0447e43bf877e23f221dc4830875067e0cf88ec82fb05f4475417782ee23aa031c00300c505ce0b988ea82f305e4475417b82f623aa0eec1dd11e1077e0ef88f083b7076c47841e183c223c228ac29711e90a5614a88f48a130a4447a44e78bf223aa256c5f511d5127e39688f4892b121c46c40098012237a225c44b11fd0f5e33e88f287a3002424f403787a20f5c4844035806e00d447a84e711d502ae28a80ab15822ae455b849501562b041308ab715722b0c2bb8aa3154e2a4c2568a77093229e224ac10711d102c605888f88157))) (q (ReplayFast.packedGroup 6 0x15ec11288090c39225e2bd89109087089444b446f844a11ba3f5c4b910851f7614287ea8d470a143ee429789720a5c3518bae8a4f0a14293486d850a21b225ac4b9096927d625c84aa8a230a5c25c8510815712e4055450789720a1414b8506899b0a5c14284b9099912f614b84b9050a12f23e5c4b9052e1f2a350c4b9052e1a82368c297050a12e4368455f852e12e4142855f18e927ce14b84b90e651b3625c82970d9927c614b84b90d462ea24f7c4b9052e16ba298c4b9052e14c228dc4b9052e146a130c4b9052e0982271c809050a15ec11284e28bcb12e414b85e517092176005885c90af002c42b46cf89720a1414b86ce8fb315ec3ec44618af611822abc57b0aad228640488a09133202444c4533844a14ca29ac225198e14d24f6c80919d527ae4048cec847b14f429f841c847708ec11e88f693d3102c12782e693cf23dc11b833105b9279635a872e93c71fdc5b18b6c93c319b433484348c1b0944173425384a6183206bc0d9123a035a4efc6dd12bd26c63b889b10ee5277605480f693b703bc21942df91ee16ec16f49d998b6161c62e49d78a02220c39d49d585fe0c1c484407380e623ba4e9c27504f2102a191c8f9066a0c8a4e8c8cf11bd273e47b833505bd16ae2d588f8939b2ae42bb8ab6894323dc64182fb09411a2e478847b028e076a256c68b0959272e14b84b90a621bb42d786211655271e4038c4f186230ea4e2c8f9066a0c924cdc57b1a0e266c45484610aae270e33088150d7226fa4e0c8fd10f6206436e89bd927e25061798848927f1bdc37d841c9267124447f88cf11e5214637c884e863f23e413b8339063d002e25c885112662ca448989bd001524ce25a800a922706cc58a480999ce0e1467444b991f62b6c56e8809097223ba404c13511d515ee40488fd1a56244c4994297927e0a5c146857a927f23ac49f8297132a23a4272857a927f23d42bd8039052d0a1649f88f7128108966658cc91382089414288f493830d1447449bf9abe14324dec4ab015526e63108b168297052c47e46b791fe11d435b4425884a106c42648c78356231a4c2c98505ea10ca4dbc741068216d24dacab9020e2ada48dc91b11d900a60148026925724ac47c498f931e20e24d9c5730aea242a4c8c9910dd526be1d7838b0ee124ce44088ec8f6b104447d47b39102140439d43458f661ed41a288f48f671ecc47b407d80fa24ca4c4c8f904fe0c761a9831c923331e430ecc91194224622fec8eb0c3a164425f89890bf901ee03d8932934b187421a499d9a0e22a4488899b9a22344c3528cff1a051ace35986b093330b3c2414997967a06ec59f45fb91fa04f41e685fa894f188459586e08943322c64e8cae84c3128413084a6932b15ec01a8296931b30ec6274631967a18c459f498591ee01c417c82de83672cf40d98b3e861332a41848caa930723ac2198845005a05f2483c74f120d25c623d825105ce25c4178498191fa05344b283c092ff33d4681491f811603c2273c91f09cd25f628b854092f32cf43178b3e92e72d945b6496b86ae03e43a5859692cf1fa44af472b99521cac65549618e221cba21dc40908750b9637582e50e5d257e35a86b092bb1094476495b850209f420549518e7e26dc3a046a790ce1a9a4a3cb3d0c4e2cfa4a1c03b033d25065fa823d17ed0a166648285199524fe5fa823b17ed0f1e1e483c692772e3c3348b909233225428988971982226429989188c6b18d447e45f980e614942fc49398b2e03f231ac24f0c6924d66508cb2926701ac33e49318872102a022c04511a124b60a8890892570cd4170492190b62194485491f932e17da48dc87d077924664518ced1222245e67b8d051a212456371887b0e89244e69484251a5524463ec85570cc2205428b86b90a810f1e1e38908920b241447e490f96da2e0a483c907136e243627c88810e81241e27c88810e7d1ba628086e8920b0f1c20b83c0893f134c07142bb893e0aec39a46c991ee16a42d385230d91240e47b84350b4e148c3ba48b3901e162c0a488188b1723c423d8147101d118e459846311ed0cee2c583390ade0cea480c44908f223c2057c0ad015e102a473c1dd1292077a472c41d0f12038a1f7c1c9038e0a0a1eec3dd07de2132471c8770fdb216442943f587ea242a0bec8eb02ee25140be42f591ee08d417a82e28fcf135c07147898bae174c20e432986ae02a419443718e761cfc1b8878889b3136407143858fda23fc1c287e711f9237e2ec888110912376284895f0529236e04181dc91b323a4290856f0b61235e21a85b50dae1d120dac1b5037216ea251c4a311d1078e47881e1126a078a379c8ed0de6068246ac20304162422469c8f71162211403882de8aff15fc43948d1805202bc0b080269197093c40946b78d6e23fa463c13302f5231647f84790892230e0e481c70815230647a802b108122fe1178812916306ac0d785ba915f08b4205813106fa071c396c1410e59221e1c18381081521860b9894f02e921160d581af0865210647a8237081e0a3a361c5cd10ce1bba31ac63511f9118e23188fa868f23ac01881af02f10a161a387af11ed0a0e1418285081508ee11d86c311e9144e6598cb505f632746408c8a89c71e944308b9b0fbe12ec5d684e30fd621b45c38513187a1f6c4448b9d0faa319c3fc86c51762) (q (ReplayFast.packedGroup 6 0x23dc3d685250ed91afe22f83790d7e255c22949a39966268a48bca2d122d2a2e47c8335151302a441d4a87891e23e2542c6ff0e021072541c40b1503022417349cd92ee1d4a4ddc63d0c7e107228dc51b04c2273455144978d5e26ec24b4a7f80a601641494a7d80a2008c149495d865a2572399c3050f421cca39cc47b0e7129ee128847b132929d632088f294e7316c3bb8c5c94e331a43e88c5b18ba293c61d87570b3229be3518b99175929b662d8a6b93223172534ca2319e9034e47488eb11ea0d0c0198237013e034a533c2ad05460a4a532c7d510d10a9602482a50e75298e098839a81230b7404882e294c3051405246a391421a8a3eec8a10fb913a645084e890d7228443544bb914212ea283c8a10a0d12f645084bc8abf22842af44e39142138a52fc8fb08be0dcc1d147338e6610ca32dc5d90d32184a0f1ca5f13c2196c0f14a5f886a278432e81e2848309044094a5d8fc221ec4294a5b85d60ba41b082530e892966293857b19ea33ca013c0b50082009a52bc1470789222e04d843280cb0bbc03282e68c0330ec62a87d110de31ec4458c8f111e32844218cb3114628b43008896937f322c65188951086228c3ec8661137e1ae440a85571a2234145058a2d1966144c52ac801192d25ce5ce87f7100625ca529c491119e114a311c9e111dd185e476859d0c46185a31bcb3d0c6e2cfa528c8ed0a021a641a04a4f98b61d6c62e4a4d97362d8c3d243ab99fe0eac68043cf9a1a343c41b83ce826b04d44774a4b89f2187c309441b883623da050c0a10745106e20d85a881f701fc07d45bf91fa108c2df4a4981160d5c17348a1977607f45dc40ab914202ac4aa8b32815702ac5a54955967a2cfc595895516510f3e68683cf1a1d1a363468a4790f623f2522c53f0fcd290e32088ee9257123c49545bf91fa11dc2df46438c8623ba4d0c5430a8a10720d8c1b1035a24224bac853134221221ddc3570049052e47e814b084609444ba83ba948323d4198823700ad28fe6598a2d141528f647c835312b128ee58b879911d62d1c5a481b316521b8251cc77311c228de26288f492b323e41388958946b23b4070860e93db288c4f5ccaf1962200464b87fc93bf23f42d1887d1031217e07187e710bd170e28185c292bb0cdc484495986620c9a434cc65100e1cd242fc03911e9101e434885f171e2e445c38b7b12b22de216dc83905b6154a1fac40707e918ee31d83d71133124447f47ff84960d4c17344a98a86151425445d186ae1d2c3ff45358ba223f2296c5350a591f5e29a88988d471f5c35144b5896a2d2a450c0ab169914b64f588a08a4f27ac67c446f88de32b465f42858a4e0a142968c44910b149c620468f8a4e30fa237c46f13d914ce66185328d1b22144ae41fd8d1a23bc34781fd11d11a36475868d11dd231e46388ea8def1bdc4ef49b191f20d4c138883c92cf1bfc4b346ef8806103c20888eb0b9a1bba480c64111fe190c31c8900893b127447a45dd91fa11dc2ee446588c61192014c041005126463ab87770eb61cca1e7c3ed079d23864d888f6875f0e2c47b83af132226ba1bac375049e1e4246ec8dd11e901d603988e100e9132e11d84ca8f331fac3cc4a3380fe03da518c153121128be409840a945b33042994a2b8a02183a514c8bf08151256456849489a30dec1be840a84f709ec477449989a2038a058c0b1093223a2492c0f7124a03e2421c843113100a605381610051289e50e8a1f1211249e29889ef0dda06cc59440fb81ee249c07d4a25995e288e4f68cbd08dd239e47388f0934b187c4d246478c92191c20e4a219572042c55b42b5856a311a50fcc5b059a317250ecc5d18b60b2c50dc7f511e925be62d896f18b9286647983d7042226b40ef4491892223e250bc5e10fca212250ac6f90f6a214a509c6e30b6526a6083857d11d1118e23188ee8dfb23f41e6813f1301035e06b88e884f726a432a411d84f61bf447a4119878e046408e8730942304842194a0f97062e62256c8eb09c212b2404c8e9151e20224d1ccc1102a14cc48bc5570c0327ac48b41f383e61804484461191da167444186111346185201bc103020a00dc2cb47f7973e1fdc5bc8b8288ab11e422a45c389fe170c26ac4d501c51b9e6868d0f07c61b9a2cccb8f13c22e4209ac1350b3223aa501c0870cf90f3e1e783eb11fa10cc41a8a02941b32cc6888cc11a0a14cc505c9eb19ed148604589628837148421a43c191fa106c1e0493781e224dc079496385d6258c1744a0981160baa503c03d0d8d128e34185250aa501ce03984a2940b000c18284329407000c21a4a018dbe1ac2103c8ed0076081c0d3492f91e2078449781dc90ab219c42a49ff84221a54478808b03b127f6104819c93f723ac09a817893f303d402f80f0826b04d447d49f7933a00943a584328e6b311c6328c670fea30cc3ed42bb8e6a0aec1d78434933b03fc04080f6837b2cf459f81bd038610ca4cac35f0e73022c17341758ade1ce204fc175013e05da48cc103020a2422488c12508651e8e04487a28d7f23fc22f86be901326d428d44d98a8a172c27e84d88e6711a421a45af91ee26443b8457b91f615ec4ce44b989722ca44748995151e1ccc47686ed137216ba112c57b044a20246358c7b18ca2462255c4b9165623b44758b17036612ac5998b468c3b) (ReplayFast.packedGroup 6 0x2d962c08b3e96bf04745af4b6198ca2b62261c20909850a6e14d848296bf2bcc47c4b5d85460ab42ea4b5b8dc21bb25acc11d06392d5e46888f896ab02b403e431d863a23e208ec11d11f12d4e6458c9c96a3021c173484f909e269c4294b4f8282203a5a6c56f0ae21b643b24b4b961a343a535c357105a16aa4e5ca2d195e272a501c82d14050a264758c5b13b20a2414581ab02f11806629886f0d8a30cc47a8c9718761804627830914d6089258dcc9713b213cc634888f154e210c64788a319422c6a5a2c6ed16dd037e17380df16871d2c173825584a609525a0c8c70865272e51189ca967710bc0b6842896731a645154b378dda1e9259ac5bb05dd2cc604e81dc965f32bc399cca919560c243994b2d8fb629b43fc4b27987a313a399c7a70e652c966328ad919152c8e09d8a7896432cf459f81bd08ba189a58dca0d112d2c665058d3916311d9664b8c9116350bbe17782eb048a1d9258fcbad0d452c763768b6f17050196177806512212c6e65088950a26210c51688a314162c666828d111627155c4e14b118116209a14ac29511e9248e1258812852b145449182948d9b1b343ee4b0f86fa13444e98348961b0fac1f684329497292c4764adb991a32744f58adb195d2c2e4758457154a06c40fc81769613268420e84fd01c521563f088cf10a92c1e3f186f690ab173442a4667838e1cb22dcc6670b712c0e3638b03126d2c160458936960705b448c444b88c6112a580c8ad1156242a57fc9a115f52bf631f841c95f71a644d583d6897b12f428387f9100e30c257cc7db0ff12bde35a8a0095eb1d5c4c54af391ea0ce41474af18c8223fa577c5970d8d1b4e28186ca8d7f1afc47f465f971e197c5c844a5822615421d4c3a909491ace36986b286530ce419448558df221522e1c2170b851996332890a8c3f26ec47944db91d6187c26d85f6825323d401c81288f8f2ca43e388ec95db065407844978dc6125a3e3c9f30f8d2bae27f80e2940b210c45149678cbe10ca182cca9060a32aa3e3c6ed1372249a317c7c7001113ce6548cab06122814395449989e61262313c6270c5e10d21b8c967130e23d2187c8ed0bb2140434c87c30c1e0dc4187850285a7140c169826b09321b743a044f589ea1266179849908392ba65c78b9895cf0d5c48f4ae588ba10d24b3c555051a22ee4c388bb0b61235e46b84348ebf1d7c36f896695c712f43fc430199520c046554ae1906220cc4854adf89ae154a4c5c74113161d123f3c4fd0fcd2b763ab843495b70bec6404ac189fe217a518c8150d7104a61478293025228c2552c45708b6242253bc463073524b649688f894b30124025480995822a9237aca771011180663886f50c0126fe37a89be93971bd452c4927958229dc493457b8dea15ea4cdc6f51335089663886f5044912e653b8ac1097122865608a771395187637a861c912f1bd444b47f998e21fe214bca7715820a5a446cc7111191b1663886c48a2329dc28844cd958229dc26644bd94ee2b0425e47cb94ee2b043e546a194ee2b0435046d198e22b0453b88a10da1157e53b8c711582157a4f9ca7713e51b3653b8ac10d9927c653b8ac113e127be53b8ac113dd14c653b853084c329dc13044e38dea31c427146ed95821bb22f2cac114ee179242ecac110b9002e560800b16be2dda367cc71158229dc45086ce8cc31bd433046b98dea1ae256ccc7118f12b5e5608b5c95ab2b045ad4aa798e231ea4abc0490d8d16164ab88f50b0a14524abc7ad09ca154a46bc6d712ae235a4efc5250d0624f4136855292af262c3a0493d91ea1a0c41589df0aa91b2e3e184fd0e75198e37188228b73198c2dc861888a723fc229895708950d9629d81750ab9001e3c7800706c913ee476869909f628d2193c2e1127a0c9a2c2c345154d0d9608986cb06ca1612569c07f01e52b46292868311ea14ec0ba855b1056277e14688bb868a0a3a24bc8bb13bd0d260158026867f23f41a48655069a0cfc24b4109840a04245194acf8f861eca566c8f9157a0d5c0e3861b905a186a486c2a30eb62432496c3570d810d261a483670d5d055e1cf892d0736055c1cf4507958231c453b85070ff22b0c2af49c38dea11844e14143828627fa278c8ed0a022204309449f89e2127a3e6c7cd0d450f1609e83c49597049405184329593025402c8a1086bb0d741e84ac789be10d2562c8f5081e120a561c96f188d1bd637a8ac311fa351c45e8d488deb1bd44784ac39a8e11f46a4485795822d7442b47f797121fda4c3c5b1130e156a32fc65f03e223c22efc5df02ca23b2131c4d704c6097c47a885f081e0a4a396c1310e592a4647b86bb15212b063218b5293c723c45bd8b8713c52afe47f845f08952af647f847913992aee10c84ff152d273647f89cd08912ad608880f294d332bc5344ab391f20ce454e49179966245a558ca0b1a092abe47f84790d552ab62ec882495571f7c3ee4aa991f608dc554428d851a00e44754aa988be0e8a553c0390aa5236e23c88da954b29dc31088eb037a28844934aa1971e07b45c84a9f83e22d8c5c88b6d141d25b647c883d12da20ea54ec8f906b22a6e054883c953329dc55189b50a612a5e281895094f311e4407451b94ee146c4044a7794ee02c453c4a9596de2e0c52646438c8623ca227c479089d2a4e3478c529523)))) (q (q (ReplayFast.packedGroup 6 0x8f42a984d71375008647988e911f200e44778af1085a14ec29e842f06ae02c434684790116292412983df103e233c499892d01b60a9c47d80991686209c0108259167603c2217c63911e110b647788fd007223a447987ad0d0614942a984d70dee26ea1fdc7f518c90f7e2f082f3150a257a1cbc6f1103d0cde20e826514690c364018b7a8617343468786d907da0fac3cd428b855a248a01cc8ef11e6190401c426d841223b2131c6d715e908965c78b9103da259a10acb8f172224ec68881ed147e341201ccba311e223d4475868d11fe11e447c803900660ce447d840f158a2ddc14d815304f209d404c8169062a10b4218825b01162d0a094c15f0ccd038e1ab8a9a80cb30cc3d28a4d175a04a201cc8ff174623c401c849111f6190c55e403991de23a447988fd0d1a019401c853d0a7e1bc44248703137500e66198b1713ea02ac42b8ad716c62dc42038ba3151a146c51d8ad513c621ac43688f111fe11e447c868d11fa23d4479806516f62db45c188fb174a2ec4274868f11de23a43418b1b188e314c4378a71154e223465d8cf31a72346432183d7139a18fc31e821102d2122c2818849109a0e143f186f1155e176c27a846308ae038c4b48315063608543d487b1044a2e9451d8ad516da2e0c61988f519fe23f44758afb0d261a7c584896f106600e43d28a4d158a2eb40a98128844b022c50c81d905d61d2c1dd80971115085647f88f9174623c423c868d11fa23d4479806511d62d8c47d88ef11d21a0c32189cd1a3234e46798525197605a4245863f0c7a140c42487e30de20e1455784f50bb6118c22b80e3062a25a413a8b1b0aa600e45628153085a10c412d808b168504a63518c3b189e0892071c8e90d060f5c108863d0c7e23c43218c33162e27d40558ad716e22a3428d8a3b15aa278c5d28bb109d21a3c47584790a4a23d42078b1b188e215c203886b10da2dec1b88129098a153c14782951612038c560804911da0d5c04580f311ce29e4175809b159104a6474852511d623d4207868306e230cc5d28a8d0a3628ec56a8b6d1706314c5388aa71902323c437888d19fe23f42a98773072e098c094830d0b32085436c8b99137e2eb456c86a31876180462787a5172e25bc57d8aa2824708240784065974623a447f88f911e623c423c88f511d6176447688fb081e0194058853b16d205a4245835701160824175874b124a03c41dd8095025e065421981d903b604cc0f2844502ad019647988ef11fa178c03287e3137501963468ba311e623e447588f118662c5c4fa80ab10ae2b5c5b18b71080e2a3428d8a3b15aa278c435886d16f617644b787a516da2e0c5268bb309d21a3c47d88f5081e23fc23c88ef11d21a0c58d8ba5175a1a8c61d8c5510de1f44553888d11da178c2f085df1a7234645db884f066e09e413a896902461ec413688f512d233cc475847911d22c6c6238c4f197633fc47e830b19e6311c62788eb11ea103c474852508f233fc47e8153051608946868d0f106a20c441b83ed10e205d42c388730ab6262c2778253098e000c1ab80648617316c5628c65051a2b645a6855484db0d5c045820905d61d2c5a1825704b20804217809902d2122c18d842d124a0eec109809503fe2d02091ccf311d611e447788e90a4a23d42078b1b188e313c67f88fd0b62154c01c826d158a131c0a984ef044a21cc6868d0f0db2048c418845d061621c442283fb13f6195219bccf3186630ec47588f108f223a4341852511ea103c58d8c47189e315443787d1154e223465d88ed19fe23f41b88337098a0a543b78153044a34346878123106a20dc1f68ad10866161c041810b14b60d5c10480f3012e2eea19bc8e90a4a1a0c1b88cf311e223d4475855313be00e42638293051e13ac27684ef065a0cdc1988481092621cc64086010472090c18685ad14721dd445684cb10e20f7c35e409991fe2af446281c901312eee0ca81da844b32ec47a82250eca05a42458ad918ca21a450e8bb98fba07cc3ef460182a630cc61d8c4f18aa21bc3e88aa7111a23d467f88fd0db218043b2816915b207cc5558868976f23bc31f850296370acc524461d8116082449b422591ea325c65d861d15b229943ee87df171e2e4449d81ed13b22c6c1128c81189e28f46234b9596f62e645268b950b312ed61f583a2975f1f743ef81f1971e2e442cc81f103da1fea5d5c99b19ea33ca5d4cb8f172207c40f68588974f28b4505899a95130d5c54448339a1a343c41983df12152e8e477863911e52da605883570b5529a6098840a89e726fc64585131a1a343c64e8a2d07da20dc50584f314d2266a4bbcb210d410e661cf8977073120265468b1716d21bb40028808974313443c84b9f928e27625cbcb1711d629945cb87dd0472090c3ef87d3124e1e925cbc8f5162e23ac5328c650fba316c62e87df13221e94510892695bb316c62e8a4f15b92e564bc86ec94cb30cc53288f49727094c1734b8d8266055a4b7cb1711d623b459581b316b51cd656c896f0e692e2e6278b60970b21140be4b8188c611325a8c35716a128fe2798a3e83332cac0cc8b288237046c08c4b7f91f220b44964b7d976213a25bbc8f500662bca5bac35710792d1e5a38ad485370a6c1474b6b881e23ea465c9d311952da654688e9162e23ac3768927128e1f4a5b3c4f31449) (q (ReplayFast.packedGroup 6 0x20ce47988f10c7223ba369c6e30da51cb654688e911ea2e5c550872c906323d43468849010e047414748218a3628ec56a8b1711d62a545cc892703e62ae408a8ab68ec723d44088b6b16ed19965c78b910ec61992392c8ab10411bb65428af708390ec647f845f08a50966376879e84931e9459086ec82db2c840accb6313e101962818064810f103c47d40658dc62b3a010c8f300422bc4477402191e6008447784750c8618e4032894b101d0196010847511f223cc032808702da23bc3208643089a118c480848b092205a431e863f150a18e447888eb0d1a23b42ec884d11f61ed4355870d02b21a3431e863f150a23b42ec884d0c82190c47d86ab103e1134231863911e22bfc34c836d14f609620acc15901520d5c524808b04a60ec412482ed13fe165c36384c7009226da2b8c71512c105ee0bd891d02f114862558ad489df0d4c4b8445b94762b52206cc6715b107ee51185330fae060667a8527133505b61b988fa810f23cc4778af111de0084479806511f61c9447487ad0d06149423a86430c8218f4355844d08c61cbc35a89bb047a2b7a032c8ef11f223cc0328933120223e44798065119e23fc49988f500420e041c18a6a80cb23cc4778af111ea23e4479802111de23ac346847511f61c94207870d00ca0ce40198b77090604740a9816d11d623d447d840f11f2019419c80330906054c14d8b77023a008447788f30e4a1c341ba84750d1a17642ef88ed1296021c0c08129015e274c04481c900fa1ddc4c58a5b04a604ac31c81fa830323cc477863911e105b6424863911e205b4477863911e223d447588fb081e2ddc13c811d067200cc241829b0e1a0dd423a868d0c8618f4480831b062a060409489d3150601f4129834682db022c0548357149227dc17683a702da081409584ee868f1ddc4c5418191da29442808aff0b0e0db43a0408791d600cc47d840f01520d5c1a3818102f204c44e98b51010e0924101434786ae02a447588fb081e27dc4ce808713a604c41a385208407165c492406591f623bc01088f30e4a23e423a8c33162e27d4055885715ae2d8c5b884071a322a3428d8a3b15aa2db43fb886b10da0194101883116f62e0c3218641120211343558d3902d2122c22b8c81174a32ec53d8bb1188e13a43478c5310de29c43628aa70b162e945bd8a8d0a3628ec56a88e9162e23b459486e103c62a8c0458a4910120ec41d98a9503b234045d68205081a1a8c5138666840723bc479863911e1078e29d8afa80cb30cc58b89f50156215c56b8b6316e2101c546851b14762b545b687f710d621b447788f311d21a0c29288eb11ea23ec20780210e4a1a9467988f908ea1a3468c85d90bc2178c476896f082e108c4a584210f3e311c434812910622dec3cd8a95176613a43478c5310de20cc69c8ba514e22a9c44680651a020eac1d9825b073e118c22d84570c8618fc4dd8901026a140c37886dd0d6619544c581e3062a2a044e941e391d214ec47a893d0ae2078c10188d512ba0b2c14a486991e623bc31c88f09067190447748318c7223ba0fdc8eb01120724174859503ba06040ad817703f623523cdc4751492093c1ab808b14f2071c0e4882d104e27a23b2c7050e0626ea396cc6510d227643ee893b0fbd1c961b98af08def2d8c47787f90a0e316c62e8a4f0eae166236bc1050d7b23ec1b98aa50b8d199e61d8b8a8c030c345cc45ad86720a622afc8f90aab0cc441e4521896610ca12cc8ed0a02262c12c89b689f70ce401987230e4e17e439744ef954a096a276c6ed000a2a7c0de44eb9572044455b44e3996a28b2269c55f0ff22ae455b8a2118b631742be8990881b23ec67986a50ec9096e47d83a3128a0e7201cc08b160a0124206402184b600844798039119e23ec3218abc80731a3447e803911e6008447786f909a60e1448044d3942e2c1c31f89bc898f148c3d388e0890f25bc3d2442d88c6117c397440d85ce27dc12984690b6a1d021efc40d08b60cf40fd848685170df4268895b11a1096e47888ef0c7223ca0a7c7e311da168c31f84fb0de10086479802111f200e447e88ef11d605a41ef83850fc21f8c3f288ff11f6122c216847904b6053c47583df070a23f43f088ff11f610b4477803911f2008447987e30fca096c0948479162e27d4055885715ae2d8c5b88ba519e634e44998cff0d1a346437c89a10fea32ec14588f311de23f41ef87e30c7e0bca145caff109a12ac431885915aa2db4263835312520ab4159828b16ae2a0a263cc470c722dec5c186430c7e26ac4dd8aaf0bb62c2431d87e71902118c39284d30e521c6c390869f0d261bd4618898b05ca1d544b786d70db21664271414f86ae02a40458209124a0bac3a589f7020604142178133029d124e0af872c885300cc207833913a60a6212dc479091624cc0b4868d11da176457f815906ae02a40458a4908520bac3a582530df210c4426825b0f6a2d0c06d842f0d8e03dc02482110e8226dc38887150a461e9c4e28774885f23ec0818105171a165a0acc35308f223ec054808b149214843a582b10d8e040c08285970266055c0a7c14f12322a940ac839c885b23cc477863911e10f7e47c893311e600e447e88ef0d1a207c2f186f713750a9e08081af00c50966388871505c9008601c88fd11de23a43d6852511e61a0c01087e30fca) (ReplayFast.packedGroup 6 0x1b8c4c5875b0b322e645d686a31876034c47a82cb11d609e40a9827511de1904019809902d2122c18d8b0b11d600cc23c844d09a201f43e2877701a2027a069c6f5090e034a0bbcaa3136a09844b78a95175a1a8c61d8177151e27c43ee8a650fb62b6437b8c91191a22446518cb30fae053c4344177841223ac34688490bbe213c3da88ef0c8205dc4394289838e07244e942638672021a0a7c2090152346418a8cbb145a282c68288a90fb219840a786b9102a2674582855700760cdc68840d391d621242ef88f911ea09d413c884f0f6a23f447786411a72311c3718c331002262c31f82630eb60b3c1798599061628043ef87dd14ca1f6c56c8c911122026447e86e311ea33fc4008d19063632ec42188a30fb219840a786b9102a155c6888d05141628b46598ca31916323464087f90ed61da4069828903fa0cfa0bbc8eb11ea00cc18a808b160a27740c280c702ed0a2647589d902660a22169c8f311f6190c47786410c7223c4169849109990b4e1698c33162e27d4055885715ae013c2558ad516e6101c546851b12de2dbc3fb886b10da23cc477863911e22dec54a8bb309d21a3c2188c4718a621bc5b187a5004223f43208d390f3e18fc32184b919e623ec47c88eb009633fc346884905e62e943598a01175a29c43518aa7187622342b788f512d2103c65d86e3100234643e1898b142613dc2cc87df0fba299456c8c911122210c2698c8b19021d9c2b0882a89a7328c6598a2d1416341445487d90cc2053c35c88150aae3444269830a8adf21a418d83150a6f23c4104808b15da29e2269c03113310b4e6198b1713ea02ac42b8ad7009e12ac56a8b73080e2a3428d896f16de1fdc435886d11e623bc31c88f116f62a545d984e90d1e10c46238c5310de2d8c3d2879f0c7a18fc47486830a4a008447e86410c861a3425c88eb11ea23ec2078cf31656012c0d9893d07e60b4c0a9853718a623bc31c8b7b11e223f43208d390c7e190c4748cbb11f230cc47a8cff100234641798ba50d6628045d68a710b321a8c55387df187622343ee8a650fb62b646488891108615bc47488ef0d0614945b18a8d11fa1b8c61988f51916323464084d30ed22a8c19f8ad08adf328c4348cb3091628b45058d0511521f64330814f0d7220542ab8d111a1a343c18586d907d2015c53e8a7f059215bc46a8311062603d229bc84909222af2266c479139912e647987050e0626ec477449982c2057c205449793e21f72218c8f311d623bc47a88e9055a1494341891d081e23ea215c27115650d260b0834887e71614474433796963432192c10b15a50a6e47a80330d1a299c15682a30f6a0a5439e884e809f008414d88f30d1a23ec02788f10bb2212424888cf0c8621ca14dc7030e0a23cc4dd88ee829f25f46af89330a1902360ec806103c101962628324809723cc47e88eb11da1764032804b11fe233c3f0876311f1012e47a8065009623e419c8491010f2a2447c404f892e23f2025c8f511d6019401988f311da2ca46198cff11fa008458b89f501562b5c42b868d1a32021c025804f070a1f843f287e311f633cc69c823d134223bc5b188f919762a3c37a8aa316e20ce45798a3b136a101c14d8483023a2b5425c8c47174a2dbc3cf86e309761fdc486886d176213a43478c5310de29c4553888d0c7218fc4dd867316f62aec19b8a95059e1d5c163859d175a0c2c2cc8b210b0e1a8c2668133187629942588ad9190232444df404f91d623b42ec88f5006620c419c88f8809723ac47e88f311da176447a808700ca00cc010868d009623ac47a808700ca00cc14d833911f1012e37188f916be2b3c054833915e6237c426848304f20e143f188fb02a623bc2158431009e18e4478863f137626ac55d84ff07ae0f7416782c70eb21cec02582110d361a441b086c713f224dc08385971322023409987950a4614dc2588a770ee61004485406591e6257c58b89f501562b5c546851b14762b545b988ed186623d447988fd00421a344198ba5115a1f843f287e311f633cc69c88ef16c62db40a787f7176213a4347806511d623d447e88ad11e623bc47487e50fc608f447c827111d21a0c29288f511f6103c48e4065988e019447c8c5314e22a9c24c849107e609e413a809887e723b43f288e90fc608f447588f511de211c24888cd1192149447d840f0fc20e142ec86430c7e19d44dd8abf157613fc560844b0b360d041478a3907e618a224ccc33162e27d4055885715ae2a3428d8a3b15aa2dcc2038ba5097621b45b687f7176213a43478c4718a621bc44688ed16521b84551880911d232ec47e868d047a1a0c47588f5081e176467f88011a320f5c4dd89ad0c7e1c145bd8abb09322b0454a87a5175a1a8c61d8c4f0e5a2b646488891108625844b48483059e1d5c163830b1642166445187df0fb21f7433087db0a5e134c4a2496191ea33fc47e8d19051e0a4c19882cf19020c2c4df495f91fe190447745858b0a0a4a4a2c50d191a1ae465189a2923b23a4151858514cd15562aa88f8915b20cc47688f30d1a23bc48e849111de1904456491d8bb21d9442448ad91f6190c55e46018c022a52445ca7d14fe1b1a439c479139921a655e88fa80cb18fc032414f951a146c51d8ad516da2ca458b86e111da2e0c3cf8b7b1012053c5514297852e1a8a251c4a311d1))) (q (q (ReplayFast.packedGroup 6 0x23cc16b854511d6034c346802111fa001c027834911f6178c21b821b042e0864320816b11f20d6434688fb016205a4499848b067e207c3da8385047e0ab415982b9102620f4363832f020602f40f3434991e623bc31c88f083f71f2c67988fb1a3224cc5d2833f0fbe1c743ee8c31187a1f543ed83fb16c61fe456c8c8d1922328c3678891196632bc0fd42d791e6061433d82d6831f2c341cc415982b21f720b6c9f50156215c56b8b73080e12ec55189b5124e2dbc3fb8bb109d20a1444488f91516320436283df1a7232ec67f88fd1a32022c2d58c3116c61a3c3cf8c530c0231a45d68aa70d46323c61d8891189e210c6328ad9031e322c3fc8ca30fb632cc3ee8a2d1416341445488971a22343468783e307d60fa41f688351606165c0248925123623b45948b7b02d90b5e00388f3030a1a3401088fd05ae039a155c8f91512114c231857114721df448a4151870a08240d98c47136a2a8c67988fb0df21fd465d88f90d1a346423c808b133a0eec413892500fa2d8c19b840b02061d3c3a486a10b321f7c3ee8c3d189e319456c8c91137e320422f89c504b6036c0a880b705e105ae47c831d050205aa0abc8fb06b21a3408e82ab12b6213436381310f6a040c082815681cf1bc4073881e856f1bc43764185830a23ba131c8ed09fe1a5448d418f9916328c659883f1395013e47f87e1009d061647c8357004223f4479800701a60adc1a4842f06aa23e4499868d119223341cf89a704c602a447d82091076022c5828925030a063c1a743558c7223c21a7c0c1018a05f2131c2170dc61be44768907157613fc26787490e9a17fc38b871306c22a2c48182630c221864285834f06aa22d4392442f91fa23cc0038b0713750e661cc88fa873f2c1c37186f90d9626ea1a4c2b7004223cc47e8007160e1b8c37c88f901a61a3450b8349073e10c4104844b042e10dc2f1842f00920d5c582444b91fa2c1c4dd44318df223b42ec8431042e10dc27f842e88632c1c4dd43b187621862217c80d12a10ec64558778873f1b2c57e434991e618e447842b791f2034c15682b712660c7215bc34905720adc15982ad004223cc47e800701a61a3418e86f9073e0e1450b864111fe23ec58386e311f223ac409842f16ae18fc094840b05e61bc419f80af039220f41d887c3161213f438d874687630ec4363442f91da176457f8b05042226ac31d43b1817a01a21cfc6f9142e2c1c31f89bc869323cc31c88f0867f0bcc542884c85a724644ee42b180060cda14dc101140d098e47686910c2d079e0ab806914d105de3d6817703cd08fe1ac80a90392071c4ad840b10260ac411f842f0d8d013e47f88cf0ebe013a0f3c4d7148a157402481070d8d05de29288ee82d709f404c40e78bc2178c37640d3800e23cc47e80210d1a23a4069853d0a7e1bc437685e10cf6207a069c8f3000e23f4583806b11dd027e5708d0e80d723a43d684a309ae26ea027c64d05e6207a025c23f1025001e01088f30096013c00388f911ea23ac47e88fb081e00cc579827506722b145af8b5d0fc223fc47787e5070a1a3404f81290512274c05784390de21b4c1048069010a01ac31c807d0eee04cc2de80a3073d027e31c88f080fb254448a804906c203c2003c04f11fa1f8447f88fb11e6001c248826311e2190c55e400791d623d447e804f11f6103c3f088ff11de23cc47486830fc61f9411e852503ce1a34010804b11f20e140bb88f10252190c31f89bb0da6001c13a882d00f9001e346802111fa013c3f288eb11ea23ec20787e111fe23bc47988e90d061f8c11e852503ce18fc4dd86d300960e1404f817711e223e427a82f30c861b8c5b18d3919e624f41f98153000e23ac474852511ea103c1f9815315462a3428d8a3b15aa2db45bd8b8311e2079c6238c33162e27d4055885715ae2dc420387f710d621b467f868d02d2122c31d8ba510422ec4274868f18a621bc073836106321cec305896f0f4a034a073c8f111d604a447a840f01ce0c4c29b40e791e208241478057107a217c416804910260c940738b230865001e1d883270896273422984c5065a28e4384816b154a1e5400342638c7223ba0f3c2ad123905de31c88ee813f23f43f188ef0e0a26ea027c04f11e62bc4477404f91ea027c027849104c623e2027c8eb11e6027c47a8033009e23e419c86791061027e479804f0cf623cc474804f0a7614f447c80b100961a3404f817711e6013c47488ef0a7e1c0c4dd417790920bcc0008176832b09e41a4417791e20d5c045807d104e230a069cc5311e208245bd8aa3197630cc47a8d1902d2122c5d28bad14e21a8c5538c3b111a313c3968ad9192211e45ba835701160eec2af832d01e232040ca89bf03b60cdc0f386e6813f18e4477407d86ae14da027c8f505a623e419c804f0922021a027cc33162e27d4055885715ae013c2558ad516e6101c5b18b6d0fee21ac436804b11d60b4c01088f311f223bc31c88f1174a2ec4274868f0536311c629886f16f62e0c5388aa7111a23d401983390d1a18fc31e8503109e1ed42418af30c8623f43208d39165606cc67f880110920bcc47d8cf30d6605dc475868d1092177c6198b1713ea02ac42b8ad709562b545b9840716c62db43fb886b10da23e45d28bb109d21a3c6238c5310de23bc5c18a71154e223442787b511fa) (ReplayFast.packedGroup 6 0x49e61988f9174a2c5c4fa80ab11d6008400388f3062223bc5b18b71033217645958b3311da06cc5a389e316fa1a3c005840709a6108c6238c5310de2dec5b68b8314e2131c20b8cbb0a4a1a0c478848b11ea200468c8169024e07cc5cc8b1f1876313c47d840f14862ddc546851b12de1e9455587db081a190c09a419991e6008461988f9174a2c5c4fa80ab11d6001c18888ef16c62dc4292868311e22dec47a88011a3223ec0f488f311f223bc4758021000e0c4447d8cbb18662e9458b89f50156002c5b18b71080e134c29288f111ea200468c849103c62a8c130879905420474138831510220a2462384a511e20a245948199129604a42d289d2894b1b8423f89e316fa1a3c629886f14ea23ec1b988f5081e1c344788477174a122c61981690922113422b845f19021b141da8c5b18ba289c0848776854323bc24881e311e60a84382870313750a8646f864314ea23ac47c88f511f6103c5bb800706e623bc29288f30d060c444788477089a118c22f8587098a1cbc1b584a511d623e447a88fb081e2ddc546812715460c445bd8b1713ea02ac0038b6316e22e1c4788ba5091630cc0b481f3173a2df434782a10a622ae455b811102250a8647d88f9000e0dcc18888f108ee113422f8c8118662e9458b89f50156002c475802111e623bc5b18b71080e134c341852511ea103c09384570542311c629886f0d8a2ddc55182610f3232ec5bd88011a3211fc4048b6d152a1e945c18b1f14e230ec2b8458791d6001c47c831111e223cc47786830a4a23d447d840f0042049c1b98477089a115c1508c4708be32045bb8a8d162e2a8c1308799197630cc5d289f50156002c5b18b71080e134c5bd8b870916200468c8169052a015c0a9811303e6249c2988b9d0f4a11fc5be8b6d152a1a3c5c18b1f18a630ec4378a710d8a15c20f4c8ed1656252c21181b302522ccc6238b4713c62db45be8b830d1e314c53881e9051216144e941e991d623ec47a840f148630cc5d28b1713ea02ac5b18b7116562ccc47681b3168e278c5be868f0016101c2698423188e314c43784c716f62db45c18417197623c42458169024e2ddc0f98643151a2e6409a851b163e25bc61d87a5189e2aac0f4458591e208242d241e98fb6103209ac417129623ec1b988f108ee122c0b484910a6e11341d5846308ae2a941cc88d5026a07a40f043b5988e23ec1b98b6311e211dc5bd847f13c62db45be8b830d1e314c63483b516f62d8c5b68b83188e23ec1b984ed163e30ec6278b610a6e18fc31e88fb08be118c341868d1a020eac3f186f107320b5c27481350b090ed65c7892f17320ed458f8d0118762e2c29b44ed96f623c45ca84ed149916164d789e10ca915c647a88fb081e2ddc1b985250d0623c423b8ba5091630cc226846308ae117c1508c47189e0d5c032872f06d60cb4252c15307e618f411e432d88c623ec1b988f108ee05a424881f3154a2aac3ed840d0a6e34041d583b5073224bc09a81e983d21952150cb77091623d415082b914ce202c03286c7051a1292093c8f5065a20f40938294862323cc31c88ee854323d413882a106220a522b7c8f511f6103c56281530d7904565b28b3c82272ae455b8a21022a044c35e453791f61a9467984b90a6e22445024539967a189c59f45378d4a34e43ec84cf0a1a28c42ab8d111a0a282c5168cb31946322c23a86ab190114be29388fb1a0a1a9468888a91625145e47c83530d8113d621a85a7105d13a629f821709e9019603288f889b31bec29c87e6850b21ac14244bb89760a12269c4bb10d9133e330852e899b198428b44c7954e223225ccaa7192112d65538c8e895f12d456b40ab81562b5a255cbb309d111fe5a48ad488fb11f447e88bd08fe23c21b8c37111d1121e53588f8889f1e6c478444b8c7223ca218caff11e510be5ba88f8885718e447941e383c623ca1fdc4c711ed0fb654488f887bf1be45af43b18c7223ca1cfcafb11e50d5643d8854869f08642e1434994f223c2193c8db11e10b5e10b8aba855b113c47f42ab925623e2132c65b11d9098e17c847b06a6020c12882f083ff0e143f741fd83fa07fa11fc42b11f107ee31c88f282530df4094418589160f7a0b6c32711f105464c388e881a71bec26c40bd95b61282027c0971595001e47780d30d1a008447e88f3000e061402780bd05ae099437185ff06c215140a8870112a21fd46238349162e14fc37a8a3b15aa23ac5478cf311f6178c10d8217043202c4400864103f619dc5d2816c83f719041b08a8b067e207c38a8711070a0aac3be819a83cf00b408081af0076018a0cdc9930dd5054601080bd0d1a061416b8265000e23f437185ff0f820d8438089510e921d3c3fa8c4706922c5c4fa80ab10ae2b5c479853f0dea28ec56a8b73080e151455188eb151e034c4da892716de1fdc4358cf311f6178c10d8217043232ec47c80b1009e33fc68c81691266122c5d2833f103e2ec438e83850fc213a46188d39050a1a3c4778b631112314c2cc879f18d22e645538bad111a1a8c61d8c4f18ca2b6464881e7041204a4582803b03360c2c595808b02a226fc0e484af1901079e3a4874f0436085c10c8933067e178c40f88ef0b321f8469c87110e2a218c3a687f5100223b4594826316f607ec59e8b3f128e189c31586290a460ec205ec8ef030a)) (q (ReplayFast.packedGroup 6 0x12aa2c2c2f3072d15c620788fa8adf232c2054541870a212229bc823133e1aba0a7c68f029d0606474853f03011436088843289f723a45478a9889f3005c00a8019130513b663484c689af2aac40188ee899f23fc1b984750bb513363fa8c32898b09f449144a5988e1fd457c432984ee0ca2237c2230e5510fe19c89b08837106c35d85ae882f0d5c054896c8827133c28640f9810203e21fdc8a31916225c6518a0c87ef149447443c78c861904224430f8b6a0c3a1dec7c30dd10ed637187c313ad0c363e6830d052d0eae01985ac875313fc52243a784a61b8c52443718b6a235a172c35705c10aee17282bb0dd50cb633f85b0863322146294311839201a2187c4f90e810a8615088ec85c311e450442c991e211e40e38b4e858b1e7c30042a18f12107427f86950779099647e88b70cc5081e266854083d311e454041b589da2ba20c0c8e90f5a135c251416984c21b820a7cc53026b31a425a412b866205b2093c0850cf9039e05482e0814b11d4224404396c2103452787db0b322aaa003c3f7000d00a66188176804320fc4f6400791e623bc3208007025623c423b8b7b014a010c3fa86f9188e23bc47c8ba5091623ec1b98cf3024e30c4479802110021a3468c816909222c5c4fa80ab001623ac69c8b6316e2101c26988890302178c2ef85d911da2cac0d98b33168e278c5b68b7d17061a3c6298c69098e00a431f82f301ce32ec36d8d0113161d3c3a4859917322c7c61d8c4f16c212e429b8891087e210c0da825a8053029402187f5188e049c61888f9174a2c5c4fa80ab0016001c09588f116c62dc420384d3111223ac47981810bb223b40d98b2b16662d1c4f18b7d0d1e314c63484c70bc62dec4778cf300422004551826112de2a5458f8c3b189e2d8425c8891005223ec23b83730f5a149409a402991d22a3c4da84970fb61fe46468ca319661f5c014843f0b1500a647d81291a7211dc1b98cf304b6176c1d383ab0392053c01441bf994632ca0dac8ed082e252c35283a707560f3445187d9099e143451885571a2234145058a2d1966328c64583570116320417885bb016e06d410341818256124447980a5024e30c44778043000e06fc21f858b0fea311c5d28b1713ea02ac0058b6316e2101c269888911f6117c64086c508c61be4346884d0822207c69c8b7b000e0dcc67980211002346447588ed1652055c4838b3315460984370847f13c62df43478c5318d212d444881811002149465d83b4830323a454789b50f8e2a5458f8c3b189e2d846458ca319661f5c0f4894712761b3c368818083d31b242d3871511c232ec16b851d0a6e039c6804181995e11bc2998180837f001c47d8373025623c423b86430bb5055e4768699159e140436d860f062e10c20a9c03b0e6100a60148a2e825723bc31c88f281db022c49240b9905a209a021c8ef11e6190447c8007084623ac47980a511de054c0df88f108ee23a4248868d11da176440f848b11f60dcc0b480430c7e0e7c2a286f102ae118c21f845708be108c476869911e2176420a89650d1a0d642b3891904ca183c0a48981125e0ea404580ed01720bc440583fb13aa04ac027858103d1055e47d847706e6190c2ed4043837e001c21188eb11e6029447c88ef02a623ec47888e911da176420a848b02d20d64054804308ae246415c86c6808702a41ac847712ca122c47d837302d2124412d85db079a00dc0e381c90d8e055c0218a2e83d300b403141bf91e618e44774199967a06fc59f41778faa1fd45b041538922108c47685d911f60dcc3d686830a4a078c31c88f106b211dc32086f9026a054c29f80a902ed054e29287ad026a086c29f806a824f0294479800711d623e409385e30bb223b40a9863911dd054e47d88f10252252c4778171000226ea093c8f90d1a12440a988fb06e623bc34684910f5a290c29286f9109a1c8c09388f108ee10b4321844c82a71be442681530c7223ba0a9c8f1091605a447480a908ee1c8c393833911de23ec20783730c8619042ed846308be10b427d807303f2035c034811901ca0e640a98131085105c64788195081604e60e48584826b190c4dd85db0d6a10b2093c63911dd044e08483c681cb03fc08181010dad03664c98774814b23ac00388f3014a23a447788f9022623d419c80330d1a00840b480a911f60dcc2078ac50e1a2ddc1ef8153062a03942fa80d903f2190c320863f0c7223c423b85db154a0b2c16282c912a210cc024845d011e017436388e7061d044e11f88f481cb03fc02c813902061af2052c643024e23cc010800711de23e408988eb11ea23e42ec88ed1296029447884770bbe0c6c189829502a605a410481d901ca01fc3728845035e06b4162856f02e21af2052c5df0c920bcc00088fb016602d42058373081e0294098843f0735044e475831b06260a5465d8319091614943418ba5016223d4400868d1a32124431d86430c8218f431f863911e211dc1518503109a2124209876f070a1c345bb8371089a2a3458b851b0f3230cc4fa80ab00162d8c5b8840709a6311c5bd88f10422054c47a868d02d223ac0898563154614c4493847f152a1e944f184ab163e1a3c61d8c530fa2313c43784c7065a0b2c1628a9708660124192412791ea23cc00388eb11f20c4447881990bb223b44a58127051223ec094858513a5) (ReplayFast.packedGroup 6 0x14b601d8ab489b314642a944c58bc61362253c7ed0f8d0b1611b85c8845f08bc26242978fbe2d8c3d2851b094e0b1447787cd052e197c2cc8005036d090631e88ee845308a412043d991e2051c29a43d3945a288c296852e806f00dc1e983d9123121ce20e893f0751160659f8b3d171e2e4432f866d0b01182647d845f161a21cc3048133086521ce47d8235176921c647b845f130905064788141069121b62738aaa90d7313c021cb6100863172434c8ef170607ec5bd44e78cbe139a430c27711f119de68288a50ced215e268840b0bab08b449143f78baa0fdc1f94855937623ca3caccff076e3402273c8030b3223c40018aa10865076e4758ac709cd069e3f18794834b23b40d28929034d024e31c88f280bf017c04981da90a318c457281b68cfb0d6c48c45378a6e23f22e2c6430c8212da273c8eb0b8a26942734079866a01c2036c06d00f219f20bfc1ab026605fa425c7a30815211e55c850d156d20ce4768161041201044144283850623e2418c8ff08be0dcc31546fd91fa11dc1b986fc88071ed4360840311f5099647e887b04c920be3bc89d88e6f322c65188951086228c39b889690431f8443d88488eaf1f8443d894080872d84021875718b5205617d8cae9023225442188a3190223dc4df87d916c2104c5278a310e56245a404c8fb06e6046a3fcc25106be0bc208dc8fb08661cc408d45a191da140444185a080e323a42cb807108651fbe28c81508fdb156c0a8828d851a23d23f3c8eb026606ac0bd43bf8a360efa3efc8a1124e23aa3eeca3904760a3a3e8c4e10d121572257c4af167a02ac4fa8b17162a254c59f47b791d223d447c83390f6d104647d841110e1151e058854682af055c47942bb86720aea238c47111d5039e07388f8861b0c34477450d8aee143220dc8f70f5a106a06cc0d911ed0a5e2f282968f8f22ec474460185e618022f2c9ef0bc9137611584dc861f08ac187460b8c1623fa274ca6b11f10cb610d84e885b70cb4474422184420b6a369c2170da51c0610b87008c9b1934476459f8846167a2ebc64111e50ea62eb83a8814b029447f412b825623e23d7c64111e51e6e31c88f28f2b1d7457b476b8ed623ca022c28100891c96392861a894f129c22d479391ea0cc4460478f91f2123c13b812a8f13006400a81b68ef3007c00d81b68d2f30cc38e8c308ae7084434b81d8865b15cc196476f90ea1fb21ddc20907751c5e47e847b0e0d163655688fc8777022c1dd42c191ea00c416044ad90c223aa014c02911e9126e4dd88f2878727ac29942c1858223721dfc7c70e2d0cce32088f2855723f41e1894d077d0a0e14182aa865723ac43384e10d590b6e475849b10ce12b212dc333065606c208dc23504b5046638d85b50e2a0b6a08bc1190236045c39844ad8b1a12b2037c8f7066a01bc16e47018e020bcc52246d390f61b4a1cec22f0739165647c83590b2907ae2cb81eb12311dae4d583d68d831b044264769929e067a3b1c38506f20dcc52388508ebf02c441e461b8c36116a188c06f06211d6e09588f88eb321ec312474f86be03ca3a6c5b111e51cf647e8887048e16fa39ccca3112a210c45187d9082628c42ab87379a2234145058a2d05f632ca396c47905cd1c965a3862108b51c5e59488ed11d62c543108b5a85d3094c37182e886a304141a880f68e27123c47c462991fa18a4219470991f610cc11985c68def190447946f5827e27da376ccb114451ba603982dc8db7102c117839a87e717541f946d780921cea06bc8e9035621142cb807180e2035a368ca6311f503e607f80f88d9f024439b450b8d221a6c28546cb91e2022c104866113ed18ae31588fe8d9311e44ca46c19392212a35ec09500be0baa30dc7eb11da2cac599861a8d732db44f18b8912e5168e0a485a303b11ace00d8015010216ec17546a38f5e28da300c5031611179628d87eb16662d1c5b785e50c0223ba34ac24f0e7119de68881bd8aae06f22fec8eb0b8217f215dc7af066a0aea26ec23109ba0d92186c6a10619125e5bd8496813f027c6864123810a048a0bdc17b11d5129655189b513e5073e61884a4837b11844e18a310b62081a0dbcb3d167e06f4475862111da265c0db40f183a2073c0784663814602740ed466191e204ec40746498df221ec324465b85d60d8439d464d835e00fc37946498dc61f0c39d4633881e23d437c8411080a2972297cd010a5e23f2315c4770bb50f961f288ff0c8223ba314c731048e0f0a2fbc4e10bed0f9647c88ef0c7223c4320864311f6123c55e42b78b1e0ada1f0c3e107ca2462050c0a107350d7609d8432835321140d4420b84160d72238c79308e1189e1a980470116082441680fc8a1b0c94286459f88f6094452b43c191fa051c1e041b7836e10ca26fc2090b3d11c63c785a709be11c22cac82d10790636057883c831723c40e4818b031a165206cc6c90b4e036230bc8f10412185a30dc4a70c33244c5a345f5808e08242fa45bd8b7a23e2238c6330bed0d76238835c8c2f23c423b814703b118465078b1e894f1e645a384a708fd182e23c85da81f703fc07d413d91fa04f41e689808beb0d7c58245c3808e11e4261808b0ffe20b22dec3590c350b165b18b6d058a23ba2d8c491119e23fa2d6c0ff14651676054820901160d5c4fb459b8672274c33545879732))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec43d884912ea237c17985df11da1b7442286b102f6227c1ca838d0c1501be47b823708be01ba23ec47d08ee208a454c933119e2af2442cb4712260982293c527175623ea2afc35304e2157a43ac209011602a407e418d831a23e2181c1af035621d217ec84505fa0c0c0d8486f91e2230c30b460f808e183a306c4750c191f3e11e86890f9d218637d89e290bb13fc476485793fe183a3f5caa9014224420a5c14b11f91f7e1ab86948c2330cc47a8135096a27646278779154230ec5a2861084c309845a3847f12aa05a23e8c929166611fc4568b1702d11c4e3288b45162e18843898b148ea721743a947a58da61bec20389e312550f661ec88fc8a2324a428844b598d612d225ccc6b0971131e63584c68f3f31a425c4799910a21ba3c7c88518a91a3e347886e8e871a3c62a44ab973612aa392cb9b163d12be2578b708e0312bc5b9400b895e002a055c0ab16e11bee0558b728da702ac00546c38fbe1e7a356c7df0f4919463ef8b6e8a37146c3cc45e58a361faa130c2610f31029e05388a8861b1794186462f919623d230dc8bb11fd181e23c83a68bab18e447944c184e6215a213c7e309810ee61dc88fc8417109c105426f84de1752187c223061d0cb610c832c8ab3156447445db8bb623fa2b6c8cd0c5d069e37f81a689770864369422184361c0210ec21d04410ea637d83a888b708ac46b40d391f2034c2d88339010d0f5e19c83ec863f10e437840d381a62a3c07580d3151e146c49d88ff0c6e30cc25d861b08b61a6434085c107ae02c42f988f9091e0c7a25dc0d3151e146c3f580ab16e62e9445f84bb16fa2d8c35c40eb974a146c3f580ab0d421c9431c80ea8ac718fc31e8a848653173443386c081a7034c49d88ff0a762a8c13088f90c6e30cc19487eb01562e942b185f30c3622fc5b984bb116e2df22b1c7eb01562e9422d879b01d5034e5d2893b11fe18dc61980d30ac62a8c13087eb015618e40754563974a07ec07580ab095e27d4595893d162d13862ec81e281d722fc49c40d39282250c31f81fb0d06251431e88f90152190c27086830ce215ac2b68563047e034c49f89bb10ce03ac430848f0f1e181c3e888f681d71b0c1bb836d01d61d0c29486ad0e921c643288364928b17341eb49438a4217640f149419546098430d845b11f217cc194c48f065124f62e081e28fa314943e84923965612bc29088bf174a12ec5be81fb124518761ab861c927719044794753880e1d4a49cc4bb12462df2495cb7d09751d4e3a984ba92472dcc4f146378c6e2c5c4fa80ab12462e9426946378c6e02ac25787eb1656098428d8aa3151e23cc2e0853b0d321a2431d88f90672021a2e4c5c911d924a613087ea8c6f2e9449184d28297051c0a545998cbe1e2431b85989247002c2038b6316e122fe0058b73080d05fe207817e8d432a8c4da85108ba7014421945a191da174c47686990b41125e3508496839f073c47a41538412054a367c359124515563bb8ac489af0eb445f44c18e06280221ac8f904e215521e8c8ed1106292c260843486c723ec47a88f7046e1b3a107c20f06c60f4224bc4d7092d249e11680d49247011c091443f887e23e236dc8eb11f6117c3f3816109a21b6a3fdca2109d61fec3e9491d8fce165a191c8f906ae0c8a48dc6a30f5a021c4744917907e27aa150c8ed11060a82486c33507d90e761ce88fa8987011c261404f91f6005c0998399009e2cc240ac8f10116082433088970b2e22f421947db86ae1b2a3b4c3850fc214d20ddc8ed03761f6a2dfc8ed0846051c2df8209008e1da23edc8ed0412250a1dcc47507711cd664188f7107e2052389c1b311d9115639a8b6080b31c4c22a405180a20164363440d96c2103456187da8b7f23b4023842311550d76031835c849b23f412685be921726ec479400f8022003c5014559931e1562481cab9156e28844d48a6c91b70d5c07b48d784ba188a465c8fb081e23dc11b83310d9d03ae43d88fd11e21a3444088ed0412185c0a380eb033b1da40ce459391e61a0c47743fd91f223fc2478593070e0e241fe8b7e918f052436b41c5838a275233bca0b0ced22f601d80fc915b23b4594862110111d4e35c8b7c8daf2ce447645db8ea625ec2ed4153915a1b5c49b40dd87960f342cb835701ba26740a948bb918612da1dfc3bf0f49225e4788083111a077a43fc89711d90aae20785cd11d5091e47e824707960aaa437c86f10fe2b0c62948b796c61ae2396c35f0116092c39646e18a361b823cec79d152122d61b687b29163122c2468908915b011c1ac8936915723b40a389fc836b06d458f48a991da01044198209011624e2404cb33168d164e24785928033007400f801911f6117c404420b891a082a450c8cf0fc22ab220bc41711f1207647f848f13990b4e10282d2903723f440e89c9103517de43385f688cf311c3fa8b8a88cb119c232488d80c2025c17545c9910217222aec8cf0ab9214631b88508abb0bcc44644498a4a15720bac1750891225e09d81ab034914d62c988fe88931a0c29a422791fe11dc224404b844e012a1e8c42707a10c365b1830c8c5f22e434f88790c5d2236281882090eb0d4c59a47c791d6103c3e3459995421fec2cc47c78f8e23aa3e6c5d910fa21223e3c8c7116216ec018817c8b9328ac47645358a3e0542297c51f0869) (q (ReplayFast.packedGroup 6 0xec051413f8b82173c4554123842218ea05fc50312e902ee119829480d3139414640518a362d1c23f89550dc1013647985d9073d001614489d3008623cc00288ef11fa021431c8616800b23bc1eb8277126623cc02188fd13a60a2421c811d11da237c2ec8385009a001409f828913a60474138827704ea02bc02188fd11e60f5c499831511de23b446f85d91102213447d806f017601a40398477087201441c2821b0fd20dbc1b5844d085a0f5439380be80a30144091413f8512274c08e827104ee09d4057804311fa23cc1eb8933062a23bc47688df0bb2220442688fb00de02ec0348073062210e423184410246086c1b7836d06d61a1c21687710e3a0f6c05f404d80a218aa002c9d3023a0a24138827704f209d4057804311fa23cc1eb8933062a23bc47688df0bb2220442688fb00de02ec04287b5070a11dc03d842b0ed608440ef802501ee24dc2d280cf009229640a4813f009a18542cb85d10e1207dc002895108ae07d416a8622824723b413b804311e60f5c499811d11be220409184ff043207fc3f884810ce623b42ec88ef0c721322091c9bb11dd02fe200854d0f6e151c2a487ba817723b42ec888108721a641cf86d714a2055c27884a90a8a0c5c0f483f1099e20c420e80890f8a094c231836f06d60bb403987b30ee210b43e484010e1d028e0ce88ec813b2d8c4778a6f0e4a200c5bd8b3680a3191444e889b0a95010e47d802f91e6274c13c806f04e209dc43d828904ea02bc03d84391a32311c08e8339014630cc04e863711d62c542e689f519e602ec10c821b0aba34e401780bb043609dc4e98439043215741448315157900be017821b087208642ae8d3910f604742e68cf313ea30cc057807b1a32311c37184bb02aa2a8c18889b500d202141308c8111de2d8c03986fb0d7232ec41d85b10c4a21245d28865070a2df434786c500a205cc0918925007602fc19b8a8f0c7209845b686c313ea1bec35c8b7d15262dec43786ad19fe1c9461d8c4f008612d44df41738f7a086c10c88ed0f061df430586b108c60e2c3b984cb0af21ee40b987b680a312ec371887b023a054c42e8a12805f325c0f487a308f202243e2809904a632043a588ef16c601cc65d85b10c4a2e940db80ab1092100c1c2860b08c605fc5bd802f11de1a0410d82190b9a1f6c47384fd0a8a18042d9863b0bda1efc3e486930caa19bc490402f91da2ca4456843109fe1ae45b68aa30f2a1a745be8b8302d21a3c5498b370d8a18443928ca11876313c4088d0d066e0e440178051090505fe31c88ee82e708f41a740bb84ee028c04e88eb13a621ec21c8289023a1bc445489748147274c13c806f04e209dc43d843904ea02bc08e83390146274c13b843904ea02bc14483390432086c2ae80bb062a2af205dc2770bc609c443d811d01761c740aa82530dc607a205dc0bb0d81028e378884f0e3a028c43d811d06c20c543a286dd0132233c2c240a38146069c05d8584814704740f482531076262c3a085b10092237c05140bb926620ea04ec033081e09c443d89d3051209d4057807b0872047419c80bb0906027423c808911de05cc1c287e10de21da422683150fe60bac12981550eee112c0274173813a11e42078033067202ec241827104ee21ec4e9828904ea02bc03d8439023a05cc207827104ee21ec08e8361062a2af4467875713a221244ba86dd11da177c3a287e70eed05ce0f4883b04a616c4424897511be177c47687e7068e16720aac98b0e82012427f80a3824623b204ec40f00660ce405d8483030a274c138827710f60a2413a80af00f610e408e86e302fe103c01983390176120c0c2827104ee21ec4e9843904ea02bc144811d0432086c25d855d010a027425d86e310f604741b0831514261d1415289cd09fe0b34235817311d9027604e82c705ae09b403e409d84ee09c425d85e3081e00cc19c80bb090606144e9887b051209d4057807b023a0144219813307320554051809d07ce062c4e982710976021410d8219087209d40578289070a0e6c3b4848d087a24640ee89250541062e454884882ff1bc40bf86e3081e262c1da8777059e0b2c16688ed026604ec1cc8b0d0e62028c1f3847d0a6e23540f0417f82fe0d8418a88ef0e8a19043bb82cf139a04cc0c7847c82ff1b8c207887b00a202140bf877702660e6458687310146027423e853703b905fe43d807d041220ec47685b111bd05ce33e86d4817733cc619840f13a601bc138827710f60a2413a80af08723464623811d047608cc11b828710460e143f087e30de20bcc3b485b1062a213465d817f0dc601ec019840f097601a40428073017613fc35885b2817701cc47788ed108a249405d8597026604ec0b986810bde182c13d834882ff10e43f182f30fc234e437887e5070a316c11b8c81046600cc207887b00f6325c0f4847901121f1430588ef16c60e541c88d0d03162e9431b88890d8a10e421884ff02fe2a8c59482a1095e1f445bd86b916da2e0c5be8a93026a328444a88430f2a228c4df87d916c2104c6278a311876155c10a8a6e831723b442286cb1612112c4d085f10ed612b40bc85730176062c1ae482380f610e408e88a907191b2e47786390d951e5667f8795102e215a0bfc0850066249409180bb0b2e06440bf46b18f06182c3be84630ee109ee231827a871b) (ReplayFast.packedGroup 6 0x22c31388e7016e0bc202ec86311ee08bc03a845f0c8611e4326818b0de601742b6834504b612144d988390e42023a0bac8f711f6117c32186410559033e41a883702e902de06780b680eb01d447841b186f60df405781b0811f1b7c5008787116501760d582f505be211402e808e83631e8c14541ad8d0614bc1b2418b88f20c0c379407f80fe03f2092c40d191503a6599888481231ca4048407782ca1daa017c64111fd001e017863f000d00be32088fe800f18e4003400f8412247a003c8f90c7a012447880070a7608f40008074800f1a0c12f81f711f218f40e088f70a4a320465d88f50c8618ec32082670c0617341798d3911d600040b28571001e070447c868304be18ec30185cd11d6059400082670c8618f4246848b11ee23d447e804904e20d4c01788eb11e211e447a858f07ce08ec00383f70de60afc15e88450362020c0f7402f824a23ec0e088f90d06097c31d85cd11d623c447b88f5025220b42b081f8801f311c00785b1124630cc5d28b1713ea14844308b7d0d1e1b1447581b3165623c42478d19091a122c67f88fd0092163c1f388fb19e608ec0178007151a09a437986e1035a06bc0d5838d061630ec28d8c4f137e2d841368a270412062a007c8f108f20b94524814106ae20b400780e9102901d610484e4801f23ac478847905ca29241ab8209032a03a412a88970816095c007807700e907be0f788e6871b2dec1c641f7876223ec32088f10c862af20e0c63f0c7223c447c8049038202c429d820915cd07060fb88f904be1a0c1ed863b0b9a178417986410a0618ec475816511fa1b7400088f10c8621ec47d81c1155d0f6e47c83db11e907de32088fe838323c409488f5046e11e4198804906ae08243308b0f105a247c036800f03ee1584039898b038215521edc12b059209d42434121824223da171cb450955097e02986390c8223fc478864311f2123c55e88fa824b23c40a085c280a7190c31c858b00a503d61b585ae80a718e447886730ce219d431f863d0c82190c108804911fa140c43d88490de21f8c27e805311f203d41ed806a81eb23ec1c28aaf11ed014e31f88fd0cea19c431e850310f6212437884fd04be18e432088ff0ce6190c108804911ea23e4029827509c9014e10888f111fa21ec36087b510920e14029852511f61a0c07a83db11ea23fc47884a3068a0d242728357021604ec49340f591e20f6c2ad409191ee1c9c19882370dd2154a029c8f511f623fc47b82a108be2afc198823715520c5418d82e30122028409280f5087a1fac0298482815b02b4260454d905a1b3c2054549839e32322a3c8fb11ee117c207823706620b8c0488271014216243f58031053114de39484a2872f21ec1cb4013802600444e9875a89932d8425c447d84ee11f209ec13d0c5110d65b186b885bb0d6421a412191ea0cc411b809105c62904508829480b730ec284404f91ea0cc447d82e305ba024411b840f05421e4c14a8057088a110c268812100b6013c21944ab96f62e0c26484aa812308dc22f809087e30c641f8451f94de166404e45099866142228dcc3b033902fe43d80be8a1314244358631166d142661988f5189e21ac5b0882f166d13e627e8afc87cf1d74213438d968a0f9a18fcb4504b109ae3ea840c84d309ac13441f991f220f403283391055070601987ec8147028c67f41a191ee0cd447b845f05ea23ac43888d309f200b40d080c701a207e40e080b7139d052e47e847b029500be09488f5005e2ddc468838d063e22ba1c6c22d046604a405788d1115e230c21c807b0a060e32051c1470846028a117c37b045d13961ab88f1059220b448f416382ca058c410410b8102042c079419d8f1e067216ac7ad05a9137e5bd8b8311e2161c255859909932d8c59b44b591ee320c39b44a990ee216c426448190f6285a1fac8fd0ede214c40c86af10c60fd223fc37d0da109a6134855a85c723dc11b845f05c50b7647b823708be0b721dbc3b3076e028a23ec11d10f62122236c4eb03e1025603f82e5012a236a0aac87b02a911ae0548313105a23a4284800110e50ffe1c285df07fe2122229c40f0f6a179c47a415582aa23f2225c6ad155630cc47a8af9105e141a224c21904361f3a0abcb2911da07844f9815688832be4550865f04d910f64fc85d28803123c35f43f1826a271c25a43e7970602721edc35716090b0e16188dc87ab33cc47d8287107e288c65a8cf5174d0ed64008c9719390e6e5d288ed11d606cc2908b4510d202721c5c4df11e10dbe2dd859711790d8e47e83730e0d071659e8b3f033207140db435d8d061fba08fc577023e23a21a3c1af007e018a176c8cf11fe11d452942eb98761d0a16ac68308910b3e22f8452859b0124307400990f222e400442cb91d226a428f855084070d5c10142c791d61a042fe42a58dc22cdc5558c4715f2240c28342a191ea23ec47b845f06620d8a0bac17511d10a6e555859902b10a3661e87d4850f245c39a427b8d5a2cdc510811484db29cc50d421589da063c26341ff80a222b458b41f78abe23e20fac08b0ff1078659487d083bb214459b419d826a12d40c7cac3189d01561ac829a80470154011819e804b022c012408f811e239a0c5c08308da07bc0ef417f91ea0af4119829282e7287457c4157968a26e432841558d1a22044768209028e))) (q (q (ReplayFast.packedGroup 6 0x21ec62387f518622c5c4fa86d3151e014437d840709a6222436288e90c8223fc37c88eb03660b7c23c8d391a32325c55184fb0c3a1674104808b074e0d5c17289b501521944024803b0082006c09989dd00720d443fb8741066e041c081822316fa1d443998a93111e04d46508cb30fae037c0d588ff05ca11e4524835706e60f340ae86950766056c30d843b1161037e67f88a3037a344468280df14162dec1c6853316c630ec6578b370341037e3d388f50df2120443d865d100a196432b852b1382206c1c287e3161a0bcc19f84530e2a1c441d0846308be1db429188ee8193190447f82df11d623e447488fd06e618e413440898c8223fc04484910c8223fc16f84790c862732044c0890e061c144dd408987ee0b7c475837510f623e431c82e906ba08dc198840f011210dc13c802b11820a643a8898b0dba26ea044c63907ee0b7c475837510f623e4174835d074a14ec11b864111fe117c341840f025211e41ef80070192190416f88eb11fe04a41ef80070a7608dc341887b081e11e429280df11fe11e4144827513a6026418d883101121f1400382d90579037e1fd84a68193279c162807303fa23ac47f812907be11e4144827513a60264557808909160c541ff80df11ce03243e341fd87f6129a064c257019208040fe43fb874e159439d43df846e23fc1b98831039215ba1d2c3f705be23ac1ba887b11f218e4174835d046e190447f840f0252010c01983df16ee0eac262875113161b744dd435d846e0cc432088ff08be103c09484790412022c1ab82e5032a1acc14583fd000e1d7c1d2859d0ba216ec4168a410a5a0004110835d0b090e96045820908f219843318133039213441d242e985d21c0c38289ba85d30fdc31c88f906ea2e9417484e1165614844918b1713ea21845be853b11ee149464086830c8223fc43d88eb03660b7c23c8c471a72346410483a706ae06541fd828b151a33fc00386e10e7633cc1c685650f320b5465d864302a21b1417c8661112e30cc136866685d30dd424083f70c72190447f88f910f623ac20782df02522e9423c8d391a322a8c104808b074e0d5c0ca874b051633fc003874107f62a3465d83fd05d22cac2ec88df070a1f8c11e86430c7e24044858661112e2b042e8877708d50ba66798b1713ea09844308b7d0f4a320447b8b7b11d606cc6238c9702d20e343cc82d50d8a328417c889304ba210c0ac84eb044a2d8c17443fd86ae022c1048479051209d43308897105a17421fdc8eb02520ce402182b687ef23a4475837511f2190447f82df0252010c18543758c8223fc47e82df028e23ac09488f906ea18e40b843db8b9a219446486c0876f266c248857a835b23d467988fb0df22e9468c8c9705ea266c5958cf50dc2288c59b81ad01790d9602083b686170ce4071430395722adc27585830e650be664b8ca11126210c64084f311ed0ba60b48cf311f6311c64b8b37155609746458513193a0f5451682a5141630cc4cd87f519ea0ba457142f58902176446f87e308610ba655c8ab709d6288c2c18b2e85bf18e447842d5988e0c640e042cb81060be44b140af808a08bc09488c3015d0afe1a9824504522a0a156c47b04a2265208cc2ad0d661d2c38a871b086611a408c85b501620b2c49242a185120a82071c0e311f10af6174865a856f23e4054842e855b16dc3a0836117250a9e044857284d323f4104808b0d160d5c0c2828b04d2010443a428b811611ec437824f149109a647e847b028e241438b859703d610842fd40fd82a215dc07e426799fe19da096c8fd06e604b212ecc3d189e115212dc4cd15c509665478b170dc223ac0d988e9166e2aac15381f084ab04a4021422b9722116c5c7401f803e007413641f9844608ac56e41f78486097456e41ef802a005c13641c1826a133428d41b18c3201420d6caab039d06a6362851b1122210c1fd40e791f20ce402180e6815f02bc42541a190d62d4a0c5c3d711f105d628e876111c103461d8800711e2190c068837311f503463208534819b02340d440b7800e190c31c858a80bb19a42c88654800f001c29d80b1009223e400780b6800f001c31c88f0800f001c321864107f9001e003805d0f5a23f412f8683009221ec37c88fb15e2190c06685b102ea1204475807711f218ec1d882670c7e26ec37882b700021b74427807501a201ec4c5871b0ac20b52068c5611055033632188fb0c822af203dc47906a623ac0228129015e2a0c20582450f8a01ec06880cd170905d62e6863a80bb017432088fe819f343468780cf0db10176024805d016214ec47c800f0c7223c205bc63911e1017602e83b111e1017602e88fa811f096404e405d80ba23dc321805880bb001c3fa8c8311ee33fc47e825f0d06012468c887b0df223ec679805d188e023c2d888f90916123431d8ba50762099c30185cd0c8218fc4dd8b2b11d62c5c29089231a721bc400086dd036601dc4fa86fb13c62224427807513162df436284f70e921a5c38d8715152606b409a823908d21b6465d873919162d846278c3b071a1b8454682090341023e47b88fb08be190c32082ac801f0d5c007405d91fa001c47d868304be190c37c887b08f223dc02481750b6223e4245848d0c7608bc1d882670c061734320863f13761bc447586ab109e238c03b81290362017420c82b306a6) (ReplayFast.packedGroup 6 0x1a3c3628b2b06a632ec23c8d391a3233cc321807b0052203a0bdcb2b174a2c5c1cd8a6f0dc22e4433284e7151e193c3ce411b84b20a7c36440a384da10cc5b0803f01460be208cc129008a11e4122811b04fa055203dc8ff023209f403d4029962e2a3c3708b7b028e33fc0148b8f039607443a580a9102902b647c80ad087d037e5958b170c860e6c3708a8f0e5a01ea035c8eb030201ac0b2863f072d01ae05e820901b623a429d80df0fc601aa06fc6f910f6036c47484e1007202f4475887f0a761eb4341852511f605442ba82db0946190447f88f904160d4c23c88530e36190c0358abd0dba122c06f81a50292051c00383f50e8d05de65d8c97189e2d8403c8ca10a2628b450588a5037a344468282ad19fd037e0d780de82ab0d4c0228a82825f2dec05e88eb036600e43208d3911fe346464b8337044a2d8c59b8aab02ee322c64e8caf0a66282c45281bd1a22341467f83730e62167a08dc35308f2091415f837b1505046647f847911d601ec125837b0452204c226884507260e540bd41078106223447340df85fa0bba06dc64111fe02f401c804704121cb447c83b109c9032664b8893111e328417d8c810a3501e63cf818f0971007622f842304a211d41b9811b0e620f1200dc01d0036005447480a900f1030e55c8583156d02f631c88f0805330c461d88eb0366320428d82f900522aac5b18b36812b23ec20782710662117c117823708fe1652044c2b3034500e632088ff0072173404488f50df2219c04a887b0d82213c24883851201025647e86430c72162a044c089012a02f401c864111fe1244053853f0a7a1bc431e80be817b23f404986430b15029e24885cd0d0218ec12f863d0c7e140c05f84d50de10256474864111fe0b7c04a88f90baa010a04ac8fd0c72190c2c5408991f6190447f82df08f2190c4e64039807223ea021c2c900860c2a020cb7b188e325c1c68b37187621ac62784b91942144a01cc64111fe0b7c23c80390922190c4e640398082190447f803905f6022447a87f518622c5c4fa88eb03662e946238d391a32325c47c80c919e602541d884e11656148449186fb13c622245be8a9309da223c05e80a711d502f654686e1071a30ec6278b610972328465987d7017a14ec43d88f50df2190447f82df08f21eb406f882a817b12842998a0b076e33d465d8a22812b022447a80c919e621ec47c80410c8223fc01c82fb0fea30c458b89f50da62e9416f8c471a72346464b8aa30186025413080070df6088420384d3111232ec05e800710f61be432088ff05be11e4110808b06ae1a0c29280db0232214c3f189ba817b320c362888f108602f42ec863f072d02f66418b1713ea098437d88f50fea30c447581b3174a311c64b8b2b017a05a461d8b45189e1fdc5b08b7d0942322c16a8a23193a328427185268173022c1ab80b881bf15841fd40db86ae022c10483bb0a5a02c40a840c98c8200e416f88fd0c8620c2020c64111fe0b7c23c80410922190c4e64041811223d402088e900721be447580c905ea23e4053c64111fe0cd416f812908f2022c188835714921d2c053840b01b60ada064c8e9007223ac32088ff05be04a423c820901160c4447c81850b3a0d5c172890d0266277417b848d0db6102448c404191d2190447f82df11fa0dcc47c88eb04d2190447f803905be11e447e883111f20d8c47488eb03aa074c0e6815d0081031e2ec86a880830d5c17280a906dd00e632088ff05be11e401c84910c86273201cc08911ea010443d88f700721eb429286830c8223fc47c8c810df21fd45d282df188e34e468c80c70762137427089231976222436280df16c633cc47a87f5190230c46238b1713ea148437d89e316fa2a4c09a8b7b11d62db45c18a6f1876313c5b082f9019233fa063c08911ea0104679887b0072190447f88f919021fd46188b1713ea1b4c5d282df08f2311c69c8d191546022c1ab82610e961bec20384d311121b1404a8cff0c72278c5be8a93026a030c54680c71876313c5b08cbb05f1037e5c78b91045619b41b840c988f2082452483650515031e58b82610116082447581b3174a11e41c68643017a14c40ec8661032e211a061c3570116082447584790b3a277406380c3026606ac0be84ad02ca114a05ecb17165605a41cd40958c8223fc0a38639089d010632088ff05be23f41b9804109221712020c0390c820b7c47588f900820ec45bd88f70a4a022447a87ad0d06137429d8c81188e1fd45d28c31162e27d43698b630156101c26988890d8a1be40d98d391a32325c2708b2b0a4210d45be8a93026a328444980950c820b7c47c88fd11fe23ac1d8837304d10256546882b11b21b8459b839b187621ac04a81cf155608ac0f885b502aa15942b0873e812b325c28980bd19760f4a020c8ff08f223f41b98147120a0d8c094820901160d5c1728695105a0eec04a8925104e10cc097861b11860574246844d03ca2a9201cc64111fe0b7c23c80390922190c4e64039811223d40648cf31902311c3fa8ba518622c5c4fa86d3151e014437d840709a6222436288f911ee1be447581b305be190469c88ff192e00e417a8b2b0dc22d143fb8b7d152604d4650889316c60e6c31c8c3b16f6313c5b08c8b0a2632743eb8cbb19e634645168a0b076e06b467a822b15422d9a01cc8f519e6)) (q (ReplayFast.packedGroup 6 0x1bec35c86d3080e23ac3fa8c47136a005c54784fb0d8602f4142888900ee23e449983d680ef30c403b8ba50a3d01de47d88fd197623e405480cf1a3202541e040718c7223c2037c8fd084604f2018c8f900e201bc01888f50c72010a038c06f11f200c447a88f701520cd447e8639027101be31c88f0806323e403788fb11ee03f401888eb015e0ec4478403191f21734433809311e201c447e85d7080200c2038c45f06e601c2037c0fd11ee23e447d80170df2056c43d86e300de19241de898b01ae1d440b080fd11f223ac47d804911ee117c19a856b0ace08240f3807710522612037c12f19fe056c43d87f50df2311c07e88f911ee320c47d8017154602a449486d302be0824188816111d62c5c0d9806f025230c45d282831a32058c1308007016e1bec110835712a2101c2d6875109a6079c44486c502ee17645958169168a1fdc5be8089073630ec2338c8b02ce05920bbc63f072d058e47c80a911ee057c18888fb01fa056c0b088eb02520a0c68c8ba5002e01bc61881b3162e2a8c49489b5025e33fc3fa86f9188e0cd46418a8f0d4206c437d801b09f6194407587f711122df4362808916c6023c61d84671916059469c863302c61f9c1dd887082cf34e43f0863304ca111c3044165997623e467988fb0e720eec19b416190f617341aa840106ed057e31c88f0825f23dc47d80d70c86190441840b791f20cd400b812f016e284c0b640d78c7223c2038c5d70c8618aa01dc0d7041205942ec86e502be00ec038415f91f604cc41983cd073a102a0adc8fd11f60dcc47b845f0126190447886430c5503f647c893311ee0cd4043406f8df223ec47b845f081e01bc11b80fd0b3610a43a8891482ab14445a3414f8b9a00c201bc48d091602a447e847706ae162c01b8b11088a18d4461414b8d8a22420a0c8fd0702093209cc58b051210ba097c361151501ae47a8c3100d5047e3e185fe823700044dd40cd808e23c410488fd019a046647881470271033639e88f111fa04640a384770846057c0e380cc823323f4443824d0815041e318844a81fb11fc47d40df91fe23ec1b986430149037613e82810a99036e2468473041d033e3fa8c47152613b468088fb0d4a33cc69c8c3b08ce01e425a880103521adc64040c9859e23fa039c07301f902f62c3880309bd02b647d823507c20e8a053c5cb09a9028e12e8c8a806f082404580a906ae00dc07b409584120372005c00b080e2d8c2574089986223d462387f5029d01ee0ee8aaa80d730ec233404f91fe0fbc55e403f91f202a41914039943a287c5dc40178c8223e400b88ff091e00e41bf8475078d00e647c8357002e23fc24786430c7224041a4814111e20e1c1bc89490072022c23c82e1105a077c5a185db12da056c12b82d102ce119201cc8f9091e09fc39685bc8053240c0ac401d94de27cc27580c303e1005e01c80170c7223c40a588fa802f00e400e8029007e190447f8039002e17344338031092205ac47d403f847e23d2018c5630d8100a600e801711d2190447f803911f218e4014853b0c8623ec0538abc80530b242e1401d8c7223c200bc8fb003a02f401c864111fe005c47b88eb015e23e200ec0bd0072007453d88fc803b23a432088ff017a00a400e84e10c86124455e88fa803b0ec432088ff002e23dc4758039007e005c47b82fb192e320c5d28b1713ea2a340288029076221845be87a511d606cc59586e1071a1e64362888f11f602f401c864111fe005c47b8479059623e447488eb1a7208bc018801d02ca058424c88c308722af44188491000e08841cb401d91ee320c68c8cbb11f211e416582fb192e33cc421801d145a32cc650851b012a30c201fc8f511f228f4138804e806323a429d82b1019d007667982670846193400e402991f2190447f80bd00721cb402383b100e9005e05e80390052190447f803911f20d4c05e801708f20ec432181068053052c47d4017802e00a401c823f11e900ae47c8045025202b2014c0db11d214ec34188f90072005c47a82711866190447f80bd11d623ec6798029006204ec0d58133005612443218abc805723ac32088ff017a04a45d28b17151a01444fa80db11d20ec43d2886116fa1a3c29d8039100e23e41a98cbb08f206cc69c8d1909c22cac370838d18761e3c10a80c9108605dc015816100ee190c15384c0805723ac2078179005613040f482b5011100c647a840f11d2149429d86830b120fcc119843300620b041a386a3023e20aa014c8f504e20cdc1e7833b0581005e00b864111fe124405e88fb0c862af200bc0170072190447f88f906a602f423c80830ffe1af41d88107038e189a00bc8fb11d601ac06d80170a861514378802902ca0e5a014c8eb0072190447f88f9017a04a408c8479155a23ac43d86f9090226f450a80010fce055421982b30c99005e32088ff007223ac05e88f900d604640228129015a30c45b180af190218e45bd8ba51976036c58b89f51a72346464b804d1656248c290886116da2df45c1868f0d8a00a40b2807704221a7c349863d0c7e2a14360886310b233cc3aa888f108605ec61d851b19420e5c659821b098a127c5848a8f006a1b840978017007e028c08d87d4805323ac01c864111fe23e403580bd015e32040228129015a30c45d28b1713ea18e406d804d0a4221845be80df1246) (ReplayFast.packedGroup 6 0x6a447788fb034a04a4474853b11ea23e43418359008e082402680b300e506a647488f511ee20c400382210c7e0e5a039c08500e6049a0d2c8ef03f623c20a8c8f711f6117c26788fc809b23d4474853b009a16fc003822111f21a0c2ef85e1004e15dc4dd80010c4d009e4ad88e902a2146420e800108161654013834500d215620d1c8f111fe2abc164809509a1068632388f0821f32740f78b24821b343468783e3066e0fa4086810e82bf09845b68a8d11d22e0c53787250456057a055c0ab0179066e2d8838512f60dcc2c641978de22092088c03d02221d3a0c8c69b0d221d52087c10f1211063e10882cc82c72ca44768a8d11d62c5c3708162830f007c1244163966e26e40b1417d8a761a642c9863a82f7311c5be8a93038204d4537822b13b105e612e8c8a82ef2a8c54688e9126a030464e8c8b04ba0c0c24b41758b4e106a0b3c4eb092d058e54688e902c62cda0b2c90313e5058e4a386ad04f6090c3e94161988e096c283415f8fa61ab20aec4ff00e1056e51286ed06122cb43fe41558bca07fa09ec70113c501ee273807a808b011453740ed91fa23ec3528cf31a0203b464b8801112206fc09e4139827201420a9cd190aad053e3998934827b210c51680eb99e623ec47e8d010d4a03aa02ac0a900a904e64898808825f02bc20940ed818a327442180c901d903f664e81f9164903ee130891302a903b64518a2d163103ae0688b1881cf229c06886a519fd033e67a80ce81bf1a8c37540d7988e2224266868e81a3282c45240cf9416341a064cca31969031665088928183328465a40bd8da6101a05ccd390fb102de69c8460815f34e451840ad8be61a9c44c40a7854223d2021c04311e5025600680b88027004c47c405d80ba23ba049c17511ed01f616e88f880f31014229407781d623ca038c53f014d014e22488e8809f18e4479404580621b0a01bc705065900d61f882d48063014432840198032190447f402b8bee23aa00cc8f911f6005c0188019006e013c03c8491091e014c01588f90062006401b804f00f212442478053002e18fc0d3807705e623ac022807c805723d419c802b04e223ac31e863f10f61b8c03887e3006901f637c87c310f61b8c1cb854509fa20343a340798c8200dc47d84790c86273201ac63f0a061f0c47a860109f200d4161874680ef219c0a74053802e18fc25d887b0de201c402981a70b0901c631e80be80a723d419c88fb11d609542078033051e08ec00b84bb07ce26ea027c037012623f40a384770c86203a021cb170a4201442ec81e3151d00ee464868510c6125201bc63911e1006e37784030e0a1bc200cc8f9006e006c00c88f50c72010a004c7c1119a1a6c0044037803623e401d85d5006d00ee00c88f507ae23e200dc63911e1006603885f5002e00c403b81a711f21be40278491091e120400c8683047a18fc179863b00a602f200ccb630fea311c027849100e223e40578a8f01d622245d28aa31252123c03b86f906522c5c13086fb136a19443fb8b7d002e23ec01881a7012a30c454984ed09f606cc371887b0c8234e410480a9100232ec679808f1876119c03c88911086006403e801711f623e403880770062069c057804f0922123c04a8c3115461be41948b1704c226d45478651174a06cc27d808f187624a437d87f716fa311c549846700f21fd4075888909da34643208d390152006c01d838506e61f3467f8b2b016e059201dc8f9015e006c47d845f002e01c403b8031034e190469c804f0922123c04a87f5188e2a3c0758889174a2a8c49486f906522c5c13086fb136a19443fb8b7d18622a4c2768cf3197620040d984fb011e30ec23380791122210c00c87b51a3212340c280a9007633fc0b28c8d039e125c59583570c3a03b40c880ad123901f61ab808b02a601f43c1877d0e2a1c440cd8774817b005c0d38221137502de24b8548807723ec3218830803330c455186f906522c5c13089b5151e194447c8ba5036613ec0478c3b12521bec3fb8b7d188e2a4c23380791a32120447d812910f602a465d884f0d820cfc1c285d908722cac24b81cf191a328c1ea8c81066a117c00d816519fe006401d40958df21204094887b0672095420781950cd624543a8871d07560cfc1168930809f005c03b8031034e013c06882211375013e47d807111f21904054804f151e23ec03880af025201dc0738031002e19044008cf31a32025458b84fb16c623e45d281b31a7202dc4868c80816f32ec3fa8c4718622a8c49486d30d42221437d840709a622244da8b170ca21fdc5be8a9309da0224448884311f202a40478c3b08ce322c6518cb3145a282c1db8cf514460a1c0e7849706ae021c30e80ed165603140608191030e05f2057c8eb012b1be4433807711f617343b188f90eb22402027c8f9009e24b203bc071041223e405488fb11fa0dcc23b807700aa03ec037407791f623e403888fd06e611dc0a3890500ee0614057848d012902be32080df11f9025647e80a906ae022c38b80ed040607ac0ae407780e223f447d837311d6219c37c85cd00ee10942ee88f90152025203bc8eb10ce173434088fb11fa0dcc038803111f2005c49988c9119e233406480770a520cac10e80d10a4a11c4110858f0ca6238203bcaa3162a098447d807111fa11dc467837311f224cc5b18b6d1252)))) (q (q (ReplayFast.packedGroup 6 0x23f2001c64311de000c19988fb157a23c2001cc8100062a340aa85e5023e23a447b88f9174a1e94594813d16fa035c36288ed0bb223bc24881e31546123c68c8cbb188e2dec013833316c62db400e8035004603b4056814e8057311c5bd8c8111ee03b45b1805a80472a340aa8b29027a2df4640803511da2dec47888f701da2d8c051400391f223a406688eb0d12047c47e88f108ee009c138835900a2108c0a382090282011c06d813f0056008c32188fd11d2047c066802704e223c4028814711d6108c023813f11ee00ac47788fb06e6177423b8209125e0f64228800311ee141429288eb0d12015c3da88670666113402e83910b4e054202bc00311ee14944758689097e058c2d38175068a1dc411d833300ae0e3c2264023833e23ec1b98905004617740e383c9105a0c8402f81b912b900ae06688eb00a223c447e8423008e04fc104835911d21a24477802b14ea190c08f88eb07ca23a4316849111fa23c40a38423004e09c423b808d11f60dcc2ee862b00de0e441c785f311160c4c02b402b91f6190c011c8fd023e108c47883730bba0f240a38477120a1bf41048047033e036c013827111d224bc04683d90196162401181bb12ba00ac46e405180a223f408f88ef004e09c40be4051951a033458a805111d623b43108b290dc22dec5a28b8306b2009c138811f11fa23c423b88e90922123c5d2862d013a23ec477837314ea03d429f80b100ca06643218b80833323dc120858f11d223dc4778525023e124447580530e5e26ec1b4836b11bd03d607a88ec819b23e408f88fd019a23bc013827102fb145c05980b5110e2402066c11f004e05f4066819511f105f647c8199151a0554594811f092223c447e85bf11ee11dc01388e9091e09c41ac8ba502fa2a8c47d88ef06e614945b18b6d003a03d429f875f0c861134231808b09de06a20ceca8d02aa2ca409e8b7d16f623c40ce851b187a30cc2f9808e835323dc120858f147103d647488f7197632045468155165204f45d28b7d0bca1e943cc86c511e223f447d8b6311de047c1b985d91a3211dc5bd86430ed618f431f844d0a96140c23180c7034a30cc28d8c3b01da322c135808f069e12a4432861f0b1e142c07a41a5804e23a43d68536803b2dec5c1801d11e105f62ec817c83471764348867f0c75066632088ee81df03bc2444197967a2cfc0cc8780820f311c08341678ef61dfc39d41598a0601c205ec0bd02b1059662381590882058202dcc3300b6322a083c10702c1058e47b8525097e136c2d4415f88f607d20abc7dd0ee1054651c8056803b0384310801c80ff01b44e9405f91fa051c023806f00be01fa051c08f0145053e6458c331876313c284816516c103ee07d81548187030c275814e823f23bc53a88fe80db01b43bb411b8ef22e7a013c643004d023e551816316522c5c4758a8d11d2023c061804c811f2c5c5518a8d1652058c0478bae821b325c17d893482131b9c0848205021a03da013c8ef004e1ebc47f40f3852e25e418640e196f62a3458b805116da2e0c47888eb14de06d40af8531046211b205ec01f03ee2142047caa30f12059a044c1350a36007c0fb8b210719007654688e9003a023a02cc0311705009e47d88f3004e124447788cf157a18e4478404d955616040ac4045811e18842c08b170089009e01388f30c8223ba013c8f911e623bc47a88e9009a0164247802707521e6c47d88f1012a23f4418808911ed02562ec83a90c7e065a044c7ad0a4a0dcc418862b08c618f44dd858f13c9009e47488f511de009c479804d00b2123c47686f911f6022404a88e911ea23bc479805911da01ac02680bd11de23cc47686390b15025647b883111fa001c371887b023e17fc4a8864b11d604a45578783012a0e14268854110a610e41798711084d02f647e81a71375022647781fb11e101ae341853f0bc6088412f863a80b323cc47788fb157a18e4478404d91e623d401387f5188e23bc6188a8d0bca23a400b88ed165205541d486fb017a23ec026848d0916123c056819b174a34644758b1709a617643cd86e11112078c4788b7b10c22a8c23c8aaf05ca022c5be835700b223dc640874b01122e0c36281c5013a01ac64580e10c7e065a070ccbb01d9013647d88ef11e62af431c88f0804f23bc53a88f911ea23bc02688f3004e060447d80e101e6069c4dd40f391de23d401388e9009a23cc0c088fb01c21eb429288fd08ee0dcc226846308be03cc47a88ef004e23cc0c0875d137503ce39786b51375038600b8479103a23b42ec8a7b11fa18fc0cb40dd834e03840cb4059951a05544748157168a2ae455b8a210afa0452026c8ef0f3623c2013c02711ee013402c88fa809b23c4477863911e5009e01388f28097221c113402791de1ebc47b88f511de046c47b88e911ea23bc0d488f711d223d447788fb02a206944188007044206ac477804d034a23d447c88f70346176402382090bbe20a42f088e911f223ec4188007044204a44748683004e02c4261402791f6130c104804706b2037422f88e9016602d4416802709a2012c286844d03ae03ca0d1c4c311f623dc05981a2835721ec40f87e3137506a647585cd10ce23ec31c88f1106223f400386c104421bfc4dd411b91da1e6c47888fb106223f45568385155d01ce08d882c809b23bc47d81a502a2) (q (ReplayFast.packedGroup 6 0x228c05c8413015e036c5588a2d037e0144592401d9902005c47b8801151a179401a88f3030230cc269815510c22df43478027100e23a429f8aa3008e052c421840f11da0844478864316f6190429280531056128c58b8069003a05fc5b1806f051a2c940df8a2d019e289441f8af9011611e44ff811103be026c219810b012e0ad41784071869e23aa014c8f3004e006c4788641005223ea028c28d069e01ba023ca8d0bca05544308b7d11da23a428d801d069e2c5a014c8f904e203ec566400f91e618f447c801b11e223cc47480510a7602c40148047001d00a647980291376000c3f1821f0b6223b42ec854a80a323dc47988f9003626ec0008037000623cc01489bb0fc6087c2d888ed0bb2152a01bc04706b2009c13888f111d20b243138075105a15dc032882a805323ec47c801b004e09c447888f30c8200a40008acc806b2d8c0554029937623ca00dcb7b11e2005c479800311ee19044008c81174a32ec4748683151a179462380e100362cac076800b10c22df402880370bc614fc0c084bb0e0a30cc55180850b6218ec321825f11f633cc03888eb162e06cc370838d05aa26340a58029108606fc51680cf144a20fc23c866116c600d2042c8f311e2190447d8643157900de47980370b62038400188f1002e23e401388e911f618f431f89bb0de2000405f88eb032a04a42058119000e019e47884790dc621ec21c81c90de2140c459878b0e75017633d86790c7a143a01bc8fb11e223cc32086431579006e00180170dc621ec00d80370e0a13fc3c1873a806f23dc00b801b0eba26ec479401b91d223cc2ec81390b62078c001805f11f2005c00488f101c20824371887b11ee19042928683004e23ec09f8219042e086c29f8705006e0b5c27f815d003623940d1863b0c861cec063854107ba23ac034860506c21ef42498b01075e050411c808d00ba000c371887b11d223dc292868302ce206c1a683670ca9017602e85af14720c6c4e9823b158a0214093899100ce03da0a0c8f70b4e16a42d787b1099615fc208413f825e04e2046c8f1092608240138477028e046409f862b011a274c1ca8991052504fe4788003004e051c1b981710f2208b41d68398827323c409c88fa81c3000c00b86e310f623c447988f711d2149434188ed0bb20024070853f0e0a00dc16b84ff15d61cec3de813f0b62068c091864307ba2c043c1808b08f21e343be83af0ee628642d1854f0c46185432a834b09e904fe47888fb027323cc32086431579038647680e1025f23cc2ec80030b62215431e863f01d71f8c2a540e191e623c432088fb0c862af201ec1bf107e03aa011c8f10046001a00bc8f3027223e4479801711da1764001887d11d21a0c013812f01c20d4c138813f0b6229d43cd87cd0806150442681e3142e23c43f188fb08f208f4364808b0c76048c3218245143227fc44b86ab013623dc2198525034a00f4148874e827f009c47c80e104e20ec428b88f106661cb42de80b5118a0df447d41398c8223fa070c12f11e6005c47685d9000621f43d780e1027216c43cd854111e223ec3218aae827303843d788f9004e0ec4478812b002609e404c88fa81c323a4479801711da04bc3d78c47174a23e465d85d9000621f454681551652325c34185e5004e23dc64081390b621e6c3e681e3142e017c4788b7b10c21e943f188fb19e62a8c619847916fa08f45b1835701161a3c549863b0c86048c30f890f0e9628644ff889702ba026c0db8b1701c201bc136817b02ee039c06287d682731ebc1d888f111f6190c55e412f91e61c0c38289ba817b13441398a28806b2dec4788027151a00d4474409196f6132405e8090820f05942cc8106824b0a74192401d96522a34370815511da0e344a38b29151a1b840aa88ed16f623a40da838d003a016208dc28d024903ee1bd826e819b28b406740a5814a29540664029804e2a3408f8029164903ae5168a25019d039e640811f193a030451680cf023608e407d40cf819e039c05c80eb0825047e623817881770b045d480bb0449046e64088f7144a11bc07dcc4702b503ae05780db01d61a9467f897e81eb059408d8af8816f007c0fb886c812b220452840918992133404a408f811e13340484011908628b455880d1016e036c097400d801a00445d040ed8bca04e40aa40e983c224a407440eb9a26054a05bcd11016d036e688815281af30f43c740b99a3202e2062c4ed0189033626380c481971b1406240c389da2242052c4c7112100c601887f681472d143fb4095881a12e2048c40d1919023e5b08c8c80af12f40b0404580ae0112037c08f11d901ae048802680bf0254479401b8556006a02ec8e102ad016e03588f280af03ec3894051850a035a025c8f906b22562001c8ef00061904479403582ca0a9411587fa805723e44e9812a804704640254003800623bc3cd88f111fa23ec3218830800723bc001863911e500763bc87fa800723cc47788f91976000c64b8c8111fa23c4474811f006a124453d8a8d002e05542f28ba50f4a2ca409e8b7d01ae1b14476848f16c617640f18b6d154600740ce80c51a32311c47b8cf31086190401180eb0be600ac51680c313e500d608f88fd004e00d40e388f90fbe13a201ac8f9023e23f423b80271492093c01a838309d100d647e83330149000e32180030b16) (ReplayFast.packedGroup 6 0x23f423b88f3003223b42ec88f911ea1dac00e82890286001200ec8f911ea0ce4071400791ea001c3a6818a80230a240028383096d001e4798019000e15142a188ed00fe176447a863d137608fc2b4854b0a0622d2003c8f3016223f423b8d01003223b403f85d911ea23e419c8cbb00da034c6198b29174a2a8c11f81e1001e311c440801d0066022408e8289000a09e413a8383028a010430d844d0e9a122c246831508c6031c3da88fb19e61a9421a883114c204c45be8b63190212cc3478a9300ce2c5c0b48039010a01ec1848801036e325c03780070116004423480690681022647a88f90672038a03dc14b037e210c51688a3156202e406d807a810b05a45d2879b003500e60b48ba50071019e47980b100321a0402785eb0bde05bc49785f90caa19cc0f680670c25010632088f280731e6c044401d80fe23cc00c88ed11ea08fc6238b291546003c0f08d0111fa32ec47c806d01a630cc5d288eb162a18840b480a316fa1a3c5498085091612340278b7b00722634047828911f633cc352808d10622d8c6408b3705aa00740528843114602e403a80af01b62ac451681bf10020102047c8f511f20ce4071408d8c8223ca042c8f90672021a03fc8f511f20ce420b407d83220f4203dc0af00eb081c3a6841280532d8c014401f82d201144c6801e80e323cc00c8b29094a26d455188ed174a2d8c022401f964a011c00f807080e7311c61988f511e6006459488ed174a013407a407183ee25da037c08b11e6006447682110dea27fa036c8f511ee0d0c036874d010d01b6479801911da01c444188f511ee01cc2ec88f900de23fc47d8075023a01b203ac4030a82029c557406f91f223cc00c88ed0bb223d43f0847d00dd01ce47b88f50686105a038c8fd11ea23dc37b88ff11f620c447c828900d901be47a834301c501b647b88f506860ada035c80b025901a6024850112d5019e0248aee80cb022c1a8405d91f60dcc385870d047610b202dcc9d19e623ec06580c91086033201ccb7b11e22ca44758b15007205a428f4059992e320447b89350182043c3994057954626d43e540119902146c02b80cb0021015e640851b131a320447b8935018203f4395405382aa2ca447689f300a5013659488ed00a20132029c05913722c72028c9b5077d012e07c818f1339011e59280b7023500e60f08b2911da23ac58a862102d22c7201bc1bf076a032201acd0d1a1e0fac41a807a80572224347801f03ee21441714013993a004a00bc93501820c241828c9d036e005a009cb2911da2c5c00988ea801b23bc479800d0c8223fa014c11f164a007c0fb807a804f30cc083402396f623c414d8165011d006e5b18b7b121e311c47888ef036a263400d401d964a00e408f401b964a287450f81f703e6047c59281871555005e59286cd164d004e51286ed195232ac18487fd0f4e045402b400f81d21c02006c8f311de009c00188f9091e09dc006838707122dfa006c8f90006123c4804007863e0272001c8ef11e6000c32088fe80070ec400388f311d214f4001853f0de221ec02e40078026006c479800711d6173447485b10ed6097c47988e90c7e18f42e681590051001e47d88f30036004c47888f9001e009c19888e90252001c138807d0b2a003402d8072801b009c006823704e20cc4207829f0a29001e47d8027081e003c22f801b002623c447c801711d223cc341800310f6065401185e3006a00ac0038037003a1be442789510de21c6438f84d8806f23cc00988e911f2003c47888fb004e103c0ca801b006a00ac00380230bc617840018129002e00dc03389d2806f009c0ca840f08be23c419888e9108201a401b862f0242110c22284d102760e2a01bc5e30bc2000c2c784a30ece109c4dd40358c8223ca011c00310f604a4013840f08be08dc47985b10662005c474876b0c86008c014863d0c7e097c1c282210e0a2a5c050885f10822b1418d807e8057009c11b800310620dcc52f828909ae230a014c8f30b62000c01187e310a9008e43d87651091006e00d800f147a009a00ec8e90d060694035401b804e23c447c800f02560a2413c811d0006005c371887b002623a4479864100461cec1b0801b059200aa009c8ed002623ac00e88f3000623a401487e50fc608f41a7849a805323cc2d880030f9a1c14097401d801e23ec47888f9004e04ac14487af1579004e47988ed0bb223c447c800f004e0cc44748683002609c4025807d06b216c405880b3016a078c09188fb046e117c20784d101421b442a38073105a02f4292818101aa129c0928294802723cc476800310fa23a4009853f0a7a1bc402e401391da23c447c800f004e0ccc00e812b002609e404c88fa803b23cc2ec800310fa009c198801711d216c4097864300be10dc16b870509fe217c201854111f612c411b8841026604c42418275063601b4205400f91e618e4007401b91f202cc2d5400f91e623dc47c88e9004e006c007853f003a23ec07d8036803b23a4479800f0a7e23b40388cbb174a009c00d8807001e23cc01485b10bc623a4341853f11f218ec47681a303c62a8c47d8a8d0bca00d447b81811866134c0aa886116fa1a3c34d835911e2190c21b827116f6005c001864110023204023814b19e6210c00e86a30f521ec403280bb013e02cc23c84c116c6050c4878cff14de))) (q (q (ReplayFast.packedGroup 6 0xc04373806880272d8c0094017802e11d447c8357192e0264246848b001a02a465d8ba5000a003c47680ad162e26d400d8a8f165200fc47b80430e022a8c0188b7d0fea311c3a6805911121be447985d91102213442c88eb00763204172808514922d8c0e2807104a6125c16a830f023e327402d80771449005e5b1801381321d3400788ed000a33cc65d8c97007e32045d280ad162e00344da801b151e2ca447b80430e022a8c0188b7d16f2014c478880314de0b543fa8c4700b2222418c80c5108623ec0288017155628b408f801300ad006e00286f901321d34479800f11da1764440884d10b202b458b89f519e623ec475803f11ee00ec0218c81174a1fd4594800d188e01d402f879b03c623e465d88fd1a0223c45bd87a5027a2a8c05486a508ee22245be816916c6243c0da831905aa026c01f8c81174a003c59488f70132010c476874d0f3604f45be8005015a2c5c47985d903c62a8c0b488eb16f623ec02f88fd11f2220403a88f116c6243c0da82d5188e1fd44fa87a5111200340548d01091a122c65d87ad0a4a01e437c8541109a2004032801b18621a5c391895100920d5c04986c700ba10b4014409b992e29241ab80c504a6210c1878069156228b449a80778e561ccc0c8810100ed010e3a6800f165223b407680e9151e2a8c316804280cb23ec67986a500c9026647988fb0c8600d431c88f0812b00bc47940938f0a1e0c343407791e6003c47688810bb201dc4ab8340807f00fc01788f281231d341fc8540811f2e945b1804c807f23cc31c8005001e23b401f88f311f6066c4788643007100fe01f800c811b23e400788ed000a123c056408991f223cc47780890c7223c2044c08d11f6022404788f711e623bc00788ed0336190c01c88fa811f23dc4868002811b23bc01788f281130014477408581160d5c3a5404d801e013400640238312060c011405f80be001203bc8ed0bb2025201dc7ab0075016603b800c804f01640134045808a23ba014c029001901fe0ed800480fb0364002407b8126001203ac7af11fd01ce2dc800480df0b1c002406d830a0032034c8a300b2036c013c02700e9019e5b188ef001e2ca42574005800a0032013c027015d0196013807a80b7009c02d4059804e02e202bc027019d013e45088fe8083009c267403d804e05aa01cc027155d00d60138abc80671a9c47f402b804e1132003c8fb11fa11dc12383cb000d00a607f81010e11009e477864111e5009641f83c28047084c0c982d2803b044c398401984221a640124011821a0162007c00d003223ca003c4150572260436380f1083e041408188fb01ca246455280ee800b23cc002863911e1001647a88f9067200141388a9c800b01fc479801911da001c47a88f9067200142d0800f0e9a0fb2007c8f30d3217643b584310a8603aa002c8f511f20ce4002874d010d001600788f300322a8c0f088f9015223d4036807f000e004447f8c4711da21f42ec833901a630cc5948ba50ed610ac108813d16fa1a3c549801d023a0a24002847d0d82100c2a087e311f633cc0118185026212c46408027162e00e401488f3003223b403f800f003a047400385d90d8223e447a847d0fc6008c0138b1710fa100c2a0801111fe001447d8131096232040c28aa303c202a46198b29005630cc1ad8084805716ac2468084805300a4400808b08f20d5c4ff813713ed00a610888f9015223fc65d88f3003223b41f6808b08f20d5c0a18065091a042467f807a804f23cc2ec85f115d6126a011c00711f223d4479801911da176400e847d0fc6003c475802309360d3c547401d91f223d419c80e2801f23e447a8339001e1d34043400f91f223d4036807f000e004447f801d000a116408e88f300322ca4551800f03c226d462388ed10fa176465d80d318662e9423e84030a821f8c47d8cf3047a2a3c2528023026212c46408027195232ac18488010f421e9c64b853914da0c14051888916c6139c5be80451526263428d80a51086039c55583bf009e2dea013c8f5000e007408e88f3003223b403f85d910fa100c2a0801111fe23e400288fb08b211f43f1823d151e008c09884b1190233cc5948aa3001e07844da8c471976034c6198ba5004e23d4003801d023a23cc00c88ed00fe176443e84030a8201b400888ff11f2001447d845908fa1f8c11e8a8f004604c42588c81030a2ca42528cf30d820a24551800f03c202a462383391976034c6198ba50c42013c051838d16f62df401582eb131a00a428d81bf014a28b43eb80cf144a20fc1f6808b08f20d5c246844d16c6118c01a88fb026200cc0a28a610966019a01accff00f6042401a8172804f2c5c0188b7d0d1e2a4c01c814b10862d8c00f81bf145a033c512883f00e618e45bd402391e6006459484a5023a01fc4768cf3000e21f42ec854111ea23e4036801111fe0a24551800f03c226d46238cbb01a630cc5d288eb162a188402783db095200c41c68b7b16fa00ac175898d00ae02440528843004632a465587a10f4e01f2011cb29001e2c540188b7d18660bac4758c47131a02445bd88ed0c4233cc47d88ff08f21aac5b18c810046009c01e401d91f223d419c80e2802323cc00c88ed0bb223e419c88cf0fc211f4071400791e6001c32088fe800f23f447988f511f20ce4003874d119e00440b64007800e) (ReplayFast.packedGroup 5 0x23e447885d911fa01b400f8263006a01045aa83270e9a118c0a2800b06a6020c218860d09de256c00086b50eba037c0c6400b91fa005404080ff06be008c4ee80a90016083417f8307003a01aa010c02f11dd007e0308097001711d4128835305e1002600488ed001e23ba004c8f311f233cc47d85d9000626d40278b290062007c5bd88f110fa02240548ba51976002c08e84790c0e022c1ab80130e9a123424580910f9a031c24087e311de2d8c0338005002200ec04680430862017c3fa8859047e0abc14082a904fa23ac58b813d0ea62a8c3638a8f1862292417888c302d2023c5be8105077e01140048797005600e406b828d0d1e01246408135008e02940108037004a210c02b4013807a0044477400b800600c44778011153a0cd46408ba5003e013c594800b047e30c4269833d065e0d64044800500762d8c65d80a919e623ec2ec89b516f623c443e803d0c0e022c014874d091a02b4021819b0fca1f8c009843100be23ac58b813d0f6a2164551805502122a3c5be80f3009a1a3c175851b02360a3401b80a5145a1f5c02b80d10042009c06d8ab119fe29ec40b815f09de002402580490e16276c2e3404980be2a3c002804f165200c400f8b7b10fa0224231845700f6065c06e850709fe2e4433280730091013e00788ee80931be43de8746807f003c477403191e6013c00288ee8053000c18e874d155a23ca00fc8f30c7223ba00dc8ed002f003c47740138bb217a2008c09900222a1c01788f28023003c04c874d11e623b400288810df2176440f80110d320e7c2e485430a8a0c5c20e836d0ad21eca008c09516c6001400788ed0df20044483803f11ee200465d8ba5013202b458b800d136a006c5478b2900861c04551803116fa1fd4623874d00b2222437088f30bb2220442688eb1902011416a801311e602643a6800f11da00146798cbb0fea00fc47b8011100232045d280ad162e00344da801b151e2ca40218701154600c45be86e111d6011416a8c4700b2222418c80c310861be42ec8881109a23ec0d38481002e0014479800f11da026400689b51546006c54780ad162e23ac5d2804d0c722dea00bc11f006e28b402b8021039e1c74391872705ae024c48a841d0efa14743ba401391fa3404032811f003e125c6188697128e1c8c393809300f9004604c88f9091a122c65d8ba5000a003c47680ad162e00344da801b151e2ca401f80430e022a8c0188b7d0fea311c3a6805911121b844408cf311f623ac37c8c81192e0d5c00b88fd19fe004c172808b08f2181c5b1874b00460c3c02281c506320b5424b80c5164e047c4218011193a016c5168a251562)) (q (ReplayFast.packedGroup 3 0xdcc002800108661cc400388c71301001e003800c802302a4006400f91f60034475800f11e223bc0468012801f23cc31c88ee8017004447740058bb2006a001c48f001a23bc4c48010800323ec00180050e9a23e40008339010d0006477800b000a23e40008015001223f4475874d003a0dcc433800308ba0224007801111da0d64037807f0d760bb423a82510102021c5ac891b08c60b9c15d849d0eba068200ec01300050056001800511f21d3447a8339010d001600088eb002a17cc00288ee802b00fc476400b800223ac477800f000a00cc4764001804223ec04480030c8623bc0078005002218e431e88ed0012) (ReplayFast.packedGroup 2 0x23cc477802f11f223cc47780070022000c479800911fa005c47d88ed1102003c0368373000a002c006847704a20d4c01e874d091a01e4000802d00aa006427886d7038605241dc814d05720a8c08b8062800f18e44784001800623cc00488fb00161bf447e8477002e23b4440800f00da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x81004008000000800000000000000000000008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x81004008000000800000000000000000000008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x81004008000000800000000000000000000008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 179, 207, 218, 228, 235] 0x81004008000000800000000000000000000008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
