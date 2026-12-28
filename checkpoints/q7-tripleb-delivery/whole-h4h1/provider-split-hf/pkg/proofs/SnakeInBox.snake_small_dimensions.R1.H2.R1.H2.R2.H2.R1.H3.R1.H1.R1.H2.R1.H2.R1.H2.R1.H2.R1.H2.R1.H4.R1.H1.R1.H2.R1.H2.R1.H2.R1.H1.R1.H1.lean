import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c437851) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1111f7)) (.fork (leaf 0x10f1a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb4561234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043e841) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x123896)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c629c51883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x11318f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e434859) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2944682d) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x121812)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc8589310)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb8569236)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc56831) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124898)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 6 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d639c718a3)) (.fork (leaf 0x16228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122894)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109147) (leaf 0x5b036)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc157b2f4)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba35469895)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6565234)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd5da4246)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x4e01c)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbf57723a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x114a27)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10e1a1) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xca58d240)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba56d236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c457891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3446784f)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb255d2b8)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x72064)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10e1dd)) (.fork (leaf 0x19a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdf5b724c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10815d) (leaf 0x11f88e)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c436869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da39452865)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb5563234)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043c841) (leaf 0x107607262))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd4da2246)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 4 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d6394718c3)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcd593242)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114621440))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x120890)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646b859)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e2844f81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd85a9248)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb155b2b4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a81d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd159b244)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x6a054)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x114197) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e88c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12689c)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1101df)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11b806)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd65a5348)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be35c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee15c1b817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x105147) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc05792f0)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4781f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac3284d) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x11018f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc70881)) (.fork (leaf 0x1131a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646a859)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b23542c855)) (.fork (leaf 0x1e22c457891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da39471865)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb355f2bc)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda19416825)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd2d9e33a)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10615d) (leaf 0x11f80e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb4d62234)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd45a1246)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422744d88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121892)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbdd742e6)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b448831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023846f8d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x120810)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd7da8248)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c71863)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb0d5a2b2)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f42e83d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2544681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x111197) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e80c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12681c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446684d)) (.fork (leaf 0xd618c2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb6d66234)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd5da4346)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xced96242)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x101147) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbfd782ee)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19626c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d452895) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1de39c678c7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xcad8e240)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc78881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c457831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c4784f)) (.fork (leaf 0x10a16f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13625c49883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3783f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140850))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x73066)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644b889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2dc53837) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc658523e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x1161b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x20220438841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd55a3246)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xcdd94242)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x87)) (.fork (leaf 0x1622a452889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d88a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61dc39833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16a2744a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc54831) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2844f81f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e639c718a3)) (.fork (leaf 0x13625449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6d05a)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x115197) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1141df)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc7d8830e)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb7d68236)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1c23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x124818)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac738e3)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c63857)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122814)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x107147) (leaf 0x5a034)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a875)) (.fork (leaf 0x15629c51883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x11218f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11219b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xcbd9031e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbcd722e2)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x142854))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x10e1a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11a804)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043f841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd219431825) (leaf 0x123816)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc4581300)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xdfdb836e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116e4ee84538fda26b2227c2a709450a262358a7c85070a241418276811302242ac8a74810b020c0428a0f14e9112e143862d0c49111e53686510d7d1116143862d0cfa1892221c333065e09ea0ddc1bb14d9110639a8438887f213458d8850887b24d449b82788873217442b827c885f1fec4ea8848884313ec42e8828882f231420b441d94ee0dd41ad441b84ba226420bc8c904f9021604286f28823048c092827a881f29c424880a10419101e2488466880321ec43f827884bb29d444a825d11310b7e04180f485bb0b7416f827a87fb3c6479442eb85d6355a1fbc2eb1aa90fd61758d5287db0bac6a843e385d6353a086c10d18d50f460868c68879f043463343c1821a31921d5c10d18c50ab61568c5c87530ab462d43a7855a31621d2c2ad18ad0e861568c54855f0abc61f4389855e30f21c2c2af18750e0e1578c3887030abc61b437785f62f621b9c2fb17ad0dbe17d8bd486d30bec5e9436785b62eda176c2ed174d0d5e1768ba485df0bbc5cc42fd85de2e5a159cb8905fa0acc5bd435185fa2dda1a4ca670a310d1e531850284d32994134431f94f628bc18ec7d512d10c6e051839b02290c6653b839306b10c5e53686c915e61b1a18ac64b0d8d0c4e36686330d550c46300860315110bce6b487d71ad50bae6a580011a990ba66208639188506de0db8a6c80570454015811a85ab020c03e42b1927224ec13c42af98660a1c61a42ad98a2314c0afc15f0cae29ea0afca6d02be29c432c8a7a8557310455f8c42821b317c14a8c60820b0414604400b8016306460482ab00160be417d8c19021a2f245ec8beb0016306c6008bf485572f7455b8bde821b30245df8aab1781002e188810d05f62f6c17c8bcd05e62ef41768bad055e0ab415882d505d20aac0058f271e4a2cf2005c00b16950aae1558b5885d30ba45b142d585aa2dc2158c2b117010ab61568b90855f0bac5cf410d85f60be416d82ed05de2fbc5f88bdd17be2f645e48bcb177e2ee45d38b99021a0acc1578b7916f62dd45b4816516cd04365c4810d17050c466028bf485fb0bf45b2827f16cd0bf61578b6885f72f3c1488bd085f30b6c1798bba85b70be417d82db05660abc5c58b8d170a2de45bd8b7516d2058c5b342fb85de2e6a17cc2ed17510bce17982ef05d62e72179c2ed17550bbe5c9800317290bb65d0828117450bae15682db171d0ab615882ad16fd0ac616a82b116dd0b5617482d516c10ba617482eb1e4a3c8c59d42eb80162d22174c2ab16ad0b6e15682b316f90ab615882ad16d90ac616a82b116bd0b5616a82db1e463c8459c42db80162d1a16ac2ab16a90ace15682af16d50ab615882ad16b90ac615882b31e423c7c59b42b380162d12158c2ab16a50abe1568b5b055e0ac478e8f1b16650ac60058b40855f0aac5a742ad855a0abc78f8f1d16690abe0058b42855b2d44155ca651699002e5308b3e80130024575800a85530024574800a854f0024573800a854b0024572800a8537002456f800a800f0024567800a800b001454c8006852b001454b80068523001454a8006800700145498006800300045488002850f0004547800285030004546800284ff0004545800284fb299c5318a8484f729945308a8284f3298c5338a8084ef29845328a7e84eb002c52f800884e7002c52e800884df002c52d800884db002c52c800884cf27ac005425d8fc2001a121c7dd000d09063ed8006847f1f64003423d8f56000a11cc7a7000508de3d28002846b1e8c001421b8ce2001a10bc66f000d08563368006841719ac00342098cd2001a102c665000d0806331800683fb198400341fb8cbe001a0fcc623000507c6310800283c3162400341dd8b06001a0edc581000d07562be800683a315ec00341cf8a7e000a0e1c53d000506c629d8002835f14e400141878a6e000a0c2c535000d05d6297800682e714b400341718a52001a0b7c527000d05b6292800682d7148c003416989d2000a0b3c4e500050596271800282c713840014161800e137c0024159800e1374002414b800e136c0024149800e13640024147800e135c0024145800e135400241438006134c000413b8006134400041398006133c00041378006133400041318006132c000411180061324000410f8012131c00541078012131400541038012130c00540f38012130400540f1801212fc00540ef89760022076c4b7001103a6250800881cb127c00440e3893a002206fc49b0011036e223800881ab111400440d388820022068c43f001102d621e800881670a0400240b184fa0012057c27b000902b613c8004815709dc00240a984ea0012053c2730009023e121800080f708fc0004079847a000203bc171000901d60b7800480e305b4002406f82d60012036c169000901ae0b2800480d3058c002406782960002032c1430001018e05a800480c302cc002405f8162001202ec0ad000901560558004809702a40024047814e0012022c079000100de0388004806301bc002402f80da0012016c06b000900ae0338004805300c40004027805e0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf861f08a7887af0f5c53c43dd87ba29e21edc3db14f10f7e1ef8a7888930a9422441b9837229b20c9c19314d506360c68a6a80e7000c0394189831229aa0c7c18f14d506460c88a6a8c4b0a1c3124211842229c2109c21314e1083e1078a708477001c11d4659929e29e232bc95114f1193e3548a6a8c8b1a8c53546438d5629aa320c6a514d518fe4a98a788c7b0aa4527462f93fe29f2315ca0314f9189e0048a568c4727ec53e46218eae29ca30fc6f314dd18764a48a788c37280453e450193fa29f2234c46914f912f61408540870b1d3c539436f801212f2177ca791392152c29d40438086140453540bd870a02f46138c1f183a04ac53440c3818629da05ec36f14d22fd45fc82ef17ba02f45ef461994e61d4458887548317062c535461794fa28c42ab4615818e031413b461394da056c0e281c08c2308ac02981148c1f328c3688ca48c1b110c186447588ea29e2305c3b304ed182646d88e11511181e4eb860393622c844d445b78b6e2e1a23ec47d1dd9180623e8eea86df0dbc60945ab8b562eca2d1c5a3178517e653880a3045608322fbca750f7a23bc44a44ed935226b4292880d09d917d63608a6c8be729bc39186f68be33b1c4ec8ec885c336ec1708dbc8bdf0a442a988e50b1517a667a872719ed175e70488cb1c151756015827a8ba71b7c0f3827d0ba3001413d45cd9a6208cc69745cb9a06341467a8cf719d22b3467045c59b76217c6de45c391ba2a222e0c71114e10d6653b835915620d8a2dfc7830e9d16f62a988ef0b2b10e42ca827c837f06fc53645bb9412281c54445b986be2b541ac450593ba145c4d44373918e230c544436794f2095423d83d8865b10cc0bd841485f719f4342827885f3292c282423394e608cc3c38a6c85b729b432a8532855f1a5434b8278855b09fc27642ab8d221a2413c411f8fda26e4416408f94de1bec58286f680cf019c0478276821b29c432687210e29041608c8aa9023d0406198832d150d002e15585b9021a0ab41768c4f055e0dcc1b3800b05b60be417d8c2f183a30c45ee8bf502022f7460e8baf019229a2080cbb7179604145ee8c1d02022efa082cbd9178e2f5c5f68c01020a30521b3c36717ce2fd45fe437397ea0dcc6008c17001630c22dcc5a918f10aae6468c8b0b7231ec1558c7c8b730bb462583a907a20e262d48c7685db0e242dc836f182e0bb41b98c028b7330b41b78c11181230ac60f8abb18390dbe1768bfd17e90bbe1598be285db0acc1b38be885670dbc2dc85bb05da0bbc2db82b28b7716ac5da45b98b462f122dbcb8300b62e122dacd3d000e34fa2d9cd77000a35e22d8cd850fe2361a2d7ce45073e390a25ccebd13823afa23ec47d1dd2152c773447d94f212e4774847d1dcd12e625c8a7c8b5b3c241548f0a86ef3c440048f1286e70d9c5f683770b460be45e4436786e616b42d583668b5b168c5e345ab975e29bc5d8808914d116a66368a730d3231ba179c2f314f508361068a708b4f18dc37945a594e219543be87188b472efc0528bc08b4336d46e48dcb1b7636f46d78adb1b4d117e53886550efa117a2cbc29104f516563db882c8b2723ac4738a888b2311f44f9846e8b1f1c8c39084388b0b2124429850d0b0a09f44318a888b0b21842c2458d93622c8c4d545898df229ba2c3ce9b07d23a722c2c86704f9160e53a8a6f0aa61bca2c0c7ed137226ba2bfc2e70e6e124a2bec89314e915ee0f48a868af329b429981fd0d850b9e39d873f08710b9617382e504f515de04d827a8ae333d467b874314dd15667048e0b09ea238c53a455794fa27ec5938a028aab26ac58989b288fb11f42a58a7888db11b453e455194fa28bc49689fa81570c8405583248a9f1a9c535454b943e29ba2a4c7610ece29a4535804101ed145e3fb87f904f1016e28b805b14d9150e1dd83b904ed14fe44a8a748a7b11ec1d784708a77252c53c45399d3625fc74e41e591be239413e40d38006079406980728a6f1b64544453593721fcc4d545338d7e29b2298c43d12d114be77784971de100d601a8a6889733b9c77484b9142229d2296c65514f514ae539877f0ea914a656081bc8a4f126c4fd4525926224bc13c4523995232f228fc5610e2d146644e8a748a171f544f184788a070fbc54344ff92da2c6c4b844fd8c5e189227cced1054a3b4a27ace09066a382a279ce9b1d3a262c4c6827c89df09f4275c7b7113913a6553811889cf19e44d744e59bba37c2271c67913ba1fb44d644e19ca20a6c72944df93ba26d226acef309a913763de8a7889b70d6453b44d98e3629c226bc3af08d112c62588efc89ab12c477d44c1898229d2269c97912ee2a22268ca2b14462a22267c47b08dd13264b78a7a84af095c26444cd8e421c6a265ca2b0f12295a264c7c114f1131e53d896b166225ba251c4a314e1131623d846a89870d6c53b44a194721282260c30715a20c2225fc9dd135912ee5368433037512e677384851dd112de4298af310a112ce4128b1f104512c677b82a71df1128e51884a18caa1c4224dc8870935127e49689b2893b26b43408a72863f29ec496831e8937221413c41c1838229b224cc35914ed124e42c885b1511123e3eb8a7a86bb0d7453b447f87ba2b441ef447990962c7c42444758f7a282c4a5441b883629d222fca7114621c4222ec9bf0cf2) (ReplayFast.packedGroup 6 0x1e8e01c80c102f200ca3d0c15303211e7e53e849108ce1e760f681eb04ed1e6e12782448f3308cc1c247978ef61d743354795838a0724221479382fa0e123c8c2250cd51e3e126878b84ee053c1db81eb0f0f057432f477583122b0c0c54773838a072413d454b8d0226fc2c644858a96121453c476f94d600fc0e4818e8edb166425e437f86fe23bc53a476b853a0a7c13b4769925224ac13c47638f9e1a3a3afce171c3213d46fe8ddf1bd11d6653986770ec2188207eca6901fa2a8c07b47579d3e16aa3a7ce751d150fd67328e3907e91be67078e2287c70f8c6ff46f79bca37fa37acde51bf11bce6e08dd48de30bcc6d546ed9b2e36aa2dacd971b6116c62da85b08dd733ec68746e399f63452364c57319c91b1e6678ce48d8b333c67545218a4232f21c0c38119351b0e6408c9a8c770e0464a45d3990232522d7c5af1d421be474445af8b5e1be474645af8b5e174c37b8e668b5f16bc73b45d38ba60fd437a8e3a8ba717343798e248b9b16cc3788e108b670f8c3768dfa87c70f8c3758de687c70e9c3718dd6874f0da42e68dc286d30bcc2d98dac85e70bcc1b483a707c63582179c2f31b310da62e183690d92349a2e1c5ad0d8e34422d6c5a90d8a33f22d4c5730d86339a2b9c5730c7633422b9c5210b8632fa290c3ab0b5232aa1d5c3810756325a16ac28105a90e061d083811905147636b81df0ba513e6539868b0f06166c3a744b993d21482257ca430ae50e8e526851c86a3292c47c4271874609c212dc4af04b50236257808c85670acc60683510b5a30921d0c2b3074213e4607447d897211f2382c4b90e091c0638087048eab3a6475647539d2e3ab23a8ce991d551d2674b8eaa8e8f39b474147459cda3a023a1ce2f0b451cfe7038e1c8e77381470e47379c0e386a39ace051c351cc66ee8df28e5b36dc6e6472b9b723732394cdb91b9d1c6e1f68da285d7346c17547199a3a0baa38bccf31a0d1c566788d068e2733cc6844711998a336a385ccc719b9002e0058cb68e13002c65a42b38e120acc5f2470997c22fea1bbcf0106ed0f4677f837687533c0478243899dfe3c1205ec0bd193d0d5e05e8c9c801702f40058ca085db0d5c64240bd8e120e241e883a9017a0bb4626470986ae3222383c357190d0dde781837689633bd4258447d9dca11f2382cee308f9180677086008e073b7c30044b99d7612e2380ceb9097116de75b85b68dff3ad42db45ab9d6616aa37dceb10b551be673985af8dee398a2d1ce410b450fde71f83f689c338f427085af1c9513862708e588def1bd437b8e370b5e391a37bc4e11ca91bd671086f39c1a1bc66fb86ed9bc61bae6e986e39b7e17366d485b385e636521f6cd6707d90f3e6b283ce8783358c1e045b19abe0e9a179c3e30b6216cc6ae82f31ad916ce2d98d7a8b6316c46c442eb9a5a0baa1d2cd2b07490e0e69483828b6b34941b443e38d920f8c2da8d230b9a34ca2dac5b51a811b2668686c799f21b1667186c3999a18ee65d85c3994e16a664983ab870231fa1d0cc2306a10e062d685a907560e846228c21070116a62d48c708b5b302c27ccbe117ed0bf65ba82fc87fb2dcc17e437787fa0ddc2d68f0e86ef0ddc78b43fd87fa13e42d68f0c89f30ddc78a44b989f23b3c25c8ec489f313e476c45b78b6e3b3425c8ec28b6f13e476b45ab8b563b2c25c8ec08b5713e476a45a38b4616bc72745a389c239721fbc3f70b5e39321fbc4e11cb50fd61fa85af1c910fd62708e5687db0fb41fa82f31ae90fd62d98d8287db16c46c843cf879e0fb41798d7287db16cc6c043cf8b62363a1e0c3c1079e0bcc6b843cf8b6635fa1e0c5b11b190e9e1d383c105e635ba1e0c5b31af90e9e2d88d8a85d70bac1d385cd1a750e9e2da8d48874b0fdc1d285cd1a710e962da8d4687070fd41c185cd1a6d0e0e2da8d4486d30fb41b485cd1a690da62da8d4286af0d5c1e780bd18920e9a1abc5a918e90d461a883c1074a0e0c62343518b5231ca17ec3690b4616ac1ab82fd06a216da29bc63b14dd060e46388c30a6e105a0a6c287030605740a645479c12382c2ac85c28a830a042a385408d8329dc1c985b88d7f26fc2294397872e0d7a03ec281016e027403e44c5898a29f227ec28709f91af614080a100f91aee14d88db12311ae6140808300f9132e53b890501760d82004c00909951276256849c86270c4c53546b786522aa419146b394de1bec57c86f888d711ac53e44e989d2047223fc47f14f11abe3618a6c88cf119c53e446f88de29f2356c71914e11aae38a8a708d531bdc53746a78dea29ba352c6fb14dd1a8e38b8a708d3b001c3ce469b8d8a29b234cc6c714d91a463568a6a86070c0c53a468f80021eb2344c2a513e11a164a68a788d0725ac53d467d92e629ea33ac96d14f50a9e1538a488ce700143f4467192d229ea25ac97114f50aa615484b481f303e4534436386c629da337c36114ed19b61af8a768cd71d5453946698ea229ca2c5c2910b15199e44d8a748ccb225c53a4245800209122b6c0a514ce15b22b7c0a514ce15ba331c89914e9198614d891887b30f6453c465f850e0532182c30514e90c1e1838a7486170c2c53a43ad85360eb2184c30914e9197614a86728cb70a0403e40fd81fa29a207ac0f514d103de07b8a6881f703ec534403384fe00ca0dec1bd14d9))) (q (q (ReplayFast.packedGroup 6 0x17c437d44e190d61382383c2e90e0d16c643485b085e70ba4434886f05e636c21e0c869078116b6174886f0b5a34521e7c869079d1c6e434871a86af0ba41ab498f85d20bb21c0c86f05d20e0205ec2e901790da6174886910de0da2378c86f05d221a437846c985d221bc36445a985d221bc2d445b390de21a417485b2874f21bc1748869074e37524c2c86f05d218ea2e1c2e910de170a4bfc86f05d216b4687497585d221bc29043ab85d221bc1d543a185d221bc1d042b385d221bc159457385d221bc2b98cea8e23002c388470b80161c2a1f1c2e910d221bc1f147018be21c0223ec5f108f91c162f887048b6f17c42db46ff8be21bfa3a3c9150e8d1d1648a874487ef21ac1fb45a390d638c42d14973922a39a23dfc9151cd5095e3df825714e925c653984f90f061a3413c8599070900be0c5802f032116fe2df8a7292df172c6648cd28e7b1d0439e827c81f729ec13e87a90f96132207cc0fb153603e2332c7d11109198e3328b150cc525b6440888304f118be505862e92d702ec08d496994ea110c260495d934a19a219cc33906822a1a4a9c9d714f502260448a6e92a30a2c1478276929f29dc1b8835e929b29c451886550d59252e53a8371098116e62dc8a76929329d46f084f511a1251e43782e90756148c290860f19210d8653b837106c125162f88e9511c21d5438286ff128712c438184d51225250653b839f072e0d8c49fc0bf0ed524ee53d89d50ce21f4449c43fd8efe0ff249cc7ef12570abc4d447ef8fd61fbc13c49298fda26ba493ca77051a24961ba835a92330e3c1904911937226ca384c76114dd002e17487091232323c48b8911001524661ab800a922f22f463d49159cbe1f6c73042e9988224546208c43122e0ba4537491782aa29aa48aca790a6e310a2f8c5f114f521be17e8a6890d321a44378a7490d721ac53449139e0e0dda488c2ed0179243e3078c7c8f4307143d0481b90ba206a486c8bf0fc609ea485c84f0af210e23e3ca31125a28123d7c7af0f8e1a3a482cc1f02563072121c24309691ece3d9853a907320e453648fd84f2149432984448a9f153c538483f807200ca024c83f14ed00d601a8049006523e64ee85151091082630f82090d5102563e8827880ff025403f4243848619c247ac4870bfb11cc23845fb8bfa17ec54448f394ee0a5c478c38f06b123b603b827a90a310e442848359bb237bc70088348d9b1b34538462f923a18ba366ca3108911a4653586cd0c660c4c57786908127024c03f48e99d2a1d5441788e19d523a1474748d79d1e3a8a0eccca303b23292397ccf50e5e33da46ac60f1922174a227c481089d234e53787230aa62332468cde9119f37f470948cd94de1a9c58186a88a3f29c421c858f0a3d0ff62b285c085672fd415942fd87fa010c17e48c19b3636ba45fca75010e0ccc26048bd9946073465248b59c120d14705481394d609ec3b9803d0fc91b8642e88128c8729ac31986e10c8522a673c8e8e84b329d43df8a6104b1218e4318a6c914b0e241e8486194da0b6c32a8860913b328c36f8ca49137332c669421594da29c43248699042a136244cca6d14e2192435682150d31225e1c98895823a02ac208489392722212399ccf50e6633da0f2ce0903ca382a448c8050a7d222e4df89aa83bb14640ee853e910b1ec4347487985320a4c13b4877909a2c6442748758a1a2132439c2010436131a271c9bf09c521c665186d7194921be6ac82571ab521ae719837f1c6921a66ac87bf1ab5219e67a873d19ed218e32a89d705b621860b78698906b1cfc3af87431c561d141fb883490971c7c425485184fa16543db8aef10551fe646f84ea889329c439087f8823f1ef408f41418822048209ecc1f183a04f40a0827a83af075c224484b8e4a2a22422ce011c2d01fe03f865a90870a0413b405780ae1e8a420c0d1150d1f2621c827d0f92214a41fc371098520f632081730c8520e64eb82da906b1d24735882f1cfa3a4c7534833872a0d62418c7d513aa214a417c7010dfe12c4381838909aa0f42416c72304f919e64df867913ae26b2413ca770cda2b5c261482399a633a2409c8131632206e28789dd109d20564138b151051204e28789dd109912f62a684bc8a17145428541fb83f61aca2a7c7230ac61a8a0c2c4fb104e06142a744f189e20ab2408ca710c921c84356480b8436081435644ef937205d63de882502ea20b220dca750836105c2a984ee900f29e44dc891b0cad0cb620f832c9007153435342ef94f21ef431b82ee900317e40af8670890b28842428a7483b7187c0ed85888caf29e43d486568fff10fc53d45618ac229c23fec0bf018209da3fdc1ed03d61daa3fcc64d0d591fa64e687e7936e26ca3d3c47b0f4d1f96535818d157a064a3f1ca7504a60cbc18547e194da278c16d468b8d161a1c13c47df82fe09da3eec39301760d9227fc4ff14f519fe33f867b04f11f6e4998a7a8fb31a344ee89a889fb19ec27e44cd94e2193426647d784fa10e43e588528caf29e431f86570f7218d413e47cf923e248413c47c58f661a3a3e1c7610d021d6a3e0ca750aa61aa40f086628ac3158439187ad89b22c2435147ab8922125c31147a992f625f413e45418ab61502294ca6d0a5206ea3d3c4850a01182e1d8860a8f4b29d43ca8773010e1302125c24b0489) (ReplayFast.packedGroup 6 0x2c8658d8c09120a0eaa58fc4910bf12c761d08b1b97ba030c5ef4acd99aa33a45664b178ee236ca26bc47b075e135c565846e962b29dc1b88b13817619b2588c4ad14ed2c3e3f987f504f12c2e13b8b0781420c82581ca79137218fa57fcae108d92bf634a862493230cfc46f899095ef010c020882a95eb29a40928ae495df0e0c67f8d1293cb36ec4f28dbc95db053c4a84a9d94a639e21d2c14f07b1017e181805f06150e0e3df838285d71efc3898cef05d6340c38d8d170e5a0e9427287710e6a36cc3a18dc90e92376c54e882e8b631efc2d84aeb8f7e0e9238cc7bf0e312ba63df82ea86d31efc1b446f18f7e1bc21d3c7bf074d26464c8827a84c309841224ae7925a27544d94521864a0c8c1cf848f10a5031e7428a7b09c23a4c29087551cf220bc73885391d4d00ce063805300652b96534803d01f92b7e19480550641244e6f48e030e7e1d0c3a487010962244c26a87030dfe3a9c7498a1715062b7670b875f15b7175c6fa489b9a06172c2f4889a95af01640824ad58872165427d8814927b270449e87db07b11cf639e8a6e95a729b432586d30d312266538821515f62262433c86714dd2b3e53685150f0615e2436cdbb10da36f2566cd0119921b1a564ca7b0ce22cac3414ac59d463a9429c8e710e9d2afe74d8e9d131a19ea106c3d902ab0554537406b842601ac106407180e20f8255dc2250c3d2ae63ae87790c41235e73c88d6956f194c3124ab3890a11ec3154ab181460e4c1904a2794e2289c39286aa8f7f34841128d1e817b1efc05e8aaf193102f605e8cb0955f328c6528c911592323a33dce9b0cf63a72555c9d514f5012625680488c3b29e431b87bd0c0b1874595853a8bff17fc302827c95531214226862a86cb0d941bc836b150d0b7e53482770ffa0b7a510ca2105a92a9e2cc859b04f12a960e581c7150d2a8e4918a04953f26cc58789a880570e4c0154a9d9bda3a9c7008e931c2e2a0c50b4a9998fa1b0c5358cad195e22f464785d2952f28dc3134a9594da0aac2994a6194da14545304a9394a62a467098e150bae37d437a4a6794f619544eb867094c329b43c682da8e2f1dfc1c247138e2e1c4c67a8cf719da33845668cde8e8f09941c783208e8b030c33445d5872602ac2ea45a38b461d1a1e0c5a30e890e0e1c183c086af0d5c65847bf817a32ca3a3c7bf0e8d13863df8e7e87db13847078e28879f0f3c43483ed1b4925ce1e78da08ee30f3c6cf44e189c225ca1fbce2d07ed1b6627a8a7503ca1b7436c8546844b1dc41128a688ee329ac3b88a6e94bf051c5334a3f827228fa3e0c7c114dd1fae43e8a5e863b0c7453d47a18f4229aa332c7eb0cc924ce53b838f050a19ba449c7f311251e5e3cb8a728edb15343b644cf925a29f448d8933099e29e247ec14311f920fe029883e93cb2194172886d132119ee1f989e48cc7198c53a43fd87fa29c22adc62d0cf618922a2c55b0a8a1db2045c08914c2022a361c7070d85025e04b811a951f1ef44dc8824951b283c30d4a8b848a09da542c543048918be53e887d145e18ba541ce2b07ed2a0628a853294cf299c53c4a7f90fa29f2533c7a90c6a1a12532c6310c49298e4968a7c8c7b286c31e4a5f941e281a52ec3b5076e09da47ec139026223f2061c0c314d1296e08d8a9f02391d0e3a18744907f02e40bc883e94b314e453d4a57875625d429188bd191d29567098a5392e6389c2704a518efe1d6a527cdbb15b636f237cc6f907e929363be862094972a1c21681cb0375292634a89311351291e3f689c1136529163ea842e94871a8c58386aa890b1214537431d93aa0c7207cc0f914d129064eb82ab135128fe20084bc947b29c466f85e90e6733a467f43a194d22fd41d0469b94da192c4f185f516221a6a250c4a114e1172e68285cb19be33a229ec4910a791cbe397873304f9140e74d8e9d0b0e140a4e6ccf50e7a33da31cc43d139905560aa863914d528b604f865a944302dc05c827693cb0fc453d827b1316279250fce171d4e38ac74983f7142f1efc73e4a138146280a4e3c765138e18f2508ca7504a60c1208bc115155e045a503ca331409280e1928ad306450c1653a830b15460c12500c77f0b8127fe051832493fb013c2744089811229a24fdca0f140927c65188a0493df23943d489ed80060cfc13d49eb941e187a4f4c0a50146117a4f2c00304f9277e052845e8fa71f4c34749db941a28124ecca6d037a2a7c0df49cf937e26d23d9c2330efa273c538476994f209e43b487b28ecf1d9c53949cf814608324e6ca2f14092716018802d031d186630c866b046607023b3c77d0eb105465378151029e271207bca690ec21d9c535803d01ed271630f8a0d14f126ee5358155031d14de3b08767031905560aa853714f126c64d1802b015609ea4d7c5c51b89188e51886229347048c04c811a80bb03d402e80f6933f328c65281df03ce09ea4cec39b01460c82036c18b00da06324cdc12702522a1a4c9c0b304f51ae605086b889af29f423d84d6874324141d04991852a09f2474ca7706c22b644a7463b84ae1fbc34745218be223a217ec2e9191e29a417e8bf50c7629b4291890f0a4120d62f8886b122a372c6ed8dc510690bb61748c9114da29ac63e88bd05da3264656482f8be220ba3a1c86b0e850fd648a886b07e91d5e2f887568df7)) (q (ReplayFast.packedGroup 6 0x33525fec6ed17fa39e2134c0ab0642123c1344c0d888209da605c603180f24f44d64c058f062a02601c5230d8d3006221857697ff382470588b513212d865b08a7c89ff19344c684fe97fb1bcc4528a5297f7180426a4bf99b3a36ba4c8c8e513212fde3638b4097e7294c6cd8e131b5e37f45f8cdc516fe37a236fca0b0dbd2fbe2688a0496071ef45814bed8f5213225f5cca3194a267c14886d697d337d4676889b1a2e2bac3b88ce919fe1cac6d98d131b920e0c5bc8d9b0e6220be6d7882e97cf028413b4b6999aa2da25efc07717bd2da666f8a3d19d22da25f2cdf51bde2f6a2bbc329064a098c2bb4be39a260e0a5f0c52319aa33a25efc32915be264a5eec26506412f6e700873f0ebe1d0c5418749142e3a4c5eccea70dfe250a5ebc27717ab09941224911923624422e1c5c30b610316062809f02292f4e1f883f304f5160648d858097a328ec2478320979f246c4ea8910979b1f6c2c08a789633105c3e4827d08722c643db867286b70d6c53b4bcb8f7a282c0ee4bc994ee02ec4934bc78a1e1aba452cdeb1bfa2a444528e12848329e43ee837906d60e4c05d8a6b107e0e9c1208aa5133608a4110819114b6268c3d08813029e027c5e2c26104ed2f0e051822b0922296c4d880e101ba01b25e0c221031929963298a64977f026452d4bbd954e09e428882ac977724b44e74bb9925e19925dbc6a90d4e08944a249cf8d02273a5cdc7bd13722e6a5dac14f01c621044cd864784520462283c50714f118a6314864715f911060f58b4e85cf0b9c2204507943a201a1d1c3a30a0d2ece50787c69763028c08b4baf84660e125d6c11500b6212424787d506412eae5348405080629dc1c983589753286c50a8a88859f0b3c1224ba781c203740c64ba5954e16fa5d1c2790acf159c3b642e18de20da437982e11b252e861bc8a86973f24b451789fa97032e0453c4b9d82a610425cdc63512a91ec637686f286cb1ec43e9424187260e9c1b2423f848208fc28c4b9990ca244a5cbc8c90cc52e5653e8a0f0a012e4e1198532972310442744b8f8a2e2dc226bc4d714f9169e5378a1d0b4d2d4e67a8b5319ed1f063e0827c8b6729cc340866885d30ba42d98df50bae1be2381ce851cf621bc7478702971b29ec518894697170dd43ee49cf8fda273a381cea90e0504b61f083dd090a04b239cc73915112e263de857c96eb2c245ba47b5991e1ed45364b8189de201a106c7d504191ed64c28b808ec71ed43b14b8796a609ea269c90911fe134a5c2c8b504f60cfe704833f1c152e0e4dc87ed13692e06291890f07e9241e483862696eb05240ac8b7293db382470588b513da079236fc7bd0a7d1b5e36b86df04f92dce53d87a90cfa13fc3e5864d04f92dae47f884c96372dd413e45fd891217f2562c6f10de5295e704833b1c15260e4c189891511251e53d8b7304f125160aa8190922b23644254913909e2bc442948a589ea377a381c5b70e0a1c0c25884d5114917d60b985f490df29ec7428e8f158921ae38184d490d311cc23b8a868f7f2dac53b45cd96aa29ea1d0cb1b074114be2978912818f14bc06343f599722c6c52b42e99ba22c6c65c87bf07ea21a443782e90b9a388a175cdd10a5e0baa41ac52f128920be6e8852f10690bf658d8cb905f917c665c8b1b128d16be297882e8b57374465c8b1b0f7e17c4174891510d621a443785af0b551bce6e886f285e732e458d87bf05e516b658d8cb90b591cc66e8873089cb3744272438196360e02378cb1b19721bc2364cb1b19721b222d4cb1b197216a22d9cdd119722c6c3df85b2930b2c6c4c245c3963632e42e1497f963632e44bf4975963632e44ba43ab96360eaa159cb1b0565148e65c85228ae732e458d85728e2332e4388400b9972002c6628cdc87c7374465c8b1b0f7e0f8a258c52f0961135629784d496ff37446ec4b7d9972330a5bdccb919812de66e88dda89bf1a344dc89230fda137a5bbc2af13692dd63e587d715e2213a5b9c5250ca619c25b8c9030a22212201dc08f00752dbe53e8473090e11ba2bfc7d50cf911062bf844109252db653e846f159611a255ac4c3156a0d8a416c7211059299e0a7865e841b28e4533403b8d521acc242820c806700ec019412d82aa187a04bc227025a025a5b5c39309b521061ee884101c70f6407183dc874f29e453e847308de037c1f043699972374458d83690de62d5c1d349438a5e1c144a14b699a02332c3634b6799722c6c4c28523122e25d2284c92d0c0d13c628484f096cb1b1c5b1c6e307052d86496861696bf29f4506850096bb29ac0a78b5b8852062a5acc14f03151f0e3bf87c287330e641b74b57949e369a297c52f14f63bbc51d8ef08a5f14bc538470b9972330c38545cb99de172a5aaca7d125a18aa5a9c727043e29c25a8ca770fe2030c1c984988d271a4c0be8a6c969f053c3c3496f94e23384676896e969b29f42488aff94fa2bfc2334031806209ea5a5ce8f1693384c54e4b4794ee0dd45954b45942e3a4a5a1ca7d09221312273c9bf09cd1f7e3468606830306043ef4b418dd616c259fca7904aa11ec1f04b3d8a26213a59dc7cb109d2ab61938aad06510c36221830c967333d410e8cf6966f0d64534437d94d2021c1be80f8966b29dc3378ad90cd92cce0a9818e8d0b05543424b2b94ee0e54591c0bb0cdd) (ReplayFast.packedGroup 6 0x2ac450980ab05a213a409381290822054c42081ad816a266c43480e907b5067e63e898f017a1c2c5be8cc919ae1c4c53b8a7b0f5624b453e8d0b15d2129448d8e7114f23b74498892f01da29cc5348e8514de29ac5558eaf14e2337c2f48ced1a06345c57583cf122a17140d980bb0e2e30245fa83a1072624141fa8a990d8e2dec3758b690b62344c1c189731b3a1cac2d08b790e6206b463e898f017a1c2c5be8cc919ae1c4c53b8a7b0f5624b453e8d0b15d2337c6768a6f14e217a46818d1715d60f3c2e28a6914e624bc49881b30e2e24145358c0917ea0fd41d08a9916f62da4689838312e61cac36386eb0b6236742d08b790e620e4c55587ed135a270405d8915117a129448d8e7114f23b740768e851d5e2a840cf8c9105e631bc5bf8e1f176a2f9406281a518f106b66d38daf18de2dfc70f8be5035a3a6c74e8587035206941f7899b023106ce2e28a6b155629bc6648a6914e629dc3d58a7b125a29f448a8c7d131e02f43858b7d19ae1c4c6858ae919be33b453885e91a06345c57583cf094a246c7388a791dba24bc0768e851d5e1a3434982af05da31cc1d08b7b188a0e4c05d86c716d21bac68985b1070636744b985a10e562de439881b318fa263c05e870b16fa332466b871314ee29ec3d5892d14fa342c5748cdf19da29bc53885e91a06345c57583cf0b8a29cc34682ed16f624bc15783a1188a2da4689838312e61cac36386eb0b6236742d08b790e6229a463980bb072629ac3498aab122a129448d8e7114f23b740768e851d5e0b2c5a38b2b1c3e364c1b585b518de2dfc5f28e9b1d3a140c1f883f30442308a0d9cda71b5e31bc5bf8e1f035b37bc6fa8e010e7e1d7c1e08a6b17ca2a0c63c8a17085220d46c98bfc833f02ec550838f03660314535877d036606b40cf862115ae14dc11280dd03222cac0a788788e2f2a9c38b491594e229ec498892f14da1a343be8655070a218c3108a9503621d942e084d9146e257c4ab882d0f6e1fb42c789ad0ce626dc48a47ab98fa263c05e870b16fa332466b871314ee29bc5398b951a162ba453d87df05da2dec66985cb1a2e2bac1e78a6d094a2aac30180ed14d23a145358c6b0f5631d43d58b951a161f7c5368aab0c061a543498eaf0fda24444d98a791ce226f44db8c0d18e619941574c0d99c233a43c58da70b8a2ee43968e1f055e2a9c140876d0a8a1e5c0528c7f1226123c190839f06a610fc02d8c1b14ba09146064c75872602ec0518ab10456046c308848f1362049c0948885050225f45238a7902a629744204c6b98fa263c05e870b16fa332466b871314ee29bc5398b951a162ba453d87df05da2dec66985cb1a2e2bac1e78a6d1556180c5358693094a03b45348e851d5e29c466f8a3d0bd231ac6898edd070625cc3f68911136629e473889c118ea30241c980bb0566311436386eb0b6236742d08db516f21ca43988c791c3e2f945bf8c6f177236bc1578da705022ed263fc5c510ae21744078859139a13cc6c98cff0ee2344c6d983831b92366c5bc8daf0e6237145bf8be51dba13444fd478b8d262e545508c7f05021db462e80a518361d1c3c54c7f871e1a4c15788850002123c5838c5d18361e2a62ec29918ba21e263cca6f14d63a6c74e8587131a0fbc1f883f31336308c52d82251536026433d87730e4626ec3594bb581760e4c53c84a501da10b455082cb183619bc52e836b17aa2ed413b4c77824a07240394c75955629cc5378a7b0c0629c46398665055d31ce2b2876c970329e450e8b8098e31edc42b882a98df17146e248858d2a0abc587888498db14943014c6b941e27c254ac27902ce2a52634c561089209f2633ca0f14f9319651d8a3115fd318e2f48ce08b2f3a6c74e84f307e60fc42cb4c6185962f522ffc0050bfd317e4d987e9137a212a62eca5d08812e663e58b98970f294c5c28e12843b33d467b821d170d316e53d897b0f9619f262cc1770881315e4d487d90d2611045364b2387262c8a62ac22b0229019e53e8b4d0f3e07b40334149814608ac08b40fb82c205240ac80fa91a3031c5bf88d114a517461f883e0843f33d467b89cd043e08742e84bd99d2620d43aa8e791ce214e45ec4c539506285c41a4c5194d619a41c282330efa1dfc536839318a605dc0d48c5096270e4c5894c5394d610a4112853716ba06640cd8c51818a25425e0c1c7178126262708e9284cf3a6c74e898904ce2a22627c14f04ed0d2602d8348969314bc6f4875f1d363a746fe8a8307e6263450b89ed169220d2626c2250c3d312e247832098933a1453d8be515063a6c74e80c707e626346154c4782a62102622cc7d14d629b464888bd184126be4d78b7e988700e45344c4197ca30fe6d78c26987b030c1c2412f825e2a1a61dc393182530e67048e0b06870cec1a18a86905f369c2e2882e96b729ac0208b5a986f04041944c3594ee18543df4c339a2e2baa618c345132130be1c9866e985b32b45bd4b2d935a2cb44d44c2b93da2952614c51d1949309e6e28b7e984b08ac18d4925850a2492611c81308222efa610c5d30a45306e3d18a7691e323c453b4c19808601044124bdf87b20f5c22a8bde982f06640c64c159bd237f2056c0ad04f5304e04f8320979f344c1c18d9a92fb1fb45e7465d97a63a7231ac64d12fa18d4390865c982318545164c0f8a46)))) (q (q (ReplayFast.packedGroup 6 0x138441a4601859623c22a4c5490c41179e1198620835306a40d281048a8b104452d44f394fa0ac45ca44d598c633fa267c3750569082612e82090f8111de5368c91117a0da221dca7706770db433742eb924a29da120c2dd056906ce23e86fb096218041d484d506ed06b61c38a8681df03bc53c419f831a26ec62640ef87c22af41ed40b594de29ec21d8a77035a12441208ab1091e29a405d839314d6067c5558a7b14e61fb44888a79055229bc05a84911562028c05d839305a2045c61280ef14da0bac0d940b5977211dc3ed892d099e2dbc5b6848509e6028c19280ab1556239419d8345086e08cc077822b044e29b4543868d103602d4485899105e6016c01e80d289e7198c2a9854d086e0abc292823304560e140b3890a88ef1fb452484911562028c05d8393122229e453586030fbe291c49c869314da0a045e186110fba297403d8c5704ed10ee53e892d172910de0518bb100b611da175c7db0fbd09060d68aab14f629cc0cf8a6914ee1fb47428c7d131e02f45be8cc919ae29bc5358a49086e0bb45bd8cd304821fb45558a49086e29b4248891114f22a8421d8c1b05d61f6c49684f285d72aac3c5860284830e4c3f68a4914d610dc5368bb90f3e33846748e1f154e369c63e898f017a1c2c3898d0b15d2172c68b8aeb079e17143968491122239c453c8df51d5e0d6446887db125a133c5b6846718b23b746ef8797090a07b44a88d930482369c3b68545014a2f942f3832084830abc2928bbd135a0e14278881d101a205c4de89b70f12244c0ee82410a8e1f2c17548d19c3e29245dc8aa71b4e342c4888e711d5e26cc3f48939137a31cc3b685450f2e33840528ce9064231fc2f348218aa6239433147ab90f223c2175c9cd05d51e7e63982af0e2d179e247891289e72f543cf44378d1a1f7c4978ba484cf1cb42728cdf19da29c42f48d031ce229e47428a7b1bea334c51e8d1915d61dc46d98dc916f237b4700873f0e862fa46898e9b1d3a0e0c4c683f31b3627b46d78e171b8a2a0c468424189e6099c42e850d16d506b663e898f017a1c2c5be8cc919ae1c4c66f8ced14de29c42f48d030e3229ac53b8a69033e2aac53d87ed122229e41548e711bea3abc5d981ad086e090476e8c090fb60e4c05d82b316de2a645bd8cd3147a346457583cf084e369c2e2872d1a16344c1c189731b6637245bc87311c3e2c542dc8ddf1b2637b46cd8e011b5e1cfc6e2874316fe37a43af85e6884f02ec21a842d1542266c08c8229084e2a1a2f3cdfd189111de19089b1091e0a5421c884e884f0dac41342a9884e11dc154424198fa263c05e870b16fa332466b871319be33b45378a710bd2340c38c843718120acc54c8b7b19a628f468c8aeb079e29a453b80bb072606b453d8aab14e6067c3f687df188a1b1c371838312e6179c555819f14d229dc3f68a73136627043018a6b0d2629ec5378bb3122229e421a842d1542090405d839315c209c4140809f110a296c2478c3b090e0aa44cd4241859609022f3cda70b8a36cc3958dc916f21cc468586eb0b6236746d78dc516fe179c37986ed0b72364a2f3cdef1bea380439f8a7b122239c43af83c114de2ecc76e8a791d5e37ac6fe8e1f18910aa61bc8223055109c61db8270886f29c453d8a6f0fda2aac5398a490efe31cc21b892f154e0abc1c2443794de29c45398a7b18e62aac3018665055d09c652e88790f4506b65388a7b14de067c5348a77155629cc536868d0fbe1df432a839301761f6c16d88630a2614940d68a3b0b22133c13881b1070906b62a68a7114da19543be85c10b4a06c4416875b0dd219b44a781ac84e3153453884d90cda20b40d6c8ef04b9067e5398a6914ee29ec5378a6b01da1eac3ed892d123624bc4988a7d14f212940cf849104e206b453587ab0fb629ec4968a7d123629e40cf8a6f14ee29a4539892f126209c462c849118fa263c05e870b16fa332466b87131a162ba47428aab0fda17142f38a731c3e17145358a6f14ee29a453d87ab125a29f449887db123624bc0cf827109221fb463e898f017a1c2c5be8cc919ae1c4c6858ae91ce229e476e8e8515563abc3468693055e0bb4220828118e61db42a28b7b19c225bc0528cd319d2345c57583cf10422a8421b48219b4e1cb45f28913091e0c841cf8353087e09145fe45e7974a0bb45bd8cd30b96345c57583cf0bce0e3c55082cb05a6318460d8b0a8bcf369c396871719c233a44978931125a1c5c6708da7174a0bb45bd89ad137a387c2e28aa71a16246c7388a791dba29ac75783850f2e0e843c48c45159a344c1c189731b6637245bc87310bce14945de8511104220344268d9311fe366c1338c40835b0e4c05d80a30456296c19280ab1362049c09482f302a606b22f3cda705021db42a285e70bc62f9421f4b4f82ee2d3a5fec27700b61e8a5f2c5c510ae217442f89cd09e633fc689838312e636cc6e48b790e622f945bf8dc51b5e366c6c98915808210a41ba8951056910ee1c78491058a0a641498b07161605dc62e44378d260abc220828110f22f5460d827684e3124425280ed155629b43468ba503660e4c05d80a3156210dc19280ab091e1fb421d89ad04e22704134807b05e613a408d805b0466213c48588051012154c47283610ccd0bce53c81270252311c20841b3871e124453c80bb0146) (q (ReplayFast.packedGroup 6 0x296c62e8cc90cba09dc093885d10ae16a44e686eb0b6236746d78dc516fe37bc2978ddf08f60d84077807b01a204041954271816a29cc53d8b9f04ba2aac100859914d629a4140897d14f21fb41b380c30aa209c430189ad0fb627040338a7304ba16645358a69016a29ec2a88a7712fa030c1b382d705b213a416982cb030e03b425282f316560dc424880a30656232c0598be50cc5019e53b88f10532019a138ca7914ee0e54346869314da08ac2168aa1086a0b3c309811904e21294434436786ce29ba100c5250402180a1b3ca7b016a29c451c8aab14e609742af87d51772251c66f8c7d131e02f43858a710bd21c545be8c0905662a645bd8cd919da340c38c80b514f629cc2b48c4516d2346457583cf0b8a3244534890514d62aac12e8bb90272249445e8bf50d921b8c1c189730e5606c4140897d0fda2e7c76e80c30aa2175c757836719be31f44c780bd0e1629c42f4871516fa30241598a9916f633646768d030e3202d453d8a730ad231145b48d1915d60f3c2e28c9114d224145358aab04ba2ee409c8925117a2fd436486e3070625cc3958a7701863a1416582d705b22d1c21a842d1b26366c2d08b790e621efc2a88a77168e364c6cd8bb9027224944be8a7914e239c45cf8edd0bd2387c0618eaf094a342c59586eb06e20dac2d88ddf0c8e16d46378ded020e2dfc281852e86cf369c6d98dc916f21cc41b38a71147204343f6874b0e9a153c2e086a308721c7c392883110ee23ec4808c5f132a256458c816f0d12212c2c9863c86cf180c4d687db1382332468589050d9239c453c8e1f14ee1bac2d88d9d1b5e37145bf8def0e6e1d0c37886f31bd6380c70b8a83142e20d473c8a531c261bdc1f18ddf1b260e4c1b08aed06cd1e7e16587be8ef314945e1455f94e228e42cc8a010a4a2e3a12ec25d14dd12f65368513084f1df441c425d84ba02d45398a7b17721f543f68a7714d22aac5248427097a02ec2af822b0ef2044413f8697161e016c1c98bb08ef31fb453d87d51772292425e8a770176157c13c8a3f14f61f541c9879e8abf1fb45248a6d0d1a26b42af811104fe144c587455f937a29b434687ed0faa2ee425e8a7704f215342af8a3f014a1de402d839316e11de6536890b10ee11e43bc878510122014450875b8eb6124a5b8cbaf02292c3e27688768f3f029411580bb022a016c45c84788eb7285444f44bd96e22e8a213c0b50fda29ec5558a73149209746d38b9f1dba25f47388a7917721f542e28a7714d2175c63e898f017a2df43858a6b14e2337c2f48715097a044434b87391272302461d8905056622f454c8cc916f6335c6698bf50b9628f41fa87191a321b1c57586e3079e0e0c39689731b6637245bc8731120a31f453583f50d8e02ec2f48e1f1d5e342c60e86eb192216c43788d9d0de636bc6e28b7f1bde37ac39b8e030e86385c5418a17106a39e45298e130dee0f8c6ef8d9307260d840208c5084bb097416c82d705a60b2c05a8a7314f629a455587ed084e1f6c5248b9f14fa25f453c8bb90faa29dc5358245161e306c3ad8c5904ee0abc29284f10ffa07b4337879f12062ef4288880d10a91e7e3cf84e8961f29b43468ba5176208cc1c2479f81b201f2213c7ed14922ee453b89390fbe1d6c536425d94e62aac05a8a7b17721f5453884bd0d2e2e7c53e897d14f21fb453b8a6914d6180c4d687db1876270412e8aab14e602d453d8bb90faa12f434b87ed135a270409882d905ae2e7c53e897d14ee29a453583850f3e08cc0628bb484bb0aa412e842690d3049c094899b10d21042323c99b0c8e2a1a3adc0bb18c113c61578b0f1359109e1ca83a7084d09765388a39125e24c453b85670ad61dfc1578525161e1a8c61e875b120e26b4278871f0e4a20b437386e9104e26dc2c9825c98d7049c094899b05e621a643483eb01dd31860888c60983b1a345fe4ad3933625aa2b4ca710ad21df425049fd824a27f2420ca6d0ef22b4a168c84100fa313a12fc395017607b40f5887904ee0914168825f05e613a24c3c987054d0b063298a0085730ae41608358859f2a841388c5910f21e8c13b82cf06b109060208375048117fe60f8c1d0bfe04f2630ca3f0ace02942b48c6114e1019e149806698c30e5462a482786e2209a100c6950d2e2f0a0fdc20103f5260e4c18e9c940329c42b58a0098bb21dc418805b073e045262bc2250cd100ce1478032989b18443ce4c4983d607b44a844bd94f628e44a385690979311e0bc817704ed25fe4bf85b0968f0a145a3403382f200ca32ec65d1d3531066858be291a329c451c877d11a130ee536868d14e228e43be86551072170428985690a49157e2af84bc981b2c4c53b420d841a29ea492ca6d14e228e43be8655124a17025fec77d07092b3667f8b6286770cec53b44d589aa2b323ddc4170f521eec13e45ad8b5a0e0a5f4ca7913721ef429d4be5890a03ba5c7c65317851ce63ea8b8e8ae333d467b85710e71085e10b868297872c3c1b2827896d7148c3624991999225fa492c56915291f36095810483671bfc0d947bb8f9a1eec339478d94e228e42b5878d11a319542e048cf919e0fda448c80911210f1e53583c70796063e0c88a9b031d2076021853685db0bb45bd481b8086205240bca9916f51f763108b010cd11f066e38b7e8f17294c1fb83c11cf2) (ReplayFast.packedGroup 6 0x25dc31f48a592e636ca03ec1ed00f91c86287884e8c9329c4324872111491e7e3cf8a6c942b10e43e4850f10ed280657d84d8800f001c54449ff892227fa29dc2790f9e18c429d4995905a1aca4c8c6c509a91e7e34582790a261df416d40b7816e1e7a2bfc82d0df90f4653d8a2f0afd0e261c483d0928f29ec32a8762924b26ec30f40fb94f62dd407d492189222c1a452c4d915f6204236aca3d17c51b4e36986d51511228615985d2912736cc436cdc90c7521a605d84c290af309c3e0886d0dda27345a0482794de33242f48bf69043100c022481f9b261c2a3fac6f715251eae08083248f3f027c08e478b98d629e23b1ca7b14721f54564475b8d122f6a398ce031c2d1cbe41f8a8a8e3721dc0b588148e33028c52d42a78b1e124c50a8a29054d1c5e01e807283c7328c0f18ca48e1716d42e28c268de730a465146f196963a8a375ca77071e136a371c013002a2882314c9310c510f3e38c83ce8dbf2ba41e746db8e321c6a258cae90e350ea625883a8871312c41c446d796f21cc2344cb791bdd18ee5bc8dec86af0d5c5be40bd817a2df2308cd1915d5179e6578b7a892f29ec51d849714e116c638b8a728abf1c5c5394521974a29ca28cc7ab14ed13f64668bb689bb280c29044bd8d2e12f2220c82714ed108e6178a7687432ff45394383904229d21b3cb1314ed0bce36f8a7485b327545dd42d7979629d216ac87b0ec50b4658f8a708093012453b42cf8846270420f84dd09650aa60a58a5e84ff04ec0a1863a84e32d1c53b425f876e316212ec4a50551091e4908a64848b2ad453b4201848e09820cdc88111250346490865309f902b64528948808b29bc5348aab016a29ec539825d040202b40b387d508f203443fa8877008a1a5c09b811102622e7c1cf8b1509e2180c40488050fb6066c45180de836b00f40c1c1250392013403940df95f21462068c0b504022aac12e80ad02ce29ec3ea847912020e7c3fa887710ae21742e28da7008a31f44c780bd0e162df453983a115322dec66c87130b3630245358bf514d224141fa8cd50b961c644888e7114f21a5c09b81110262387c53b80c30aa23a1475780ed094a342c27886031a2e203c3ed892d15d6364c76e83cf0ee229bc664872d1b6627343628dc919fe2de468987310706366c6d78dc516fe37bc06f822b18b22ec402681b50b2e324405180d10a5e07b416a8dde81bf215c42e8137022204c427887f512221a5c3018a6f139a24b476e8805101226f442d85c50bae29b464784bd19c2037c6518ca510e21b5c36d81830aa61d6a100ca6f04ba29cc056859b14d629a455580b514f6154402287f5122229e434b827f026e04440988b9f00ce29dc1ca8aab122229e406180ed094a13c430189c10fb6097c16582d305b2091433784e906d6049c06c82d0808b097453980ad14d22aac05a820114d202d453d8a7304ba030c2a880ad008a1e7a100ca6f02ce29ec3fa887710ba29c442b872f14d61a5c25e88bd18fa263c05e870b16fa0e8454c8b7b19b21c4c2cd8c0917ea24141fa8cd50b961c645b48d1915d60f3c6d385c50e5a337c51c8911026e04440988e1f0bae2e7c2c78edd0b4a324436486e3070625cc6d98dc916f21cc406fc6c91ce23abc68584f10dd6203c2d88d931b3a16d43768c6f19921bcc5bf8deb1bde380c1f187371c2e384c3c540458b3629ac53b839515561fd44888a790d2e09fc09b81110262030c07684a509e2180c4e087db125a24942168aa105960b4c122866f06d6191c23980e301de053c06f83eb04ee11ac1798045023904b64c885b0815b29bc539825d155602d453d820114d2061c3f6836714ee2e7c138812d0c0626b416782711b4e171463e898f017a1c2c5be8a7304ba2aac05a8a7b04020e8454c8b7b19b21c4c2cc8c0914d629a44828bf507ea33542e5871906ce04b466486c509aa346457583cf0e5a061c53b80c31d0a03b46858d13070625cc6d98dc916f21cc416b839312fa08ac3f685c5015a21740518c5c85af29dc4be87ed0b8a29b4370839301590b3e1c987db162a066e5b684851122198c4518830815b154453b84a5135a369c5cf8edd1ce229e470f8eaf0922028c0cd834d059e165c0568ddf1bda14bc5bf8dc51b5e366c6c9880f1032207c16b88308337028c70f8a770cde0d841ba836b1bbe364c6f68d9b1b5e37145bf852f0b2e066c28142d79146199a056c6030fb629e423d8c0b01de054c1868443010e02b419542cf824a00ac07b85e68337089c015412d816a29cc53d825d155608042cc8a6b14d225f453c836714ee030c346869314da0e4c0cd8a730d1a29b453d897d14f229ac3498367155602d42a8812d0fb6110412e8a77094a03b41388da70b8a31f44c780bd0e162df410083a115322dec66c87130b323024534890517ea0fd466a85cb0e32342c68b8aeb079e1cb445e8c910ae61354689838312e636cc6e48b790e622e7c76e828101863a14068412d94ee0e4c5558a47016a29ec539855104ba29dc25280ed04e208042cc8a6b14d20d9c3468a6d0e96061c140897d0faa1fb4061822b14f229ec55584910146184452d8bad14ba22dc179812d07e219f20cdc22b14ee028c5898bb114b60374070819b0fc903463ed822b117a369c4828c091ce229e43f685c51c3e29dc5558eaf0922028c4d1802b0c22))) (q (q (ReplayFast.packedGroup 6 0x16c43c580b715ae1cbc1198199029e1884112819083f31f6c4d441a994d229cc15c8267016a100c06381a91b4e171453588bd18fa263c55589c1135a1a346488c99185a29c466f80bd19b233b444d800b0e26342c61983cf0e5a291c0fc8697080237d470f8b4b1dba3abc5378cc9163a334c6228a3d104e2f8c6ce89730b4236bc36b8c270d12380439f875f1506168c153891114f50a9e53c8e710852285c6c988350f622c3a0d4caab016a100c1d380b5155629cc5388a6f0806099c0d48df5164a21ec43f88b1115e22cc45682af10a626b44d4858f137a1a8c35587770f020a9c4ac8a7a835302d455584030352244453d41a99ce229c453785e919be31f44c780bd1992335c6768d03057202d453b8d0b186629ac06388bd163a1b0c6168cd3147a2f8c4b98da70b8a002c38a83cf0e5a387c5558a7304ce100c5a58edd07ae18047428a7b1ce2369c2e28a7114de17a466f8c7d131e02f46648cd719da340c0058715057202d453b8d0b18660f3c39684a51c3e2aac539826708062d2c76e8eaf01da29ac06388bd039e030c5bd8c090726241415986c3185a334c51e8be30682209c57d8e9b18f206a41df83bd02fa128a0d4ca71016a03b40638a6b0b0e31e43c581a88c0330744f343d78b8a369c6d98dc90dae3a1453d8a6f1d5e29ac6ce8afb1b5e3a6c74e8c27131a262c1f9868913da380439b875f0e862a0c50b88351cf2294c0568e130f6237f46c98de906ea377c446888f08f60c3435386a902aa0894251817d16b50e9e53c891114f50c3623d8e9b1d3a0fcc391882d0cf6000c186434198fa29ac1fa8bf4858319f458484c8857329c41338a7d164e2da453d4267904202d63f680b481d329c451c82c0816b2aac53980e9016a01145d589c110fe21ec15789ac821b1dc444940b5816a180453440b58fda2eac05a8aab01d2270453989b316e229ac0638a7b123629e42148a69155626cc53d891b199229bc53b85c514f62aac5a58edd1d5e30341c9896106e2377c13340e994d22aac5d580e90fda244453d40e994f62dc40228a7701760e2c5d587ed14f229ac12e8aab14e62d1c53880c714de1efc1c9810d0efe2584550842d086a0ae414c82c5074e2b8452e809f16fa121c1958341067a03a43b983d702a609ec2088716874f29c41d3878b150e2a94110822904762de4090410d94ee0e4c5b8804506ce02ec3df838b14f229ac12e8aab14e62eac5a380c7021a2a8421684350532191c5b78a5d016e031407080dd034a305a086ca7701761efc53d80450fda29c45378b7f164a28e445988ad10622914086858f00b610e435185530b1608cc3e64b7f8b8a29dc5b8804506ce0dc46ef80bb0d822aac5398bab168e3b740638a6f1d5e33241334b7d93362a1c114812096f31c9c50fc0a50f592586538877f0ac2287c5bc88ff0bd62424266843912261eb462f895f12c217025bcc56114e22de44e180a50bca11245e884788f5b1eb453842679b4e364c66f8c7d131e02f40058a710bd21c5453588bd18120acc3618c2d19b233b468186db1c3e342c1334b4b910622041578b4a96f729c43bf859b0a4a26cc4de89b716f6242447f85db10961eb25bdca710efe15845bc89c30bb218a423c8235154d2d1e4418881055e2d1a5bcc4cd13852dd61b583871669287e45887d5143d2dc653e8a7114de283c53d8b6994fa28c45aa4b2194d22fd45904b4b93f226a25a3c9f90c052cde00d8019003a204a58fcdc90dad2c4e5a085e914dd2bee6ce85a11b5e1b5c57d875a808b2eac0224aeb94de1b245754afb8b8a309a186c08706192bae2f48b4093cf3114413459f8fca26ec55d44a3980e26a2250c7bd1049031e5368a7b13ce2bac5388a730efa29dc3468839094629f406384ad070a073c0b385250fbd031e57d8e7114f22bac539859f162629ec53689e7163e29c453d8a6d0efa12846fa85c51b4e364c63e898f017a002c6478c9914f629c4536868d14c2302415985d30bce33643898cdf19da226c36d872d1d5e1df42518edd1c3e29ac6858c330ee236cc6e486d7018d2c7e3008a68818f29bc6648af9018d2bee2cf8a6d14f6279c3f689108b3f29dc1c9859e894729ec49684a2818f364c5e780c68487170412186ac894322cc250486185262f52417c5630d55031e2e28dc91b4e36bc61386891c021cfc3af83c11b263a1453d8a83105e031c74d8e9d14a6262c1f880ad17d62bec3d8cda70b8a1ec2251ca7114f628c4536865509462534430824383aa090a589ca770d8202ec534466d851a2e2a2cfc405166d0e2e53b836b071619b2257c4af0b3d119e57f8bcd08cd2c3e0568a9c92670dd44994afb8a46209a57cccd314792bb606282768dbb105c36e837290170e4c47444b5872602ec59a4243896a090c405827c904f337c4138a7087531d94310437787520dda575cbab00892a6604c811c943f29c42b5877f1226163c3514721953229aa2d7c7491bd216bc7018a1e805310e43904027804e00a42744ae9890a283c5b6464994e21df43244ac990ba21dc0b5882a956b1dac3fe86bc9533382470588b5067e0d0c11087a11025142e481850a9527287451440c981920eb2532cb6318c616b2267c041099d297e24787d5156128fe1c989fe947702242fb4a298aa62e5a510c29d18221daa4e1c4390fae143421f49779386) (ReplayFast.packedGroup 6 0xd045394b7596ea29da4bbc97714f128a65148a7487530ea45394a93952629d243dcc1d14e50d9643d8364965321f45cf450194fa18ac59485009487290c5384a6594ca29aa500ca7114021ab202bc29900ad070e0e18a72854f2204153456790fe159a1cbc37b072d2df65be861a87af0f5c40b41ad835a30da293c137028629f45178526977b007400c81d28047008c00f81d2858f203c6c941bd94da0b1c16282630ee606f2551c92d14f22444505869f12b62a8a3f3c9cb0fcd2eee115802a977327545c1430d93aa0c32245c49509162a924f5c443155918b631689ea805f0f7c0178190976f16ec5f74ab9957229ca5dac7df14f500ae051802a96bf248c5af47758eea29aa2c8c4970b212dee54883f68f6b1ed45bd426784ce29f25d8c25709652ebe3b58048865b0ebc1964bad94ee0e7c05d8b3491db2834315402f805e23b25d5c05103750bd617882f507c10f2e1e6815307960c1402f8992974b29d41b8808306052b0e28989dd08f11ce64ea87388f9b14a40df80510f99018603089ac92532b0c0dc43338fb60ebc5558928860f0ccc1834ba386e22caa30dc61b102d2a165428276972f020c03e449d93aa12725c7ca7110961eb2445c68111152e2e701873f0e861d24380837710d61bfc7538e93142e2a0c5bfc4f51c2d169e2d38a6e96db12145068b6c96fb30b4307881696f7323c5368a6b18f6183c610438d82520e3408d4b79895a29da5bbc4d517c527ae3b089ea96e3385452940db81b601ca384c0890e12187a4f5c9eb14dd2cce13b824f07b12c9602d8848961f29a40e2877308222c2604380f894cb05ec53243a5874a29e254cc12315312c0e04180f895f7027c3714aed837a057c2948a710efe1702570ca71014608ac41e89b083673a1473d8e8f10de3aa40d949ab89222672030cb2f1355011e03080470649186e3838a6d1922326430d4ad799a625bc677889a928f29ec4f18946951b08943344a65883e1e824f3c51717791a7e5818a788ae7055411280430d3e062a26acb1d0e0e32646168cd50ae61354537499f978229aa4c8cc7d14d60fd45fa4475938211d24c6ca7701760dd43e949838dfe250a471c2af0cd11a4653586770d210d0e04480830cc5001e46e834311c6001a30ac3930ed60d3c04f8a5a848b29dc3e98245053a18524b0c5a914c9255e0918bbe91ab33844bf48b393063a6a458c09d18a9063e0c78a6a9127094c3b947c3981224144c244c99b261ec2191c323091e2754264437b86f629a23c9c7d10f8907663e1879314d5074e6518ca5133e29ac3078a6d03b2074a41eca7102b617e2311c62314f90ece518849714e2028c05543b1881a0ecc1d88409098729dc3fe837109851e2e3f689d510790bee17d89b480eb1e2c53b406980d201d4107488f83920144294488d94d6110c3ca8b32907b1f54481884890671fb44e0841f15cd1f4e53b839316690c6e18d829714ed187630e8a7889432724250431b8fa629f4537876114f61c5c44088830cfe19a43e98a7d14de29ec38b8883110219fc507876101860d04310823300b20c6c5b48a708ef319fc1a0440194ee12b42d043eb88021de21f2c3e507d6266a038c07107b1190e21e8ab686270c4c32181ba8fa71f4c534467b846619ea410c91d14f51f4e53b84ad11e11f360ad827a8f171ff426145a78a9a169a1ccc22d07311d6e33f883c8e67154c2bf472f941e106a30eca1d0c391c8631989948ab7194c2ad461d94f2272430e471794fa283c13341d383a609ea35aca8d14f9068e3fe866e834329c40f681a10346103a354c401174519ee0af86b5036d186e1eb8617922e30b21d3c05904560e9a300c7770c410eb609483ac8b4329dc14b88328a7712345434399891a0e62201ca1d0a750ff6669873317c50f5e3618c2d11aa179a1dfc49105110ef621e87d2874f0e6c5d843418ec2070a186c7ed1372246c5bb42b99992334c4c88a6e854f24d433242678c362cc4280423d817608ac05183931361070e3348b010c4106a61ba89510995069653e891d0c2d066667f861081db377c29740b58fda02d2063c2af18d902d605a8a6e816f098c40940b5955629cc06381a914f610cc4888e7114f229c42f48cdf18fa263c05e8cc919ae33b468182b9016a29dc6858c3314d622f458e86c3185a334c51e8be312e6002c38a83cf094a29241338b4b1dba3a14757842d01da0e3c05b838f154210cc55581a502f205f40bb89a90fb608f443085b115d902de05b89c1085226cc4d68d93047a1a3434b8d9b09e2311420085a11b6a387c0e188271bea1ca438586d70eb63a6c74e83ef131a255c4ac83fd0b821aac11987230cf629a404c8ad2816f29a406381a9085a02d40768aab14e629ec219891114f20ae453b84a50e420e3c53885e919be31f44c780bd1992335c6768d031a1630cc53588bd163a1b0c6168cd3147a2f8c4b9800b0e2a0f3c524826716963b747428eaf15420b2c16182d3149e1cac2678d93016e39c453c8a710bd2337c63e898f017a332466b8ced1a06342c6198a6b117a2c743618c2d19a628f45f189730d1a1a5c6228401104e37d470f8d9d0b421b5c39a87430e161a243ad8e011d363a743af898b131a2a0c50b88351cf2294c7098dfd1bd2377c446888f06e211ec18684fd0d4e07240aa8bde816f26a405d87db047a)) (q (ReplayFast.packedGroup 6 0x205c0ff8c7d028230241598817175629ac45e8523164107fe5348c091756241417e411583ee07fc08a414194f629ac5348b1d102e2eac5398bbf188a29bc6648cd3147a2b2c53b80bb072a0ff402b897b028212b400087df126225c21fecb1d102e2eac6228a730f0629ec64783fd0d1a21ec2ef883895972c7440b8bcd14ee2c7440b8bab188a29ec5658a730d1a1fb452f88f90bc216fa5e6c88b1a162f8a5e5c5990a4929865ee82768ba7278c53043fd94de31f453588170ba60ff45638522978b2c742e94bc3965e29da5e0c4a509522a1a5dfc00f002e05024bdca7710f212623e4c7ed0f910f3602c8395022d0f261e483cd031d1ee60918099024118fe53c87b912f618fa241c58f0f590ff66708cc91a160ff2194ca770ed60d620a0cbbf188102be5368053090608ac0518140814f029c0578328977f1e744454baf993230b231fc63f14f128f60f68a3d18812eae15c8d0b17c52e8653a81010609101e2568406965f21e45cf439989520e62572c2970da324b43ef46058c0a29e225ac4b514ed110e0f486d114d504fe0808443044204fc5724ad3844e2b4a51dcb3507162e82341ca7d095a1e74203467594f619d459786828cd729cc3bf866a90af33b468148279b4e171461f40639b36337c5378cc9104e1b1c2da8a3b10ad012e0258063064924d64ee893497470abc5a941c182ae07025cdc7a905812e5624b84910c552d960ad81c512552c160aa87748f4f14343d3471d82e2214a32cc27d105a158c38e463f8c7e2c1432c4961999225825b1c695048d241e51a878913a6241a064c0c914f92d4e28b8446961b0e3c6004aa9892e2aa22ffcb390bfd1e8653584290f4229aa584c68d13ae26a23d0c7a10f2a110c01f87e4950310f413c87d10d1e20144894935950229b213fc9350fa209fa57cc47b092211c22d6ca6d03922eaa1ebc24f10c109861fa8cc90d8e2c741eb82b914de2d8c2d68b53139a00140e9424984920982568ca6f0ec2169a563cca5194633d467b8b530e82147223fca7908f62f4c2e8847f02a609ea2e8ca7904a6174255dcb790b4229a2550ca7508f62432183ca75010e0c1a168ca7102ba0b42225c15f02ba09dc140867f04f210f42254a3b96ae309a1b2c3651681281e539868106810ac66d78c27056236f24f0ccc90d8a269e58e8c4486cb2d4c1b247798ef229ca322cb0d0c8926962568a769343297413b824d17a925a64ea8a7a83ab1ab40ea85c0928b29cc16c8a7a894313dc25043658bd227345388003167209ea03bc92f06c900c603b80308a3f1584224851f163524fe53d8a390faa1a0a495ca6d037e2a840e042c1858229ea445ca6f19922be2064c92301910df6534812306f921d653d89d518b510ee53b8393087514b653884970a5a170232dc49b140d153e2a784388a0329bc6648a7119be17a45b240c9941a1402048c3710191020604080910cb521960268104907f0a7c41f442b885610c454347a790ba10fa375ca77052e1baa305c2770c16299a0cac1c502a60652320c6b904ed167e312844b128914ee24284510c55130642e8874890729b40bc822b00a6184a240cbaf14ed0f4653d89d507a1111e49689d513510f1e09b8111060724b44ea892a8563309c42b88651b7508b652981ad89ea384a0c8ca6b0cfe19020c6c2b11115033e536851513c6111a004c9e1001103265348411161209ea004c909001102a624787d5155900d60c886810d1a29b45358693083e00dc53a8a77060629dc1b888bf006a1a04535841f134a1a4c3468a6d090a11ec2408ad1090629f45598501092e02a424b8a770d1a29b4255843107220dbc1168a71146229ea054c3c715a229dc1b888bf14d6107c05f80c10c16130453b837114d607143ca81c712d2033c53a8a771296020c2418ad109020dc445f8a6b102606340e58aa5035a2dd41c380a9019113060c7814f02a61dac3fe826104f50f1e5ba8aa5031e05540a9896904f602240418abb03190ec6243853a86070dc448641d7892215da0c8c03514e900de5358153038a063a01aca7706e21a04535841f0d261a3453681c9166e063c1d8814f006a1a045358693083e1a3453681c9031e053c53b8371166e0884111803d134a26844d38485078e1e9c2cf8089035e13041578001046a1ff4474839f071e0e44429810110be10ac0eb4035832200d425584310722105449f8b34806b053c110822314ee107c080842b006e020c17880cf0ed623a401a830f151506461b8894b0616020c067824f0ed600d413b4037829e0dc4181824f079a1ff40eb803701f10636535841f032206341e1814f00721dac5e247b594fa25b45ca45f1963a1ed21fac5f107ea29aa4f3ca7707760ee43fe8b790f7e0eec3b589e707721ff41d78a79141611945bc8367145a2bec51d49e79102220c1d78a7914f60c34539435786ae328c05e898f18fa31ec5638ca491ef29a453a8a7706e223da2cec0c30b390d1e5348043068d21a64348a768f9b1f3453641d98efe07624b0c96114dd16b626a85ac92eb0abc4f344d592ea1352321c1310c852dde4ba8b7691c7238c5394185830a29aa014c14700510efe1df8a7c877b04ec1de4995932a29ba4a9ca1d17351ce6088873889cf0ebc3ed895309cd2e7e5d18a7688eb107c23a43b3945e0eca447c88f14d91e4e48f87928683) (ReplayFast.packedGroup 6 0xb4453a804f032e29b44f1820916f229c40518491000e030c53b87bf0726297c3f887fb166a0a9c0c08281145a039453682a70d16278c0af832281cb103c10887b3044e08bc07289370ca219c2072c08914da1a2c5378a0f01862cd453b8b7904f229a428989e701ce03ac357890b08e21d0407286a7119a28ec0aa8a6b088610640c4418194de082453b8b7901861efc53887fb053a0a7c2488a5f032e29b44f180070302065c26f8a6c830329e40c0815f125a19c20c0ca6d14e212443d98181063a29aa191c5310e5629b4534851301b214cc1198b9a83030604305431d8eb229b2168c20916f229a453b81a186e20d9a0cbc209018629dc1c9819711d229a20cbca710922028c1048a7716f2030c3df87fb05a22884044876b0bf20e4c59a829d053e1fc4115804f14ea0a9c5378a0f14d2036407380eb173604842cd85e10bbe00240d0819708961ffc0c98155002d082618e8a6d041229d44ea892d14e2124400380c314ee0e4c52f880108c6253c534431d925a1f7a104c9d5125a29c4248800714ee297c400846314de2d445a589fa809f29c40518491000e030c1cd82090b3616645348401064608ac02c804f0242048c18e846303d6136a18ec43d073629c4051883d0bf209ec0af831d015508260618a71041229b41a180c316f21baa1a1c92d0fbd0c8e49687df14d9082602c8c24800f29a45178a3114e227dc4f984970186001c0518a6f06862de41ed845114ee23cc60687bf11d22ac451f8ae106f61fc453a8383091e29b419189e3005210dc11984eb112a016c485874b0d16153410444eb94ea0a5400d827d186213aa191ca3114e227dc5988793064511461c98a7687b70d0c5bc8a3114e207ac0f68a7707260ca21a1ca2f146229c40038b31092e030c1a18463014629dc3ef87bf07262ac4536807b18990d0e0038a2f166228c424b80c314ee1f7c5708a6c8647199453c861f14e9066e05883d881ab2a9406a418d91ba137206ac155031d00d63168a6e800f166459889d5006a0abc3018035154e001c5808599055e033c4ea8a77166228ac5118b7916a226d44e089bf136e26f44dc8a6b14f205ec01b81c314de0894314875d166e134424988ff122621344e189670b8e176457e86e50dde162c46d8a7506e22a8201ac00713aa16642cd89f71662050c3e887f7054e2a043e289b5136600d453c4007945e29dc2cc859b146229c44f9849701860e3c0038acb06862de423080d50d1a1a045368a6b0d261da206aca3114e229dc1c78acb16621fcc3ef85350c0606345368a7912c629ac12f819b0d7229d2003c0c3146229c45178aa7050e221423186b914ea29dc2cc8b79055e070c25284a908a211841c78b010b3627dc4f98b311456125c06387df12ca256c4e58a6d15fa055428c87f10cde0dec448853f0cc617dc12b8bd507b20f6c06a8a6f07521de40038a6b0646015c5f34519818628c45388aa7050e221423186b90b32166c28c8b3116f2031c157896514de070c3778afc8a3329d4553828714ee0e3c2cc859b13ee27cc59880c30cc6146453b8a2f071e2c042cc8a3114e227dc5988a2b092e02840f68a0314de0d0c46e8b790fce0abc58181c28a33146443c8b7908c219bc520818d06f629b4535853f00ae095c5eb476994ee015c0a18aa3169e1e1c53c81550ed12a8e0008a77071e1ae45858a75091e066a3b4c9b90ed122463778a6e8d7329dc1c783610d7221e2442ca77071e28c4538834309b707b428c4343960216642cd8a2f13ee27cc5988a2b092e030c4a784db14ea1fc444886eb15ca0a64149818d15461f9c5368a6b04be21e458580a10d7a123c5018a6f0686221446e8b030c4122460618a2f09b61fc44a78a750b3227dc4f98b31092e0a9c553828706060ca458386bd091e022415789d5136a22444894b0387521d745db4acb93ee2cc4231894f0cca29d2025ca71014608ac41e804b08222b2c13d4ae187262b824bfcb790e2d25062e98a6c90cf1a041a042b999220d5c00582ed19b21c4c58e8c4519aa172c61983cf0e5a1b5c6e48db312e60ae45f1421b943a2e22102c2050436136224dca77071e23a21dec14309360ef22ffcb4112fe219c2ff41ad9bc229d437b81ac923f29a43fe8b0285ab247c16a82390cc91f065378a1d029e05543de89b90c091c7638e88488ac329c43bf85608e3722f4536461f96f214f204cc85d0e35011e04c804714b5005e53786a70c3e1d941734013802e003c0098a7d0a861a0a376cc270f822d5c376464f853a1dac3fe80830d7919161bd894114d113de322864e85f729e45058976832326fc4ea82fa822329ac09b8111139213dc0c84bcd8ec229ca5dfc0c307092eae4e589b713692e6e1c9811a96cb1fc4337473d82c21cf2494ce0911ba382a35aca7d10fa1ad20dbc929036d2c961dd840d186907a60f48338959701340904a3d845e0dba027c125009e048224cc393093127be19386b7014a125c2e049db94da323c3078bae92f72b5c619468594f201b40c589ef0d0925c63b08c4314d5200e5cd8a7a8e57301453645f188da2b8c1444117879a2c9408b42138be21b1a025ca710136012c109472996ca29b22f5c68d13ae26d22aac7f113820ffc2aa45e5900629ba291c91d13b50ff62f285eb085d0bf61b8807483ff1ca43958b571b6505060a08c090566))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9c441888101160a1c4b682cf0fde023453480bb16ea12d41bc8b79077605940bd83ff055e034c0038a7a81a7238c62b80d3008615cc0c5814f17d1034e0428a8f055a29e402d814f11ea034a046c35914d1022e53b806304fe2de4122887d07262aec1688393053a0d3c3b586151442011c04f80d905fe09a4135808d01150b461ac8a68859f2de453b866d14d109fe5398881110629ec3f68302846329cc119888311020abc1c2800714f508be06e861480c7018c53d41bf844a070a0bfc28f0461018e5398191006a27e443e88831102018c4b6869716a625d40bf86970b6105fe53881bf0d2e2d4c28b8b79000e1a5c4ea89b5138214445348bb9101a315c0218a79122610fc247839f124205fc5ac832883f72a940c741bf827629a2067ca6d0d0e033a031ca6f14d207ec44189f714e6001c44082af00c6064401a89f910fa09fc00382af18ae1fc416787f1000e0abc62b8491050e29dc181830d16f22dd44f3876b0ff6104c1ff840514f217f4050825d01560e440678799154a16fc11781be859f0b3c181830d019e299453c42cf8fe2001c1578c57050e29dc181830d0ed61fec2098a7900fe204c067427f8fda0c0c5bc87be845f057c2cf40cf94da1e0c067406394e21dfc528865300c6190a0fdca731102220c1438a7714d202fc0fd8b7912d22d1a0fdca770fda0c0c1c98328832322044418a730cfe06443b08a6e832319a40038a7a806b27e4535803516f2152c539403594d629cc01a8b51045e29ba01aca73032229ac4fc8a6f006a111411787610aa622240fd80c30d8226fc56a419194d627e444188810a2e064453d41798b5205e2123cda71b5e26ba118c3710516010416f422f8ec216ca08bc22b022d05461ca8150845315d425c83488413124c54489d110a5067e12f887881c72de40718a3a830329dc1ba828d06b905fe0bf832882f32c4c46a415180b222c20a1c93314ed04ee5bc88f28273176c2ec8848823329dc02487fb0c9d036e118848d09520dba069ca6b154a191c212818e810329ac53c814f02ee0e94449818e80c71b94356404f94d629e423d803702f229745994025841229d2003c02514ea018c4ea892d000e2d1c4fd8a6e804b018c4ea892d009e001c06181390fda0f1c2238ae716122a7c3a689c114da29ac349897d137a29e423d8143010229dc01284610186066c534408186062a9c0e781b114d229dc01b825d06e2066c1c9842308b212a45378bb30fc6243420887a51846000c0268bbb007a088408c85c10d4601cc0af882d0b1e1c9c15d89d90f96213c0698349030204fc28d825707920be41a8844f068e2f04415829b11ed00963e8806312fa29e406187ed088e24b44ea8a9f14d61a4c5848a6d15ce2704027802d004a022404040258726030c5348361004a066a040ca6b14d200dc208837101f1014e01b8410805b29e423d85d105810096003804f00c624b406181390fda111c3a58b0913aa2a7c53586930276118c0a887d112fa2b9c4e083c7004a17842ef8a69085e2bec5e1402594f20a9c23d834d0fc61294254845908c60e4c3e8800114d629b4016827700a600940408a69161e0c2c0778071082204fc06d888c82a3054432f815f12750206535825704fe0ef44fa80470ee6067a016ca6b013e020452d8773005a11fc33e402d94de000c4e2802d02aa249435289f50f5e20b20a1c06312fa29e423d892d13aa030c3f68a9f14d62c245368ae71382095453b843b072600cc14585b908c611841d28277013e1b8c534413993aa04c409c8143018d018e0318a688433158c45c87c88423055c13d406380c629d45bc80c3033508261978a10833729dc1c9894e830308a41188ba082d31a1c31286e50c410596218836e810b23bc6068a68805f29dc14e8b79164a0ffc18683df033600ba031c04f14de283c03181cf0f8d018e16c804f14de29dc1c980c316f21efc146818114d223a46ef86eb0b8a369c6c98cc90b3630241598707017a335c5fa890507022df456b8085111618443b88db31b9218ec66f85e90e221c5436d872d09ca2cd41bd87f102ca31c4153813101ca059c0b48e1f14d62644167817b0a021b1c68589d51682018c3d88de90dee380c70c8a910e7e2a0c52985a309c2082453589e90efa19543658a5b039a2e9a104c92d14d622f463e8ddf0b8a364c53785e91992001c64882e91cf63a543aa8a8f14f239c401b88e10fd637d46648a6f0bd20ba4742886f0e9e16dc23e838917f61d5c2d58e9b09fe27b20cbc6f7152106060278a6f054e09e45b1804f010a29bc0c0887d054e09e453c869514d22de406187bf14ee0a1c3b5804f0ca610f42ad80070c4a05540cb8a7701860e4c59a8379071629ac20f817b13aa063c0e381cb0762304c2478670832f29b42d2845f0ba61c8c2b784af0b390606537843d141e27c2042ca6f16f2013c0618a770f7e0e4c3f8828d0ff62cd41bd82a7010a29dc153849114be013c0c08131027227545c64181875e29dc5bc80c30f7e1fec1538393166a124452f8a6f141e028c0278007154e29a4496818104561c6406c8a2104be065c5e68a6a832f29bc0ae814d043205543938588830329b44f186550ce1021653c808514d206840c0827902ca2a3a0c0c54d039e0bca042ca6f050e091c318876b144229a43a5808481cb29b44f1879e809f) (q (ReplayFast.packedGroup 6 0x2d821ebc3b507ad18ae0be817b088d189e0178bb28c4b1114228461b94fa25b438b41c1838a0702308cad90ff62be2305c8830e2d17f66648c02876f275452443a5876e0e921a1ca7d123a0d0a185ca7504aa11ec18544bb82f612ea2fccedd000e3b6a229c90111f62e3a1e9c7810eee2ea2047ca6f143a023c46683d30d4d0d8e4e08452867b2de41b141a5923a0cf40d245f78f061d6463e83bc8aaf155c0178a048be30ebc5f68a7889af12b426b45e799d210722edce71032e1bdc5298e191cf2314a2eac5d71bea37f208ec4e913be04722e9cd0b14da29ac45e82ed181e278420e45d18e5e29d22e6ca6b083e00da0f4cca3194a078c0f481d28b73072402880728b6703fc6658ad68877366c21d45ab84f20abc55b45a593a628d4313442194de26fc469842104fa20b431986b30ec229ca2a2c3930a89167e53587610d2116766ce85b48b1f05ac41441ad94d229dc5bc8393054e2c5453a4197832e06b203aca77095a01d22c5c31b00ae29aa2bac9e3167915ce6858c328adf37d4056455b963e14cc2264535877a276c63e445f991e117a228c86d08a214ce5ab8dae8a630e544fe452d8d4619ec3554523824a21921dec3bd185a179c5578bc48a3729cc34685be836f06dc536441d999229bc577841d0bd214666708c0288db14dc49243d3844a2c121a9c28d06a629e448d89d50fe226e44d943c5890a2834236435394e625442808285051a2754140828b0ffa1fc41e28951051a0a0414587fd189204c409b8ba307a60d4c5a643d3851a1a5c14289d50fe2018440783d3091e1f5449043c58a4a26cc40783c513aa1fc41cf88530fa2031a1e2c3c500ee031a1e2c7f11242123c489884f00b61f641e243d39226213c02d8513078b22c453643bf84ae27544d48a9f0fb20abc3498a6d0fa21dcc347818f005e0f4c1e283be8a0329d412a847b174913fe16c8a7289f730b448b82b289ef13845ec44db871e007413189ea89a316ec268862a89ab300c48b8406897308ac05180bb0241068e0d18a76895f07240e28b0c867b282c01789f0866f1dcc19b833d1549126646386d30db911d605e896e873b0e7451e4063939218dc27d816f00c511c6538877d0b81119659f8071132509d632e87510e020ddc43586ff1d4e3a14749427399d20662137c68d070909b6139826f04da09d4268852285670acc61685e7155e228222fc18b1932179c4ed8c7d114111661ed8c0f18fa183c38d8c7a845f1c441174231881e02f438980ff046105a60b48a72827f04fc534438183160e02228cdcb0c75113e6e58688889b372c36b444b9b921a220ffc97303fd11164b98db488871dc40ff443b8ee236d2217cd010c2110766808be286af0d5c66b441986ae3362005c357001502f605e8cd8881f02f400543f587ea1b12203c3f50d8d0f6e1fa8cd4877b2c7436143b1963a1c1a159c2b30d850bce4e482f281732ab44f740af817202ba1ccc4d512c1005600a891e86df124452f42fd85fa29da1aecb2f14ed0a0e14189a08087124402140db873a036a10dc21b14e90d4624c8a76869f101c53e434d886a0e621a1c8ed14f90cbe50c89c68647246c5dc431d892214b2014c14500510bfe5af8a7c8117022c53e42f990ce29ca0cac5f114f901de3f9807682cb04c439c40a7828e1cf2036cd0b163a1c1c05e8c0900d624145be80a7032a1b7c619816500da0fd43b38c7c85e718dc3d487bd143a2552168c681137e0182167ca77051a12b420e4195814e065213fc4ad0cd901b66488a6d181224145b340659a1632441ab8a7119be019458e86df0c3601b2069ca7304fe034c6488357059e186c0538cd91a161b7c6198cc915ad0b3e1598867181109fe069824599220d5c17680a71a161b7c61989a702c905261c9814881a729cc1228677163a1c1c05e8d0b17ea0d043b3806b01a62df40ca424598fa263c05e8d0b163a205c0538cd90dbe30cc6648ad6845f1c4c11741958dbe0654619423198661b7a117c97b0dbd01b60368c32832b33644b74191926a29b20c5c2b30e0d059666c8cd50b9503fe5388cdf0bd2215a071c123010e03fa069c00b0e26332466b40a780163364389408d88520652045c92d0c4501b666c8ced113501ae60489050701019666f8a7100161c5438985e91996335a031c4f714d5011e4108b948087125c2e6402f94ee0e4c13f8b79008e29a4441802f14da220453b8063046209fc539868b10fa00d43be8042808f0d64534404394e60e140038a7a806b02ec1c98a710922028c3fd806b136100be4408883006a0644031827f00861234243823114e629ec003844d02f629dc1c982af061a29e40328a6901762dd425a89a306f2315c552802f008e1f92032c27f16f229dc1c9835914d1011e0a7822e808709fc5bc8a77008619b453440438116119413f8b79046221f453b80630726059401a8a7302f6064444188810086019453480bb13460d641ff818f14f6071c0e58773061a029c071404390fa00d4031823104fe2de4539888111060abc0c889f9048a011c0218a68808f1fb45bc808514e629dc5478a79008e02ec534404796f229dc1c987bf008e1dac04f85d514ca29ec0038a8c808705ec53b83930176268c1ac83290086185404f80e10baa0714036819302aa11d2045c27f16f208c453b8063072600d4539819113f2) (ReplayFast.packedGroup 6 0x11f41bb8bfb0df63a8c7428e8e81a329a40a48a71146224b429d862d14ea02ec1c983611c3e13d46fa8de11812062c63e82b3017a29ac45e8b21181e172c2f48cdf19d206642078713079e24145fa8b0919221b2456681ff09ca1cd454c8eaf004a1dcc1458d931b36197c7008e171506168c742897d020a39c450b8e930eaa29d427a8de1120a29ac45e8c7d1bea08cc6858aeb103e252452984f703663b6c2fc86f908c2118c3c886f515f6204c26480d110f104161798104851729d4535842900660954145818f174a313a179c0531556270424f42e9848e09c440f42d792922a72053ccf7014e33d2167c2330a910ac653b894f017e0ca2154ca75082e0e8a136c5c510d908a653b806314d202ec0cd8a75017629f417f89231102220c15783670d820dec08f88371705077653e8a31068507460e88d9c83b728743b0863715a2076c0ee42178c2e0ef20fdcd93103e16d4227416391b219ca031c06314d223cc4be8a7a80c729ec0318a6902c607b40f58a7712fa1dac1c9835882c729a40b18a7514ee0dc4606416394f6275448d816314d229dc1ba8c0c82c726e43f687bd0b1e058c5788561042e270a0b1c7bd0fda26e44ea891b010a12cc0b181fa842f1ea44a941fb939e17ac1a341e19682132207dc4e50cbe1cdc3a185ae812b03ec416877f0ac21eb440185650129073653b837506a621a20d6cc0f07b6261463e8767192106065fa8bc514d2300c2ff41718ffa19020b7c7fd012505ae1588c1480c729ec031897c81a3055c533406380b6018c068850d14d2052453b40d180c61a2450e8a7b14d2016c53b88f302921444578816f14ee29a40a48a7b0692034453b8a6902d60ee41dd864f05f905ae29e8a69029228741a7802f000e085c2a0880681a303445a689d50fda00bc003891d02d6150410b416b8f52254c3eb40d194d229dc50e8a7b0c3a03443ed83b90776150c3fe86bd17d210341fd815506b603ac073877481a31ef450e834f005e001c48e81ad05f609b406885530a820b5c331827911d60784304863102d505be53587610c6e187430f8b4d123a160c179416b8eba1bf2068c2a90872195c4ea89991635018e34487bd14d2018c0b8816b010a29dc13f81fa80c729c43448a1d14f608a4534806311e6369c53d8a7114ee387c6fa85c50d121ef450e8e8517ea0ec445e817b01a2377c0b78a690d1223cc5388a7b0ac21dfc0c08c6513aa1fb428f41818a0e29ea0b7cc0900d6241405d827f181a02141c58c2d1b261fb41bc8d0b017a08c407f872d0ae6139458b886d1c021cfc0b783af083e319447a89d5039a060456888d305e612843e7418195fe11a42468180845329ac3b0863702222b4446981dc83f71fb441541dd8f9e0bca0e6ca7b005e24740ee8b7283030f540fd416f9b26369c6fa8cdf14e214e4737861d0e8631f43a483db0daa366c6d78c271bd22b746fe8a83142e3a4c75386271d463a3c73c8a531c2615bc0f284c90c6a112457540d194ee0dc425a406394e21a2453d8bf5076229a416a89471922326425d8ddf0ca630243e1890509f608a4068817102de329420080630b8a0ec453889471922326427d80bd0b96103c66f85e90e2a29a42b983cf1b4e1cb42728a77017624142eb8a7b0a723a140bd8d0b0daa22944368737039a0ebc53d87d50f7a27543f6876310a6057c1cf8a670302191456441cd9c3e337c5388bf514d239bc30e874318fa1d245758d9d048e37a47018e171506285c7498ea70c4e3a8c7478e7914a61a440cb40d197ea29a45388947192229ec34482d50ca61f0c60484bb14ee28740e680d10bae377c2e28da717ea0ec453889471922326427d80bd14d2241411485cb081e337c2f487150ae60f3c39684e51a161b54452886d0e6e22f470f80bb14f628e43de8a1d0a723a143478edd0fda0b3c6c98cc91b36300c5a082b1099237a40cb86f71c06294c70c8a830b4613843a48e930e060ba448d8875084231f2068ca6b0ec218dc06881110afe09e2348c9270991189e2db89430c4e3b72347ca7b0faa00bc48e8a9313aa200a329c0e90ca5073618d81cd14d512ee53b837106cd07360bd8a711472016c219883b039a14b43dd41cd94e20c8c31a8233039a12ea344c68914ed018e0318a6a8a5b29c42b187230a591a265348a7506e20d9a343c75d0eee1c7c34e467f99922b122c7c1710b1d15fe2a683a3118a15fa1d1c54d10fe198a1a4c29f0f450d1e0ba882506920e8c1a343c794fa24b41db83c70f6919f634a87b48cf70b24165888f13d517f65b5841c8173098c05c45e78dda37a22e4cc9909f511263588c90864729c451c8448842f25f419181ad055d07f60fe82168adb05f41c2442f99c2179a114c3db122e303a0a6c7c1029907462fe8b4082db05b42e481d1045215b21b6c7230aba1eb2196cc0f085d0a0e14b84ad065901c605f828280bf13246f5403f94f229d423d842904aa0db4185805f050a01c416e8465007e0ad20cfc9c1083e067c16a8a788ce32754636466d984e113a2e8c9d50a4a26d2201ca7510fa17420cfca790f7a100a0a8c151033d10be6708ce90bfa10ba02fc25508f6017a32fcd9b0c49194e28886a88bcf303c2f346438bda302231dc17d03850efe2b383ea84a30934128825f0ffa1e8c3c7879d0502024c28b83be8c6718a413e462d8c4e))) (q (q (ReplayFast.packedGroup 6 0x9653d802512fa29e2012ca7b125a034453d8a711c3e18b453a84f51bea378463e898f077a02f407f85e919be29ac45e892d14d200943ef8c91178a303c6748199081e1c541e78d0b0daa07fc272873514ee3abc0be80951b26197c6cd8e011c2e2a0c2d1816914e229ec3168a6b14d205f4518808b0efe001c3c8816c82d33b6c0ee8e71142e20d473c8a531292207c5a08cc9180503464ea8602811729c453d862d14ea29ac534802514ee016405d87ed033603440be828a804b29ec01289d5125a1fb454f402594f606045388a7b0c5a29d4045800714d229ac41980250efe076453b8791006e0dc459b8aa0804b29c453d862d14ea29ac045800714d228c44968ab3004a20cc53b8371017622fc3f6862b006e204c0b48aa0830325f453c416d94ea29ac4968833156600dc59b890d06e229da0b4c7910466148a045cd0b14d622f463e8a7114f618b44968eaf1db607740458e711c3e05b40e7818119221df44a68655161205a428b416d94e229ec0ee862d14ea387c5358e711db631f44c783bd017a03fc6858c33046222f427a8de11b4e3abc6fa887b19222f1460786d503fe229413684e51c021cd470b87431506285c41a8e7914a605b44a44181931e0ef405e80ff186608c453a84f51bc2369c6fa8bc5181e1b540ff88a504da139470087351c2e1d0c5418a17106a39e4529894902db0ef45e28c0f0daa29c42f48cdf03a2091a09ecd9d1b5e26ba082ca690a46049416741018b8a2b1206bc75d0c010076082801d0d020d02066ca9b044608841c78a75111e10d4216810112962ab406b82bd0b71023626d827a803b29a453b816d14ea0dc453d892d0fbe29ac082805b13aa25f452387ed14f218ac45f8037030202340828a6914ee29ec49687df02da2754523897d14f2060453587ed0c5600dc53a8e1f003a0e3c33d408d9c3e00741c784db06c21e9413d8813019a14a401e82c30b7100760828a6914ee29ec046892d0fbe05b44ea8a4712fa29e40c08a6b0fda18ac01b8a751ce2171428684f51bc22fd41d8840f18fa0ef405e87131b2622f46488bc5181e172c36d8eaf1bea369c39684e50e6a1d0c0e3801d166e04f468585d3199230cc6cd865f1b5e38046138e1712922a0c5298a171cf23a5441a8755036617e437c87910dea190c0bc84c8838f29d41b884f51bc2303c7578df51542243410f8edb090a33245b48b6b19c20cb46018b17159a09b46cd8e011b5e385c613818d950608e20c0ca6b0fda18ac01b8a7506e222fc4ea850d00b629c43bf8a310a3e31a41c980050f4a204c3c880bb0bb20d841658aec82ff071c0e5838f04ba075a0b6ca7b125a283c2ab8a23145618b45388b950fbe04142888af113aa1fb41538603078e292457387e7055e2a9c01789bd05fa1e5c5db8493014a05b42c9818d0cc1023653d808d12fa29e204ac28514ea0dd45358429117e00dc12a8240811b29a402d8a6b14ee09443d18a7b13aa0414286808d1a162fd41d88c7d077a02f46648ad71866034c45e81bf0d1a32445e28cd313c210740ff817f1bc213946fa8a7509ea1cd434a82250c7602541ba8eaf085222fc01b82550fda17144be84cf1ce20b741728b991b4e244c4e688a5091e1f4413682af154e380414087910cd6385c32185cf19c20f040c08c1f1b3a091c56289490dea0fdc1f68a171cf220d476d825f14ba2a2a128ca7b13aa04142868a6914d6023468583b118fa0ef405e8cc915ae30cc06988bd037e1a346488bc519a6278420e81ff02fe37842728df514ea13d439a8a770d2a089404a805b0fe20a145738e1f1b4e22941368e011c2e2a0c2d182510fe2342c5348a6b0082366c6ce82c70542244c11a87d119c22a9c29542519b5e0ad470f8a6b1d5e37d44be82010b8a39c476d8250856b25f453c4251984e08e650b82d7106908d663e8bc514d622f45348c03168231dc10f420184be0d4a0bfc10514d629a404681bf0d2e1a5453d896d05e60a9c157408d94f624b404689d50c05023602d8a7714d605f411a808d14f225f453d408d94ea29a4535804106ea2d7459b808d16b60d0c0bf890d0f460f0c10082de846b29ec11a897d14f108d653b86950d2e29ec30d8a6b02fa041404a8a6900822d741a9842914d229dc34a869714f6186c08280070f2e24b45078557144628ac5ca896d02fa01041ba805b13aa094433287ed0fd2164c15a82af15ce217c17e854d1032029444f853f066a13720ebc34d03ae0ce419b409594d624b45348a710ac21dfc3668095037e1e4405d86950bb217740038aa702861eb43118b69047208d4392871f141200244ea8584812b24b41a38a710c5a24b45188a6914d601041ba869714d605f434a8a710efe14344ea8c69012a001417f8a78868f2754301434394d60bfe3d287e485fb25b43b642f38b321db42f18790820b29ec49681050d0226fc2c6410594f6016c5348a770726052405d8a710c5a29d41b88b65020a111a145c14914e218b453a80bb07260dc45b28446820b29a40a48a710c5a29d427a8df51bc230240c58c7d056602f453588bd1642303c2e585e919be33a40cc840f0e260f3c4828bf5125a02ec1c9837116ca2c2464886c9159a07fc27287351d5e05f41af8e1f01a229e473785390e86342c0e88aeb05d218944a48e0114a62dfc73c8a83142e1d4474a8ea70dfe) (ReplayFast.packedGroup 6 0x2a0c50b88351cf2294c70988b5067e05a43b982251536060c0b0892f148d029e6cd8ce11b5e309c6f4875f1bfa0f0470f897d1ce23abc5418a17106a063473c80a7167230aa095c97d1ce227546d385c51b2631f44c7840f17ea0ef405e871309621cb42728a69003a29f43f68a6b117a01042488edd1d5e37d46048b21029208f411580a314be0e4c51f890501760f6c02d804d003e054c4b584370b96213c32e812b028a30cc5ff8b170e6a21b47008e1707823a143a489831d4e3a4c0d78a1719c210bc1fb8cc91b36384c601816a835f23943f683b712fa275439185ef0e1e1c342ae893b0cea1f6c4978bd3055e13c41b18809100a0f7c242847b0afa154c537419994d229ac53d8a77003a29f4020825f06a60282020ca7b00821a044ea86be83072a9c33540d188722cec13e4041808231f4068801d14f629ac45e84f51bea17146d38d0b19be29c42f4898f081e1c546c984b10e5a0ef405e80ff18662c5c58f873512fa39c476e8cc919a61b546cd8daf184e113c7008e17078225f473887ed1a1617a47578df51c3e2a0c50b88351cf2294c05684c91682300c0c18b20831b25f473887ed1a163abc6fa8105106a324473c8bc514a6300c0f080ac83072f140828c908303387c529404194f601044be8a78808333240c1801d14e229dc06884f51bea369c6858c7d131e0ef405e80ff1866334c36a88a514d2034c0ff8a6b01760df453d856113ca2c7c39a83930fda010445e85e919be3b74757897d020a39c46488bc5180607445a08daf027a113c700875f078206020c1c0d114d629dc53480bb06fa007448283931b4e342c63e898f17ea0ef405e80ff1866332466986d5114a034c0ff804109ea22f453d8a710bd2337c76e8eaf1bea3024590840703a22d046d7855b027a1cd42278e010ebe25f473883c10303387c19d8a830542285c0c1827481430dd4050417f9bea380439d87431bbe2d2453a4169966e29ac45a833f170a2ffc3b9803710ba1f944e0881a81a329ec0b48df51bbe31f44c783bd1a1608c405e80ff186603446c9844309ca369c58b85c510da380439d897d1ce21fb453588bd003a29c42f48cdf1dba3abc0828c91178a303c36a8d9b1b5e309c6f4875f0782387c2ed84c91682332460141718da61b620b4cdf51bbe31f44c783bd1a1608c405e80ff186603446c9844309ca369c58b85c510da380439d8a7b12fa39c453588bd1642303c36a8d9b1b5e309c3af83c11bd229c42f48cdf003a3b747578e1f0bb613245a08cc9180503463f68ddf02d2034470f8e711bea31f44c783bd017a03fc6858c33046229a453c8cc919a61b540ff84e50152380439d874314d610a40208a75117a29ec4ea8a710bd2337c6d3801d1dba3abc1db810519222f146018b41027a37a43af8dfd1506285c41a8e7914a6384c45a833f0ee605840be816d935224bc2d84105876e1a343ec892f0a41034670f8e711bea31f44c783bd017a03fc6858c33046229a453c8cc919a61b540ff84e50152380439d874314d610a40208a7706ea22f400e8a710bd2337c76e8eaf18122c8405d8c03168203446ce82e90d1a1df46f4875f020a18846fe8a83044a285c3ba883502a62e1c73c416992fa29ea0b0ce091c16237c01b89bb0a6e2e14001899481a3324453588bd18fa369c5348bf5120a2bac664813d1bd204042ed40cd8ec2051c0b087208153369c452826c811b015c1eb825f0f3a05c2034c38f04c609245854025838a05fa00ec16902da29ec496854b14f624b44ea8603004a007453d892d015229dc534806906e21a340be808d04560092046c72901a22e545548a0d060e29e4066808c82db281c53540cd819a2cda068c72914ee2c3402880a301a105a600e8025074e29a2068c919095e0b4c0dd40a994ea01a653d8025003a29dc534862d125a283c2ab8b95071e24b402c822b014626741d984b905a610440ad806903721fb4584401d94f624b42a5801c81432c8c53b408b94ee02ec211401d94f600744be8a78803b29ac53d87ed0c56022c53a802514f629a453b837114d620cc01b85c509ea378463e898f077a02f445e892d1b4e3abc6fa8b0919222f1460785cb12fa39c400e8491092a2aa470f8e851db624340e4803d166e267c1118d0b0ba630cc15c88a504da1cd470087431c2e2a0c50b8e930eaa260c7538e9b0b0e0f245d0401d94f62b9c00e8025125a2754534808b14ee26f43f48a4914d620cc01b8a75047a00240548a7b003a009449689d514d2022c53b897d1ce229d452487e915ce26f45358833006e08f470f84f51bea37846d385c518fa263c20783bd017a1c4c45e8b0919222f1460785cb0142364c36d872d09ca1cd43a180091d5e216442e82e7038e072401e85371376342c2e98589186622941368d9b0b7638046d787971c2e309c2fc818c815310fc427839f11fe123c3e880a913d624e45538795007a2cdc3c8877b176e16ec0d7846c814329ac4198037047a00241b8880f087e213c068839f11fe123c3e880a9014227ac55387a10ede1e440a7877b12a2068c26883b50495034621f884f073e312a045ca7b14d62754496808b02fa180a04ac0bb0a89022e53d8a6b106629a401b8a770fda29ec4968a0f0aae288c5158025172a007457383c7000e08f43cb87e9137a124c54488ff087d009601284ff14f5)) (q (ReplayFast.packedGroup 6 0x29a4010801d14fa007c08980c30b3200940be8670804b29ac12f8a7700ae0e3c24880b71582080c0fb874714c20c8435e81bd0346039c0758024816f29ac53b825d04be015c1a6838f09221ca408180b7018a098c13287cd0f3a09dc16286bd01d6068a089ca6b003a29f453b825d003e097c020805701721dfc1a6838f092207643c88025016e2b0410181f70e8e298419087fd0d7a06f4073866e816f29ac39480b7020503160e480c482170e3c02b8b0a8213338400f8a6b117a007476e8eaf1bea197410e8cc918062d043858de91bfa384c1fb8a170ea2260c7538e851d2504161c7849104c601a41da8b0a804b29ac59b80250fc9040e556832115be081c19b892a818b0cdc2bb40b9803e01041d38a68803f007c53d40b58ebe01ec700409f9bea1cec39a8e0109ea377c32f40918756135203dc44b0a66113a010c131026e1a5c2af401f803e25f453c401f8082342c63e898f00f629c41de80bd01fe30cc1188a690bd2337c53588bd003a3b747578df51c3e09c46c98443004229ac00f817d00f629c40ec85990b3619c2010ca751bc213d43f684e50e6a03146648c9119a62f1436a8c031b36197c5a08e01103e385c4a48a8314a6168c74284f6803f01ec63e898f1a1629c41de8231017a03fc6198a69008200741388d93088629ac53b8e1f0bd2337c45e8edd1d5e37d40578c91178a303c36a8d9b088a156c00f88b50e6a3a1400c8ddf0cbe380470b8a830b4613dc5298e131bfa37a440f8b411992300a00fc7ed008229ac03d8a71003a027c085811314d209c405780b518fa263c68583bd046202f407f8c331b26110c45e8c91178a303c36a8d9b088a156c70f85e919be3b747578e85014e39c455589108033008400f801914d202ec04840b594d229dc05d839b173e0dc407c808305ee0d741938263056e06f40da8210813f007453e804114ee01ec5388a6904e231f44c78d0b077a08c405e80ff1866364c2218a6b04ba387c2f48cdf117a3b74757809f1bbe13940578c91178a3a1460786d5014e25f473840af8fbe146c27c8bca813f0e6c5348a77017601643dc8a710efe29ac58a83710fda12a406280af024203e404f82f706020d7405a81c1036e16b413d815f017102be1cd80590212049c09480af1495031634689d7149205b2057c103090e1eaa056c559125205c2053cd931b3629ac45e8ddf0cbe05fc40f8b411992300a03dca7b13aa31f44c78c090566342c11880bd01fe30cc53885e919be29ac45e801d1dba3abc6fa8b21181e1b540ff807b14ea378427a81d10fda139431287351c02385c0538a6904e20102053c9111ce20f046648c031682207c4a483f7142e20d40c08e7880f731f44c78c09056602f407f8d0b186608c453588bd1642303c36a81ff14d229ec4ea8041149e0e6c02c8a710bd2337c00e8edd14fa3abc53b80bb153225f453c8e7104e2364c3f68d9b088a2c7c70f807b1d0a029c00e8a7d1d0a12342438e1f0082293c63e898f18120acc05e80ff186608c453588bd1642303c36a81ff14e229a453c82711b26366c2228b1f04ba39c402c839b01762a6402b890517ea337c76e8eaf0d1a05f46488aeb05d207ec0bf837106c211ec1eb894f0576115422b8afb04ee0204533842502ae04fc1d68646814f26a41b187db014e29e41cd847b129e020422b8afb06b9029e6ef845102fe207c5a08cc9180501ee0208a4f18fa263c60482b3017a03fc6858c33046229ac45e8b21181e1b540ff801d14e229ec5348a7700b20e6c05d897d04e2364c6cd8445163e1fb473889d51dba3abc03d8e1f0082293c63e898f18120acc05e80ff186608c453588bd1642303c36a81ff1b26366c2228b1f14d224145fa8a710bd2337c00e8edd1d5e37d43468c9115d60ba40fd8e010e761d7c3a18a83142e20d473c8a53015a33241b4407b81ae26a44d683630fb626f44db807b02ee029c648877d0caa069c31083cd018a02946238bc308e21eb4513826510c228dc374884b0dce164c35b825711ba15f2053ce1f14d622f463e8c0905662c8460786d5131e02f407f8c331b26366c2228a69120a2fd453885e919be37d457582e903f6380439d875f0e862a0c50b88351cf2294c0568cc906d101ee3ed8e1f14d622f463e8c0905662c8460786d5131e02f407f8c331b26366c2228e7114f229a4020805907362a6453885e919be007476e8a7d1d5e00dc44a809f1992300c5a082e903f63a140bf835d08f60202020c0410d021fb44df806114f501060208a7912fa29ea027c68d13ba2cb2020ca7b14d2029c3f68a6b009e041453b801d14fa0dc4020825f0922028c5cb8393156202ac057827700f6022a027ca7b12fa29a40538a6b003a29f4020825f092208ac0518b9714ee097411e8393147e06840a9896b066212a402784251335058634684be82570d9426440a7833229ec4be8e711bbe369c2e28d0b1b2631f44c7840f077a02f438984b10e5a139453b8a750fda29ac45e8041003a3b746fa812b020a32445e28c0f0b9630cc58b886d1c021cec66485d3014e37d46ef8da7033217146858d9318fa263c20783bd017a1c4c258872d09ca29ac45e8a7b0fda29d453b812b020a32445e28c0f0b9630cc58b886d1c021cec4be8e71076e387c3a189d502da05f4534801d1dba3abc2e98d9b1b5e309c6f4875f1bfa) (ReplayFast.packedGroup 6 0x164c268849311fe10fc3d385110c3618a458d85fb0d7500d6000800316f229ac0bd8a6913ce1fb453b8a7b13aa011c003803504be00bc0348a6b083e29dc1b8861100ea10543cd8079008901a6034828107260ca2034ca0f125a155c5118797054e002415781c3070a2eac3b28bb70b26124c47f843f12261e9c28885cf047e09e435d8632803f000c53d82a714ee283c0008a6914f2011c01a858b11e604ec1c7860b003e030c2cd8b35087a0dfc5ca85571446011c553828714f6000c2cd843d1602000414b838f001229a4535817b0b9a00d43f689d5055e10245d581c3037e0ea4034875d166e204c24984d10aee0d1456f88ff091e19842e38854803f00045348a7914ee23cc09d8003008e1e5c53d860b0002129c2558297071e29a42c58433054e00245078a6b02f6173401a851b003e1fb44ea892d16aa0abc0218409111e08943b28bab14461e641c285770b26134424988ff11ba19842e78855091e2b7c40980a702ba01a2023c003008e0b6453d404794f602dc5348a77017600041c988e914ea00d4051822b1736000c5068a6b02f6011c0d289b1096a056c0e280e101ba083c0378192816f000453c8a69006a08ac0518a7701760e345cd8a6b02f6173425a823d06f2038406e848b0fc902d66c98da70b8a0432057c7b702c5027e07b8618806b29a453d8a710002000c53b8393017623a43168a74800700d40018a69000229dc05d892680832fd43e1403594fa00042568a76800729ec01a8a7d14d20004001809f015e29e430e8637139229d453b801306e20ac408c80c1017e0d542a18b6d0c0a1c2412b8041061102be001809f14ee29a4000809b07260d6204fca7d000212b453b400394f600d4001809f14d229f400089a511e5027e538877f0ec2275447e866b0fda060c3e881390906244a001ca69013e000c0478a748007027c6858d9314e217a466f80af18f6263c20787150962302415980bd01fe30cc2218e8514f600d43b08a7d14d200046fa831b0c3a02146d385c5162e2c7c53b8e1f011e02546ef87ed10da380439d8cc9019a334c36a8d9b104e000c6f48a831bfa168c3a480b51ce2285c7498681137e3a9c0c2862703ca1bc205ac9c902ea12840ed4095872602ec4ab8a711d363a7432e8abf07e20fcc2918723012a08cc50f409f94fa027c00040af815e29a405a808f14e902d6057800114e229ec01a8a7d0c3a02141d7841f0fda26fc01dc0cd0ec22b540a281590aa61c8c4ca803b0d422ec2057ca7d000212b453b409f895a29da04dca7d0ff62d32047ca770176066a025cc9115d500d601a8a7514d2000453b8371096900d653b8a7d000200d413f8a68806b0004534808f006a29dc0258a7714fa1fec206834e80970e4c1ac40358fda29a4047800111e629ec0258035013e23ac04d409f806a29ec2b0804b1701026e2b08a7114f21ef450e891b1372141c34f89d512ee2174260897909a62054484831102e61a1a047c00114fa12b453b40718bee0bb2025ca77000229f40258a7100a229ac12f8a69169a07b41c9832880a312b453b404b94ee0004535841f14fa0ebc0bd8a69095a09745b7804b00262d340fb87fb03e607b420a843106520e1c2158aa50442267c11d80cb01ba0d6a025c00114fa0ebc2568b6f006a0e4c53480bb14f615840008a6b02f6107c25682830fda275412e83590716101406d8aa5031e05540a7876b0502012c09881370b36144434b82ad103a060a025c77f14f614942d587d112260b041fe8205087100d601a8a7680830c3c5424035800229f45348393095a00d453d8041000229f45348393095a012c58a8a74806b29c4115803506b1012e53c800114d209fc48d89b90c7e12b43f6839314d602143de8a1d09de3064403882d0aa6023c1ff8358808300045348a7d095a0ebc5b7802594d6097420f8393017612b40bd84b506b20e2c20280db154a063c0a78ba70c29007e334895d0d2e19f200ec681137e1742000ca7b00021a044df87ed00c1000653d800112fa29e2000ca69003e010400e8a7d000229d4535808d14ed00060008a7a800737d405a4001803a29f453b8041003e29ac0008a6900ae000c12f897d14f1000e248809b0e8e1e741c7816f14c10006000897d14f100065358a690172000c2cc859b0a4a00040be8670800329ac020801d14fa29dc00f825f016e12443ef8a6b13aa1fb41db8939148e000401b810b04f60b4c4474003803a29f40208a6b003e29dc534805704be01c46c980251a1602e463e898f0a36091417684751866110c025856d01721dec3c48a6b02fa18ec001897d1ce1000e6fa8a6b0082007453e8a77003e02346ef805704be01c46c98c7d131e0bb423a8c33117a32445e2842f0cbe38046cd84e5013e33846648765016e387c76e8eaf0e8627543f689ad136e151c70b81090006014401e80c5020616d2025c97d004a29a46858c7d131e02e428d82ed08ea30cc5358041003a29f453b801f011a377c122805704be01c46c9844309ca02bc70f8e71192209741a6838f09223b74757804b0456029a081c235057e26aa062c5c5184e3a140bf40b784be015c2488263020a0a4c08540a78e520314495404b98fa2f146708e85014e33d40f781f5015602ec025407194ee01c40a140af992231f42e98bc4804b00944be8a78804b02e40578a6b0082)))) (q (q (q (ReplayFast.packedGroup 6 0x303404287bf080a104c06685bd15aa00842f9404d85c606d2025c3db17e900b653885e919be30240c589050002005470f8a77003e39c453c837501a609c46d387ed0b8a1cb40168a6b18fa10a41598cc91a1602f456b8cd318661b544528b1f008a2d046ce813d00f629ec594807713aa3b7402584ad1d5e0edc050809505460a840da8e850a5e377c23d807512a20a0404184f1127218340a9893c809729dc1ba8c0c808b02445fa402d8fda29dc53d827f05a1009653b83af16de0092010c52d00b601a200ac01f14ee005453c8a75005a0114535808d003e29dc00a8a7914ea00b40228a6b00ae01546c98a7b05063abc63e898f117a342c1b88de11c3e39c40008a7119be1e342b0804d14e21dfc2b587ad01d2008476e85f9125a012a026c5e900c632440328e85017a2f1407f8c0f18661b54221865f1b3613940268de9103e29ac45e8b411992300a02aca79007e140452e404d94ea2e2c45f8abe8097196c374866a808b1d8434081c2805b005453b8a75003e29e405d87ed173e1004016815114d60b4453d402d9bc200541388d9314ee29d405d84411a1629c42f48c090316103c66f871509621fb42008a7b05a2018c05e80ff1866110c2728a6b117a31f400f8a79072a00b47578b9f120a387c5fa81ad0daa197c6cd804b02fa1a346488aeb103e37a4022404b803e29d400a8a770fda29e41ca802d14f6100416882711b26342c6048a7100c629ac45e890517ea06b436a8d9b031602f407f8c331bc2197c2f4840f19be1c54258844309ca31f45cf8e1f000201844e08e85117a3abc4828e7114f20aec4ea8447036a180c76e865d0fb62e2c23f8de9127e207c32a804a808b3a140008a711472016400f8e7114f20b2c15d852d036a2afc0268b8a806f29c42f48cdf1a162d046648090805b02ec53a8123010e296c02a894a802b29d453b801f14f200043f68a7b13aa1f5400a878b0a16244c022885f005a29dc535801f14f2016c53a847b06e217b42ef822b036a15b4309890c802b29dc05d8a75002a2e5c00f8a7914f600b4535825f09023abc68580010192364c45e8c7d1812062c4828e850b8a1fb46d383711bc22fd40358217017a006459083db00da172c3968c3309ca02d466485fd1b36209c6f480491dba20cc315803717762a82026cedd125a20cc1e8846108fd012670f8a771ce229e45c58bbb0cb900b64ea868105b2135c35f401594ee02ec040800114f629c43ea89d514ea0dc400f8a79003200540be86810092001c496883307a20c7c0af802d08c23032024c001003e29dc53d80bb010203246f08c0903162fd40358217017a03fc48280150d0231f41ed806f016a17146d38a710bd2103c66f87151b261b6c39684e5117a1a3464886c919d22b346cd88271bd2380c39f8e7114ea2dfc1e083711dba303470f8a77095a3abc68580b70bb500b600f8a79005a11fc5878053009a027a00aca7701760204538800114f61f544ea87ed003e29e453a847b0196111c49682d9106618ac1d78049005a173400a40cb94ee29d405d808100322fd4604818b00d6085c000801f14f6032445e89051d0a27546f08edd019617146d38a710bd2062c2078cdf0e2a02f407f8d930db61cb42728a391c3e29dc7388a79095a3abc3018d0b035a30cc36a80b51b36209c6f48b8b1d3a2afc4ac8723105d032e53b8a7506e23032040c00114f629c451c87d513aa1fb453b8a7506e229ac3b08681137e1afc5d68049148a20c438e8413080a016c05f852d04660c4c3eb404592061e9c5388a390089005653c841f06e200642088081002a1daa064c7ed14f229d423d84290a02095403a81a9122a217c418401f803e25f453d40c5870230b2053c7610d02070a04ec4e50e6d01f645e8c0f1a161b52031cc7d0779007e53b801f000212b4064401f800203240008a77018a02ec115801f00c620fc1148543013a01f453d80d90b421f544ea847880c729dc031839306b1018e00f80c514ee032c11580bb00020a5c53d80630faa029c3b5809d00fa03644ea847881b30e7c4818bad01b2046a00fc0cb000229ec16a8a6b0c6e1d8408889c9003d032e53b81a114e9031653b8001018a12b406440c58b42000453880cb018a29f451986b4818b032c00087ed018a23242a9808f010a086a062ca710002032c53d8063018a26e44ea87630132193406840cb811e29d2062c0010c5e09fc53b40bf94e228e4191854e8173056439940b797ea369c33f40a783d6053203cc465061501a643b885b10b229c450d83d300d101d61d28a7880df29c466f85e904e501a643b885b10ba1f5423c8a710646114c2b180d0808f29dc14e8350808b1dfc28f403594f2094c1f283e080072de401a4001800229a40018a77051a0282001c04705f2000a01aca7506e20ebc23d861f0c2207ac19e84c30f36093c1878304803f169c3ad81da8013002c3898cc906ad000e53b8a690002000c53a83710969000e53d801f0006011c15380090b320c32004c00314f6007c3de891d00120bec0238a0d0aae28ac51187970b260cbc249811e8013000c0238a7b008a00d400440458006007c53d800114d223cc4bf88810276182c186401f800229a453b801f14ea0dc425a401f94f2000c0238a7b003e00d4004c60b054e002450787ed13aa24b45aa82af1446070c5d5875d0eca) (ReplayFast.packedGroup 6 0x283c51885568143015c1bb409f800229ca00bc01715dd026e61c82a50a8d023604683bc81333abc37f40959d4e16da048c0bb0a6101e612a8078811b245c5d74087809a0dda041c2b3122e0312040c29d0ff62ad203ece850ea501be73c806e80f7369c2e2872c80eb1d3c7524071942e1d42037ca171d2901ae7018e1880d3380439d40659c023862005c00b0e25017e76d870080b33b6c38240579db621aa02acedd0e01014e76e8704809b3b744354003800629da025c7db0be101260a280b8808b230c24c403b95b2026a01bc07114e500d61d18a7480431e0454b401f883e0d8a00ec4950739005e1fa8015877a0f6a000c015000229f453d892d0a4e15444438a77165229d41b887ed096a0c0a00aca77002a008453d8017095a00dc000856700ee029c1578a6b00ae1fb448189d50faa19c42cd851109da215200bca7b002a00045948035003e29e403389d50042240c0b28a7709222bfc0f681eb120e159c3f6801d077e13044188a6b0c521f2412e855300760ebc0bd8329033e2ba45b78391070e035400b403b803e29e401a8a7b000200540108b2900ce00de000856702ca275403b80c6803b159c0b287ed003900d60008015004229ec538877f01d2159c03b82af154e0e12019c765137a18f2016c8d310a1009648087850b49008601083a7199217146d38025004229dc0168bf500da1cb46858c09031612b453d87ed05a231f415980bd120a0f6c2e58c330002007c53c801500ee00cc6c98b17163e2c8445e87d513aa2ca476e822b0176175c70f8e710bfa366c413807b0e6e1d0c01b80450002007c53c8a77004229ec00a8077005a009425680331b2630243f682d118fa0acc4828bf507b6342c45e8b210bfa366c0c580bd0b9630cc6d38b17104e01ec2e2806d0e5a2c7c7578b291dba02ec00c80350fb62c247428c910076012201aca77005a006400f8a7908f600040108a7b002a01dc5948edd004a12b401985c51b4e2fd4036872d1a1630240c587ed05a231f415980bd120a0f6c2e58c331b262c5c58f8e711c3e175c45e8b210bfa366c413807b0e6e1d0c01b89c11d5e12a412e80bb1d0a01246f584c902f232441c981490e3206ac01a8052808b0e4c051811718ba22b44518809100a037c333403b82f2017a01bcd9318121fb41688c7d056624145fa83db14ee342c45e8b210bfa366c0c580bd0b9630cc6d38b17104e01ec75780bb1c3e01843468c9102f213246f58e030bb6377c00c8e85009100ce3f683b704be27541ba8201085200cc265883110be203c26784f1049a210a012c01f14f2008453d8a77002a000459480bb004a2fd400f8a79004200b412f8a7b039a00540008b290bae39c4757803718fa2c846648a771a1622f476e803b0342377a01dce1f0b8a369c6c98c090316103c03584fb017a1c4c258872d120a31f41ed85cb18662c5c58f80b50e6e1d0c53b80bb0bfa366c4138de91c06385c5418a17106a39e45298197099205e41c98c0d02921c6464880e101ba06ac0ce87e4806f29ec3f682d0805b007c53c8a6b137e29dc53d87ed093a000400a8b29004202ec0128a7b14d61fb4168402594ee026c3df40219d0a337c604818b081e29c42f48715005a364c01d8c7d056602f407f86db004200946858c330886241402586d51b3611142ad801f14f229dc1418eaf002a000453d8b291dba175c70f8e71006e207c0fd87370e86016400f8e711c3e337c604818b081e29c42f48715005a364c01d8c7d056602f407f86db004200946858c330886241402586d51b3611142ad8001002a29ec5fa803703f6207c7428a77008a12a453c82831d5e0e5412e8b291dba01dc05d8019009a2e2c02a8dea80b3377c6f48e031c2e2a0c50b8e930eaa260c04a8ea6809b016474d8e9d0b0e19741f7804d0c8d015666484770faa27543f68a710ad223443be887b018e22e405f816710a901160168d9318122414538803b18fa0acc01080250096342c36a8d9b19be062c20785e90e2a02f407f86db1866110c00f8a7914ee0a0c7578015000229ec5948edd0176175c7388441008a00dc40f40459d0a387c6ef8a77012a03ea01bcd0b14e217a466f8b4119920112012ccdf1812062c2078a710bd21c540168d93007631f415980bd01fe1b6c00a800114f62ca476e89050bae387c53b801f1ce2369c2e2872d004a12b47578d0b009630cc36a8b171b362c7c413807b0e6e1d0c5fa8037099237ac70185db1bbe00545388a7b14ee009425687ed17ea007c7388e1f0b8a337c604818b081e17a438a802d1b2600ec63e82b3017a03fc36d8da70e5a342c6198b17163e00042eb8905004222f402586d51b36209c03d87370e863abc4ea8b291dba01542648bf5006d01566f58e0316fe2a0c50b88351cf2294c7098cc900aa0f8a012c03b14f6009466f8c090316103c53885e90e2a00b46c9803b18fa0acc05e80ff0db617146d3872d004200540008a7b16523b7470f8a77003e39c453c8eaf164215cc03e8b171b362c7c413807b1d0a023c04a80ec804b00540008b29003e009453c40559922234432486e1043100ee0108a7b005a26fc00a868114ee007c53c87ed06661274168841f0fda26fc53880850075008600a8a7b005a29ac010831b0fda0b42010ca6b137e1d8400a800114e228e453b80bb0fda275424e82d10132)) (q (ReplayFast.packedGroup 6 0x3f41b880f5023629e40938a7314de000453680d908f6054c55e80b3082104fe08d8a75024e29bc0008a6d14d2030401c8a7914e60364346847b06e229c404f877d0c42089407a805d01fa04fc537800114da29cc34689c108b504fe059803102a61042018c3df031202cc018412794ea0684534411b94de00045368a73032a29ea079c3c1033103c6536868d084d036e6858aee814300040a48a68800f29a43fe80068103046c534406d81e603c406d405f80260204534403391d600ca01bc001006d014e0368a68809b0134029812680ab013402a805e810f226409f40038142000c0434017802e29ba0cfc89514d1027e04f8a68833b097453440d394d2034a0cdca69013e29ba0cccb45032f1d2402a8123009b01341bb4057999229bc0008c8f06ad013602b80030099057e001815e80d7000c0354131800604c2029c00300a50156001805480df000c037407d800601f209bc003026d06563688a7c8077000c01d411d823a29f20c9c4ff14f9004e0018012831f000c0ca418d80061a0a0c2c94514f9060e2848a7c83030ecc53e417f93d229f20bec2a714f905ee001846680cf000c033417785b229f20bac00316dd05ce0018b4282e3137c53e416f800613120b6c00308d505ae2638a7c82d3000c2374159944629f20a8c88314f9045e5158a7c821f000c1444093926e29f2017ca7d1106099a001ca7b000629cc3688a6d000229ba003ca73044a01744b8879d044a29cc02e8971012609da001c003000229ba001ca73000629c4536877d14f6001c0b34003805e000c26f8a72805f29b40008a6e800729a45378a77017600045368a7314f6043c5178a7916f223cc001808f005e283c3f687d513c60544325887303fa131c34d820b0a26179431c410f94d229cc5bc8a6f000229b4479868d014612445348a7914e629ec5bc800114da29dc001808f010a278c51f839301760dbc0178a0f070605643f6802904fa13ac3258acf1362046c5c941078dee2dea06dc10f020e2b4a059ca7914ea284405982f4810730244828082819b033406d40b78b8a369c6c98df5162e045c03484f5016d00060008a6882cf09bc5394165811e377c53b80bb0152197c1758d92813f027c3b38a6c80030004539403788be00dc6044163944a261a024ca1d0091056e066815a826729cc3c1868d070a14842cc813282bf0274398874315061d245a28055024601341bb415d94e6000464787c3120a30245368d0b1992005a0adc8c101b505663fc8a7482af29b40f286d9178d05561b68a70827f0a542bc821500b6029444a40fb83aa04fa039c1e700e502fe53a89e30caa28e43ea88d1140202fc07d80290e3e1c9425b8659163223ec48088ab13022ea42c9841a82a329d40178a0f145210e450a88770a1e0e5c201412b94ea154c464857c809318dc3b080488237016c28a88968203040456d8a5481a309f4068800500b62e42080ca5516e23824705833f0dea237c09540659bea211403288b5067e37f40e98100814321b4050406b9bfa39c408c806b0e86046a06dcdf51bbe036c032414d908e1f82050c13517e203840504103818a323c5368985020505266478a6d028603fa0a2cc0908be323c53687c30207040c4878be082872414109413f94da10e42ca88150a1e17d209ec5c517e104b6459829b0a05048639885d500d501d66fe8074818f211403288b5067e37f40e9813e80eb323c5368c7d018e29aa02cc1210ea601641bb8057025a3a8c09e8074827f2fc42e18bf8818f29545b88e091c1622d437a88e50de6031a04ac8d7012904f652c8e70801710640054139811a1062097c12f083104c65418130826724bc28241318b4604c2076cda717f204ca050c7431506028203ece7109ea37d4076807c826304c409c413b8b3a179a09cce7100dd04060808bf082372a0c037411182222b6c08d40a1968a01c40504099885e2fca03ecdfd14aa01be037807d00aa02641bb40cb9b4e032a09bce71026d028602f8123014104de037807d00aa0e2404cc04d01323a1445441338b8a19b2043c66d17e204cc0708086826b13d4088413389ea0272043c7431506021a098c9890ea601541bb804d14b2048a043cb4500e2014c0918086811b0ec404680c4825f117c0c585c880b33aa402c40999d520262096cea90b6d049e753805880a73a9c02941239d4e0262090ce7b1d1d047e6ce844480ab3abc02a405f9d5e017a034cb1f00d1046e2268068823313940344117963e1cd2089cb1f0e6d04462268736802b00542e5410d8dda37aa063c2e1018d005e086801681af035c539402193a60082086c08308b101ee1e7807a8217328c65281e30af5020e04180c48213342c57540cd9bea13d442240978a06025c11380cd02350416130889d0731040e00a8ce8820310bc46040ff96822b1c09640178bfa183c5638c7d002d03ee53885630e46290a07bca390caa1df432c40ed9bea13d4467407780ee0aac06a40e98dee08b2070c4f50e61037e5388a7b0efa19544f1824281bb2f4c1f783e9025d02c653c842507b20f7c05883e704f5036e6fe85c517e1033674d8e9d0b0e19741f78133019903663ed8ae3176903562928606819b04d454340ad94da07940568314809f1fb402740cb827a37a2064cce1018f369c08040c5876214d205cc41912dd02de6ef80b4814f) (ReplayFast.packedGroup 6 0x295408088b5067e074c66485a8807729cc007800114da1fb43ec4039815a051c0ab402d800229b4007845c805329dc0018ddf14d202d41ba8c0c8027003c0008a7314da065453d400f801e004c0c28a6a802700e45348a77017629cc0008a6d001e29ac33b859f000629d404287bf179200a43f8801314e21df418b86cf10a201240ea8a79075e16440164039800229b40018029002629c432a8a7a805300040078a6914ee02ec3df800314ea02145368a730b3e00e453d401b90b62164173849317520dcc0b1400f803629dc53480bb0f7e0a7c3f88047000629d40428a73000229b40078a7b13c61f54014803902961924325804b031900e60008a6d0fe2278c3ea802914ee000c53a8417006e00ec02f8a790112086a01bc00314e600045368a710efa02fa018c8af115a12da015c003025600045368ac9142a22b420d400f94f6000c534801b002629c40008a6d0056145402d8a730efa29dc1c980bb0f7e1954206800f052a20442668497014a067a007c01b000629d40428a69179229dc05d87bf0fe2004c0008a6d0056143c579800f000600045388a7314da1df453a849701be265c07d400f82d21214007402b94e6000c00d801314e20004536877d14f6278c34682da801f000c534801b000229b428a8a7701761efc0098a75010a0e4c02d8a99000229b42878a7314e21df43f88a690d1a0ffc2098317001e29cc538800114da1df42a9872309b213f405281df0101003e21c827d0a3a1edc57b8537001d004e53b8a6901761efc14f8047072629d40428c0d0076124400987fb00be27fc0c68a790ed6063c1e2807f011203ac07387db08160fe43de821b14f60bbc342401b800629d453d801b0e2d00760008a6d13c61f54014800314ea29cc01a82a91146230c46388410411006e0008a6d14e629ec0018a7514fe05fc0be81510d1629dc53480bb06320a743f887d306960de44c6802b13c6319c0b88b6100662d545318555080a29e455c8a71092e056408b8181003a124c52f82690aea244c427826b04f201b402d808104b6194408e801b02a609640b580dd07b900ae5348a770176103418c401f8002323c53487c317e9000e53d8a7714e60004536868d0006060c53483710969006620481f88007000c53d400d9a163324050400394e600ac4be8a79001a000c019800114da1a343f689dd14ee29a401880d908b61f6400f83b7136e24bc09980bb0726006401b877d0caa20e4431800f0742039402d822503622bd418e847f02de045404385c102aa1eb451b895f04fa10e4057884a806f342c0008a6d005600c422e8c7d14e61fb41db813318122fd4647813914d2241400a8c330b8a369c029872d14ee0e4c1b8808b0d1a00344be8a7901b212a40ce8e71000600cc70f8a7119c205cc05181051992312403688a501422ae46c980ed17f2132409a810d0e860384541807d004a04b4038805502463a145a24031811e29a2015ca77095a023c534400d805629a453b80bb001900ae535800109c629b2008ca77000229b4256845c801b202c53b400b8e9226240b8804d1ce20252003c00714da0004537400780061174535400394ee000c536800114dd000e539804f0236342c53a8a7314d20dc46f08a791ce2049c537800114da323c70f868d01b2000c5388cdf0bd221ec04f877d00c6003c05d8c7d17ea10642d98225131e30cc11889050fda006457a865d14f63a143ef89d7125e24c403086550a42270454a8c09028a00440aa8aef1b261bcc0ff843b0cbe04246f08a75027616740708135150603ca001c11b14ea29e40938a7314de000453680d9000600fc6c9868d1c3e323c254847b033a39c46858a6906e2378448287ed01762e5c5e1828703d6053c087848914f63a143ef89d7125e19e4251852118fa00dc1298c090122263c05e800b17ea00640ae84b1002a0032001c12714de0004536845d18fa323c5fa813913ba046c53a8a730d1a29e400f87ed0fb217146d3800701b2387c7388d0b14d20dc46f089050176006457a8a7b1d0a197449881331812014c00a872d186600446c98b1700060574460401194ea29e423d8078801b02c432e81d3199230cc0ff865f133605e407c813b05e238240af40078236049c53a8a7314de000453680d9001a046c53a8a73024e29bc0008a6d0d1a0894534800714f2036423d83710f3a1d143ee8621049e08cc07787ed02c21f6449e802b079500360b98a78800f29cc537800114da1a340068225001e29c408d8a6f000229d45398a79024e29b406c800702e5003e0008a4d14d9003653480c10072046c53c812714ea29cc537800114da036423d83710fda038c0b0845d138203d407e80b3173a00c2003c11b14ea29bc0c4814118fa00045368057199229cc3468a690182003c0068e1f191e39c468583711bc22fd4062822f15ae30cc02e813f023629d40938a6f000229b453480c1007200440078a7914e60364346847b06e2027c3be8621044a001c07a80fd029200c44e0845a80bb33840ff805d037e30244828bc3028603fc6d380a90196047c5fc80e1026a2a0c1e0806f01d21324147842280bb046c53a812714de0004536818914d2030401c8a7914e6036423d837101ea017407e819914de00045368a730d1a270422d4199816600c40a984108313000422e8a6c829329a401c8a750182))) (q (q (ReplayFast.packedGroup 6 0x7a409d83690fea0052004c0271a1600240668023167216745a080290a3100360068a7a804f29bc0158a6914e629c4001802714ea0004536877d09361a345df402b801a29ea013ca7b004a29c200ac9890dea1be4013400b80160052014c00b0055009e0058058804b002c5b040218016064a00fc00b0301007600587168037002c5aa40198016319a009c00b022d004653f800b801629da007c04114d1002e007800b14f5003e2568a6914de23cc001400d800e29b40008a6e8017001c536800114dd00266fa8b851089001e5398a7712fa39c453c868d14d2241400f8c8f0036002c6708a7113ae001c05d8d0b1c3e00243f8849106de028c1c9800f0952129400c8b0902c20edc4978a6f1992015c00180330022004c29085c5136e09c4166829905920a4c5358c7d017208bc60484e917ea364c558832b0f3a22840068c330252005c01288cb02da05cc08f859d088600746ef886d027a04443fa8121020e1d0c037400f80ce000c537400994d2006c537800316560dc46ef8d0b0016007c647800904e2364c258837906d60e540038cc91c3e02ec4be8e7114f21a344828ce114e2019c051800f095211740098931125e14845358c7d0172302404b8bf51866041405084430876197c09d859d0242044454183c100e201540918e85168900765fa801f191e006c0058ce113ae001c2428473006a042c03b83690a2633dc2b882e70039007e0008a6e803b1fb447d885480370654539400b800e002c5b0400f8fbe29ca005ca7714e61df434689d714de00040018941097a16043f6814d14f200840078a771a16015c664819b14de018c56b8c33045e000c5348a730d1a00044a082711b26110c00380330efa275c0a68021007202ec1c980f100b62a6448285811ce229e460486550d3217a45358e1f11e22c5403382bb1bbe337c41180db02ca002c32e8bf504262d0409d8e8502bd003e53480bb14e60004078805b13ae1a341c9877d0caa1a6443180070066000c06c83850c42018406b80d5039e061c4db81b1063a003c08a81730122043c2428663008a30c44ff400f971e1eb4473882d0dd21edc46c889e801700f40928072800b046456d809c8007003c0028b11003600140008c8f000629d400780131bbe342c53985c514da29a46d38c6701a61cb400e8ab9004e37d40148a791ce229ec742817f003e00ac53b8e1f131a29c405c84a7095602ec1c98b751b2630cc04b80b5016e01943a18a8300161fb40198a6316aa05dc5d58043022e06045358547064a07a404c402b98ce29cc017817d000200ac0538a7c8057024c0724029800229cc0b88a6c804f000c53a8c670d6a229c01a88bb116e29fc0008a6d158613ca00ec00114e61a34536401b801e00140018a7500a229ec00ac00114da29cc27c80cf0c3500160008a7314da27743f6868d0c0600143c185bf032216642cd81f104f208dc2f088f8800b29cc0008a6d000a065453d4005800229b453987ed003600a46648a7b1d0a000c6ef8d0b000229b422e8c7d14d224145fa8c8f14ea004c20c8c09002a30cc5e28a6b002e02a43f6801b0dc2175c53b80bb1c3e17146d380530e5a29cc0278e7114f20e4c051806d00562ef4438801d0b2e00140af80f7004e032a015c00114da29cc00d80250b8a000c53a85d71bbe342c007845d18fa29a44828bf5191e004c20c8c09002a30cc0548da700a61cb445281130fda1b8453b84a9094a387c0278e7114f200cc3468179019604840af81311d363a7409687f51316035c4e680c88053192401b8a7a804f3384050401d8fda000453689dd14d2008c43881d30522034200dc00f14ee12a42528e1f1a160004536845d18fa29a44828bf5191e000c00984191812005461985c51b4e014c3968bc514e6013c7388a7914d6377c6fa83931d0a006c51f80a309223324055806d002e07a445280a902f201a45fc80cb0e8603346fe806b150629545a28a570a06065a00dccc914e60004536804f1ce2387c6fa80031bbe342c22e8c7d14d224145fa8c8f14ea004c20c8c09002a30cc66f810314e217a457780a90b8a369c029872d114a01a43a18143018e2d0454180cb00ea01ba009c001191e0232007c02900261fb4539800114da003c248803114f5003e0018ddf1a16003c009802d181200fc6198a7714d230341ba80b51b2600ec03d80bb0f7e0e4c0008a6d0fda00a43708a750bae387c539868d13ba17146d3817b14f625f453c8e71003612140b487db09ce0ed4742820d028229c4460879d17e2009c0af81250b2d006e0008a6d14e600a453d80250faa1a344ee800314ea00cc3f6801d005618a4420801b0aea0faa018c649006d00ae53b8a69181a0dd40018a75010a0004536800f0fda00a437089dd14e600ac20d8031100a0582016c029000229b42858a7a805300046858c8f005230cc09c80011992031456b40299bea00ec0018ddf1a1617146d38029005a1b7c3968118805b00b453d403f8002323c22f812f19922b5a01dc001191e0022016c02d18fa004c70f800f12fa39c43a1803b0fb629dc53c8175126229a460683751b2624140148df5000229b40018ddf14ea342c2e28c8f1b4e04cc5fa8c09007e31f45358a6914ee30341bc80bb07162414539800114da1a344ee8d0b191e05045bb817b091a042a01fc15b11822a0c5f881371bfa) (ReplayFast.packedGroup 2 0x2ae4002802114d500165348a77004e387c1ca8a7514de007400880a300da2fd40418c09031602f46648ad71a1630cc069800d131a364c22180bb052e0c6425587d306f237d400c8ddf0002323c0078a6d120a024400b865f000a002454185a300420094019801b008631f46708013003e284c050809b043a)) (q (ReplayFast.packedGroup 1 0x29bc534800114da001c0048a75000a1e0c24d80c302cd0026005800480030004537400594f63a1453b8a69001a001405d849a800b29bc0008a6d0d1a) (ReplayFast.packedGroup 0 0x29bc0018a7b14e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400a000000400001000000000000040008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400a000000400001000000000000040008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400a000000400001000000000000040008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 102, 156, 178, 205, 207, 218, 235, 250] 0x40008000400a000000400001000000000000040008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
