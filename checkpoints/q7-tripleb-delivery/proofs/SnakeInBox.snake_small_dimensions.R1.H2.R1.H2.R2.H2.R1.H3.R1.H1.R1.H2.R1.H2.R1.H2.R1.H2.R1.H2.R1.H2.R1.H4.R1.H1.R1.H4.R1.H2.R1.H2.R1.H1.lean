import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10de14426)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e27c4781f) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf7de825a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x128e4a276)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x129822)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13783e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde13c1780f)) (.fork (leaf 0x1171a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1035ff260)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x136e6627e)) (leaf 0x1de3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x10c16f) (leaf 0x113e2026a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfe5f525e)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc7d8830e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x130e5a27a)) (leaf 0x3d03e0780e91c832054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b8a6)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb7d68236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12163b272)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10960b264)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x124818)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x13b66f4dc)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 6 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b924c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5602c)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x12ce52278)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a8a4)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x11a804)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1388c0)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x123816)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x140850)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe5dc4250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1005f93f0)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x133e604be)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf3de0258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x125643274)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x133836)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12589a)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13e675282)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdf5b724c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1348b8)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e82c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13c848)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea5cd252)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x14224447889) (leaf 0x137e6827e)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe45c124e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x114e2226a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619431823) (leaf 0xff5f73ec)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x132e5e27c)) (leaf 0x1de3b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf1ddc256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x12363f272)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10a60d264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd8daa248)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x1418d2)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12781e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc658523e)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13d8ca)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee5d5254)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5d64234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11f637270)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10760740c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x13a66d4d8)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe75c7250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762744c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1025fd260)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcdd94242)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x134e624c2)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf5de4258)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x11d88a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x126e46274)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x142854)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10e615428)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf8dea25a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11e80c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x13224444809) (leaf 0x129e4c276)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe95cb252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a62d26e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x103e00260)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xd0d9a244)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x10d18f) (leaf 0x13766727e)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2c45782f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x11462126a)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfedf63ea)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x120810)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf0dda256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb8d6a236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x12263d272)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xd7da8248)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be704de)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe0dba24c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5a034)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfbdf03de)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11f80e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x15623445883) (leaf 0x12de54278)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb4d62234)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11e635270)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x106e06262)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd45a1246)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16228448889) (leaf 0x139e6c280)) (leaf 0x1f63ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe65c5388)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x116e2626c)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1308b0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1346614c0)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf4de2258)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb024a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x13f677282)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x110619268)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfadee25c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x12be50278)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeb5cf252)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11c63126e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105603262)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xd259d338)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13866927e)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0x128820)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b9))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x11562326a)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619431823) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13365f4bc)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbbd702de)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x13de74282)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1358ba)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12f82e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc758723e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x12fe5827a)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xeedd63aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xb6d66234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x139842)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11862926c)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x14d86a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x102dfe260)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xced96242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13f8ce)) (leaf 0x1f63bc758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13b8c6)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb224a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3283505a09812a24842014) (leaf 0x140e7a284)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 41 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf85e925a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12964b276)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc758e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1378be)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1035ff3fc)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x136e664ca)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe35bf37c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc558a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x113e2043e)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf625e)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc8589310)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13165b27a)) (leaf 0x1101e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf05d9256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb8569236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x121e3c272)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x124898)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x13be70280)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2c45682d) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x13623445883) (leaf 0x12d653278)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb4561234)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11de34270)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106605262)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x123896)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1408d0)) (leaf 0x1f63ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x130830)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13466127c)) (leaf 0x1f63b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4d897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf45e1258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x13ee76282)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x85)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12e8ac)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13c8c8)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xeadce252)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb255d2b8)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11be3026e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1318b2)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd1d9c336)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x16224447889) (leaf 0x137e684ce)) (leaf 0x1f63ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c1380)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf825e)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13365f27c)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be2844f88f) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf25dd256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba56d236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x13a844)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10a60d418)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x13d673282)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c436)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xee5d53a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb6565234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11fe38270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132834)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x13ae6e280)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe75c738c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x117e2826c)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1025fd3f8)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13f84e)) (leaf 0x1f63bc758cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbf57723a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13b846)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10d613266)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x1428d4)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [119, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdedb624c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x134838)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf95eb25a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e88c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12a64d276)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe9dcc252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb155b2b4)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ae2e26e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x103e003fe)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd159b244)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1376674cc)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe3dc037e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc4782f) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x114621440)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f725e)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x120890)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2844f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb956b236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x122e3e272)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x109e0c416)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x141852)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba372)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x5b036)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xfc5f13e0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11f88e)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13d84a)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xeddd4254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb5563234)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x107607262)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd4da2246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x13a66d280)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe6dc6250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac6d8cb)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11762726c)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x101dfc260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x134e6227c)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x13f6774ec)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622b45582d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x110619430)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x12c651278)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12a824)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xb355f2bc)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x138840)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04262)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1386694d0)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1288a0)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x115623444)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1005f925e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12c8a8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbc5712e0)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x124e42274)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12581a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13de744e6)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11361f26a)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x72064)) (.fork (leaf 0x1822844f891) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc758730c)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12b826)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11b806)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1398c2)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x108e0a264)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd65a5348)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x13b66f280)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac738e3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x118e2a26c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2340e80d)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x102dfe3fa)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x13666527e)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf75e725a)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x128649276)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x117195) (leaf 0x14167b284)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 3 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3be611382231cad3bde116822b1cad3bd66928d349d673acc5b44ef39d662d9a778ceb316c93bbe7598b629ddb3acc5b04e8d9d1a29e2775ce8d14ed3ba67468a749dcf3a345394ee59d1a29c273ece7d14d53b8e73e8a689dc339f45334edf9cfa299276ece7d14c539ee73d8a4c9db739ec5254ed99cf6292276bce7b148d3b5673d8a449da73a7c51e4ed19d1227aa767ce8913d13b3674489e69d973a244f24ec99d2a2722747ce8f13713b1e74789b69d233a444d54e859d2226a274cc99b1d323a144c64ec59d322622761c88b0c913b0644584be9d7f222c1fe4ebd911e0f0a75dc4c90a813ae62a384bb0a393ade24f84a111593ad65bd865716f93ace5ae8e6516bd3ac652784bd14a13abe2e585cd0b9e174472e8ead8d461a9c4564eab822e224a754c7fb112600dc44d4ea78092010a752c7690ed63962751c9c113863a061fc88949cf729047318a429cfb297c5308e8b89aa224c05d84d7112d3a1e52788d914a13a0e53d8a7d1cff034c06f889109e6224a746ca6d1cd629ba74eca2f145a234c5024ea1811a286274fce9f145228647498e9f1d2e3a245148ea113b627ac4fe8e9f1d123a545148ea1145628445098a0513f227a474e89d89d2727bc46889f09d4328644e888c713a53a7e74f8ea11d1227b474b89df1d26273c74789bf1d1a39fc7418e871d1639f473d8d331a62253a73dce7b12b939f673e896a9d173a2c4ba4e879d0e260a741ce83132539fe73f89a29d1b3a344d84ea19d123a5c74a8e8f1d22280450189f113d6276c4ee89d3139626e44d58ea11d0a3a044c5898d130e25ec6e089789d43266c23889969d3f3a2474b8e95142a285c5028e9b13fa27ac4ee8e9d9392270446289c29d3728144f788cd13e13a6674c89771cbe25e274cce8112f53a264f08e6913c53a5e74a8e9313993a5674a8e971d123a14740899d133e265c4c5898d130e25ec6df89789d2f3a444d64e959d1e26ea749ce931d223a344d74e939d1e26f2748c9a51cce269a747c9b31cc226d2746ce7f1d12268273fce831cfe2642741ce871d062602743ce8b1d0e25ca745ce8b1d1a34c4697894c9d1b39ec4ad4e8b9cfa25a2744ce7f1d0a263a73fce831cfe25fa741ce871d0625c2743ce871d1234bc696894a9d1339ec4ac4e879cfa259a742ce7f1d0225f273fce831cfe25ba741ce831d0a34b469589489d0b39ec4ab4e839cfa2592740ce7f12da3a047418d291a4e2512741ce7b12a53a0673e89609cff39fc7408d2b1a52251a740ce7b12a939fe4b18e7d911a257a73dc88912a139e60048907001539de0048905001539d60048903001539ce0048901001539c600488fb001539be00488f1001539b600288bd000d39ae00288bb000d39a600288b9000d399e00288b7000d399600088b50005398e00088b30005398600088b10005397e00088af00053976447888b1151396e4468889114d3966445888f1149395e444888d11453956442800a9ca722040054e5190fe002a727c87d00153936430800a9c97217c0054e4990ba002a723c85b00153916403800a9c8720140054e419006002a71fc801001538f63ac800a9c771d5c0054e398eaa002a71bc66b000d38d633480069c67199c0034e318cca001a717c663000d38b633080069c57197c0034e298cba001a713c65b000d389632c80069c4718ec0014e218c72000a70fc6370005387631a80029c3718c40054e198c5e002a70bc4eb000d385627480069c27139c0034e1189ca001a707c4e3000d383627080069c17137c0034e0989ba001a703c4db000d381626c80069c0712c40014e01895e000a6ffc4ad000537f625580029bf710940034df98846001a6fbc421000d37d620f80069be710740034df18836001a6f7c419000d37b620b80069bd710540034de98826001a6f3c3e3000537961f080029bc70f7c0014de187ba000a6efc3d9000d37761eb80069bb70f540034dd987a6001a6ebc3d1000d37561e780069ba70f340034dd18796001a6e7c3c9000d37361e380069b970e740014dc98736000a6e3c399000537161cb80029b870e540014dc18726000a6dfc391000536f6003838f000936ee003838d000936e6003838b000936de0038389000936d60038387000936ce0038385000936c60018383000136be0018381000136b6001837f000136ae001837d000136a6001837b0001369e0018379000136961ba80089b470dcc0044da186e200226cfc36f001136761b580089b370da40044d9986ce00226cbc3650011365619480089b270c9c0044d91864a00226c7c3230011363614c80089b170a5c0044d89852a00226c3c293001136160fa80049b0707cc0024d8183e200126bfc1ef000935f60f680049af707ac0024d7983ae00026bbc1d5000135d60e980009ae707440004d71839a00226b7c1cb001135b60e480089ad702f40024d69813e00026b3c09d0001359604d80009ac702640004d6180ba00126afc05b0009357602c80049ab7015c0024d5980aa00126abc0530009355602080009aa700fc0004d51807a00126a7c03b000935360028023000d352e0028021000d3526002801f000d351e002801d000d3516002801b000d350e0028019000d35060008017000534fe0008015000534f60008013000534ee0008011000534e6000800f000534de000800d0005) (ReplayFast.packedGroup 6 0x28b451f89ef1d363a844f88a2f0896270a750c9c913ba3a844f88a2f08c6274a750c9eb13b227a44ff8a111d422892767cecf13f23b4c74e8a0c9da33b4c74e8ed11422289c74f8a3e9d0f3a0c543509195362a648488a891d0e2a2a848cedb14b23b8c7758e919d062a1276dcedb1d223a3c51390911da2284a748ca3b1d1e288450c8a39145e23545164e8fa122283c5068e9b21273b344fa50919d9a3b3c4fd4ecd9d9a42448498e8f1d22423c74c50939d46271a848d08113ad423e44d908f132e0f044ca508f9126265c01c8994a11b2d3c7378b50a1172e247368b8aa113226c5cb81ff1731421e62e875318bd4136664902119953df644f8f7d19ea41346794f7d9efa2282764cd151cee345a842cd1d1cf2347a768cecf13fe3b448408e9713b53b3e76790851d463b22842d08113b1420e0588125023d42064e8841113a535ae44981171ad6046a83fce691cb541f61d5851ea0f7132429f507991321a4c34c83af1c4a397283bc7410e7a22b283ad04d10160d0a839c1df048941c671a8e5ca0df16cc44a506d995a0b9c657506b88560e941cf50699d1610442dd8168a0cf10a42158e58a0cb3c9472c5063912a20c42d75061912a382470285aea0bf22546ef8e5d1c1a384c2d7505d912614f4703905b9bbe397282cc6d11139415e2d58894a0ab04f44554e079126407c703853ca0a72c1c58485df112941460b58896a09f1f6c49487e2a09b0d4444f504b867e2282824c61d0905411e450884b0eba2072822c5191121410e4498e051c1a14ea818c487206241062498e5ca07f01d4146826ea07b227c18082a7059540ee166903985c20b8c72d503785760ae472b503585fa0c0c45550338d421aac72e5031890e37ac241502f831a065447785f6a05b1b4c44e502b869e0a941a250298dfa3d0c3795027913a39741f490259e0a1b62811c557115940863f88898a03f14e4449501d836e406e061818ea033144c08488e10205405e44e825906a6078c1215015960e05d4584501387da115a808c5670ac622b2807c5650ad622b26bec89311363ee41898f850426045c6be900d9ad6396a805c66f1cb140263cc87931159401e21787309efb33cc67a8f7d10662272802c541121e14fa801c7190e263972800c6710ed21f6a7ffc8db02393ff63c8879711593fee7ad881c9ff31d843af8e589fef085444d4ff595722b3a7f9c4ed1e493fc63228e5c9fdf212c36286551fdb1bf448c86f69c471b6c44e4fab853e3eaa70fc8991c3e388c3484feb8caa39627f4c6551fb93da641f8f689fcf0ba44554fe591263d6446e8f169f2b3e544484f5d9c023d727f1c4cf0f053f3e34e8fce9fc31c444564fdf88ca11c422f4fdd90963c4c3c34fdb9bd237c42444fd999ba39cc66f4fd79cea22aa7eac8e903193d0e6f78f429ec306bc7b04fd38caa1e0a7e8ccad195e1e743cf8e5c9f9f125c3ad4fcd9cba191436d4fcb8e9a3c727e4c26f11ee09aa7e3c4f10fbd3f165fa8c0a9f8731ac7388c6c9f6b33fc7da4fc191f20d027dfc5c7112d3ef6152833a9f773e447ba87889f73226c18982149f6f1afc364826a9f533e947d487889ef33de46844fb59ef2341a7c4cf8911393ece27684cf1e553ec6422883b11593ebe3298f449f5b188c30e862b1ec2225a7d5c34f06853e8e7d184889f5322647188e350d1d3e9e300842d08b13e9644c8e251c4e1a3a7d1c90f09153e8644b814f1f3622527ccc8910c023e627cfc1e3113d3e763ae884d09961e0a7cdc5cd0b8d3e6627d8f979122146470685169f233e444484f479bea3d1a7cace131c1e14527a3cf471cb93dd67ba88909f2710a41f24f919c2a384428a4f8f91360c4c10b4f8d8e921ce41364f8b9e923d5c7a94f4791323d1c719868e9ee321547b84f89849223cc1254f479bea3d1a7c3c5490a813e1644983131e2d3e0e3ef89430fb93e062a4854d11593dfe65682e5195d3df6679835719e93dee38a88ac9ef3340c73a8d049eef134c3c14f759c0a381c28a4f738b26164472c4f7189a616f27adc6c71eb53dbe228845309113db643588869ed7120c48e84849ed321244564f678b1e163472c4f658c0210b422b4f63886a115a7b0c14303153d2639c8f489ebf13c43f24f5d9bfa145a7adc6c51cb13d6609088929eaf182444a4f559bee383c72e4f5388ae247422a4f518e921ce41374f4f9bf239727a6c83d108e22b27a5c2cf11e60b427a4c7430e922274112826c9e8f38bc72e4f458df624f437a4f439c6e39727a0cb0702da2c22783cf0711393cfe146889a9e7b224430084fb1e6d3cee19e88a09e73190c3484f3791220ec43f785169e6b01341fd889c9e67224c05c830f1d553cc644883af0a96147a797c6f31c521be2796c897109e16f2795ce630b0612e42594f29829a050c0a5814f112e395c42a85bd1cca134472c4f278aba158c7824f259126133c29c4f239cc612e427b84b29e43398c0a1814f112e13442594f1f8caa1bca78ec6fb12661be278dc84b0d621bca78cc70510821bd278bc11b11253c56301860b11593c4e3b287671cb13c4637d89330df13c3e1578f0d86c20ce2785c36310b2225a782c7031e093c2611782311cad3c1e77d86d71e0b1c1c72e4f03899e1d9c2594f019126150c492853c9dff20e441883409dfb1abc3598e589df722743698e2f0dad)) (q (ReplayFast.packedGroup 6 0x47245554e91a39242445584ee79dce2a4a8e4d1c91d223bac7718ed91db6296a8e4cee7152d471e7738a949deb343c77a4f799a023de27beccf11ef947166778f7ca19f33b486751c399d6433a7ecccc71fb147066628fd8a11f330c84751bf9982423a762ccbf1d89421e8de8c7c9d0b316c7424ec798b23b1a7e1cc571f86421c6324fc39f8631ca8ded1bb237a31448438c60a37b3f0c63751bb987646e661391b7982246d65fe91b397d646c65ea90b5977e3ad68448ba89daf2de476b4edf96ee3b7a770cb751dc1422e5b88ee8a1133bb4844908b16de3ad45bf508ba1162e32844d08917353ace59f8eb29de72cf47794ef196763bc2846cb371ddd3bb68d78eed211a2cd485a8b44a11b42345a951af963e46b658591ab95ea46a656f91a7959a469655b8ed595423b767418a8c9dcb28cc8404e83a09a3a0c7728edd14a628c476a4e839d0629fa826ca1b1d9327cc5034ecb930e3b2a842c9851d953bd677a90851d92346a842d0851a453bd677a904d1d923462826d0851a413f667ec8cdb209a33427eccfd919c9423e8478cd9209a333a847cfd919c53b167628cd7209a3332762cfd919c13a16742908718d13a167e18c769d8f3b1c8438c669d8f3f0c63a4ea39d46421c6314ea39f8631c276bced71d463ad45c34ea3a1162e5276bd08917453b7e76f8ed71d6a2e1276bd08b17253b7e8448ba09dc33b8476f8eb517053b7e8458b909dc342245cf4ee99dd23b8475a8b809dc3422c5c74ee9a1122e72759ceb31dd242d45a64ee9a11a2d6a779cef31dd242d45a54ee9a11a2d62778cef11dd242d45a44ee9a11a2d5a777ceef1dd242d45a34ee9a11a2d52773cee71dd23b6452b8ee09dcf3a0c5415081a1023b9c76f8ed714a942067418a809d973b2c8408ea31d8e3a14762908ea0471c1438090231e093cfe33986791e7e09aa8d1ce6301b202cc05051a181a2425283dc8930a8e41ea8cfce7710ca220a8cec7530e4209c28cdce6305460294050507d9122152c83e51999cc2017c0288042a0d7397c8354f6d9cc6035c05a80a09cf339e47b650138866404a7f9cff31125465e7308f929f43050c7d051958fd21fd43ef4eb99d7222428c9d09703853c0e7318f029e1f3c3c4505191945e1264516518f88b2244c22f518d831a238c0c8518b912a16d448a85b2a31339ac17180b1024a029c05f5187868222827aecf5d11213d2e7a5889e9f671d9c7d951858a7a224a8c1c3411141460619c88a0a2ff0d0c450517d8b8a225a8bdc5c1112d45e62d88894a2ef16bc44a51758b6a22528b9c5c3112d45c62df8896a2df39bc319516d8a7e224a8b5c541112545a628f8890a2cf091444e51659cca18f28b1ce731011458673a8862a2bf39b4336515d9cee0db28adce69084d456636c889ca2af1b5444e51559cca07628a9c6d71139454673383daa29f39c43ad514d8d3222628a5c69711314526165889ea28f398c0505145848622728a1c24711394506124889ca27f093444e513d9ce20a6a89dc24b113944e67308042a26f397c0125135823a224a899c2d3113d44c6164889ea25f0b3c44f512d859a227a895c2d1113d44a673580bea24f39cc19551258232224a891c10d112144860838890a23f0424448511d8216224288dce630965446673781cea22f146c44851158a2a2242889c51d112144463478898a21f145c448510d8d222262885ce771105442634a8898a20f086444d51058426226a881c8211141440641288a0a1ff39e444350fd903a228287dc5ad112943e641388a0a1ef208c45050f5903e2282849c33b114143ce73083e49d2739e41bb4e8f912213c43f7851aa19b00ac44c83b511213b6676c90cd146e28b424c8a2ea19b43347478a191d263a3c50c90cd21e6424c50589f31d9642047518ec71d0a423c7628985117e261a749ca0514123a4c84950f393de01944f850f183620652877cc2320063092876c89507ee20c425e85aca1d7041444850e983f2080472b50e780e601bc72b50e58bfa0fdc22d50e385061ccc13750e1912603640598eaaa1bf0ec47d350dd912602bc0928f58a1b72acc2a78ab4a1b30aa472b50d79cf20dda75dc8930a8e3aea86ac8931e02381c2a58e5ca1a71fec868c7e1126a1f62847d08f13313a3e7478a209efb3df467c50cf9efa33da866ce8f14453a8e75189c4a10342044ea50cb8fea1f82864c53b1125431e3498898a18b22542e785b0a187334c3fe8cd4a1832c1c2e98b08a17f225444b85cd0b6a38142e250bd912a22b485485d10b6142ee6118709184942e62ad813b1cba42de7368e5aa16b2d0c84b8b40a1672c5458b8b0716122bec4768af2a16316f444b50af84d6232c13a50ad862a226a855c11f112542a6417882b1159429e38287011159429635886b51e1b3c3445050a3869e0b2a850c279051209d284fc897081e3cb284ec313018e0be284dc67707521a4284cc4f709fa396284bc1b50c4e225a84ac19b03193a660cd818d1da705340a58e569d430a341478e9b881e120a744c89309a6407a74bc8930ff63c9274ac8991baa37743474e9f84aa1c2444e4ecf842e226a768c50b0a1a396273dce5f073d39f628385011cb135de6b48d771cad3a3644b84cb0b9a1702743cbd104422f4a848d0911d0e3a3473e8edb14ba39ec7688ecf1d3e3a5474b8e89147a) (q (ReplayFast.packedGroup 6 0xfdc95e889d0e86227c93f889111423b4c8c08f0b21264afc03a80771cae4a2c06580a503264b0444e83f71fb6246494b889d07ee228493c8143112e3e8490f917f1e1645cc2e785cd252949e644e83f7114246048498f0b243e4a2c783819320c206bc8584fdb913a1d0c4508fdb113a22848c090931e164a2c0c981af112e103c244849324f14b068a3889302ba4a9a95fd093113a1d0c945918d1126487c44e874325164a6c284818ca57b3f341d6849308b94aee0c588e103214ae61d790c7256f377c82252b5a1aa2242959c6431cb14ac61d18e7aa55f224c1dd88991baa376c6ee9185218e1fdc3ff92ad8fd63ada954d093243e227445091811e163f34954918d0342066c955c8910fde4a7a954c89325124a9c0d8819103361fec75d8890a54f225c26385cd22f94a9670b8e0b22f94a6e94d8892a547424c90f8899243601ac44e88a1254646340d0819b11221fbc94f8fcd075e431c6e98ddd25414a8e44c806b11264a2495183bb254a24642468ddb1e014a9644983bb090e376c78052a39126424c90f921b113a4a6c7e652a1891a2464243529f912212ec8c585cd1c26225c8898e7f1ec14a768868dd922994a6e94190d29f9b22747838f0507ea3f3294cc897081e49e294bc3ad0926117294acf051cba19148ac4fa19f423c1a949c491080a122293bc14324ee225a7edc89d07ee1d0c0a18897081e1224249927910b241d47ed8fa1a0c23e82948c30121394a3e20590f2a51b0c2417c527f8e860ec4940528b913a0fdc90f860f1df6116c8bc90fb250f124c7aa528187ee182422b4ff19132228444d806b215e09b43a9828d243609fc44e8ff1250246047859287231a066c44a88910fde24fc945927e9fe309fc44e889b051a22643a9806b11423fc4035889911424a340a19274a51b4a343f787fb1ebd4a3644891a1212a14248694ff191263fc444d828d0ea622840a18895112e103c75084891b9e215493c4ff1a31a46040cd8f0b112a22443f78ff124fd4a2e06e8e7f0fb94a1e44c928121260a343a9806b1126225490f9287251313c4284909511214a1e49f8893113a4a0c7ed9285877646146ed8486a507225449f88931c0e13241de916b1ff2383470983ef22ed4a0644e828d0ea622840a18895112e103c75084891b9e215493c4fdb913a3c147ed527f9ec2225c2078ea10912373c93cc8970df249e48b9527d833206a40c74ff181ba39fc3ed4fdb9e0e388c7ed8ff0a4f706640d38190a4f317347825277898e3e8293ac89709a6103c42a90b0a4bf180492f52739d161e0a90fc839243e2272938cddd1bb21162937d0fb1be641ba936c49107e2116a920d241112d49ae0ac815b1d5549a603380691cad499e72c92571cf54996265917ca47b050c91e52638fce1f8a930c5fb24bf13bc2fb525d9122448446b9122a4b70c3444d5259874e39ea92bc50309fe396292ac0cd1cad494e27c84f51cb149461d48e7aa49f0a8c1508e56a49b02d48a3524b9bda37dc244524987e6124422d4f9b912e132c7cd52478bf6491627d85f6a48722741fa91791bf6454a920c4030b9e48fe7df892722e548f60359220a47704fc8d14fff91263ffc78b50d9854e436291cc84d112d48de0d681bf115548d60138069018a44da7d5cfab114148ce053911ca46317dc0a1861b112d48be0a481471cad48b60ef9154a45702cc8a35229856e0ad472b5227824a04a472d5225855a488e1a78344a44306bc0cd80c30329487e1ab889ea43b10f4879521b850e1d1444e52198406081472b52178aee225290ac73b1131484e3238898a4231a8444c520f991a328a906cc8d193d3a8e63f8c531d45482e6148c3ca4132ffc60c520797fe304a902cbd717d9480e8448bc0a4032eac5e0508b97562f1a777ceef21154236846908aa34f2c3459051af961a2c9a776d1a515ed3ba65708af6a16b2b8457e4ed59daa2b3a741ce83155146de5478aa8a37b3a0c55151bb951e2a8a843d087237646f46405087a10e323a8ddd1b91d4646ec62a51b9a36a46e461f51b5a36a46dc61551b5a36646d460a51b3a36246cc60051b19d6a46c45f74eb59d6a42d45ec4eb5a1123ad45e15089a1123bbc7748eed16e542268448bac9ddf46b477791af167146b68d591ad164546ae8d491ab161d46a68d291a915f146968d291a715c5469676a91a515a13b5676e8ed515753b767418edd15493a9e7308d3d1dee3a9a741cee51d062a427e7c73f1ce23f3a85cc555026e42e27c9c6c707d639842c2840b1f2539de3058e770e821fcc41b8882a3ff18b426051fd8c5a0ffa7bec87b0f453b2643d871ea09b21e42b74ecd838e07128e5d1cb1d9942068e58a1d2102413451a4ee5a3963b947648a1e9fb33f647be51c59fb247128e0d1c1238947ee6558cbaa3f332a465d51f7995632e28facca9197147ce6438c9aa3e3321c64c51ef98923a128f6cc21186d47ae60f8c36a3d3308461a51e7983e30d28f2cbf51819478e5fb8c0aa3c32f345f151df979e2f8a8eecbcf17c9476e76b8bb69d672cb475951d9965e3aca8ebcb05163147565818b18a3a72c1458d51d195ae2bb28e7cad915dd3a467488ac6a39b3a445625091958a42445574ecd943a3b928e5d1cb1d9a27da8e5c9f314153bd66868ef49db7342c77a4ed99a1a3442771cd0b1a2147268e48aac9dd7) (ReplayFast.packedGroup 6 0x37448b552eb8b964baa974c89d113206840cd9243112239743f78645229a38cc71152e5921a452a932c8970b9a49926f0c3ef1cb1395644a81a1033641bc25d8890a5af446c72c52dd9c2241ba94fce59096e446a7f8c8a100d63fc494f92dd2302424c785889b258609fc44c889d24364b5c3a9826b03fa07dc44a921f1caa225444e918d1bc24b641f792e52545395644992891caa377c6e98f009cab4afc44890950196395c7308e55112622646e68dd10772431c8a587a70c864ba48b54e558ff6224c44a8e55113a36d48c28dd70ab2431c728902307ee454a96bd29f25ba226c03592c325ae224c44c921b04fe22748c088a11e16303c5658be9255e2ef43fd88a100d64b0c44c921b04fe227444f8adb1916224c94490c3153a313c85d8bf9174a0a0413d91811e1633f463c8c39163a41745e992bf11222a2c0cd91a125762cc465e8da121220eec4495091a30a375c2ad914b1566484c8488b6b23a24b7c7738eeb154e2b0455e8ad515a62ba45728b0123a63acc8ed91e11f8a479c8f791f125da46048498d9719d231e458e8f0d24f642cc64e88ab165241b477991f51dbe4b2c5d98cb517924b8465252ed881e225a975c5d111594ba62678e58a5cf306c61852e58dca454a971c04522714b865ef8c9517e632146038ec7183630c462252df94a202a4527505d9b6e36cc6e9905ca5af226490d827f113a01ac8c692d708164b6279ac0dd03154b7694f8ff1114201ac0a188971132226c96192c704fe486c857889d0ea60a342078fa12566431c96e828d0ea622840a18897081e3e84959914b24264b1c95f889110aa1bcc94192351da54b7644983bb090a376c964c7b30f4e461291ac03524694a0e0f49154a56737546e68484a583224496d92c0a53f225494f92b32302424c4508f0b00d6226c9618899243609fc44e921f1f9a224c9538f0d0992424c90f92890ff645ac70a92830f154a7e959909300d6226c9618899243609fc44e88a1231a06840cd88951122487c7e687ef253d4ace035889b2586226490d827f11424b1c44a90af25661d4c96488929bc709fc1364ff19fe22252969d10f1bae444a94dd0990fb53fc644c806b1fe24a6c969889b2586486c13f827b0502378c3a9826b03f607f40fb88a123023c2c849921f113a3784449928925ba4afc2a58dd31e014b7645091811e16424c90f889d1bc2224484a80cb1cae460444892bb1b42224c9449093113a487c6cb889908ea1d4496e927b02c222ac89c87fb1e0239cc79a87dd0aae4b7c8a952dda4ea224a6f1c06b11364b0c13f889d1132486c969918111423c2c94d8db51fe24abc6f192d9231a06340c888930a124b748c08da11126142403592c304fe2274140827b2342224c8c090931b2e2284785840f08e2225c93d88ab0ff6434c7808e7321fe1f7480f87eb0eee408c37e52df8fd6429a6f0d18d0342066c96c88911cc2378c6f08e5721f6035c25e8f61228e3a2c85852dd91220ebc3f7854b1d1f3a3c96dc92120894b6644c81a1033622441d787ef257e4a746ef864321324112957c8990df21c1496b889325124abc96c81b1112e134c85852d983224aec0d08891075e1fbc2a59044a55f224c1dd92af09094b5e44c918d0342066c44883af0fde4afc6ef8fa1208a06dc73f818aa5ab3254956cca519694b4e4508143112e103c03592d31142050c94d889900d6226c961921b258e42bc14692aca5a7227413f92c311354b4614690aea59f3a7c72d52cba38246fc7bc91c31dc63ed476d52ad8ea63e8444b889f257e224442a86f90de645cc38087050b964ab444b88552162226494887770ef643fc96587e2a55b224c1dd92ad259b1ffc87f52cb8fce1fac456529985ba22aa7d0cdd31bba1212956c899090a375486387e7255940760cd901ca5374a6c44d52ab8b9e397294dc06b258609fc44c806b2586486c450889d25364b243a9826b03fa07dc7699093231a487c0d0819b25563f3294dc06b25864a6c44888931f424b12964c89d11424b2491e889710aa4a62964c89d113201ac961921b114222443f792c90286225c44e885525314b26849918d243e068494f8fcca58f07f40fb8ed2a537228490d8893256601ac8d090950a12486c849921f1f9a4a6c44e52c58fde13c43fd87dca58709c447a826c9f43224c450806b03f609b490d92b32126487c7e6854709924a243fd916aa4f32b9457d4fdb8ad24452960d115222e068473f818ea57f22641d792bea5171fbc86352bf8fde3cc6863893122114a8e1f790f29fe301ac7f892a304fe09b447a889aa56b38dc37d4f4f881e1be47978f4f091141d62e79172a57b38148c54ff19fe24af444d52b38286225c44e92b3028641d444b52b3a54e3f34782891522b2191472e92778b9e101c8b9507590b2246c83a92771f9949c644c83ad218e49c46ee891108b94aa61f590f2a54701ac13f8270a57b07f40fb81fb257a23d40358271112a226490d806b03fa22840fb8ed303f64a8c95492b3036e46340c581a1033622443f78e7f25714ace44c921b11423b4c4499289255236dc6d99093243e46041dd92b1256606c40c8819b0ff64ad2959c89d1e163b4c44b840f216245cc26792b307f6168c2cf8f31212a066c06581911cae023c89c52b3913a4a3c959902ca57b225444e88990e8622847699093243e)))) (q (q (ReplayFast.packedGroup 6 0x47ce75891f2a3e33ac48f84ec7a7463b1a742d3a318963a129f6ceb119054fae7588c84a7d310cc21b8e589f3f1d1c8855213a4263e7c44e53e7886610dc75253e58bfa4f3a6a7d0eb1a9e44729f1c0d701b6395a9f0c2f120423e0a9efc07700f243629eec42b0a0e39ea9e5c89d1cb24f2c321902ca7b710ac2839258a7b3038c0728e56a7af15fc2bb8897035e064a9ead0b315b62b929e9cdb7077640c29e8c5dd0bb239729e7c61d0a0a17da9e6d1571262454a9e5c6b90d7639629e4c30f016a3aaa9e3c87323194f16450858b109e43f29e1c0cb21294f06517849914594efe4f7843113e14ef606e93bb835e064a9dcc7071bd61be29dbc891074a4ed6304910ea7673b2c8428edd1fea3b5486d8a9ea7630edc1d08e7aa75f2ef45f093ad978a4eae5d28baea7532f745d29200a7433de48e18fb5274145c68b8892d21613a7630d85891d394e9e2bc8894a5371fbc94d4e918b9e100c8bd4e3f9c7e390c3c5539f84ea4b0c0fb9268a74b17ec44a51cda10a47349d28a9d25e24e7c74853a59dd63a42978ce0d15113ac663c876318f5421644f8a4f14a242147588894a10b02a44484ecb91323b2c1d99084a5df4bbc978889ca747313c99f8c4ca743344c77a539f9dce472294ad29511394e7621f840921e54e6e03081b725f14de603080cf26f138b644c83a9213638b4863539981a24e5e18682f8a72b436c545539380d6378a9c8ce271c661bea9c7ce2f1c4a1bea9c6c0dd01be1f6a919c12524654076030901ca7171eb43d3878ca71321343ae8828a70f396473e938588860ef473d53838c7e19448b25337a66e1e2a9c0c27f04ed4dfe21f84431cb14df67198e270de94b3643692cc9d1f22442a584f11d1d4dee72c8ff909a23c8a93bd277112d4de60199372a6ef213c42c917ea6eb224472c909909724b4a9b9c027226d4dc66e88ddb09094dbe25c910e9b8337046df8482a56b12246e784829c5738ac95a536d9142213c8d0536b89260eb494b93699222116283ac897080641d29b3c495092e22b29b2c8990d3e1f9c8a65363913a484c1fb902c9c47244c71153618922100c244535f861e0be29aec409232d4d6e30483b11ea53d7e3f78f5ea6b31f543e790fca6af22643f890c6a6ab1254302845ea6a722441d887ef21323e5a9a8c1df26854d3e8638e2d22194d361d983b1226e4d2e0678890a693224c01a8893063202e406d8eaaa64f22442789326a53f396473e84c3253d4d1e3078609031e030c448534583be227a707d0fb1c1e45e29a1c1e722a94d067198e270ded4cfe3a48898a67b37746ec8454a677103c7b553399c12432299bce2b0f054cd61a38344a667127424d88aca663066c068818ea65f225c4269264a5cb4b948a6532d881e1722995c21b1cb54ca61b08344a64f22442a384bb1d7224348b452e3809e4b8a992c2fb11553cd60d78f34a647151c72e5321909e4c7e20786f2a63b329c8fd92cb263732d465b8f7f193a328298cc64122c94c5e6508cb0a62b2acc0998ab4a627436c54f91baa6230d548ae5177912a45dc4909178a10338948844e9d881242c28e5d1cb1d3a42027f8c06b1fe24b0c44d52e9975e2f12970cab30ac22ad2706cab3025a2ad297bc8911cb6489c014925c9fe309fc44e8ff125ee20c444a4e55a046453c45652fd9e0a3fb478e865325f9486e7828feca5fb101472e52f7912a4bdc03592fd04fe226490d8e5511261fec97b806b25fa09fc44c921b1caa224c944889d1fe21d74425882910d621947068e07230a4b842ac902307ee454a94fcea5253d378644984c90f1638548b54e0d9096224c13f889d11320eec1de92e1099245ac70a8e131c1a1e3c8318f030caa378272ac89d113246340d792f90342062c448889501be1fbc72a92e9256f0ebc95b92be9cab225444881a11caa12ec7099112a22f224425d856122253da638384050df14b666488ca0a60f225444e930707ea418a97bc27f113a3fc497b883111294bde44b92f71132486c13f889d25fa01ac7f892d911261fec7b452afa55e224a96dd2db222d4c3e7718eda9ed301ac4499289112e39464498e8909a6394282fcab30ab62ad296ccdb71b6622648c681a103364b6444a889107de0ebc3f792bf22f2417c8cf90450d4e1a8c2e58eaf1ed221ac41487b90ea239e297bc8971132486c13f8ff100d64bf497b918d112a224c44c92e1112e213c953530d95ba2b92985cee7154e2af455f8ab3237603a48c8908523954bde44a92f725d14c260db818ea6031da498053079bf637cc8a95305a2e6382485853038fde1f6a980c64322c94bf67f8806b11364b0c13f889d25fa4c0444a88310286212c8d05301912a225c427806b2586226490d827f113a20c48d092c7215e1d4c146840f1f421be48b992b30b96431c3f587e7214e21ac73c87a510514bf6035889b258609fc44e8ff125fa050c44a88311096468297ec06b258609fc44e92fd1062225297fc1fd03ee395a97ec89700d64b0c44c889521224b8297dc13f0282395a97cc19b0186063a97bc5cd1ca94bd65fd8c02a5e72acc2aa8ab4a5e32dac7cf8b6ca5df2dac9098b6ca5330b7c94c4def8dfa37bc37952e184fe486c7e64d97960e176458452ed833e066445552df896a446a848c84f081e427c7049172a34343dc4a19102a55f134c3fd8e891ca3) (ReplayFast.packedGroup 6 0x4912a79c8731da2186ca78c42d0bed53be3628f1e9ef71c347bd54ed89a61fec3c154eb8c2a125424654e99d523aaaa73cf051cba194c37e54e19b5653827fbc3bf1fed3a2644986231d11523e6f8948ea9cb0fcc248845ca9c70ac41599492a9c3426483551d3831a233c0c951d7a3ae474c5838b0915fe2bcc4768af0a9bf19f43ed4df188b237c422b54dd94324efc8e54ee197a22f4c3548898a7d737746e9848aa6df4dcc4488e5f226e3964866936ea90b52144504e859d0a4faa8f8ce8523e13bc67788ee09dd73bac56051f3a3922b0a9f5d3eb23e53b5e9f58c969f873f0c6148c42a3733ac49778ecb210a46e276fcedf25de3b5c5dc54db9dbe2ed29f6cedf17653f0e7e193ec9d8f311c763549380ee524aa6cc7fb063a224aa6bc60f112953562c084fb0bf648c26bed41d1af9526e69f949a9ebf1fec3ae8f5ea7cb10b49f2530ba77e42149855243a48622529a8c1f704464d428bad1751129520e3589482a8871ffca215233a4662242748ce91112d4f4e6da93d2a79303649e45091a122225aa69c2a126a14d1e2fe9346a69717f430786092696063a980c671260153460ef889ea99f077c44f52898a0a4a22a66c57d07de487284dd09b11313a9e69b8ea6a95307e4a5453db8cee4f6aa3dcdb128f550063609400a82f0bb4a0b524d856649329e6d3cd1139532e2ba83e7080243ca74ece9d112d3cc67988898a99315ec25c84f52235531e9d38e7f0bde062a75fce811d7d3b0e9098ec2a36f471c8db54c5a12e186c0c754c3a12e06c48b8d171112d530674584d320a206c444b54bf8cfa19ec72c54bd8d5a1d8ca3f88a110e220c4a5dc84b21f152e63f7934ea96f01d496154b58ea609d40fd889aa96720c487b54b18afe43d2a57c06d227152b6961889aa06f40dc8aa54ab897243eaa54c2b12685529e6228ec6a94b1d8c3ae9092a947224c3fd8e06a9431acc2058f1ca93f036ca4ec035226d526e9149342a92f525c450549991321fbc1d8910ca92f1ac441894958aee4db2a49c0791cad52461d88898a91f4d3c72e548d851609d29edc3bd27b5522e1de925911314f761de93dca9134cdc72e519787da465a8d0d1a11141442e41b910aa90f194c9578e5ca90b424c89c947ea2eb12dc2e69174a653050c99454839062509e2bb9426a90351ec72c547f85560ab472b5225a44648941558e56a8a72254a2990faa8fb01dc89c547b9b5a36a42b9937aa7474e8c8f854798ce62262a3bd46328ca22aaa3acedd1daa3fd47068a9ca8cf519c85d889ca7eb4fd41e08892a8e730b4a38d3ed18823f0aa37cab3201e2ad2a36c45b12121172991c54b264551ae30d85f69b1b095c6c654698b12161c72c54679846096c612546597a251845e9546397a62f4410e889aa8c3087c44d520ba4163ac2a2fc8ab061604ac78b500b8cea402aa16c89301ba50b2a2ec50b0ec21f62a2dd173124645ea90fd21f112951662ba840d255150ee21a83eb0aea50eaa2bc0cb019e395aa2ac7fb1cfa1f62a29c92d20ad51460ff889aa89f2fa41148be6a89b360c72d544b912e2bc4860944995f62c429dac89107624ed2a23c07724314b569f592d4a88b32d48df5083a106224aa21c6291cf13d0680a8f41115551063fb87ff214d50fe44b92b5260a3d3a7b8cf71112d50f635e86c11cb150ee360840d21e54c9617f9324a1672c5c8598af115f550e60c988c9031550de0a1814521f93f9e0389136a0db32b4657906d1fcd50d658393d1161150267899408a80f501c25e8890a82f0bac72d879d282d50ce6188cb5286331146528ec7285f4fac64a542d86263aaa939d273228d50ae1f98e5ca8534104245524d81b24932a13c84f105150967409142a847227489f88c32285508630d90b0a83f1e344928786a83b226c449802f06263fdc6a88f84a83717f41fb8456a83315fc4188828a82f399c72e54158caa4592a09c313113536463398f5e9b1b36346c888aaa42b48543999166a82319bc8b2540fa12e45f2a06c6530ded502e0de8eaaa813212c414511f9122447ca03c0a9113d501613f82292585500e8a6929d1c663972a00c43f251d4e9e9d38145112d4ffe42690fca66301ac99853fd85f64a329fdcab3156a04dc09d8e5aa083124482053f9890e245c24553f7815a451a930c61d24c13ef6450834f1f794fd601c889aa7e710c422d4ea39df2378a8f7cd711ada3c5a98ec73f0e8e22b28abc89d10624d8a711c89d1c46455a861c89f21864c72773d085153e224c4488a8b1c1a3b9c5538abca597430c96553a3a74647ba758ceb127463a8a762d0c31d89421e8428eb127463b2c977908719453f0e9d18fc2a38f42148e3508da5de4232844d08525de3b2c8448bc69dc34bbc77051aba10a3b2c8d58b269dbf4bbc76f51dba5de476a775d0851dd54fc68428ee69d073b2c8428e82a39342148e451b39d964bbc84291b318253bbe76592ef210a3bba901cecb210a4bbc90151b1a10a4bbc76591b09ddb42147658eeca353421476591a89d6b3b2c84292ef1d6a2fb28dececb210a46f28d6d0851d9646b29f7cecb210a46ac5904ed5a10a3b2c76a4edda10a3b2c76e4ee5a10a3b2c77251cba10a3b2c8e551a5a10a3b2c8d28afca3a347348e851cfa39a473a8e0d0c323813f668618fd8a38b430c8e2508fa186423a8dfd0c3237d)) (q (ReplayFast.packedGroup 6 0x577628480c91125379e87d8f5522f157a6052922a9c532274356873522a5575e44e86452b79515656493a715954f5644b8af315fe4f52af3c8a1069e08948494e03914257661128fbca4232f449088bd2ab5b56ec6f295ad114156ce45095b32301569e44c87432b4d37966f2889d0d62572a6f2cde52bb21fec99b8e032bce2264ada95cb102a1b14a2a55e7ab7656b445055d9ab765764ad688a0abb357643a9889927b6579aaecd5bb2bb2575c71495e904ea56b444c933f1bce5772af4c6c92b9538a6aec86532bae38a4af486c90dfa1d4c7e455e9abb256ecae88de52bae09ac3a9826d11324cfcaf38da9074e56d48a555e79c52194c37e8f5b1c061fec99b55d783f6226a6f3c8a1112a160c6f355ddab76574444c95dd2b5a228403b80792296453448683a711222254a9e8e650ca2524ca0f879d113e4364aeb4de59c523792af2cef327d9578ea178ca4abb356ecaec95ad11413f1e3f78fc6abc321dcaefc50521a55776810911107622244180889ea4ab035492a4de58ca63792aedd1a72119576635f95caabaf02947a555d5a11e51c498b55d3a40e482aae8ce271c6a507aae7cb0702de2c22a24c17315b62c245729448ab9b06c403a92ba9c5338a471b941eab97194ca0f95c79c6e3fb2a95d5b50fbd531e146806304dd4b363a792cca89f1bdc49d86f4ab8b08cc13555af91360c4c0fd9104a8231ce499f8274ab834efc50c93c11db9379e3e995b51bce43e2772d3bf1dc957265738afb2aad56ee7128e31283d56b644c95ad274e36dc6dd8fd10ca62254add95c9283e38dc71a87fb113e322c99b8e032b8222646f294112b5e3962ae0d5c12b8a206c2c2953d2b6a4592ae2cce911325714ae08225069e53b45798cbd184a327467e8ac92126303c6f282ab055a56d472c91650d5e2feca27889921ce531aa27ca1929ba226ca4991c723e62b548e793bf289e30e45d288992586501450293c1267e3a0ca95950511222a2c569947515d62b9c8eb8aff15f642cc75995571652476c5928ef32b8d572644c8653283e38dcade8894ab8f3bc49f692d4ab8b2c74adb85ef21a5531e3fd81b1298e434c3ef85f30fde4aec44855c39d02116aae0d3db113156ee44a8653283e38dcad695bb2b7a2262adfd3ed179156f644e874307ee4162addd41f113e38dc11295b910363fb2adcc34f054a3ef4475917ea8231af4a084de59bce379437b55b78be62c72adac6710cee3962ad9c8fd209556c62bd857d1cb13b969e08ee4ab5f22641d386750e72452aad6c89709a61fec99b55ab8ea6103c7a255a9a74e424aad3c3a7229556963f089370fbd48a69148f6cab471a043418456ab43142c88d559f8f1224cc3c5559d91260eec74b8f011cb2102c9b8559b81b203847845599851209ec1375275912e188c93a55979de22c445925595a2a23972ac9c33703195616ac290fcab23134c3c7558f9e120cbcac6c0a5229135768b38d5d227d562e44e83f72b0d562605b919a9de3472477851b9a39246e2846d1c921193bce8e48ef2a3b347248ec4eb3a3923aca901d1c924053ad68e48eb4ab0f2274418902cab0b24bc87c55838e5e01ec13655819dae430c6458c90aa1322541fb9508aaff06bc0c5557d80e600c489b557b86920d34a885579869a4572abbc8970c46134c2019170aaeb02e416d5573a7ea0ef47555571806a4d32ab7c84d09a24cdaab6c89920420c049a783b1112155ae79a8896aad3228441886b122054b565d78bcb2ace47745f991e3180e479c60d93a3186247d4a5392d52595559e5e593aea23f12e488f5565914221d435f90fcaac710b42fe85f6a61b2c5485990c12619503e0c78fd5281d55861de9520aabf4f4444a555d912613242a8916aaab74ef44648f34aab32acc2b48ab4aaaf2c4c56d8ee8aaab1c1c6f486f8aaa3472464e90b516222c947788baf178a2f6c5f88c03182e30b4a388ed7194a47ec77491a7211a480490292072416324c6509550aaa7188c26985c8aaa332dc8df8fd91ef24c3c7da90cf1d8a553e6598c8b2419505e6568caf0f3e505a743cbd117a63a1c9955169a2d22434889554da292501ea038894aa9736dc6dd9294a85750ac44e55499cda3972aa3cf0529ce101c78e542ba8563c1aaa2c3bd1d11550e6a08d3b1e11550606f8f60aa7f1f9c3fb87e4aa7b160c2c28e58a62f324498b553b97a240cc5e9553989a2446aa9bc4d1223551e681094790fb54e262bb9388aa6b536417787e0aa67228436490fcaa63487c1a79100aa5f224c0d780dd1e6554b6a728909249154ae1d887ef0d3554a625483ad08a9549e25184a71fa1549644b88430ba245ea8e4cb3329ae2cc28f9d1f32392548c55351c9a3922b02a91cab3156a2a7c4738a9ca82f32b4a0b8caea9b3536444d5521886e4962a8fc06b1f9154760f09130aa37086c44d50ada15a0c343c555199d161334a165517881e4ad2a8ac43d08823962a89c89b006e0a3488255118256049c455550f87da43caa86c6f312721bd2a85c0dd0329542644a88310c12160ca5555079da651fc8a35505957a436ca805503980e32d460d8ca51862529ca175501951646dc4488abd157e383454e91baa9ff01ac0cd8fd59faa063aa7ec28d25fe3f22a7dc2fd251953e64498e7d203d53de30d842d091153d684b81af22e54916439861b085a) (q (ReplayFast.packedGroup 6 0x57245948b251de63bc476f94db23be3f148f394fb1ea60eb44498673085e1d349368731252a1f543e584c92c2245aaa7dcc39140a3b948e38aa72a0a3a5c50c935b151651d4ae48b251de236946b69477191642ec5fc889b177a53ec5e488ab17be0a24b158c07183630c48f8826f294e51545d28eff24062ebc0aa80ef178a2c1c5598bdb1b1646c4b178c05182d451e45091c3181e08bc119963105e6579c44c874319d2589c58e82ef05ee5364218806b00ea099ca498a05143230e4052914727823a2c44a83f724fe4dac9018a8b1e0e44bca3a879f15b6567c91d94591ff24f6ca09523b87ee1d0c6458efb26d650d4783927f151653748e391f32c5a473c5028a1927823a0c85d8c9d17f2225c579923b11262a74a828e9715d6475c9ea8eb316523bcc76f92f32b923bbc5928ef129b62ec45e5956723ba58ac8f18c0723ce306c9d18c31294e2ef4a2a5413a826224a8e1d6311132589c8e1889b05ee063495d8d6d212a22841799093112a46046cf834b068e487caf382ef05ea4274a7d88ab051209ac42b83f70e8610bc9b590acac67065c0d48192abab1e0c32b9154a6bb15d49ae51c3ac4e2c7403a94dd11320bcc849889500d610c493f95011d2e286450293c1151651d45738adb238e47ccb168ae921662ca477990b500f201dc90f91812c62579c67482ef05ea226c5de909d11264f6c54e889323a253748e391f32c5a2ba48eb8eb31dbe10c43a1936b278249fc5458a19140a0fdc64e8bf905e60bd4a6c8c0f2176215c8568c39238640b477d8f070c8650d464592f3162246a459291a71de24234a6d8bb11792559c8ee962b23c6301c8f38c1b274630c4a53945515e6188ca2c8ff91cfa37828e1c6b31dfa3fe473184cf0f064a0c72b5455a17628645028bf922a63bec7838707286a322c9798fd1285e515477791f5194a2ec465a8bc5238a2f747bc962f261e300c7da8c17238630b4aea50ad91261d0ca6c86730d5a38a43a692fd0e0a1c0439884c90faa219c43687cb215a37843c98617115958c6186889aa36b065c0d4818ea2ff22841a3835922fd421684791c52386421e7bc8fb5261d362620788552a19362e6c58d89145a308c75a8c2d240e51c49058ed71926329c98d91fb238a3de49878fb52386423caa7830d1efe2eec8438cb0aa9f3274650954e9d9747146588f79211e4c3c977d1c31f693ac67fe9040a5ab22841a3835b230557d61a3834b1155480e90f9148a77f1954a765627912a589c41888730afe1ac43ae884b10515156a2a93bf140a28649e09202abe757ccafa92d4ab0357d4ac05551abea57ccaa85475a8aa4efca3a51b9abe64efca2a91b8a39357cc9df945523923ac49778ecb210a46d461e50c3abea430a9d9d455277e4eca965d5f52595421eaf99455277e47248435205abe64812844d455277e472484451aba77e51548d551e5abe647927e2d5f31f893a0e9df8e82a36757cc9df9455239246ca777d455277e3bba8d8d3bf28aa47248d84eeda77e515477651a9a77e51548d451bda77e46f28d6d3bf28aa46b29f7d3bf28aa4fba76ad3bf28aa3b5276ed3bf1db9472e9df91ca9feb51547fa51a5a8aa4efc8d251d1a8aa47428e6d455239a2b5c5774f79abea3de27dad5f51f6958beaf98bf0ac5b515456a4e97a8aa2b4ab15d5f317e558363ae884b21f2487c8a45627ac4e58327aac7432c530ecc22b562785e60bd417b94fb113555363eb87d30bed5836b0686af2a9a589c44d561f9ff213443c1554d91362284179960d0466588c44a83f70bfa0d1c1a5921f2b721ab449c82ef05ea0bdc188954d05ea0bcc177909d1126583444a86af2c3e2262aa6d54d21f622643a195d72c5210b47aa5629a15e0a2445581a3034e050c0358194a17f0eb41d38e5d1ff24cdab06d60d217e226c44c960d11420bcc17782f5213a224c44a83f72c3e58a4b1585fd1126141417a82f7085a4f6c9f2928f0c3a01ac3da8e591d2e398c9fa936f1e1158ae17782f3112a0fdc2fe82252a9a0bd484e889305ee4e5ca6c83f70bfa1d0c21693e524924a5c3e59613252958a6b06889905ea0bcc177909d11262254b0f962902862282b14c8a12b7222541fb85fd05e61d0c849921f1c1e3becb0e83ad2c4142fe44a83f7217e226ab13c89507ee42fe44b88950ae217f417982ef05ea0bdc84e93971126141430c8855217e49dca4394ed0f961d84b12d3e90bed588e450917f11d6424ab10c42d20821182b0fd3db2b6158767078f06ac373bec6f3561991261874b0bc3bd29f15856146807504d5584e2648e172b3d584670a959eac1b58343af94150c862262955c5cd2555583e0529146ac1b36bc6d895b51131582e42a94ecaa9b45e48c5921f2a99580eb0190571c223814acf5609a292501c87d5607a1ce09aab02c877087617dab01ce091c2e1e226ccc89f11420d1c8bf8d9922653ad6a2a95f3277e2ef475a53a1abea47149d05601a8aa4efc8de8ff525e23b52affc75d21a557f61db92b0abf73ba48d7d1af1de157e630d8571248d57de1d78e5cabeb33ec42b8cfcabe72f9caf98be70d6a2fa2af9c89d04522fa28e7d45515aa473a859cb01216557c61f88de72bd957be45088730eba4402af6c45b1216117a96ece1725b957ae2e98173112d3a5644c8e951bba24d48a54f558b46439422b8dd51ea9) (ReplayFast.packedGroup 6 0xbcca8495e7212e22541fb9627112253647f9874311313fce7838efb1b664352b1ec42b0852425ca6c8ff92c7a224c27895cb21aa1c1c7b48fed08ea19547f99066ac7b0c4c44d5509aa120c3444d5509ac4e2244a84964d0856419c214875d29b2226c189889309e258f432a8f1aa487490c72e4f1b88e611dc78d563d91261ac442595cb21aa3da438384751fde3fcc72c564dac9a1d0c44c5085993a324caa78ca12109592e7459050a1db2134b0f4ecb99223294650931b1d9559461d58493231d3d7eada8f5ea633194498c52458b164912b26d627112259343048894ac9b59349d396510d62589c44882f305de2254876883122920cc442591a0ac9b589c448964d0c122252b26d64d2ca21ac4b13889105e60bbc17b94d9112a0fdc418964b0626226ab25c89309e2592c186889aac97592c3ae884b2c7a08e48a49491280e43b4230907d20ae37946fb54e58b1a133488d564991220ec43f78f96ac9b5944358962711220bd417b94d92c9a592444994e5112a0fdc41894b5061a226aa5ad64b0eba212cb1e90f910e24e4ca488456a9cb589c4489649112613c4b2886b105ee5364a6b86011212064c0c691d3212e5394186889aa9cb1d7442595cb21aa5394949807d0e9a52d2b24c31311355936b2886b12c4e224417982ef05ee5364b26889309e222541fb860910625924186889aac93592cb1e889f069e4524a038f371131435675d88931cba0eec86a564d8626226ab28d627112259443048894a10b32dc8425651aca259344499649274e49d2b28d64902862282b26c31311354efe72c8ff9277d5926b2487431131591e7828f1cac93589cb249647112a0fdc45082f305de0bdca6c964d0626226ab26d64d0466089475c963d2406501c44884f11e6e2262b26d6272c92591c44a83f705e65364849921f113e579cb25964cac9f194c7f6563d912213c48a98f070e021c141d5963d08ae11843f487ed094e46c445690970c3e50e275cc89109e2225417982ef29b23ae4b2587b1243e5904899564d912213c4b26963d0fde2262b26c89109e20fdc783964d1e6e2262b26c4b91dfa4f6c44c564b912213c444a8eb909761ec4b099056ac93224c189889aac8f0c3444d5645a082463aa87c5892a1d590e42088acac8313243cf959eac7f425ca1c563d9122152c1d59044ac771e748af4d9f953a367c44956399baa116ab1bc5771129589eb13889eaa1f1034a874d9fa37a367a813d0271cb158d60d381949bef37dc72e50ada9ae4ef290ec3ed08164872843cfd9219e421a6cfcff5272a51d29d4cbbd17622f149d451e38ea243fa777d2931cb9428ea6b8192a82715542ad8e5ca8ab0ef472c558fa0824f4c1dd96099232123299cd4bf0e9a1cc2a45cb07162158c6820845aa363373c6ed9184ac4f589c8d8963129161ac499c52739cd23972b06cf050db9522e4188894a6734e9c42591a0ac4f589c44d5043a086415c7099338ac4f589ca4582f7031a22541fb96311062535cb06940721f6160c939906726022262939d48b05ee589c0c694d7112a0fdcb1888312c1a501c82b90fb05e60bd417793970eba4274449909529b249cc42596132b5a4102939d5ed11315836b1891b1112a20c4358960d085649cc42591a0ac1b58c48d8889510621ac4b06884b234149cea9e930111315836b1882f705e60bd417793970eba427444996272916063444a83f71062535c95d9097212a46c4a6c960d10961f546f095ad208257b444c548bac621ac4b188895106246c4a4593a710964682a45c89b2c6246c444a88312916029417b82f505e60bbc84e8893272e58c444a91b124e5362e2bb884d2341522ea498e6505ea0bcc177909d11261d74218884b1f26468487c8e7d2a7a1f4ca4552738eba20c421882f305de0bdca6c960d10961f4c3ea91a124e6522ca9e52739cca19549399492a8db51b422e83b321d546c617a96312362050c44a82f305de362a8d8d6312c4e0bcc17782f723620cbc112960900f2563ab04c18d112a535c41883f72b1e397c44c8743247658228d8d627236222541fb963110620bdc0c694d7212a51543ae82f305de1ac442594131ec22264449874326024f6cae58f931ea64f5c94f83ad21f650aca0390a2a827225417982ef05ea362a91dc5830b0a4f2aaeace63099e5754a4951b1ac6251543ae884b112a3e4c44c930111360bcc17782f529b2427444993db1cb2398c267949325061e0a9ebd53d074e4f6c7a9889329ae4f5a980c6b10caa4c026c5c8970aee49d444d909d11254cd61ad9334a8ab0c3444d5611832e069c0c955059e163bfaa7dc7950f3622b2b0fd61f1cb14476a03911ca28f10e41d38456ac6358c444d51c38b9e173494a5631914258c40a182f505e60bbc84e8893274e49d2b18c8991142589c17982f72bce58c48e18233228e425495d818d29ae53eca824fe79fce3c22a7dc855112a0fdc84b874305e60bbc17a8f53081e4d741d683a71ff2226c84e889309a653b48b8865502c6396477f85732c395416b138b1d1142451c56d91d105ee42545028ee5238e47ccb168ae923ae3acc44a83f7031a0674a6b92bb1ada369484b91c32176303c1199631193a0bccaf38bf911321d0c67482ef05ea536444b8af31ec206c496a8893153a2864a3b8aa727823d4c9ad9505075a2a2c74b947527aa))))) (q (q (q (ReplayFast.packedGroup 6 0x102ca6b8f6b1ea6584c9fa921f22660ab4a3f92ff269952f6450920302864aec84b929311264f6ca5e93392dfa36c473184cf11365224b7a88572df15bfe44996d52d9d4f4e9e992fca55b47d4956564791264f6c218842925764ce4b7e9097099e3c94b23959ea0af397478286450db9584e44996130992567c7089056adfb56d46ce8e58adf7434c9649339297a2144b71c62923c54ce628095b51b3a39f2a5ec40b29423e8c3819008a5931d0c3f592c8ad4b32743a8874b177a2f248ee93af1f8a58ac8f38c072746306c61894a7285e32948fd92cb196a32b46578fd10f3649b430296a4adaf224c26996d32dad480e44996cf11295bce44a88a12de65b54217874d20fa219c43688930ce6226c6d193db028636743a183f726d6227c901842f0e9a228403b807904ce09a4a5e91811e16572caea90092da23962901d2bb212e5bd4901842f0e9a224c2808e7d2672102c6de96e2a407569481087e724060ab478495b31e16378497e52039142579c9019295279a557485356f99e125a7ab7bd47f2c455bd644993db019e07f47ea94d71eaa57b489b900927ea1c0ca509064ade72254b678892ade34b1c0a6814b1e123b4ca5e9282a63322841a7962326324522b77c70722b1585e3af889309a6188c9ae9616addb3fd485a5581982e30c4ac056eba0da57cab23d16b1c2a591a6d1cdb91b45530e3c1909729864abc6f084070de2539ab74c1b102864aea720cadb27dd4b26306910aa633029477b533991261d342178da32dce4f4c20592fd1cba4ce4a5f885110824c644338e7d1cb256941de92c9090e39049b35455a082456ab6bc8930c46516473e94f92dae5152b73c74d1f963e8c3819040adb7224c44b96db09a6188c28396e5877a407aa84c75d10965424ae656e3a0123e8a87cc865105a43e2b70d53d2ad1401e43886730e9a401a804c4952082125c26490092b3d5b7e6589087a37e3b1484353398e6a10bc99c56dda37e433ab6dc89724ea5b4c7b356d9a55645eab6bc89310aa103c31185732aa637842e78d86adab050cae656d390aa19543af94ecada3102c7d156cf912e215420786232d9b134c8b84ee79dce3a5ab65d5011d2d5b265ee962ea1e3515c878568f975e5a3a921d6ab1621383e44a8efb2476383c92156c791262a7c7068eb49f3f21943f5860d1f3d5b16820906708b93ed69a38f52a61f32448df8ca11fb232c47bc930ea8933fd4736944927f5433e7ec8ec51ef2433c76c8fb51de944ce44f913311ae44b2b0bd6171ff15b0e90f834f20595b06183834b050206948ae55e9818257a2b54c1fd2d524bfab5fcc8b2cb9363e448819b019e009c92e8d8f031d5af60cd806b2d224634aee8e50ad77487c1a7961aad734aac2dc85b7266d5ade7fc90d0a963228443994b0ad6b39646e294f8ad6749049328e5ca0c7225441890610f16384470b9062ad63245c746540fa81e535c8bc56af9cd63a1ab56d3672bd95aae8608af2a0ff32b46578fd105da0bac83f56a9a8fe594a9f9d2bb29ae4fcab53d45703195a966568caf0f3a1e543cf9041115a183422d56a3940a2a2c4488a19278251d2b50c0c12ca55a7e45081432b655a565798b112aae5a54a1a569d960e2c24a1a817302de42dab4dced719495a660cb8194ad2f51fcaf35695a0be3fd2b49c79326cd58e6b1c84569b1f044c6c7569180d64252b47cbc52d014de60fe9378ad1b3a9473e90d0ad172ca4779544d9aa25132b44cabd1d2d5a1e0659588ad0b42e455a568387de4e72b40cbdb2c5d59f6588967cacff300c60b539d8aea4e72b3ecbc5164a3bc45d7567b8fbe24ac3f15679acb632baac0d4a7185a5602b3bd3a32ceb529cb2e543397be479cb1593a3180e47d460d9432ace73fd45735581a8e25602af2cb292bc959c67fa8ee8acdf2f445e98ee10d4a22b2987d30f1d8a59b68678fb4a0cb224c73e9064acd73ba4aed566997b658bc601566797a2086c5e95665a75258ba766cfb1105143261dd90c8a3273944a444d8f9b4a53646c74d6f95662ad49fd8e69282550cea1992ca9b1f363c6b7831f23263b3419053a1a85e33a49d05663964a3bc2b30cff515ce2beab2fca0514324f0477653a1994a32d48df93a0a35b46b484654899bc25222b2ed1f5285e4ab695692caacb70bac1768e5aacb30eb48635657a66a4bb2b2ac4b7098a5682b29c1472bd152d625d85fb1f2e444c1d48e132b62462a6fbc831271137967ab9206a407487c9019093014a3c2283ec7330ce61cc278dc837106a22b2b1ed16f11593fce72c94cd88165332b23c3bb08e211d4b234eb9974a3ad29dfd295122a3f3274ec89710aa134c93a8e9d077a161c9df54198eba21cc42594189eaf48049024d9d8c8650526c3c8551126521ca764d998ae615d472c4da39b663c142028fcaab8b1d4c87156278e0e4f32a58c8a1106252c2a84d3a72ad22252adcc8a1044a56e2af5cb072bd62c22b26d64d085a5424186889a9adb062c6b6818caa135424449831311355426a8488a12c4e4e9c0a19274ac4f0bbc17995091142589c11982f705ea593421886ad04da57146d18d991b0e062c0c68d6d1b3a22ac946889aac4f54244509627274e050c93a5627ac9a10c417b818b022a589c448950911423d5c44a83f705e63ae444f84f11fe63bfc785963c9fe7593421882f70316) (ReplayFast.packedGroup 6 0x3b7c0a181af0e8622440618c9d217632f4b5195c903262c947b0889529ae3bc403b807907ee4dac9368f5329b657b47e8889f074e51fcb2994931e125af4b01875d1ff25b9c6458ce92d3e102c5fc8c0f1e162e94af98c390e9a09a437992831135580e732889507ee050c3a180c32c06212c9eb9062ac07050c0619093243e580c44d96a925055af61fb87431e0a410494a86452bce20c436e50bf9142212c3ae930111421d0c44a956907ee4e9c9eb5175869e3bdcb1154dd828606bc06194dd0862062aa6ec143035e030ca6c88550e86064c44a94d707ee51649368f5329ba0e9cb7e84d10ae645d485f4ff5912e3fd444c96172d7a480a7fad497112957968a589352221587e44b88550996567c70b917aa0133d9c7dac4d1213d5376a2c8457074e3fe2b5ec8910ec622541fb875f0ec2225c42a87430186103c833935d26d63fe472f83a711363d4ca6b96bd112e103c42a909722e2132c3bb8f050ded5af60c993a702963b4c9638e8d1e123c1494186f6a407226444896170186536444a9203036e01d40c59347274e5af4a6e520387ee225c42a8743081e4d74901843108565bf426885731d2245c47469097217e3ed2901c89707ee4d7420788550e864dac90190972d72402444b83f726ba1d0c237845d074e587c6d896fca0134c2cb7e83a71ea6535c0c993a71d1a551a901c74326d6225c1fb935d081e21548b8920309a2132c3a8874b2b6a5bf46ce83a71ea64d54b62860d20115af61fb889710aa103c9ae8479085645c426896fca9bb22541fb889710aa1d0ca2c8457075a0e9cb7e8db122ea587caa3530b912e13442b9917aa013194c7fe878ca407225c207885522e2122426590411e0a194c37f5509a8fe424ab0fc89710aa0eb41d396fd2c3e13442b986530de25b62b3acc312ce94ce621a84391cb15b6e44b9171090613446e38e58ac2f2244a6c96172db64ce4b6a9508a673585c44c9339112a480c03596171132536444896db0eba066c7ea95dd21a221c406580cf1e12402413f87451096050c95d90971bc22c7454593f123e6473cb168a9d14324c2c74b8aeb23ae3acc5d291db1032203ca6e91bb10d6219444f8fcd19165af456d93d52bca2b9403581432576425c4498ba503363f5406580cf1e1230e4aee8c0f163a42ec65e874504fe3f345fc905f2d7a0eec82e8ff515e63c947808bd32b9215648ef8b2520463f1477893cd23ce2ebc74083ef2746559c5de95b52c563fc4603947f183651f46188153294e2c1caa85339912a4ce4449503184fe3be49615009a586226a83ec74d20f9480eb0b88932406226499c88949b0f37846c35647880a456a99cd3010eba212c9ed96e0a407585c44894d91132480c44a568da5060aac44f52038e864c043ae884b112620c41fb8f9f2406572c7c993db02865a3499c96fd2a7a591c43584cf22364a7c9b590091cba3c1422d84050b3a456ab04d0412c1240c2b0bc8952c2e2284b798899112622446d296d52d9d3696448889f11425b040358c8b0ec633a46078893163a327485d8a8b27e247ccb1691cf29b232f4a6e96cf2a02050ca7f927b1d2e579c9e192892576033c5758bf9212e369478491d7294a5a7c44d8eb3243e3c2c0b1815515b62bcc9ea8b0715ca2bec5948b111de62c9476f8ef129b65bac3af876111261ccc339874d26fe4b3483e88672d4a1324b7f56a59126407c8b583bb077a3f347fc955d0aa65a92b75cc3925862e9413d96eaad4b429ca505617912a2244b0b88a12daa5b3c449540d90aa4aac782940cadcf227c1a78ef72949585e5028ee52a023a5cb79889f0ec622646748893163a2a2ca6c96a327b63fe42059197274e579c5fc88952c2e224c9ed8ff908161d843af90670e8619cc3a68fcb2dce1cc47d1870509921f24436886726ce154c802561798724fc48f991cf2c5a2bac8eb8eb315ce42cc5948ef31dbe1d0c3b0875f20ce224c9ed8ff907da4a5c6458c0f153a42ec65e961715e657245928ef129b65a94a5087031e0a50d4979965f234e42345d89567179658ac8ee93a923ca301cb1791e71836300c9d19580ade72264450889129b25bccb6b96d5112e226c9bc828d2de24f4ca618894a7a7052c9638f09215d5bc644a88932daa225c44d937910aa53b4a6196f1113d530e44984d310aa018495d928929855b5e44a88a111262244a6c96cf0286591c44888a111265b3c0358143278653fc06792bb1142224cb67814300d64a2484b8f092dae227cad98f0b02c237849e9806b0ea642bc138889b25fe020ca3e56d7a1a22284339874d0e5e367444f95b31e163784b7fd2fd2bfa5672b79c89911422244a6c96f32dfe2252b79c89111422c7454593f123e6473cb168a051dca540474b8aeb23ae3accb518ae721662ca47798edf2406050cb23889507ee228490181432de630e43a18c0f11262c7465e936b113e322cb6b8af32b922c9477894db2df61d0c9b58c8b113e0fdc9ed88a119d2303c64e90bb197a01dc03c947f2bce2fe4b5294bd114201e403b947f1cc63c2444d95b325fe3c2caea54bdadfa52843838fd1174a57cab7dd2bb212e5bec1fb88a1028630e467490bb0ea65a9444d8bf9044a579c7e495b304e20ab40b0824128fa4bfab7dd6fb252652f47298e4f2c26415aa5ed4bd10a24bf46f096412bba4ce47ea889b1cc2)) (q (ReplayFast.packedGroup 6 0x4a9a6d2d44b2cc55bce2a885531159477e3a183a728354f5e1fa840722b55aa697f9154a04b23fc8495653a39646ea901cbc9243b2f7cb165063981e481ab53c22f0462524cb5356bd9e123c3273dc05122715a3eb478c02a777030c9dd4e07a12e064a98cc5712ac559ae44a8adb218259aa762c55922a159b66498ca1196e46fc7ec8f791dea59b47628cb119663dfc644920c9d3b2e9484655a3953a224c54588912d02423490896672b45486e83f8cb49f373074618530190a6478a958cab302722ad2846d08b2d922ef490055a39ade46a4aed50cf9962433a8f2c6432d85555e48a9158a8931c1c37d569595e6225cb4a94492aad3b7e6dc8db32855543e219950ead0b5a1455954139566504c55a5507845e4d0a6a0cd411a7a541a914c14b1a7a48a2b0ccdab1b4e5862922c601248959563b0857b2ca947668ec8ede9d673acc76f51dba3b2476a76cceb323b53de67bc8ed89dc73de4771562bac5647929c3d62b181158b6b158c069dd73bacb1651f3a3e658b2779cb2b1de53a5e55f8e96a1e301848785697ad2e22828bad17511415b86b7088a0a47724bc91d54bfa97e4e1a94fd53d253d48c69d39230a1f343e44504d8b9b162282aa5cdbd2a9555862819560a9c3369ca70549b9a76526a9afc29d018e0c049af56838d6e5a0ab50c2ad2d414d761f5935ca59b18a49664e959baa3a52a9ad0212a694d461509350a7934f244494ebda7ea3af2760d4071d81585e6d68da91ff157ceaf996170882568a720ce412119568eb0b95f30bea5364b0b88992b46585c21e95f2ab473fe4ad190d0adfb3fe4b7e545da8fe45d2af9c8951122585c44c95f30eba2284a2e92b10f8e21bc4958869260253347fc923d112e15c442a95fd081e186ca108f9b22e65acc3b687771e0a19148af869f0d3a4baa958d2b12be61d7444888a1260248f4a2e52b1912a226caf9961711325174a6c88970ae221543ae88a10ebe1d8483e94cd081e186c7688ff92b6a45cc03585f723c61f74afe85cb0ba24aac2cf85a12c061f9c83b8efaa6034c0444a4f71912e162420686191ee14c06b0b88930a0a57cc44c94d926021f1c95894cd2c2d4ac67fc92b1243543c60cd90f0a4373fe4449875f2c321dcc3bb84c924354c06b0b88930a0a57cc3ae889f0ebe1d843b18899112253649808ff92b6a397c3ee90211d3a4c6444985050c3a381a74ec8930a0a536474e5301a99a585aaf9d4d92c2e2264af993009d131344a104e9d912e224c74e8e889c0f57f44498e072c320ef448a84c91cf63c14346868b22b14ac61dc92b09c0f224c1de95fd1cf6381c3468fcc9b0f21546c35301914221cc98096bd208d57ceb0b95f30be657cca6c9617113217bc86855f3a9b2585c44c945d113657cc448906310ee24ac90e92032ca6585c2fe8894aca701acb0194d92ca64094b5493d6a04b5364b29967b2d524092901d5b52dfa558491e8892a7af1d0caa593d72c415aa61fb8894a04b1d0caa59621075a1a0c8125063a9b2434490e95a2abe7225caf98571112957ce44b88552be61344a1055f3912e543cad190d110e6228443b87432dfa0e9caf9806b2c06418c1fb8894a0c7225c831840f2c3d418eaa59620a7af0eb43459024ac07089413f92c2abe717f444a55a38a161434b7e545d9132585ca6c945d086610dc7fc96fd0a1617d486852bd9c124af2a2ed617113251743af95a32be62252ad1d45d0ebe1d84b0b88990e862254a0d83a7243a3962a7dd4fb195d5176b0b945d0be6568aaf9c74328360e9cad855a391325364b0b95a32cf61f9ca2e886f10d257ccb299603112957ce44c96172b46367444a874328360e9c90e8e58ac071d0c1fb941b21ca0eb43458f050dba20d49b35421912e103ca1055a3ac2e226433886772b4656c444a55a3ac2e2264a2e921d2b462252b29c4c52b3e3844ad0560d90aa134499655a38cee19c472c886f10d21d0c2fe83f728364394b2a95a3075a19fc782960d106a4d9c82086530f22457ab06c74308ae568c1d6960ca8bb2264b0b94d928ba594c44a545da8ba2252b5ec5931da24342a2ec74328360e9ca2e94cd1ff15176a2e94cd2df9594e33b9653299a3fe2b29c67121a2533476856a383ca45528e7d67919694a8e20692a2a9bb03140608e56a7df4fbc8465679acf232b27f8c795195d5b3644b88550c325b327fac2311fe9363e30c95018ae217da7facf0928fe5a8285fcb11235d490e92195c89de3303c60b5503a3ea2f7c965962b2a05563e6db958ea35746ac77856179122585c06190bf29fe225c7fa949711293fd644b8855112242fc0cd9617018640742078ff500d65a44a6293a721621344a80875f113e4dfc6c755019122585c85f901d018622640cd8ff52d2201ac44b840f298a21549d390b109a2540444f8d8f829a052c9d3806b1b1e51fc7698f091fe251441359155041e226aa80c6731b3a4dfa7fac89f1132225c44890bf2c2e407420780c3112a5a449d392a310aa066c03594c522e21344ada814d0296363ca3f8ed31e12226c0fb8ff125061d34a8650bf91322244b0b80c3217e585c7fa81af1122030c0a195010862062aa80cb1d15164fc48f9962d140a3b94a808e9715d62244b0b88991fea53749ea8b291de62bcca6c96d5163a2a2c9f891f3239e58b45028ee52a023a5c57591d71d66) (q (ReplayFast.packedGroup 6 0x4212914c6ad2baa2262a80c61b2a015cf622295f8a2cb3f148f34f4fa56a3d3aa82c0af1cb5587ea8890aaaa5b49a4136518ba5c2556472e559ba80e48aa95cd2b91131384e44c8f972066431a787d3230a895946b2888731141590e4188fccaca321dcb28572d8e0a5cb2a5ad4b5112959464399650ae535ca444b5651aca20a9444f564f9e0a593c72e5645885a18047cb9644aca307ec44c87ef09f6227c9489651112a17ec0fd889f252222643f7964309f61f4c43487cb0f7e21bc7878e13045e566c8c5973b1cbe0ea4784910f028e468a709d643113e1f4c43487cb0f7e21bc7879623068e07ec857828b051207ec06e93fd00d6050c0d78e12aca31804216874307625944a968f971cba1f4c9a751a3a80e468a8c5c6432829384e9768194a227225425d91131c26462a787c8950bf607ec948831311321fbc27d88970c36103c2b88f0f044a08bcacd961f0ea654143a9822f044a225c2b8840f0c362264223844121c64592a82c06b21c6459444c8e5f075249447fb93d31e623e5ca829032ac3f225c2b8840f0c36587c118822f0bf62264b9e973b1cbe0ea472b9229221d587eb0f85cb247d3c3e44a88970ae207ec44c87ef25a242bc3a99728a2cb5cec3219165253a1bbc9829556a453501c914573d9132190c32a9164ac3f225c20788992c3e215478e92fd214e1a9c95f5643912a590c3e5823303f6227c94888990fde4b4435986af112a17ec27d973d1e1e07ec44c87ef046642bc14582890ea64b4435986af112a17ec44f84fb2e7a186c2b8840f10aa543494186532e96545477e8d7f2dae397cb598ed326693c3e44b96232de20d2c1a38f0f29161abc44a85fb088e17c4a8a92c3299212e414192bd2226462c969926f21f6386472e86cb2e69522e3e987bf29161bb437584050f061e3470591772b620ea49d890711e6145de44c90af0ea645dc3a2806b04d9522e43788690fa6225411996f1062607ec27d86af215e1d4c44c87ef05124b4449c85fb2e7a522cb7d85e72b623c2c24492b509065c8c1d4950d077a3cc47cb9045221e194cb908e451c7a386ca0385951cba086c1109461115a39a472d923722c21e6c6b582f1225d522e44c81fb215e1d4c96887d30f7e45dc3a2806b04d9590e216927f113145de4378869113222542fd91770d661abc44a85fb1b5212e4b2a93752226462c93790fb1c3239743659642a2ef3bf41d48e2d21364ec47cb8e5d0d9645dc2f6924a9e1f07eca4d8f0f291649a472b971b2e715d2e26894c8adaf186c0fd83132e460374ba4806b26de4ff49928ed325da5b5ab22c6012c895c5e450857f10625c5aa78c60129e15d2606e82f8ae8f5c6c72b80351e655d160978e5aae5b1c0478283af2e59409e8738272a96722842bf94b2ae7b5cf445090270afe2252813d0272e7a22843589046ae8722643a19718a04f5cf443988a0a5cb4b9494e909b2682409aba0c753051a50fab9ec1fb2e7a0a9444f573fa2c222b2b9ed73d11321ab4aea573d913e13ec94888950bf6484c44c87ef276a1d0c1d884bb097241148888ddf11321d0c1d885fb21365c6477e901300d6580caab54ab8af652aaaabcfcd1e0a555ab9dc233299a3fcc7318f0924d25ce601a936eacaf01ac06e81af02864ff4b2b950aae6f193c8b24ff39dfa3fcab9ac7bf0fa621a443796438ca6226497293651c6a1a74b21878cae370384b8d52e5a5ca2262b99ce8b0a5a3aaab98c55f214d4c4e98992f12d115cbe35488acae5b404482252d183f64b42b95c40f1e0a194c42a86feae53103c42a86f30c364c147448d7f2a8d5c9e145826e9aff22641d78fa1256a3cc471095149af735ec6bf8eceae4b4ec472c5723a7ea00dc24157218cae3b3ab8fc3612ae94c4e8db968926263a5a74dc61b1d355c767899414a5bf131496f4ff19fe232b2b03c28d2c0d5c6e06c8e56ae3322641d887ef2b6a4432953cadb15ca4a9c44a5717a1ee250487a571596223bcab5bced12d6d3a2644b88551d115c4e1d6849308b1477e21b91dea47f48fc44b5711881e45cab87d4d708b15c361d68458ae1722842c5884d2bdd4bde6a292f6ab7b24e4ade52f79a86351c97b570997be58aab83d65f2e0b576c8608894abe75934af95703912a3bb486095daa5f301ac97c5701acde39bca3b5545aa8a224ab7cd4d703360fdc8a356f59126225c2698e511bdb42c48be8ded2549415e7438e692a75512e572944aaa0b49dca829626a857103c37c4e239c4650aab09cf050ab2429a727c6190a0a5812729c0791a82524aa83c1f72a0d388e3228e229deb1f8c7c185071d495b7ea178c91194a328498d96dea54b1e2c99b92a51cb959ae578966b112d562e3a1958a9ef33de477a56058bfa5812aeac877088a41f2a5ecafb2d122b92b7dd3a70afe4602a61c1472b115bc690f88312c454de644b86190ae23efab6bc1a92a1556066e6914aa35710c4a6b95ecad573b4cb4851afa35e5aac8d5562787ea589aac7cdb52b1d58be6168ec6a753524c7b051a78bf2116ab72c8930c3a5b92b7fd4db17915a966178ec6a5af529c7798c3124074fb49018c1aad5f5abca9d5199829246627dfc897098e17347df5257a4ae4b5ab77c3f32ddd5bae6f88e5ca54f42d49214f0f828e3c3aa45c1491e1d3b6e26993369dc73b8c76d5695ad2a522a7dfcfbf1236) (ReplayFast.packedGroup 6 0x1fd43d594d92eea582c358889d0d9258549c9840f1d5e1afc65e875d1eb6226c0fd86c92c2a103c358889d0d8a1b1c87687c51ece134488d9407127a1e1c3fc87f50f7e5e1c0fd8e471c921e6c880889f2b560d3c1528275047644b2bc3d78728223e343a3931d0ea601ec9b39780af0f1d74b058893197a1b1436397751eb643b4a6c87c50f561fd43fc893d09a21e1c06e9787035e226c0fd840f0d6222747b3911b1c22501cbbf88912efa5de430a960d0b962252bbcc6b1113a1b2435f93931cc61d4c3a582751f6e5ca4456823d0476524cbbc903d19795de644883b12ef25ddabbec89328c244bcbbe86f4af0f1afc44d81fb0d92103c358889d27263d6c3628f6709a2446ca038e63127a427c8bd86151c964c74bc38e4b1c22227412d90031bf6500c71b8e67113e3b0cb2d8f7d0c955e1e7a295ab0e9611bc23b82751f6e22b411e823b29265ddc81e88909d5f5e0c75795ab1c92103c44980dd1c2213443a995ab1c6e4104a7b978708623b246fd8df52c1a1854bc28895105e503abc2c8ad1ef638ecbc24eaf927a1d7436286c72eea3d6c2688cbd21da1eac3c386c90d7e1fd43fc889b03f61f147b3911b1c225854358889d2726103cbc18eaf2c16224c06e94d91cc63edcb949493283a103c36f8e372f0d507687687f50ff21d7444d84d10f0e32f40fd87c51ece446c708840f2f06582c44980dd0f561efca6c97751e8a50742078cbd1126037444d81fb1ece4fd423f91051e5a35d4bbf8fff24d60be444880f72776558c44a541dac12425ca0e977b1122441c7088cbd11260374b2c8e6929a22244449912f1d222252a68ce5b29a235f4b515107a20e35d4948889e9f733abc7dc578980d65012757ceaf1c6245326bec2a7113d3ee64498fb91afa39a4b2cce5d20665962764ce371c223974a0183ad1d86431c3258e3b1d921c72bc3d04129ee122c9fa90ad1cba0eb49f590c6a15b224c6fd8df522f657b493590acaf0b596472e5783a8223e343a995ab00f638dc7249041263a5e0630a8488aeff3d9c9bd8894aefb096c967577b9ece4dec44a5779a69e4102bbbc3b10c2211627becf7d0f415dd665e86770f8643b2aeac6ad2ba9409e1469026aa0b3ffc855802f2a0945de8bb87dcaee75cccbb8c8df22495b2e7458eaaa6274c4cb65576f9aba513489f5037a06e395abb6c04923315dae72b93e3006a048abb4c89725d615c491f530389f64c0abb3ccb5194a50bca5397659de230cabb1cdb31b6a40cc44c576181a2584445590352519463e8c7845f08b23a0499f9166aebf5a2486d96caaebb309461186030c165d62badc87121253f8e3b087fb1fc55d66387871711593c2e785884f23015d5e0359602aeab094445557538e724daa6c8c7fb0eba3642ba8d1b32393482c8e4974fa1762feaba6d1a52cc55ce632b922cae3730bca38500d8e9a3c7a6a8cd5120195cfe975973ea25f049405790aaab1b563444f5161912e186c8b854619126031c18996569c37536418683130f06133c4494e3d899e495ab6ecc9d19263284aa78cb72db93cee79d88a0a0e30a148d15177927e1f6a757ce271c6a1e1ab28d6510d3a3abab9ad4d70336115a80dc19b20354af69f1949cac3f224c061961ea627471c4498a9f154e4c4a986cae527aa2c049864d579aae35648a1548b87ee1cd422d4d5b9ac2356c8a156d79cb24dfc9284d7fa8a219cc7e45729886209aaba2c7530e9a09c2921c7451131469677291c7154e5a2457391a52486225298ac8970c3642426f4cdb7075a58828d7d1a9235d4fbe57993eea9f753ec6564df39be637a4a7a542b8e9a50aa9fdcab3156a4fec44890db11264c54ba2573b8bfa22529ffc8a10b164ffa7d4ce2d1cb93d7645088710d7e411a888d3a70afe42527f5cfeb1bdd401e39c86bf200d5596450884b2ac9485e9d3957f242e225ab2bc129005e3ffab7dd49325f655fa8d1c30726215bae1129532ae87213420185c8ae7f42a4b9f539986024e62b8bc753051a4a4a914c1fb24515946975869f1d5d3cee1b08f3aa45348a445088952ca21ac4b8b4dff8e860ec422a572f8d4a5cba92fc61d24bd59161d89044a45348a43009645113e0a9418984fb2522037417c902111320ec43a196491e7a404c6ff97432b6a190c32292b927d25baa995c221265548a691480dd2c8a4e9c44f82a5062613ec118822f25220be48108899112a17ec2b8857b0afa225cb7e8e5f0752395c8d1910ea45348a4b2288950ae2225c44f82a52df615f42bd85fb01ba4e9c18984fb25224ff417c90af266a408417f828911562264ada96fd08820ea4928904527ea0ef40988ffeadfb3bf4b7e56fb8ae2225c1af96faa5a33c4ca9b5645a452227c1529651062613ec94880dd05f25914189889f054a037417c84fb2ca24b4444a85fb2bf2491ca6a806b112e425cacc902f0332595c119941925aa435c992565780d6566415290af0516595ab22c8990e8618041d8901320420a9486f94f1085a5914233846f0c3648c4ab68645112e1f343e195b522223d749c890a51f51435e145835f21ad4b4644f8313054a037417c8899204213ec220843d112a17ec9688233045e5cec6d896fca5a3111cacc8441113e0c4c15280dd05f2408496890af0ea60a2cb2b8e891dfa5ca2ba5ce8b213d421679792aaae67425cb9955d3aba6)))) (q (q (ReplayFast.packedGroup 6 0x13349ed8e58aa27226c0fd9512a0d7194c268904120d556be0178f16a4b332f49ed889311224264218925927ea01d432b889b03f63e3cad7825d062603749d8806b26a6194c9fa90411cba1224af68e69212e3a04ab98f171ad63544a268d7b2275496e92d85771129496e36288910d8e42643f7925b1c22225292dc6c50d8e224492d909707621fbc6e586eb0dd23964ada8e272a3641ac35f86c9197a546444d506ba0ce1222a8dd09727b6410444981af2121389e7128e272211496e92d8e81113e1b143638dcb0d62227435f86c92a3641aaa89c3132a2541aeada8e59197a22441d890990cae419c92293db20d6226c44993f503f650b406e93931cf2511c6b281930ca6535c9a98d8c9cf33e349ad88949b1b410422f551b91221fbc36286c72132384444a525b91221fbc36286c72132372c37586e90d7e1ac4364925b2a36384444a551b913e22441d887ef2132195c65e8e592b6a397c92c93f52a3632f4a8c889aaa3749149ed93b11136224c0fd80dd2b5e3e3c145951b197a224c18981fb11220ec43f790990cae227499f8f8d1f1201dc86c922d2e92524c17f8d8d212e39e48408f6e9b1b360c44980dd062650b47c28d651aa2064c8f78d8caa37431ca8d924d1122425c9b08e130c122252926d42d1f0a35447348e130c122252a23d44700ee01e4a4990d924593dbe9b08f6f26a6397292dc8910fde1b14363909920ce2254708c89129c712e49da4dcb9b96224ca718f5b0d8e3a943628f67099a32f470880d111223c8c44a4e11a9c63d6c6e58893112a1b1c75286c51ece384465e889f053a133479188910602496c17c81fb11354e6614e81fb273154660fd96149b9732f46e581fb11355c3e44e827f0092459a7a5c0ef1e95372e65e86c729c63d6c3628e111b965c3c7528f67099a3c8c44a570f91224d7c44f4dcb8d62227436494e31eb6398c7088dcb2e1e524a6e5c6b1113a1afc70886c729c63d6c3628fc91b961b14a718f671eb6425c0d784d1213d372e65e875301ba3d9c6e5842d0c36226c20797232a5e546484f570f9136534c44f51fda6d639726e1c90b2211372e44c8cbd031e2254a6b889f26be224484c84b91e6d538e35f86c929c6372c65e81fb1135372eb0a889aa18b0fc486255218cee3b44a90577583624bec0c554e3997a538c0fd889aa9c71afc70886c929c61b146d486b1113a1b2435f8cbd2726419c2078e11127a1d4cbba87c50f561f0c44d95ab11320e9c92c93db2bfa372c6e18cbd0d621b2435f8e110d8a5dd4363889927b647f4449935f113d47f644e8cbd0f8a1eac3e1889b113247f465e889d272636a483383a724b24f6c44892452e1e224c9fa952f21224d4c9d394d7231a524c449925927ea4f240be924d280e4edc44a4dc39cba4a4c8fe8dc2a9c709d47db933f1136226433b8cbd074e538c9ed8893061e5d24810910d24260374a549493016a3e749fa8dc72ae644d40be924d280e03cc9db88949f3b32f444c93db112619dca70889126be227a6e1c61b2e1d372e9be8e2f22115c3e44980dd27ea425c23493c92926063c7c6970ea3fb4d4444f4e79a6c23dbcb249032aeeb226cbba86c5197a384436390991cfa2244449935f113d5dd63a986c51b521ac444e86c90d7e4e4c8338e11127a5dd47088cbd11324f6c449935f113d5dd644a8891074a32f4186840f113a15dc304889f29a60a74bba867711315dd69ee93b129c25dd444993f5212e238c71894f52e92122473c8e8b0ba24aac8108497226a55b482288990e8e403abbaccbd11220e9444f829d061a4f74a70889327ea5d24a97942d279240847459493276e226484f917b1f1a168c234845c9c23226470885771129384635f8cbd0eba582c4498e111b521b143639775127a1b248fe87b70a1a1f146e390991b96370c3c68f9d112242b444d81fb2c2a103ca7581fb2c12189499894110e7e1d1c3a98ffd28514cc6998934f20825b1422c8911112947f635f8cbd1c221b1436397750eba582c44986b1113a24f436491fd0996226c7fb97891be55826b048ea128224d3a856ccbd212e06dc44d81fb1d4209d499f934f2c113abea9093f5285a226a8fed1fd0d7e32f470886c50d8e5dd43ae960b112624f436487830f0e226c3d587f50ff207ecb0a840f0882186ca9083a71c6257f49fa8eaea3fb1afc65e875d2c16224c06e8e111b521b1436397750d62227449e86c91fee47f436486bf0d622274856827f00d64b0c44d50ad8d8a1b2435f893d0d62227436397751c223fdc2658cbd0eba582c4498df3113547f63c1889b29b21eac3fa87f903f658549c9840f20ce0e9cafe925927ea38c4757861508d247f4ad58e371c9242b498e8459221a117476189111d7d47f644d81fb2822116422e891111293afe75f91fd0c993abe44d81fb112603742e48e171d5e5e0c7dc4e31a12e06bc7964df3874e3a2c06e8da903f60c4c83395fd24b24fd4ab997331be638c471a8e37229656aca084df3a0823974b8b8df3282211727fbccbd0eba582c44980dd1b521e1c3c68e8b099653643d587f50ff2226c0fd96152726103c83383a72bfa49649fa95732e6653d475794111fee4d3cb628df32cb13abe3a995ab2e2e12247268e5d092a4c749a74e118eba24f47ad84d10f0e32f436286c721da1f147b3911b1c221afc44d81fb0ff2) (q (ReplayFast.packedGroup 6 0x1b1c73e8f8f27b654f494f8ea51eb6227c9cc8fe30ff6133c781959d0dd61b8432994890b521694a2a55959f3e565465e889f02860a9499a9760ab2b339c88087b50fa61efcaca90ef1862529c742889f273241b464e8fe323ea133c7d986eb0dc2194ca448c8b286a41041f8942f2bb6568c8ad8ca52402300c2ea85db182e59bc61692052ba54056a388c2d182e300cb4095a3202a51dab99c3ad1d5a4542a23ce63197a4e64a2386571fc5574ea3895d2ab2b22641d6905d218d4f9643993e49f4f1afc65e889b0d9254627c7c89b197a3e3c9cc889e9f1f41ac44c8cbd0d921afca8c93db1eb63e3c7d38dcb112e1ac444e86c7127a1b147f186570dd21bac3298f6b27ea0eec44a8e6327b632f40fd81af018e4a7c8208e5d113e3e8c1f89291288e10b415393471f1a5bec9a68f529f1f372c44b81af197a3e9c06386c50d8e41ac44c893d0d92149429685350a66226c0fd861d27b63d6c75288951cc64a7c44f935f25223f8c99b82a70cae4104b7d9493006a4d2c9a68f8d1f1e3d4c1f890332b293e9e6e588970d7e1ac444e86c9197a06bc9c9806b0336542c101820525f541ae3ae906b112a15fc49e8873197a224c44d86bf03f63e9c36486b1113a372c44c86c70d8a3b44b998f331eb6227c7b29101060200d401b93f5018e4a4492c96551aa209fc7964d51885a17f46a880771d16043c7c6911b223e16a4b144d518d921afc358889d03f6428444b94611126031c189842d035e4e4c03b8141225e42ac9618fb71f1a09f43a9828b26d654446a88e6d1cb605c402790509ecb0a949484f33a7ea5482b99d06b112a15fc65e88931f4e031c36386c51da221cc44d83130d7e07ec44c8dcb112e1ac444e893d0d9210b42fe9563035e1884b998f3321c24e4c7b28cbd1da221cc2bf85fd2ac610b40fd8e5f074e548423484591f1a01dc92c889e9ecb3d6c88d9655113e4a4415382a5292644047c6882f0b5220ac9b5926d2bda39749b387f5266d496686c92909d5f41048c74f9991221fbc1d88f98a4a33b4472c95b52a2a49427d3c89911221fbc36386c520d63b444398893197a226c18986bf03f6372c44b86b1113a24f436480dd035e4e4c216860107623e648228fa71d5e22443f78e1111293abe72c95b5257a548475793b10e7e1d1ca0893f51d1602e43a98f170ad615943ae87e50ff24c7492c86eb080a3d943c352598eba49643c38e491e893d967fe8e5c9f4f22641d88601085a1fbc36386c51da221cc49e86c91f6e3e343a98fa71eca5c4c7a392bd208216447d285f708ce1bd2835c893197a226c18986bf03f622646e588970d62227436386c90d8a03740d7939320d63964ada83a7213a224484c87ef29c24fd478b875d1af64d4c82292bd2a5e15ac2b2873f101a1f943fc90a9112954be65e8dcb112e1b2435f86b1113a226c0fd93930d8e226483595b50d8a396484e889129c24fd4a97875d1126037472f8313035e4384b7d95731d1635ac78b909920ce4ec43f783a7214224f46be875d113222443f790991cb20e9cada8cbd0d9207ec40b814305721f940c982f90fea1fe4a6b8d711b36364c82292bd0aca4cfc98e92df1fad35f66be87bf266e1e0c72e86572e4239a499590c724b63e326bec89911221fbc84c8e59074e56d465e80dd062607ec3f291010fea1fe49d3819329ae35c482292bd026a159499f931d25be39d44558d9b1afa5d226bdc6091129427665e889b1b96225c84e889ea89b166c2cb95eca13b07ec449909d05524a42835ccbd113622646e588970d8e1b14731889529c6427444f54e3912242643f794e2a13b224c0d780dd062607ec94882a72df6524ca4e80351faa03d478b52198ad24112765c27d04f25442b1bc27d04f24a62a8ec1e12265596eb2d951d1cb54b3e6129467259d4b7e1458274a9231ba4375848aa74b16449d294f129224b7c8c78467092641048018fae9aa3410472e8405091541261de844120913cb665e82a9054e54b26e5cdcb1131496ea23889e9b97372c358889d0d8e1b24362925b1e5a227c32b8cbd00f201dca2390d91cc639649ed88931aa207ec44d4d51a522226a796d25b1b961b846128c0f0d7e1ac45fd889d0d8e1b243628cbd1e5a3544068819b033a065c50296371cfa224c44f8ecb0d8a1b1c6e58cbd2c6e39f444986572a253b2e765957f027e050490c909d113558de796925b1aa21b24358889d0d7e58dc6e586e1184a303c3758bfb127a41ac65e86c90d7e546444d506b833628140cb819d197a227c7658895197a194c44d81fb213a224c31187fb2aa6394495552bd9cb256d483383a7269e410422c509d860203440d7957f213a0c4c09f814102b60a9c72b976baed603d495e4ecb913e0c0464593c114322c745d28adb23a23b948e391f315d2475c76c8895218230e45788aff162a5a2c9f68ecb113e4e6444d4ecb993a5b3c44d8bbd11262a7c98981fb214242745e496011f920a948ee92a72cd60a2c6738fc52cc6599483691e7275e4e1c60193a31836305c8fa8c31185a529ca38942f1d95431686288949aa31b143638f2d29ae58dca794f2d8d8e1b147968ed110e658dc30d956311293cb665e925b01a258dc6e586eb0d8e1b140c78fd5212e3cb46a88dcb0dd632f492d963701a23f540c790971e5a24f498286e90d8a06dc8354d519126) (ReplayFast.packedGroup 6 0x591a898c89500d644c499881871f4e4b547ce90ad230201d403c8189088e05ec2fe94cd2c32524c7848e652de256cc78690931da20d7c1a58f550af652acb0b90fb22f2448c450889f030e424c1a7889d24863752891d4071bfa09d43a9889b0512448ca8888930c3a1fecac7924b29113d5699881871f3a062489891812c32524c73294cd00d639648ef8898a247448c7aa8898ac33533473194c32d42583c4498e8b0ff658647f98ff91fa54606998807922623e740c4818710ae212c8c088951e123fd4a668e632c1e224c74587fb2c325bf444c5331912e215403588950bfa0fdc7ce9131112e4cc490f9453299a15c40c4818728423a2c6fe960f2926399472c91df11314cc644b81872c12225c2b885fd00f206240c394cd28423a2cb0794931e123994a799092ac13215c4279182a9d736ec6db8dbd10aa593aa36d46d113144c603591309f4f111c43b86ad1f4d52aea558894ae6348ac44b4f279e4e5cc2856c3f7112944c64488899226222527cec8a128322252a54c8a10eba52ea7d3c7350e9a3e9c398510dacaa593a704c4cb1e9d375644a889f069e227422390e52836375490f8899074e225444e8491299a5bf4b2a8e5d1e0a575aa7bc753081e53dab00ca9f112628149e096009c0b381470450b9956a2acc5838b092bd6177485c53b7a12e186c97c4e099c1241ba709d1fb2cd94d86aed9081abd64202926cc032d5e5a027b7c857109656ca911c225244537fe93f860907ee24746ff5081a18250d444b8e672b9e396a6c6c8930776152c78050d783660c4486b55f7912257dc6bd563f8d62501444e5161a2c258fc8b84e79a74e050c93a53d7a5563c149eb8e5caa370fd48ad513b8ebe367296fc67325bd40fea288673207e226a92dd097036e4aba995c8a110ae21548c18143112d3f5e44990ab11823d6296fc4fb10ee45da806c40f10aa4032939d2e124e64feaa35c58b28d5364e35f90fc9b3713ec2788e7f2afe224a6bec75d0ff61f82a25c143112a2b6ca25515d833e45726b5d3a70afe3c32a97c0cf29fd35ee44884f126464b6a84ed0ef1cce4b3ab14c89510620fdc8bc511f8296583a796d2ab1129354642a96f4abf7225c57890c12bf53cce4508ed31f79574e4508ed3204954de44b84d12a6e16948be503d913e077c81e511da2363cac88e4f3b91420d3c14f8f3aaec3089444e545591261fec75d5595a8ae4252965d3e31ec15d9e6018c1d23da4e8c8fa97672595405616c8eaaa1fb212ca5d892f21f93edea6b819b1f2d547674584d32859418ea389063185d37062078dc0a04b2284812904aa073227c72d90392a3942c674580b92161511ea9394faa4a72244929910e9f1b21cc7529302a26310b493f4d85a45222426c0cd811b0a44c2b8ec3eb2bd9370e44c8dc3229951d64508f5b208d4ece9d994751121469621683f30e8612441d8860108c1499e72c83bd24cd5d56a6b85fd03193bae7758ab323e64fc45458a8911ca2ad280bc893112204b42b652bda57a22628a2c6cd2426451480b9754ae5b5cb4448565bacb6227aa82d50511255b5e80596d6a35f46bc44a4e3d9b5238f2a5ad4b51121388e44e87431c455d1eba38892aaaf555c44e54f38b1653ca76aced523494b466d492d0ae9b3b54ba64de99b6a37a2889d11311214ae695c8890adf31cccb7c4daf9b5e5c7283ec6ad20f94f962bf93e4a9c736c4a7155219b4e54826a0c2a50ec61fec7e35657acae224a897d12f112556a62bb95a8a4bf10b492f52a38d664a8ab77d6ef1139589eb13889cab17562c44e4e4f8ae2393ab36d66d2db94c6630d93189dbf36ec76f4d9d8d5e3672a0cc6b1283134e669c8d409f8322847e09180a1eb2284880893d21e9516ea2d8896aedb08b4bb65071834a41c291ac1fd24693e7e4178f9ea60318949805507856a541aa87c6b32a1d533635994cca33b4cfc8ce52cfa59e308abafd75f262552eea5d88a09ff736ac6d888a110963fea6a3cd471a864fea6a4cd4d1a924fea8d3c495234d498e3fa9262a8db116ca6b946c9b3f4bec79a4ecda1523b329c9c7ef09e23e0a7d3c67311313e3e7c09004a63f215498f53dd9cd643ba882d1051d5635d46b39492a0d741ac44a4dcba5063f8aa48d04129213f3e385874b1f9d41ae44c906b1b9622443f786c50d8e39f470883b11cb256d49ee4dcb8d8a41ac5d288991b962bcc44b86bf18721ac45fd889d127a1b2465e8f8f153a226c5de81fb1f4e28648e591c723e62a9c8e6975f15d64f548eb91db112a2b6c0689393214228149ed93c11eb654f46cf95c91de64fb45e491dd1f8a4f9458e9663175e4ebc5e2962d1f1a227c9cc9447193a3f8c7d6826d1f6e3f547d986e119ce09f414581971916303c612906d183647a461893a3294e47d4a178ca5196a471477192ef211e32c4650901519213e3683588990d921ac444e889b127a4f6c7ad8f8d288e227a7c6c6b117f62ef45d28dcb1f4e28648e591c723e641ac7c78a9d154e5d7c57593d515e632f436486bf113a226c0fd86c5127a22643638e7d112a2b6c9c98a052782367cae48ef327da2f249ed953d27ca2c74b3193af2c5a2ebc5e291cd23ae476c8ee8fc51dd24a7c7528f5b2142034444b8c3904da3e347db827d0ea60a2ca218c0f1faa065c60d91ed2b2a1b1444a8fa720d6226465e889b127a))) (q (ReplayFast.packedGroup 6 0x52e2a47c8990ce6224444c87ef291d52fe6d58623297e1d346e055a18c46103c8b8564b95fe2c52ae9c8a1044a0d3c9a895d2ac8b1fbcb224d598c2e18a44564d839142050c6c1548f91321ce41d896492572523a787c4ef1e1d44866ef8544a4e7556493950eb8762463ab98c0ab1eb158ee1fb8460aa634104922501585ae4052a10c7631d160b643c355918ff6564291cd31d2e2541ce05781251fad3e7620284891bf21bd29c2c675270943f687e88a09afb44c444f52458bfa4912af9d2132be53ebe7d788929acf103c3a68f2ea23b1d3498f52339cba4aac20385c8a74b225c30d840f260937f644980371ae7224c05a8faf86323aaab72c89309925b9296bc89107624452ae4d0bb25e94cb630d932c9b0722841b08fc0ab5f0a2cb0f56bdad7a2282b51c1db2d4544be0968561112153c66118251184935d69fa8e8b0a5e50b2b23c3f32c8d55ceada87da9b2717842f290d09ee70d7c18d8e92a20b3a2c7eb576f892e1d2c244561b8fb2586ca6c8eaaa923194ca48557b95b646ba767c89d021e3b3cabd976eaa6b214431091e38ff2478aa74d4d929d144c6898953511420aac1569492a49f5d64612553580ee111c0c0913100f201aca9a90d90d8a1b1c768887328fe1d8c0c488992bbe4344a6c87f90fea493c12f933f04ba44149fa95211eb63dcc87a889510e617f4b2a926d2ac64dac72e86131f9e42a2927c06b140a3b948e391f300ea28649e08e832ebe2bac898876300f24364439924f088e06040c4947f193a364ca9a88992bbe580457390b30d8a1b1c76890d10fea1fe4a6c86b117f61b2461c91cd23ae339c65e957305860af41629021191632b48b38d5d227e1f6c74094510cee56d413a8f731cc63a243a99493181e35d4a788bbd113644bcad78ba5259e396c74391db1b0647847678fc527ea479c74d93a315e64ab4ae492d7285d53c64488f990c0253c41d895ed1ea6184c23390410e8e5d647d75573a26201e486c88730ec605ec223818100d6364ca9a86c50d8e3b440c4889921a25364aef889b0d62227436493112ae6398ca4992ff1ae6428413a948d0ea6224c44e88730ec636a42c88dfd1aba44fc9d28891246656bc72d82532a22587c745911d112955ce898807921b221cc3b1817b0302364ca9a86c50d8e3b440c4889921a25364aef889311361ac444e86c91eb656d4a90930327ea55cc44892331e2e359ca4992ff1ae635d4850948d1d9e54441a9976eaa6b21cca3f876321fa22526c9d13100f221cca3f87631b262252919c89110e61d8c91990212a6a35f4897889726322252a78c4fb29e142de3fa878cab9f573c85b9434ac3714143fd87d8a26322648988187088e01dc035826311364bfc731961b2262226c0fd807725fe06240c388730eba577c7ce8892ac37579cb0d8895113a477c77e4f398e863ce2b0dd0932bce487c44a889d0bfa477c3a183f726d64394816961b0c8656c2922c3f12bd951ae95c8e5ca5bf1fbc96f53f781464fda898d131113a061caf3946b11353e767ce9244a51f1dac7528f5b251d37f66fe88951f263a926fed21f069e43d2a35c895113251ac9f288930bfa15fc6fe8873226222740c4844702f601e403595ed1d020fac1f8907327ca224c0c48187248a48e49f28893030e0624a109244a0e73be442594930eba41cc73281df2d464a0ca98933f1da2450c8c790df2e260ecc1d3889124ba396494892272caa1f6c12d8e5d0cfe1a0cb1d9132a48b224479e9245280e5cc2a10d4212c1d51ae9f288930bfa15fc6fe8873226206240c3844711321fbc448806b2bda3a04a3585fd1132111c6fe81872262227403595ed07d63a0403c818902f640849f288930fde48cc448857f10e606041d983a721d644847529407014a04a477c884b292654c473281df2d46450ca798e591cb635846ac964b2b4151ae22c933f20e63e76b079239284357a4a10507380f2227477c884b29261d74a9890729bfb37f47ce88910fde22627cec8950eba212c6fe90210922124c4399131113a06240c384470afe4f942fe953111263e7444c87e70fd651aca4981df2292501c2fe857f092e12544398e652a864a0c7c98ed12ac61884233846f215222b47a28e4d20dd51ae439960f2bd23a2c44b861b28d61ea49525543aa8654ca7cec899109637f424b849510e644c444e87e7112a15fc7ce85eb0f524f3c8f190a89f3b06240c39319112e56249a89492a79f21cc286850b0f5e3d6c41455af912604a4ad75239abd248e26fecdfd00f24f3c2488497092a124c4399131113a06240c38181088e3e74a498ef903be4d44b5192830eba212c86593e51129432e449929121961f84a6c87f91f4e22542bf85fd2a02558c854953108ce11bc6ad8d571aba1bd4828933f1d16467c3c38e4926cd3e9e44992271f4e5414a10ce8b28413e76b07884b1d165084af480b7112618743fd875d2911508644b858b284137f69e78189030e14142f5850d0bde142c44988951f26396473294932bd25d2cb0753cf9132224492288970c0213ec4399131113a06240c384471e7a3e64a039041279e15fc44a53cfa79e17dc449846708d211bc91594931cca077c1119351250654847a2875d109638dc37987871bfa3d6a92fd25f112550061f59400a26344c4a0c88949f4f3f5c913933183ba5a8ab23c4910e0e) (q (ReplayFast.packedGroup 6 0x54d289dc671227554866d59520a9c736b4a7152a38aea4a8aaafcdb52abd5ae64508ff52c31455e3a6943d0e6158863a188911f320ec4b10549b9dfe3f32a2cc6c728b1490e8eb9242a8a7066ca294eb3ad163aca921d2431d65559e8e591c69e53225c57890c12c95573eaf58d472ab2573a9bbc40f10aa554ab9ec8772e795d7e7ad93c4a7ff21cc3ae93feae0b07ec96f8898a33702d48cd57358e860e9cb9a556b899e1344ab58892a35346a4b824f7d91222264bbc8f99297239728b4d169112152260fd94c69d533aa4a6c8893224a237ca7457739126425c74597729e4b224c79284cf22d63744a44566b9c3639626c0c1e11b02450a92ac30124aa0be26c2d2911b094fbe9818898ae0b5c149f755e5abca2262b00c27d04e1583e745960e9a77227c0fe92ff28fe563290ac8992212431c9099214aee3011c0278227028251f2a05c893063202e4a0581bd006e5dc2bbbcefd1fd936be6d88f5b1b5d5c9e0fd9726ab43568444b4e9591320eb474a8454aef30ec46f852019c1a224a945c8992b6a4a2ab10c5fd07ee5882b64d6c9177a4802749c291062e3a4a960c3af2581502e44980370632502a844d0890d8e050c44b889526ba42260a193a721125de4ada8898a11349d44495779aef20cdca28908904ea4cfc9d383352eee050c44b8895029634eca49947b151635f458e806b2c2a2864b0696012cd62a7c6d4833100f63df470691cb238e28149e08e832ebe512c03c9377081e2b6c5788e8d1e52134498595252ace526c8ab94d3113d559e8e890c123aa472c8e391f315d22bfc58a968b23b2536c8ee8bb12ace58ac3b58a0527823a0cbaf8ae5181e30e45de96651d724e1c6028c1b182e47b461994a71d0a1854312945104ea4cfc60790c1197a30e444c8ba51f3e4dacb3790ef2d7255443dd948317f5455e44e86b122ad42269d38143066e5de4a2896152c1a2a7c19883352eee225c69d807b0296524c0358f7d1c1a35f450c91cb238e28149e08e832ebe512c58e96012cd62ec456d889521822bc4a3d8a8b211247448ea91f315d22bfc58a968b23b2536c8ee95672c5636a4732807926ee103c6078c390ea65d8cb409387183647b47468f2909a24c2c31286152a4a56ac0a18897112a0cd4198833726ee5de4a289615081e4c2c9d38e8d299e194c82092ab2f0a43b4a2894d3113d43b644e8743113156ae75c8c05182e30cca538e852b562ef450c91cb238e28149e08e832ebe2b9420790c1197a30e4a2886570ca64104955978521da48b444f50ed981e22745fc90bb0e862e9caa855abab5643b47ee87f51c6e2264955931d26d5533ea4d840f2a1a533c44e4f7d912a3df44484d3b8286225c19b977928a222540a5814d274e09ac3a98d3b1cae397c7528e212eee052c0a68d3b1cae397c75294511d92527401a814315e22b6c8e88895112e43048ea83372ef2585450c91cb238e47cc5748aff162a500c98995fb23b22a7c7aa833506624ddc2078c0f18724e9c706923511322e9450296010ce256d49a693c1254e2ef475f93af175e2f14b15937b15165d8c8d6968124024e1c9028c1b180a47b460b8c33294e3a148d985fd29e546ce58e93c1140a383454f889721822bc48d98c2f28e23b5c8e48897081e4e9c6498ca723f638c444b8cbd274e535c0bb80f51ea63f94b6e930b0fa2168ca9c4e31831e13447184e219c4222442688f229c4339647ad8e2126415d8e44b8bd117a65d8c26892112db134ee19b94512ef23d5476483350286225c1989377081e22549d38e651a763df4448875d1d1a37d46d484d126163ca474893b7298a535c790833704d60cd40a1889706624ddc32995432b56227471b8dc129a6227a790ce5d1e420eb444c4f219ea60fdc2d1889d1e42533c3e0949b250643b2bc2d3691b9a122a6fad5b511313b2644a8143112e05349d394031126030c9f188911efb39949bd86771131500e0a193a72c1a56d444c57779132050c44a8335274e5144ada94e32c1a224c948889eac1b225c31184cd213d4a166f092851cb95de63398898aefb54f4ad88d9911425b5444b577f881e1bd2ac4d2fb2b12395a9b4d36908b95e069b883bb0a8944b6a6b85fb03213f0642b884b1f81391e1468075044a09dabc3c7f50fce1f9292fd22924bd557e6de955e9b2321c46c853af977a4ebab2cd2fb1cf5452e45086b1296538d611986b121253ee644c874329715e0ebb88eaa9d7f47745d293eca75f536c9d74df38e96453a9d7cbc9275d50a644e94292c995e2604a802d01253fde4279710a853484c816545381a23f52925cf7b22b537564498a9d21b6356a921d30d2d1541ce44980c320e545b670a8e0b22d9448e9f1957e9eab4cfc9615619a45e3c328c0d07311254f769ee92cea49f493c61150ad84fe54b28eed1dd177a2f22a82d50f2df946ee77291baa33f484c8a4505181723eba6abc28d27a53eae1128faaa817224c05c940aa8674fb48f08bc91f8a50cab4ad6952cc5512e58e944b2cc5356e5539688abf7512c77952a7912a2b6c95381432bf5540665682c1113d3e9e450822520953e1e44986171f0d4fde15193f6a07b398c795911b1cae2244a03903ca197050c9dd53cf853e4ca2a99c84b0d6220a2952c1a7036622aa726c13d0a9e2242aa1c26b0ea636226e0c787127e1e12a5cc8990762) (ReplayFast.packedGroup 6 0x186c918889715e656acb1d8e0d01864884bc190dd15b6281493095ed237a4d5c74083f723b23afc44e8bfb1f8a0894922945103fa227cb50834f2d3e5b9ca4281652c3549162fe95ed07ee2fec64e92452e3a281445093c1197a33a45de889b153e3d2474b90df08b23f445458dbf1daa3fe4b7f93ad21a2306ca6c91ed2cae4b3cb4e8c31235a59946018c17185a3b1c74296beac77228444883b1113e58ec44e82252bce1d8c9f792df1eaa378c86f55fb8b4e57ea75ec8991f3e21cc44d85330bfa212c3ae9419113a1884309891f08d211fc23d8f93200e53bcb758d7d25863d5413f970d24da437c9b48dbf1d7a39641e29655209a397480b8ec10ca63d143858fe0aebf3a94baf535795e62bec9ab8ef2aef75dec87754d188fa4aa2883d6ff2759573eacb95cf1c413b0e5798ec3112d47ee5d791faa08b4f048db4dcda4e659ca6e8cdd11b9a4112bbbd6732eed5dee2af924ea4af373c92b526b89022862a0ed4cd2df95d9eb2a8e5caac32e945de889b15b62fecb388ef31d7e56fc7e28e21175e4eb45e295612ece576cb40966721015e0e05c83192f05503e898826aaa8721a4964573b83f64962760c69f0fce1fd43c89162a3f7536c8fd4d3b897645a2761cadb24f23b0ab1dc7432c7548e66568caf1fe23f443cd9238ae630494b9851ff95e62bec44b97151de6573c9abcadb2ce13b0e71095cf2b2d5d9e5fd97669cab373c6e6963aae1b373cb86558d855a563292bcdcd08bd379e6e78de69b03360444e53b79afa2c7271ec4b91c7937ce8108301209d498650c8a051c963c3c21693c11c1a5e14b398ae5236e46f456e8a8b24c22a7a725d24323232a744498a19140a4f048de91909e1f28149e08e82a0472c242ca8894aecb30c4bb294672499549ea938fd1095253ea9d6d3ad2c595dde57d8e209d1f0ebc7474ddb8d5a3f3271bc35d06b222aaab2c7632ac938665d88bbd2cca2f146019387183a47b48f890bb186155865d2908b211a58b4bb35643ac862272875c60121d55c762fe971caec309e413e8ecb11560c2c78b51219e522b74986563b8bfa58ea6fac7fb09a621546fa937722425d846fa9561224221cc9bb8ff91ee2227c3b1885509a6386445086531b8238dc7f68ddb1fc65dda6edc2331e42227270cd2ab11295d8699b92ab11293c861a79622a24321cc4378877113237d49bb885509a61fec30c88a110d214146da91211e425d84b01889d0776151470c8dd71bb615648118f0f0f16392c45690771be53c3e3e387ad1e615d8630c844700c6103c1dd848d1bb61512790c89910ee21cc4508d7d1e423d543a197609e4337d4ab08d7d11320eb428286190ff6134c89093772da63c847878dcf276e10cc2f1925708aa168c44a53b791320eb49b488949e1f226426985050c321fec42a9121075a3c843c5889f09a636cc6db87fb0c323c3c44885050a8a376c439886f10ee22646fa956126ee38641d691212bca484c9db8db52da622844348e4b1caa2274761834f1f9235fc32690c726ae47fc3d68d3b1cc2495c760973b0b461152790c7c70f5a431a72ac559115a376c28286190ff6134c8908db50e963952890cdd322414ede30c828d29ee2474ac7501fa7ea407aab0c8990cee55826fac571112943fe3fc885121fd354e7408d532eaa3d4ab6ccbb121153c8e6e69108a18b425c30d818aa147428c8624e139dae32947094f77909a3ddaaaacdb32aaa3c1a984c061261154e67ab87192d5d4a1e9e08ee8a1f745e487d92872bd957ee8b9945b2ee645ea8c8ca19232257eaa9dd53b11313a1e743889aa78b228436293c4ac574724b155141913a5444765824f22815b767728dd5151538c6b299670a4872a7492151fbac5a47265de8bc4a367225444e83f710620eb41d38e0ea40b03d47ff574983f60c4cba4537ba3523d5a9d7d4d70bf60632953d0970c3a062aafdd673272a46da989c2a505f1500eb3c809720d94fbea2893eeaa470ecc44c4e979e925c32772cee52d123a5ca9191ba9d9301d40db818aaf075e0c4494e2195b62254acb966321822bccb385219875e4862876ca1921d952ee7ad94baa1db4f048de5785ad124bc48e54de5abb63792a67cf5b21f9440613f933f26b53ec68548fb12201584eb3892f11dd151262029448a03f00dc80f56f38e0a5bccb094e339c5e38cc88455abaaa24f528eecd4920ad58f657d9714a397472cb448e972a46594a921d567154e3a5c6ea8a8b2ca548068db96731516436c9008a88a3a347449214eb3a16a55448eb93d51d65385e264878b0f32385470b93672c794a169428892a07b160c81e4e83aace3a0ab16cbe12c594e1e5f09386ac572f84b1554dba9b62f2a9f6d3ed23b93bce5898ef2acc72c4cb31576395fe2c5a775ceeb15d1520e7758aeaa39b3bac8e651f3a3e62ba2aa8d1f315d542d68f991cca7674ecc85a4ee9a7663ba28dbd3b315cd3b9677291b6a38f3b948e351cba39646daabdc8931b5236c46d687fb20c93b5676a957aa81b1734a065619ac322282ac4d4572b11596669b9658aeff1d4cbbf5267aa2a499a8d7ced5235d38f66d88e3c9d531fec7545479860251e279ccf39113153a63fd94e8a9ef0a34a7b511f855a447a995c84b265558fe35f963ea5a3163496853ffa7fe22828cdc0c1233536be6d58daeab0b5614450553590de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x471c1d8889115163b9c70680c31eca46ecaa8911f197a59cc79494fd15f6476cb2f924523c242fcbb254019b5a369c2be8e97044a17f46be83eb1cc22264a008f932eae3d54b7b8f5303fa55c286ed5711ea5499644b885524c95d967e29764a84b10b4a12889f0af62264ada8c8b21ba3cf470693a7113a15fc45082252bce0ab41558e03197a0d3c674857115e6225c61c8c0f17f6226464e85fd11362ef49e095352a162814b3b91c7143242d478796892aa256ac8eb91ed0bfa22749d38571112e15fc45095e705560ab444d96772a1628149e08e0d0ec6380c61c8c0f113232746da8db91b2e46b46da8db91fa2365c7358dbd274e22742bf8e0311420894af382ad0ae2225c155889b2a6a4f045de8e0d2b660d6c1af8763197a0d3c6748af31872303c5fd8899193a17f43f784fb07624c0c25d8d412cf621a4adb8521153e5364096855d2ef647349f791d529ba03b406280eb174a3b6485695c31432559c55396892866518ca328e87009e011ca42825f26223e2491b88ab1abe3582856c89b15e630e444e90ad2c0e281450c91c71d0646f4bc296bf2b562becab051ad9fa22a2c5d2857115e64fc485a91d51dca56ac8ed8cbd0afe33a45fd8a19235a46dc75f8afb1f8a5d94acb8ed52b6e577c54f51ed974a476ca98953b23da28148e390b52aa2475cad591db0ec632f444e834f044a2fec9818d4110d256dc54f968b237a3afcbbb8fc52eca5404a9390eaa3db47845458fc52b8246b48db95bf15f6487460d91ed274659d46db8dcf075a5c4c8c78f552a024edcab04f3da84a15ec44c889f274e22742bf8e032b6a228411295e7055a0aac3b18cbd19d215c45798c8b21ba30e46078bfb193a17f44488a891e7a3e643f784fb260635049f8859b2046374443788692b6e2a7c85a8adb11362ef48778aa723aa3bacb25968b23b23afc7e291e727464ab41d894bd11ea44049cf95ed26aa125c75854bda15a57b424b84951d614ab665792ad285e529c6188c1b297a2e94adf55319b7654c2b3bd0e72b8653f2bb2cbbd11362fec5d791fb178a306cbb291ed2ced35866b09118ab8708948738f552b8552f690e93ad2422599cacb9273297959e665695012cf20afc6ae5425a84a227c86e889d11323af42fe889b085a55346be970d114221cc3ae8ffb1da217dab86c1fb085a3d94bab8f492e1a3df2a12c89f1d7a17f444d9425112e21549ff889f11365094744889d113e0d3c44d94251d7a2ef486e92311c1a32f46458c0f113256d4a7b842d174a56d444e8225112e215493292772a7643045788c3917f632742fe97571afa4b1c5028f55294a471cb8690b521de3f4472e91d50ca6402cb058a8b1dce2a7c8dd95512ce63ca457d91db2e2a4784adf8fc5243a479c60d93a31862529ca1792ad19d221cc2fb937d1da14ffe45093ff2e1621cc3ae86c51da254dcb125675993a43bc7e89674a6fb18fc6d754f7844a225c42a85fd085a5d5c6be8f551f925c343a994f72a6a5acc2078653247e1bd49be85d11c5e45349b287eb26cd509675e9425113a437491888991d7a17f49fa82251b02142cb2a8fd311ea07dc0fe922f085a558c7b788732eae35f406181af2d3e4b0c7aa961b1ee60d6c936970d032e5d827e9c50b044a4fd421681430bee5d5c6be80c3035e3dbc4398fc904da3d54b0d969f05165c5cb86819706b65d826c0c89d21ba48c41a7822511323af49fa95b51b0223d40fb81fd245e10b47b794a52eae35f406181af25865804b0d8279032e3dcc7e94d81913256d444e834f044a43749188ebd27ea10b485081432eae35f406181af1ede52947e4826d2c360a2c13e81971fa5509645088730eba3fec7689562aec33974bb086531fc53f4e7e995350bfa030c44e8f9f10e64f942fb926328be3b4473a8fef1b5e5ab412c921328493f4eb4f835b2ec214bc9ed85371fa63962918c8990bfa2244a7187ef09f656d46e8917710e62284112889b085a5d5c918500bab6a08946be8f55297148c66be9230a1bb227486e857f113215ec8058571112e4e9c39c843b113e56e4af392df0ec62244af080c31b0210ec450889d113e21dc06182252bce1d8c1a7873924be397c6e38dbf2dee51e4bb88d7d247a354cb0d4d8190ee4fd47ff94d90fb2371c8ab4d53a44e354c0778d80ab870144bb6846d2b8644e286ec8990e7210ec75e887721ba19ccb028dc722ad44be8978e5ca7df4fd4293812d1ffd586e0a1961aaeef2bccbbb56bfa36e4bc4b394ec7a46a3fd28d6ca1923964f04ae096ffaace56ac9ab8e0d11222a248db91fea1bf4edca19d5ab1d665a2ca194e97914221cca3a571da3963b9450c976d1409586e0d78d7d032949169ab90c12e294d5eb399356a4c317548b750dd8af6142cb024f6583f63d9275ec5e91d794d8e2859474ab7b22743a192132b7a4d8a994c225069e4ca2910d2131b8558ee77e86432aad590e44e86b12c853af62f68ebcabb307ec6c2550ba4d2580a918cf551ef93af62f58ebca4bf1ce4935c67322ad5bde450834f2ded3af621685fd1afa3af4450889b24d607ec1898533212e4fd406e8f8524be48c4a8580f72626227a92fd26b1d7a228444d85fd1122497c44f92312bb22272935c5fd1afa226475e88a11136303c2998a9f239a49acab38aa72f0a520c8eb909727ea120448f93c108d2) (ReplayFast.packedGroup 6 0x46fc977577b912243bcbbd8d3a9f8730b47e1520da41a32ca76bced723ed35ae76b8ca6a85f50bc8fb5677a85e329a95bcc1d186547ae60d91eaa3ab306c61950b5a16a47528e6d1cd23a9475e85a91d6a383339c8e051c599ce4712977cce725dd4b4667491c0a97f33a48e24da999d24bba879ce8121e53c5e99f872504e1568ead1889aa8bf517c4494fb19f6222829d8c4fd27613a1ea308e86aa4f549c449525f885e497aaaacdb92aa93ffe7ff8f16a6c724ac9b156f38e025bca8d9c90b236552eea5d88a0a99f533c4504fab9f562282822d1cb20895886b10889c9ee706fc7b94ec39d862252ab2c2a52ac941468288892af075e0c4495219a4322242b2cc06d2cb1369e6d38da9297d4ece8db93b2a23f032c88f4dad9b5a4b428dbcee5236d442e88588a10afe21cc8238d7d2c7e226ab22d64511215526aa4974c9ae706dc01b806304fe531c96181fd044e3be49f18d72aa873c6c9999542a217442c95b923d11214ade44c910b247a4adc3f796772276226c27d85fb221653346b58231045e48bc7318f0924d200d49f1936ea45f1fbc89d85fb299a227ca0e8e5f075251fc9178e5724a6501c06b922a9ad72a249f890b5256e59dc3f7913b113648a465e84fb0bf6303c6b58c9d283233a488594cd217630e4645889f215e0a3450c91cb2aa2475c92891a52ced49469288da91cc615ec25c87612caa51ec71e9375221e54ecad58a9f1cba4334b298e6d174a476c5de91e11e420aac934950b17f23f148f38143293e4e8ca3f92e327f6540c9ab95be9e4354ec6748c391916227c7908bf91f8a2b6c8f38ae5274647fc9019674a4a32a24857828d1432472c3a993f10fde44ec27d85fb181e5334a0e92512b6a0ea4ad38f971cba194c6c490df055a0aaca96933f2a29437e89d94cd24a2569c7e895b528323c845fc90deaa2b1fbc89d84fb0bf65074a8a83a91f2e4ec2a5ac5d51e354ade885923d2cee17ec27d9451256e1fbc89d94b51f523ee472e50dfaa762e9489d84fb283233a485d8c39283a54549d88bbd21be3d527d4d1a52ced4ade3f792b69ad722648858d6b247a22426b5d6772832442c44f889b06320d8414f8d6b113e0a7ca0c8f211f52226c91487ef0bf6533489d8ed106c254d435a822f1d8e52d4b9695752992397c22086772bfa48bc77f96272c9e1dd43bc967aa99353347fc94c9283935ae78696231ad6051c0a492ff268649a26b5d6772832442c44f889b06320d8414f8f0d2c464b0c7aa8147029209ec97f90af051635ac91a93432d7135ae14f8d6b2de250647908fa9113648a418c87ef0bf6533489d8ed12a6a52d4b96971f053e5064b11834b22fe35ac44d83190bf6533489d8ed101720b7494c82c7246e541cb0c8e5f006a3fe4a0e84b91c7a45a40989124ae3f5c7c32b81e72c32397c7fc941d26ea12e4a6494ab1f9a4b4c92987710efa1b2c8af867f0fbd55d63bf87811fd94d0e0f39343058e55d27d4c7ef0bf621a47d4510bacee01ac44b889b0ae2103c30d923f10aa3a24a9a94cd113244eca0e95b51da25454afe96b3281a194c32286b51b123d543a593652ed221a42ff87eb2215499644b885524c959de44d975711395a266a4909c9d073a0cb445113841e48b2937d7652d015dee877855d2ef54b4e969926f22263972749c35d03823a4a78bd1351e2e3a2c84b91709fb722441d78fda9b93377c88a558dab1a227aa38c14b233558f644b8af1218258f26e3c5fd2a423af46e34ff59fea2282a93c3190186595aa23d447094a549a861cc8b19d2301460e8c31294e50bc8618c9128e237246164f21914208947904d4b9d02352a79ecd492ce1457617f8355050a4572775d1cd23ae2b6c7755743a5565d0a6e6cdcd1b493ea63a0910aa76322643f793b11f514e1e42b95b2aa934b84aac9548aa6310b46dc95309db71fec76d51c9a3924e1ab81caf1112e59949e09702ae630304b984e87acae536486888989f1b54847c64d4babda1264049555f9612557c5834d4d9a9a352c74357659b6636d4a9d565f9b7636f4a9d4d459a8635147435549aa924feaac0cdd32b0137266078c16a1172e9474e908b270d4996932847d1d195976a538ce92cb9569e1db941caa871754a8d5667a37659ca908c35b0689532ea1e94ca9b8f371c6e285f6ad935a04b6492112cce49ccb814f239ba63c8ab10c3ef0d664f32718c89115124b847185329853e4ca272ac8a1109655a2a12c42d28493fd67fa95b2a84b509444c87431caa3af4b1088970ae2499442a92771cba1914a8795432a6a3a2420795b5283a48fcb2895a6a49320c435886dcac435094a0c88a12c4248f42fe9425283222840a188990e8639548ef90e5283a492423584652caa227c72e8f050ca61beca8686b51edd588644c88910fde538ca128743283a58846e48e2ca4af4fd4745852f2269532ea658e589a73501c69c4f71adda3882a00c7391ea9540e64e953b282e540a6facdf52bbd3a5eb648c02a84b2ef444d942508660fac2be8da71cc236b46078bfb113a226464e8ebd0bfa227c6458d7d1d2e0894a008dad1b4e15f475e8e97113249947cc85fd1afa0fac7308225247a5a8497f8f931e924374b7b5401a802225c5788f71218250ec42a9459081a2a7c61c97571eaa49dc6749171174a4734502925708ae54ec7e88e8b23aa)) (q (ReplayFast.packedGroup 6 0x2244a3d87ef113e05347698d5727a64b1ca3f8a190ea64cc48e596531b12512c6e6865325062ebc97392732426529cb38909b1d0a576cb7e8efd1d3a0fbc60195871b91508e44f889d044a508c91e96752846030c8aa96909f3b225c224937f298a444e2689170a2ab508cb67889b112e2154207889d04fe59d40a680c3113a01ac96392352d564e048aa947f22254556b3a814d113a0d3c061806b258e48d4b55938128fe077cb519155042235749138ffea847226444e96752846050c0d788911f3a226cbab86730fde432ca1c500d8d7a4032a84c34f2a11508e44c806b2cea3e7444d889d2eae19cc44887ef2196225ca3d889f069e508ca1c90c5036e360c36086bf0d7a1b0ca1e90991f7a5294a6f5423913a0d3c3f7889b2eae19cc44b947b10aa103c7ce93a71d1a508c72f943d201a09fc6b3942b26fe5204a65822522ae43cc72e8737075e4852a11c14d029622741a787ef2eae19cca3d8855081e51fc7698ef71cca077ca11939d21325c948bb900321d24a0ca2750cb81ba037c8bb539d87d64e727cecf9d113e01ac44e834f2cea066c865889710aa103c061901d11365d5c3a69095203653149d3917129ea13446c186c30e5250f495a8e5f25563a6432981df289e1c4ca114f9d80d62264b3a889b113a3e740a1955b1ec249ec0d7945d231a224406d8f891b365d5c49b96e7232a2a249f88adb23e6067c77b8cbd2ba63274436886710e22fec6078b1d0fde5d743ef8bbd0ff62a7c44f8c8b069e5bdc8ba976d2b665c745d28a1906be0d6c8e8930d2ca651dcb458ec323c2441c5d78fc523d64b9c5e291f12d02300c60b962f2bc647e49688ee32e1e36a4a8094449f13050cbab8ef710e2227cb7b95b302ce3a9a7cec89111362274bab893710ce225c207885528f63e7472f943d113240347e58d670fde4dfc72c94cb1b3209fc8798e8d1cba0ebc44f834f044a48527cecf9d1131485644c840f0e9a48547c486a71bba374c71d871720f2123a7cec891112e51ec42a840f113659d444e9757126e1d343f7889f069e3e744488897113e227406b8ef7069e226cbab872b0e4a4474bbd86572e1e4f8ca3f96a89f3b3e74732822b0556077c9bf975b274e459c84b81b729ea360c95a8f2d287a1c8c7165167912e103c42a8e8d28462274bab889128f64dfc3f7893710da219c8b386c1287a1c8c84c96d727624b049fa951ca2cf508c44887ef10da219c44e8fcb04fe4b048b390f321313e7644b947b10aa103c44d96752eae24dc438874d1da650e48b090c5036e132c6c186bd287a1c8c39493b11f3a1dec36086c321321ddc79995a4aa3b3a44a27951d0eee1dec3ef4d83912e103c3a6900d26fe382644b88551c1245c2ae9c89b113a5d5c43895d31b060a7c44f55d39122227444c889710aa103c44d97570e5644743c091710c2a40343928319126e21b443388710fde574c72f803503fa527c6cc9721219a5494b9755d3aba6227ab97d72f218d41e630a862511594c1644887ef2e5a219c73b4f69a746430a8eacc2328ce4752a5fd08f297d543684b8897081e54347b49085260a3e8483c5391a1d24a42715ce2b27224e3c7198e2722bd569e7ba917aa97f52fcad35115a6e24acc88a5085a10a53d29cec6c127395c969bf9724a8bb035c0a59438aa6720c43ae953d2a655db6bb6945c9b93305c6e4510bad4a3f0c8b44f27a5a251cc7934dc9a8e645a26eccdd91b9138c6b3296812bb638c482b577ba8f6036c06b8ef711321fbc339834f2426077c84d93e31da650f473094a5282a5202960c8910e2e400c387901125814bb66118c2504a209649765539974a226474e8c03182e4adca538e8523ea4b447718da9237e32d4b4d94732e363094a339539240d5d76448924f2eba5dec2b192c09e4f5a6c7935169991645a2a96cc8b2a5a227ab3ad6752216575444c521998064e869d08cad195e0bb490c5675acea22448859565247a371aab2c8a10afe3d7290cd1eb2746305c95b94a72bc647e49d092d1195e3de43cf8da91c7b427471e4dc7a216225c2b88e89113221dc6e3925eaceb442c44f96750afe4864ab292df1131486690c889b2cea442c06e889d113e5c1442584450afe21d42fd84fb0eba3d74b9e91312dd6535444b9381205e4ff499a90d705124bb290cd10b25be226288bd117243134ee8e08d3aaa2b47a47cd936ea4d347ac90391f12d4a49a2a96d677263646fc6d493751ef14bc69788d5a9e43322c44f8c17256e529c79095e3192247e4a3992d1184a3b8c38c90df9b52505ca2252e3a5a24b8aad3cda91dc54e868f58c1727464adc9d0524da3964bc474153a1a3ea529c9d051d5a3f62ebc8f58bc5274647d49688ee31b5246fc65a95e3294e4b9c8ea8c25182e1c649265675913e227488596752b725cf444b5675a2164b7c44c516999223c82b2ed1e725ce4e8cb2e4f27996a4b8e9718ee2a45f47e4917572d91225cb425d8f2722d147de6488ed72cee4c6c8e091f6a40751146d451ffa85e4e82a81ccb51ef24b8e8df8da8aa17529cb6f4fd99fb24bbc7714f219916227cb3b931b237e36a477193759fb247e4a178f7f193938f6a3991bf19224c6a8d2ccb524a33244b3b4dcda43a4eb4b2f8dcca433486472e4d3b9ef232d469d5253a5ce4dbe9d194a724d347d4af1922fa38232d48fbcee31a77) (q (ReplayFast.packedGroup 6 0x45768ae8d571ae545768ae8d3f1a7a34dcb3a806b1d46355c45088712df6225ca4b889d2062226a8aecd571ae659d40358ea322ba355c4508fd52952485c72a889d203a226c97f9031010e52726b9c8a110965614358889d04fe1b2480e806b2586226a8aecd572cea01ac75188a1242e395444c8d571142407444e967500d6322c5fd8ea3242e21944358ba522ba2a249f88af1112e430485a9675163a355c450889b177a22445d28ed9203a01aca028d8b1916487c13f92c304463a8c90b8c39181e3dfc6b98a1924ea45848e58a9f2aa23ca4b458ebf1f8a365405a8adb15ca36948838baf23d62f149d18e311806305c95b94a7285e59dc44b840f24ea0c6444887ef1142212c80e87d503f609bc3a990850de63cbc0c790ab0f02535c7489116acef32f48e08ee325de46fc65a9677192251cc84e80a31ccd457664e930924ea458454f8adb15124fc45788897218242d4b3a8b1d1db228648e595511e525a2c75f8fc511221fbc035889b280a2ef413f8c39181e3a8c6ab8ae51b4a441c5d791eb178a4e8c7188c03182e4adca5395e323f248bc65e915d2e4e07ec9fe826f2b321d4c842818f03324bb48369473196a32448e28ca11dc632c484792eea45f47e491791c1195a32bc77182ed1c7a4bbaa63d67500d6355c44b88910fde407444e889b280a09fc97f903104de52743a99085010e063a984ca8927e22bc444b90c1216a59d458e8ed91aae228480e806b113650146c58c8b10562ef413f92171872212c6078891036e3b2498494c729fa00dca44903f033e066456d8d65197a47cca748f2927265a2c7558ebf2b7e0c6c18582071f8a4bb45e891e7243a4e8c97394a72bc648bc7f8906d1ce24bac83c97109ccf43bc733903a9c632a24b29889b2cca38c479e95daa077308ca3382352075365644b88911aae4074450967504fe01ac96182231ae6103c8b0921724ea0c643f794051b16487c42592ff206209bca4e80350ea60a2c8668fff210a1bcc78e8f2f031e1e04b9094d7033e06640408e911b2a451488b90330fa244226b9cd571142522481f8d730ff64e4a94dc6c70d8a56d494d4f158a625682a54c13f2afd445643886bf2b09421620788a10aee213ca7a9097292a42142d285a122293a8e7518898a03b228435f88710eba43f2751cea320394dfe9bf907c9d47037c06e8d57114221c444887ef0ce645daa4ad4951141407680e86711aae228433b953d1d4620c4358884b23413a8ea28806b01b6035c751889ca03b226c6ab88a1203a1ac441888910fde037c06e8f8300d6036c47180d7206252a43ae913b0ff21fd472a88652a7a4e9c78a83a9225a443e9e6859b221d407603580db01ae227477c827f2586226a78ac8910e021c1478a972c9f6f0ccc8c657259d3a59fa913d4a72bc64b8e8f49473274632448fc8ca1196e4b8aa81d42f19224b446b59502aaef39a4abb8e91244e4412867d5e3196a46fc8f494732746324476b8ca1219d545e3a69516a437322c6018c172c5e45a4af18fc323f2481c9688f571dc6576c6d49671237e351c90d53058ff63f1a8b0c897081e21548b0572b8e9a1ab4b95516f8c2a45ba865c5a729e95a469d995969d6f3adc72e52f1a5e23b92a11ccbd237d355e6ab8898a2c3225c2658e8d274e45826abd6751aae06bc0a19439018659d4a118d57035e050c06f969111221fbc33990cb10da1d3406d80d7113e01ac784918d225a3dbc98294a129c619cc356874d0fde44ecb7e972507523edc97e5691acea036c06b8d570286226c0358f092586022c8c64d57acea355c061889b2d22508c89d96751aae066c061901d112e2154207874d0d5a3e749d78e08ad235a4491a822f2d555a46b3a8d570336030c80e889710aa103ca11889b00d65a4491a96ab1eaa53149d392c727a61d4c6c486532d664acc7d095e524265a329d7d09725f1355ea118d571122225ca3d8233045e08c49f1806b113e215420793af1122225ca3d8233045e103c9d38ed31cbe465cb7e53afa2c24ebc745935d11221fbc89d96fd2132397c1d4910f1a723c226abc891112e51ec3f794232276355c06e97570e9a1ab46d187332d0619cc9bf8d892dfa4264b6b865700d6544c6df93b11b063edca625757acea355c06e889b2846224444f82a50fde225c42a840f2eae546403581fb24fa09b47aa9599215e4ff43a9828b2bea56a474693712a1a05340a594231b12195c44d889128f61fbc89d8855081e535c042949f206e484c84d96fd1dfa52841f792e5205a1f4c3e187d7106e4c04b96550da87238d4849950d0fa637da9b8c8971b12194c06e947b0fde2154207818f298a53d48b896b31f424dc42e5877b0ede0ebc95f916325161f4ca508e7721fe429a6abc891112e51ec3f79423227621542078d5726621d3435696830ce63c7484c917700d65c94433886d2a8e5cb47e58e8ca663226cb3a806b25864cc444d967500d64b0c56d8cbd28464b1c8e68089293d4cc6045918c9f974e9c9d74d57997a224444b947b0fde508c89d8855081e59d406f8d570d5a5a0c3398fcb2dfa5b5cb928f0500d636fc7468fb7274e46326abd67501b6238ca11889b00d64b0c56d91cd011606428e6d0bb181e5d5c5fc889721822bc4b678a9f239a2c740358ba51db22a249f891f31e525a2c9f68fc523ce2ef4adf8f551872) (ReplayFast.packedGroup 6 0x56fc8ea93ed27555d3e8ea974f2cb947565d2889923f64754b2e549d825200bc89a54a9a78228645028ae5249a392a949c74d2525443e6be9400ae5b0ae415d94931e7d51ae44890cd1d92514473f94b928d554e68f595389e4f529c8f48e8523ea3c9a970ca8911222e9444c8eb91eae35249709056ae37305c95b96a52e354c3e17f930e9c47388c44e5693a0821e64b4951cf940a28648769612aa0b305c8fb52e3a926448a929cc8b1fa254ec9295693ad2641027fbcff7112d5d1e9a89746a3ef322c8fb889eac470a94b1150df993a322c44f94a72bc647e486f92e2a8d3225c89d94692a093cfe0fd8fc89aaf21c46ab567fa20e59fa804d13b20125bf297acc8b23d64e8c64e92f4a4332ebc5e28c9d19164864b4093a31a8a5d949ee952ca28b4a5c72e5469a8d23a2283ec42f20f94e8664e8c8b113e30e460793a0a9ff2244300842d11325c4c7be526fa39249bca7f53fb974a22645de889b18463094a3382550e324fea97acc0325e94c3e13e95789e7322643388f38ae37578c65a971b261d34f60ef9492aa2b3274645889f282e5abcb349514aa9f4714aa78d3ca6f72f149bd4ded912e543c42a83a7075a54147fc84d11bd94dee64e8bbd1136322c44f965d26f632b4657968105da45129c6c7ef00ea036c06b938d1e123cfa867d24f219d34ee8f991d6a6eb300c9ba5219993a322c44f910724314616b799184acff2ebc9738bc5294e5a04b3f8d3aaa5b322c44f9107175e4b9c5e294a72a5a578c64891f928e64b4460b8f79180636a4b4091bf1a8a473a69bcff921a550e6aff85010a0e3d6cb6990470b1e50e28a2c79f20ad442670e9320a44f07ec86652f5982e4bd47cd9226a287484c74086cf22853dde7bb8e58a19b01d41468fc8a6eb305c9ba51c9a392572297bcc9d191647248f5965d27464bd292ec4951ff957268f5936f27aa57249734e3988ea3c7c8334f778caa3dda864c8930ab6432298fd3db2df93c86b959040a5eb3274611946721764bd479055759bc23c9477e964ea217481c8854d8bab6a4e4a838c58d2c19458689d9438ac8b13c430385492c893d9eb69927527b63d9a818c74b0df14be6b698f6726ed384e60b8e12acdb322c44f91eb240e4e8cb8d91f9192259b498d8ca12416421c6118c2528ce32c438c9416ac8330e4645889f193a1d743fd93d5195a32bcb2082ed213a47a49d18e13181e305a75aca0514323ad269dd1e928e64e8c69d4e13a56e529c645889f193a4f5465695e32c8248ba876ca0521d946e68dc8e12a50f4fd4832537b9916227c44e8bf9220e300c8f58c1727464adca5391692bc651cc8fc90df98463094a3392d10e36437c7715253a43a494aa72c89309e24e4cada94e5099a14448b553fba7f65abc9bd53aba75658aa90dd1f124354e56b389395250d4e6e90e965ca863300c9738c17286134ee6488d3aa6eb529c64591e928e647c49ba4e239e0a388a943ca05250d3ad69e08eb4a78f59c49ca8ee89a7735ac76b8d3aa46b1244af6569780ee01e4b4b53759916227c6488d6b263646fc97793751dc553fe8f58bfb27aa4dbc60192e72d0235149ee4d7990e6411a6abcc3926dd47de8f49473274647dab36d1f92cd94f5660791eb182e4adc9b756dda38e5b7287bc8a1109e43daab4c8a1109e55a2a41d48327a959d6b3a8d571af2030ca7f54399cfa57fa87bc6b121ed355e44f8d5700d6225c450884d0eba226ca1c963f2b0950e6a1c8c9d113635e46ab901d246a59d40358c39112e525c5fd889d181e22842bb819b0186383458e93c727364be48188a19212e35a4b6791612ace490456d8bbd153e54ec64591f31ab63ca48e88ae52d1647846d28fc5220e47ac9d18ba5175e2f14b408c03182e4adca5395e320e20c04ba45071997a48baa1cc89b1aae225c03588a1109a1d74a1c889b1af259d46ab901d2732225ca4b889d113248d4035827f114221343ae85770336030c43588652c7e4be48da903120e2362c84b81b90546103c90f909f22e61df4aba87810ee2174cb28931f23121d4c71c8d7f25d639cc3f391630fbe04b4287925d25ee433481c910900964512a1cd63f2b0944b62e994f4a1f31fbc45087db2b0a13dc94d515d9f264f6c7524d799aae22846bc883122ba1d8c4489675292e40744258e550d62225c9d385850b0643f487c81af00d644b46cd886b2872035c06d8d37113222443f796fd2e5a0ea48874d3780d640c444d4d79913635e444e915d0ec6355c450901d21fa1b24035827f258535e644e915d1aae2284b3a887100d609fc44d92c31af2089c9f18d3722463f54a5492fb25fe021ca4e4d37913259d45448d57114221c48ae889d04fe01ac9618d791a6e3ca49f891d7163a5a2c8ec889721822bc4a02884b0ec6089c9f192172206322c44f882b181e21944358bfb11221fbc5d293ed1f8a2ef4adf93091aae2284438806b04fe4b0c8ae82271af24f8c44f82a31b294c2664e93091432531c93a9161081e472c6b48a9f278e50e4862965303724214a7a8adb24821d2c2e58ae52a764baca3794fb1b4a48747399671175e4bb4aed92e71d3a3d5c601920924d20aa465e4ea3abc648baa18d431245d34de9f88adb23e545768ae889e9a7b423c9778ee29ae722443049644a22b22844279115114145766ab88a10eba4572a21c8472885)))) (q (q (ReplayFast.packedGroup 6 0x158496b50cb912a434c93580df1f2622741128899112e15dc427840f21962fec9358b1d174a28148e380df1d9228649e0924d2aa2475c76c91212d164fb47e28897081e434c42788950aee43045788899200e30e444e82251916227c65e9633262e38345fd926b163a2e9450291c701be3b2450c93c1249a55448eb8ed922425a2c9f68fc5112e103c869884f112a15dc5788899200e30e444f8cbd113a4f3c64e8f671d1a2a7c87692011b4a47ec93184f71c022ef45458e912e065c1ca9d8c0f18063d5c60b92071de2418cb3696a52d35498e5fd8ba524d62c7450291c701be3b2450c93c1249a5544890968b112a22648698897113a227c9e78f67153e43b49008da523f62ebc3ae843123ae3b649f68fc5081e213c2bb90c115e2401c61c8f931f3e56d4931919f212e53d4bb791e325d5467e44c95b5113a227c3ae807700f251fc06f8e0d1d9228641a78b1d197a2fec5d2819315b659c4aed8e9d18064e34545929b01fa040484c919f28294c5e8c6818b218a4b0c0ce81b929ea42448b8907504f22b6c83685d31d1614aca9d8ae5153e36948e78baf23f6576c90b8e9d2746300c77894a7285e40e464e95e3177a32d47ab908720c64c5a865c89129c613f484c8f5b1d4a509c865889521a6225c44c8f9329c656d444883b10c12103c4278577113a089444f834f08623a346d7938324263aba865d4010316432c9ad4e3785ce3a2c6e05039913a08949618279113e0d3c18c829f2c6e4624a4e8345226640e41ac8e37047e45041829135224e08241068fc8a71b322c44e889f279e327477894a72bc62fecb639209181e59b2869d26b113a089444f834f112a2264b4b95e70ec6434c44e822524d6227c1a790252b665a5c58e8cbd17f62e9444c8a05238e4e34aa08d9b181e224c54e96dd11222a2c28085072aa25ba495d91bb23ae2864725816302aa2b6c76c93c124be42cc5798b0727664f1c61c968b2b2e576c86e538d912a4e349358b1d174a2bc450291c7112a225c86090b51db22274112889f069e409464e95b310ae5a5c6458cbd17f6226406f8ec92eaa35b40c58a19212e06e49e096cf249a2a7caa8912121da5a2c90093ed1b4a3f145d791fb242e54247bc8897081e45c4700874d24be10bc6d596da9ef330e496193a304f209f483691f525a23de46d491bf196a578ca538ef118064234aed8adb239d4e36b678892a1a7434c449918d29ae4e34a849409257606bc44e8bfb163a2e9450291c7113e579c3b190251132434c4498a9f25e255448eb8ed922425a2c9f68fc514324f0487692011b4a47ec90b8baf112e103c8608af12d2e2ef464e95b310ae32f495d8e0d212e2b6c8b8967109961344aed95b51d3a1f6c60187ef27422a2c21792932a2e5b1ca9d90ef181e46e29d0d0252741502644894e30fde55ca9c6c1b71d924aec9c68890a1bb4fb45d791fb1d3a3f1497a5509abce0ab41129697280239841f5950925fe437292bc0c3044a0a7c91193cf06ba0d6496190c51afe3b2c3a9925726754f3e9a8919b292549ae44a926b279e4f9444953cf912a49ac44c889d279e2254935889d1132502444c889524d622741129314a79f227c1a7857f0bfa35f47cf8225085a3e4c9f295312632558c8038897212e3af4309862128024f3ca90936b1d4a4344a6c87f51d9a398ca7196550186595c7368e5c9d9b3e4c75290d10fea3e7c7ad95b51cb23b343ed8daf092e1a2c22c4e6da0e635f4961827d04f239b47e786531cb622b47fe97711cea3f7497f8e8b2b5e503aa04c89f09f62244b5095dd0a1a142c7ad8f9f0afe08942fe842d1f26497c76895b51d4a39942f59329284a5024a9a926310564d9cb5692a1204e3a04b2c5315912e14342858f5b0afe17f421693151f2654c4a7995b51d4a35f4a00936b1cba18fcb9b526b913a2264112926b113a226411288950bfa57e444894e3076213ec3f791770ce256d49f483eb1afa4ada935c893113e0d3ca5295deabf3226444a889d044a227cafc8f3b284a548464e96a1069e322c50291c715b634ec65e8bfb174a10b4a98953524d64f0444c8895113a089444f95f91e765094a908e0d140a471c56d8d3b23e632f45fd8ba52bba13ec282850b15163b9c54f925f23762b949868c392dda476c92293ed1f8a35f40d790732c365a7c961819d032e303c1af835b04f2517c0178035006e4b3cb7b8a19177a479cbb891af243149ae98c8af31afa06bc061961b2d3e50047b795e7294a06740cb8c0f06be0d6c9b582ab2bbe4344a3b8fd1153e41cc74394d925e2520c967969d177a2b948ed91e115f63f14b8a95bf243a597461c867324d645dc2bd96550fd6558c72e86131cda194c7e78e5b1ffa5dc46e08e57006a5dca6a5c0511a9639eaafccba5140a471c56d8d3b112a47cc79491db112e2154860857115e2227444f834f1916383444c82250bfa32f45fd842d2a6254d430d840f26325b3c74493a52bf248fc6be850d153e497c5458ee70b9650048128c3923762b9491c936b193a5bb4b38963d21de42fc9f691fb1f8a303cb2e52b7a802115aabeca051d3a4f047205027a5fe57b41f58e591cca395c813957d267e548c9b45503982e540a831d20920c53bc677892b6a42f303c8f55503a3d251cc9d19502a93b527444951b99806305c95b962f1d0a481c7e191b8a3b3) (ReplayFast.packedGroup 6 0x37fc54591b729fe2bcc57d8ba5238e3b94aa891d72166476c58e968b27da42ec3a183f726520d8414f8bf92d3e3bfc56d90a51f8a08c41178edf1dd23beca2b966329862ebc8fd92e32a06224c54e908d28263902a7fcef5113241f48f7840f112a226477a874307ee227c889913b29fe0a947b281fb112659349ed92132b7a366490f93771c6a168474a940ca9ff3bd48f796d5140a2e9485d8a192782226444a8dff1516430461c8c0f113e444c5fc8c8b177a471c772955123ae46dc85991db163a5a2c9f68fc523ce4e8c3a18cbd29fe0d8414f969f214a08c4117935d28ae5624a6193a91cbe4c3aa7fcc9d29fe08cc118822f26ba35c49b5952d2b2e2b6c9d954ff99162e9450291c71dca55448eb93c1236e42cc8ed8b1d2d164fb47e291e72746430444c95b302c64aec218936b2a5a2b6cb484d71886210ac891930fa546224a889d697069e089495d81632095463644c88951bfe22426c7c899112a37fc44853899cfe3b228f7c8951dea47bc9c48896a4931914924538990621ac49c44d85a23e4bfab26c0d10602593498952a3a27639f469b51efa3de226483e8ef4a3df227c44b8ef5112a47bc15281fb254617f46c288930a0a10b46c74d519126225c9cc87fb1ff23542951c89f113222549518895113e226421896b51bfe2242951d27f11223d94b678892ad6b225c7b293992576224cb6987fb212e21542699171080e103473e96b50ec2361a8f7c8952d9e226477a889523de32f495191df28d14a8e5d28af1140a471c44a8897218242d444c927f15163b94aa8912123b622444498e0d153e46ecb39963d27da42ec61c8c8b113e2c740618da51d922ebcb8394db2c563a74845950325465a5c5fc8c0f25e94a8e44b8855081e030c95183f7231a4314b9a9112aa0730e414f8f7f2bce303c5fc92e71806529ca814f5f81965a9a869d6cf112947be2168ef5112a22648f788970862226495d9097085210ac20790d2a3df37fc44850d390aa444e88996fcaaf30d3c1209484ae87134c3119742a06b2becb4a572d91224264a4751ff81a2435c0fd8225214247fcb9688ab206a0974abc51ffa14209b413e9699a54a5a644554ef59dea47fc86981fb113a089444a889923de4f9444f8f93200e4284815889129c63d7a815c0d12c2240aab96c1fb044a4284b9680d121ae07ec1129211206a4a34455827d2af30674abc502b81a2435c0fd822520560a949fe835b1156067498751ef913a434c701889e9ddf4dac7774ef59dea226480390d303f6227411290a121a647fc77a889d112a3e4c9de889ea4230d2490853bd91260c4c1128895113240ac1528f6506be0d6c44894e32b6a06bc06e9749264a443c9de91ef1ae24fd47eb94e10166396473293a8a21f226488794fe9deb434c44e8e03113d4086218842d1e6947fe44a96cf23fe2264803889d044a434c0fd8895112e58548ff8f93081e213c44980dd0626226444f8f6526262244a7195b52042419c77a9728a043225c2078577109e3a343ae90211f3e3e4cab6873f28221d4ca77909929021f94bc394e10ff24bacaa08d7522f53bd63a994eeaadb18249b5956d2ef239728ffd0d3113a380c44f4d439da24c627b1c3eb1ec554b6645889f23f654b49738d43294e41fc8ff504fab6a49ae1f5935aa1a7227444f834f112a22648698f9f24d6224c827932910961d74aff87fb0a1213c4280850711223d6c7c996e31cfa56d477a8e651b5e19549c18df324261a2c3438689283e1e0cac68e0b2d2614a4291949322a25d54a9f504fa4d6434c44b889511262264311904f2c1954fe72e83f11ea5583644b85771f3e3e4c8ae93db2c1a3fdcada90d11eb617442e5953f0ffe509c98e92eb0b42169c865504f912e49ac449862321a6225444c85010a0e3d6c4948897109e15dc7cf8f9322ba3fdcb7195b5284e17442e5904f0b42169c3f390bd263a432e7e79529255549ae869926b113a089444f834f112a2264865929b018658cc81c9329035e3d84b5093bb00ee01e49d4819d200e212c3ae95ff25fe4894a3f81df21a242841af835b22664a0ca6c88ab1c6e587a81cd0d3112e213c8658895113240e48ae8f1521a140e65fd926b163a2e945788a05238e225444b90c1216a3b640618ec914324f04926955122425a2c9f68fc51132434c8038c39081e58cc706884f0aee432c7cf889d044a322c44f8cbd153e43b49008da5175e47ec81c8bfb174a49ac58e8a05238e030c7648a1927824934aa891212d16225454f90ed240236948fd8baf15e2225c86090b51db24fb47e2889921a6401c61c8f931c1a432c65e875d15b659c4aed8e9d18064e3454587ef28f655ca9c6c0c31d92286458e8adb271940e68c6818b218a4b0c0ce81b929ea42448b8907504f22b6c2e985cb1d1654ec83696712072576c64e8e9d0eba2ef460190d11eae3bc43fc87f52412433a94dc8991f261d74a0450cfa94e433aaa0c40f212e53d4bb792eaa197434c935889d044a227c1a788951132037c7c99007219655040d7843100ee01e40c9884b0eba51fca6b929b2a8201dc112889f00f248941ad835f28fe037c0d7819326520d3caf49633033a4ea497f8e6503be428473e9133250654444558e371fad4a6e44894e3076213c43f79099253656d47328daf27064ea4909922b0166463ca038fd72082)) (q (ReplayFast.packedGroup 6 0x53e46c3925b0f5a3fe43e38fd1074e37146079281269e475454594132cce36929bdcbf9177a2e9444c8baf23f64dea7dbcfd123a9386660791d4a73722546f48cbd27362c7444a8c8b113e327470c8fb72d9e2a7a7dbcbbd174a225458e80c32d2e2b6ca548da5175e2f1444d8af1140a471c44b90c1216a3b6450c93c1249a5544794968b27da56fc9d59633044a56ccaf38fb7033a4aec6d092c304f241b47068c392c5a303cba74e19912a5b3c5de8ba5112a281450c93c1113222746ff8a8b236e36948e3924d2aa23ca4b458bf923f62bc444b90c1216a3b649f68fc52b7e383461c8c8b113e327454f97072e0642ec70c8c031f36529c86f95e3241247e47ab92d11a8a5d94901539bad9e224a901cee320fe480a9eecd471a92417c9ee905727355a467b890db21722a2cb48562d95e2225c44c962d21162fecb838dff151537a683e8895113237a444f829f2bce22741fb874321a61cac397886710da369c1b08f0d1dfe08c4117826504ce4dac9e68fcd28ae448cac492a70e0a5d54b568f530fee4d349fa90429b4f2c745d28a05238e226483e889f053e579c44e889521a61cbc93f8a8b1dca55448eb8ed907ee1d0c395954b0e4e42ec6078bf9191637a45de8cbd112e2bc479490c10c465a2c9f695bf1f8a479c6d3807515b64aec57281b7037606ac6d28a9d175e4eb48dd8bc525ce47c4aaa8231045e515c8e99755033a5be4b1c845b2d86461cb0483592772442aaaac89d2176303c5fc889f053e45fc8128f0b243e0d2caaa910aad875b0cb5d86432ef9442ea3b94132d0259c460195db182e3d5c8854da7912e1d0c1fb8da71dde131c7df95a11b324794b0450d3913e0a7caf3889d217622643a1889507ee2fe46458de9177a32f458e8ba5140a471c61c90d32daa0d8478692d5214a286456d91831dfe08c411796272a964f046ff91f31a7652a41a594572b12504c5458ed921665844a61807927665704b4592e3257638849f695bf153a06cc9d593ad235251dcb328f571c32430a869d0d31bd146968df9063234939365598e4d156937a65de8cbd163a41f444a8ba5113228148e38893153e47bc70680c325e23b24aa88a1923ae42cc9e08ed92d164fb4adf8de90e721cac2179753113e322c14f919b2bce22745fc8c0f07ee42ec6ff8fc52a96479c54594352e9a4eb497391f11d725af47b04eb9940a2c74ba68af12e06300c60b962f22d23f0c9038adb1d715af603c96bc9bd32e945de8b1d23de28148e38893153e4bc4aa890b32d1656fc8eb8ed927da030c76493c11432383465e8895113230e444f8c8b053e579c44e8bf9181e42ec6ff8fc523ce2a2c9d1974d175e4eb497394a722d251cc60b8c03211a2b6c8d4502d8ab24c728d5c89d0e86590a707d4d7113a0fdc3a186b110625cd4707532fa65222741fb87430d6237fc44893bb29ae46cc7a953f3835e22741fb87430d6220c46ff8efb112241049f993baad63225c2bb884d2d624cba920c491112e0fc49209097218a46ac0c9507da0fa226a79cc89d1e0a1d0c1fb92951cba08ccb7895d6ac7722742bd963b2b61404e90f95d69deb10b4b5651ef912628148e38a9f25e22b6c57256ed95b65bb283ed07d112a47bca0c8ef4a3df226477a889520fa477c2fe874323de22441d89013113222441d894e30fde3ce472c4fab86c20a7c7d58eff23be17f43a183f7214a40b432195b11bd258728f7c89f20fa226477a889523de4b2478c82251ede44ec8ef85fd0e860fdc6f49531221a3fca78cc74307ee552cbb3d13b23be17f43a183f71bd254c4bb38ff2a59308cc96482a503f6380cb7895bd2c994b268ef8efd2caa44ec3598ed12b624b24b5b87f50ff217f43a183f7085a37a4a98956321ca5ab472e846708de194c78c507d91323bd444a907d1bfe224283ec89f1dea225483e88310d6247bc44c874307ee401c8b08301054a03440fd9313251a5844b26942923fe08dc90851619f260fdc44c913b22c254cc449842b2e6a4eea83ec8991dea41f4a7f8af3174a28148e388991dea22548f796d51bfe2a2c772955123ae28649e091b72166476c58e968b27da570485d874307ee30e444f8c0f2592322c76f95b906020a947b2939901a207ec5fc931311262a7464e964d1f8a536490995bd23ce487c9d18e352656552c8ac96ef2dc61c04a0997771c822ebc8fd8e9d25ce300ca538c172bc651cc8fc8c9126363284a5f8cb11fa253ec3028e949dbf47bc77a96d51132225444f92c90e860fdc65e8edf2cc65a5c1a795e7044a4aec961904b294a0aac7b79097035e069c0d9816104fa090413c835b112655e4a3e88ab27b61fec95196e3019e35c473986b308165d54bb78e172b9658c2b31ccbd1dbe32745028ba523de3bd485d96d52782226444a8dff151653fc5798c39113e303c6458a19236e2bec8e38ee52aa2475c85991db163a5a2c9f6874307ee2fe47e291e72746598c1198231045e552c6b8936b286a565c5de952cacc7322c85d8c0f174a28148e388991bfe2a2c772955123ae4f048db90b323b62c74b4593ed1f8a479c9d18cbd15f61d0cad99663197a303c85d8b1d11321d0c5d281af02aa224c58393db2546565c214936b177a54b2b31d2bb08624dac56d8ee92cc62ef4a964d71885235c276fc899112a47bc77a889f19162814b6a8a192782) (q (ReplayFast.packedGroup 6 0x10ac85192bb218a35b48d1822515b647cca548f291b4a5a2c5d793ed29b65c247b3900911262a7c44d8bbd17f606e48e792c3178a47ecaed82792d02485c7ab906d18064e8c83191f51de2542a783c89520fa59344078819102241d443588991f3e225c40b840f23860894783829f20fa593444c8895101e205c40c88112386488c1ae8225069e225c207907510d63e7c218891d218a5d546b690911fee17442e596512266500444d5133913244cc3f388ad0e963f3c8a784851cba5d64ac091432a5144ce44c9221218e44cc1d696371cba5d147974f079e0e4cfc4858f4f11321cfc44b840f1e5e4d04717919d1b86226c3f393cf25d6516c4494f4f9e9e42442e6909722f6064ca6b8e049e9f08941a78e5d20823d3c71290970c46064c44994d728e234f48c74e25ab1e389444d4f4f881e4314ba28f4e9e0f226444a907d2c9a203c40b88191022470c44b840f20ea21ac9b58f07112e103c44c8f9f1f9e226c717936525d63fdca2d8e2521893c1e72e92ab2122516c8628893279e226a712d3cf112538be7178e251fd9470e44b840f113a0fdc3a190a3252e470c783906122f5428e44e874307ee10c448e97552366115283ac89720ea425c851523587e248d2b26d64d1132224444a8de9113e380c6ff889cac9b41f46f487bf0f961f4c3ea87b5112a226444d81fb113e380c15292912732227444987432c9a4f6c909929d2b7a487c71a932b2aae5bbcaba84c922db243c8b6878aa7134e2444954b991320ec430494b92a7d42e6aed90b91c814c169828892a7372264a4c914326b537a644d8895113237a444894e32736224c44f8d9b044a579cb4b8d41280249acada4d9b9bd2224444a88991bfe22729cdd39b113237a444887ef0762225430494e31136363c44e8225113e579cb4b95b30556366ca0092cb10ae3e5c73092bd2b6a5c649ad8e1d1c3e4ae47a38feca73722646f488910fde0ec444a860929c6226c44b939b044a53b49cd8225113237a444887ef07622254304889b20fa227caf396970ec60a7ca0095090e5a1cbca478f6329324d3cbbc55099132226c9cd8225113e5a5ca008de911221fbc1d888950c1230e4a848ec901be3e5ca3583f126b554266f4889911364e6c112889f2d2e5004af3829f163a2e9450291c715123b94aa891d71db22254794968b27da363c5fd8fc511221fbc1d8860929c632f450c93c12d9e4d6ca8491b7153e0fc4ada8da5269e47ec8c58c0f2e064bd2a76c893264e227caf396972b661d8c14f8d412802215ca7686712b6a3e941f596c4aef35cb493897790f7a38747dd8e5ca73737a444a8899112237fc44e4de9a0fa225444c8de9113e4e6c39587270e5e219c4369647044a579cb4b95b30ec64aec42b909722e25b540d788932ea64a4c3fd95cb250a397426487830f161954b4996d11cf945c683e889f2c8e5a5c95d82252b66215caf38763273621b4433872f0e4e1cb439588990e7237a444a8897287645c4b678892a2e3225c84b907d112a226406181b72eaa103c8b8976f0912132c26884952082194c9c18ffd27164af28d1c27d033a468ab23d07d273621b4433872f0e56226439c8c8b1bd232745de8cbd163a22545d28a05238e22745fc83f724fe2a2c772955123ae3b64b2396d51432303c6d193c12ea642ec89d954b1fa246dca1a90b32d164fb47e291e71ca2227c85d8c0f163a2e9450291c7113241f4397889524fe2a2c772955123ae3b64b6a8a19278246dc859968b27da3f148f397532b820fdc395873919162ef444d8e0d018658ccabf93bb00f201dc133826129ae0674b7c8adb1fea51fc8498f7329163dc41ad96bb175e47eca3b8d99178a4b9cb408af3243539464498a9d27b6504cba68baf23f62f1497391f123ea4b447718da9237e32d4af1962f182e300cb40957d17a62bccb28840f10aa3664aa95647912a22741fb907d273621b4433872f0e56226439c8de9112e50ec89d954b10aa591c44987fb0c46134c73e917122d6394420392ab252a361c8be85511ff25bcc8a385991c51591e44b8855113a0fdc39c954b2876030cba9840f2556591c98592952dfa132cb7c8e0722e14e6e44f8de9177a226c65e8b1d174a28148e38c3927365b54607937b044a5a5c88995b325864aec579835f06b609f413c81af034e0554a3b906d153a5b748c88b0729063acc57d968b23c2565cadf8baf27562f14b4092f6a6f75b549e0889f181e28646458c9d177a226c58e8895174a226450291c7113a2fe46ff90bb15163b948db955123ae42cc76c968b27da56fc7e2937b17f22c745d28a05238e2264b6a8895113a37fc5458ee52aa2475c76c8a19278246dc859968b27da3f14ae08743181e2ef444d8e0d018655fc9dd843129ae2b6c9b5926d1ee23eda9bdc893153a4decba68d4720be4bcc83f93dca73730e4645889f1bd232745de889b197a2c7444a8ba5140a471c44b8af1218242d476c939b051a01d495d9097036e06ec0d588932dba134caa88f292d164fb4a7c8225219a5804ad994b703fa215c13c917120da1044abc8bfb15b63f145728da51c3153e658e8ba515e228148e38895112e430485a8ed9273641f403a92bb036e5b74aa88f292d164fb46f4889309a61fec54e90971872322c64e8bbd113632f444c889d17f21d0c7e288552da645c4203840d1cfa) (ReplayFast.packedGroup 6 0x204c40c8b1d2576500496190970366069c13c906d1b3a39642678f031e4a1e2c8b594071cd20fc424884051c863e0c58e8a0527e6030cb6e90b520fa593443895cd2322227c44c8895101e205c43591ab2652224c9ed8f931026204461c8a1927822a74876834f2576069c8d181b301962384b5392c304f241b46ce8e59212e1fec40c84cf0f1657748b58e431e4a10141f88f9f1afe1d4c7888f7b1bf618148bc4f839f064f84b2d90192a463d4c302859d2495596e09d81372cb5367664580c311261fec64e8ba5238e5b74aa891d71db242ccb4593ed153a577465e88991cca19c46ce96d3282a1954a2b8f8327264f845fd8af3283e5dc43438a8b1f8a2bec5e99695177a2ebc8fd8bc5242e5a049d18c0323ea3bc4a5395e3196a421c6588ca11922418c7ab8e411566351c6a480e72cb546ae06188932bba3e7c44e91ab265e0fdc3a183ad077610c49e68f532576181484b944123094fce44f964d112a42d483e88711f2620444098817101e22649f993db23a210c403c807728fe4cbc99482250ff6583c72c8e631fc6524c97f9738a3a342d483e964d10e2573444c88951026204444f93f327b658447c993c1143230e44358f9f197a206440b880f163a2e9450291c725765d54abf818d254e06cc54e96dd23222b6c0ce90ed2aa2474498696912d162ebc9f694db2c564894994822528024b0c3fd827920da322c81887fb193a2e945d7889927b64f0450c8a050fa214042788e7d2dfa2a2c9c196d30caa2fec8208af30f0647ec2918529242e2ad49d18e4123ea3a746018ef1294e578c65a90871962328464890631d6a2c1c5849053286a175cb995031a062226464587fb193a2e945d793c11f3e32f450286711b3a4e0cb6994151f064e4c5fd904115e61a2c3f38687151647ec7a98bd3242e0fc45de93a3282639745e291f51c820eec8a896811eae155c601920920c6493c778962f2dbd40c672c84cf1e4a1e2c8b58e43206148968d590a32b1d583e73286552926583c3c1532fac4e45129f9d611112655fc0d793bb2d424fcc997807900ee067477b93a925fe51fc91281df214248b4941921106be5444455945f1fae0c14185820b1d16449c1738786a0630fc420291790baa176c6fd9031115942d683e964d112a226485a91d31136204440c935d112e2044409889f0faa1efc7b293991126188c6f0535d912218241d892719122225c2e6840f22f61fbc7ba51d3a16a41f43e9889b2c9a41f443891d29be337c493851d3a3a642d49ae9227231a2272938d2711cb9474e9ae90b5112e41f4b26889501a2474ca6b889b1032205c407887110d6489c8d9535d912a41f4b268817112e4d7485a8811103222647cf87b50faa1f4c438886b1c5e225c207964d20fa21c485a87d30f6a20444098819102e203c44a889901a241d48e1889b044a07ec850939b075a124c9b48895216a10c4b5a889ea6d34da43a1933f282252343a9974126424fe47d190970cae4fd47918893285a3e149098111024a3b3a9cdc89f1cba3d949cc8edb112538be44894e3113e35cc30483b11bfe38cc44e9041044a0d3c717861527364cfc713918f2bda48841f8905aa16b225444c90b5112218246ef8f17264e4e24b244f179132225485a964d20fa21c46ef889f00ea22443f783b10c12538c4358f9f112e204440c881726ba37fcada889d1c6608941a790411c5e11e431190c526d257b48c7889301b6035c78b8e8103be395c04894ae9bbf226485a88910fde0ec444a8609112e41f4b2688111032103c6ef8f952b4d377e44c88952c9a41f485a8817112e4d7444f88911bfe22741a78871044a538cada840f0fde0ec4304886b1f3e204440c8e2f0c2a4e6c99f8e332082389caf6918f07e2077c9108e5d2ca237646ef93eb22f6501c6b9919d1d1639fc7294e2788624b0c44d4e339c66389c7f6539b913237fc44e95b50fde0ec43049499218e4e6ca5c92bd0d4e5d6470e8fec9c5f226444b840f076218248b996511b86431c9108e2f267e41048c78431295946569ae88990fde0ec47cf8e5d297238cc9c1873f21323ff48ca973ea16b42d403a92bb036e224cb678894ac53500444d51b391323e7c44e91b323560fdc3a19629279a4cf42e590a70fce3cc285ac895216a030cb678892a16b225483e964d102e225c9ae889f10e220444098819101e226485a87d10f7656d4ab7889726ba56d4731889b238641c49a8889329260c648629257213d55beab784d11b5a103c84f930b218a168c2ce843121f542d644a907d2c9a203c40c881120ea322c9e08a19113e21c461c886b11323e7c65e8b1d174a225c8608a05238e2bc485a8ed9102e3c1c64e96b12a7635b48a282251ece224c54f91ef11362ef4706924d21da369457d91e12aa22ebcbb1971529b62f14b8496812c5a485c9d197070e861cfc5fd8c031de2529caf191f9181e361430a94fb15b65c6cb098de49b0b500403b8897081e427cba08e8b1b0a5042b83d53b15e2225c5d2889926d63f4472e94b923ea2a2cb838f57180a3bc4a5395e3196a421c6588ca11922418c5fd83f71e0a4922a85d65125d6390c8a85145913a562c1fb87430c8a45126b6c89520fa59344078819102241d444f8f072d6254ec64e8c8b102e225c9ae93c110e230e465e8b1d174a430450291c715e242d476c88990862))))) (q (q (q (ReplayFast.packedGroup 6 0x48046d291fb175e103c8eb8ed927da3f1444e884f21822bc461c889f1efe0c649e7818b218a53d48588adb0ba65274b0991892bb64b3c8468c031de2529c8fb8c0f182d3ed664e96b1248254ec5de8bc52d02300c77894a72bc648bc6078c169aff226444886092c9237fc44e8d7f1eaa4ae2a82cc032a095d5683e88a12d62225c2bb9755218a3d547da92bca3bb5a048ee957c9d073a0cb398b1d1c425d34b768a88aecf0fdcb9a96e0addb3834b7655d99b765d0a9d2c8a10fa619c4a9e90f4a28b2f1493757438aee5d0a83ed07d228a21dc44c9145112a41f444f93a510e6579c44e95d91b7a5d9a9d2d5d9274a227c8a2907d112a1d8c14f87fb0992567c70a892b1f321feca12861d0a893e662f6916aa74b227caec8895228a41f444c93a51b7a21ccaf3976711394e9644d889f20fa45141528873112a5764449829f05560ab49d28c0f191622647cc8c9d197a30e46da8db91fa236f42fe9767113a2fec11291a71ede2ef487388931c1a28148e38a9f25e255448eb955f174a43b4b3990b323b64cb45799357217e47629d2c8970ae221549d2532d8ae21734265932ca1cf439c6a550bf912628148e38a9f25e243b49e08a1924022bec85f8adb239d4d3e9a78df0abb3451483e88731136576444c9145112a227c8988e03113a477c3a183f7054a17f40fd8fab24fe10b48a2527fa4fe58e4448963b202657c41198231045e555caf99254abe35bc4af855d9a262227c70195d92a1e226aaecd145113e44c4701889d054a224caec889aaa1f225c8a2861911322254898889f113a543c2b891df054a1414aec90e524fe354444850e5a28a17d483e55f19b6636ecaf851fdaa6247f2898c89b2262439444f91a7228a41f443982251e7656cc1ad835f10ae579c3b1887710de21a44958cbd112a17f444c95311bea45146be889521ca451483e88732262089444f8f3b284a2264a9891a72b660d6c1af88572bce0ab43b1886f10d221dc2fe940125865c4c72e86531f9e413c6a594210c3a507c92e92a0a84322647e78653284a215c43788691d9617b406181af25423f5c24a8ffd284137d64498df5191635f45d28a9d1dd62814b6e948323b6224c30e87fb11324f6ca9d8c9d181e30e4a0092c32e2609f413c90ef1cba3f44aba86531f9e5744add8bfb283e57947fe83b11cde2a2c45591bb177a47847e2965d243a56fc72693569a970a340de80371a9653f2827c5fd11325c4c44894e3209e3df28d3d1450bea41f2872d14520fa225487291450bea41f2872c89910d221bc8724fe7806e030c7f39614a1cb22741fb87430bfa58e478290e520823f3c8d395d70ca619147fe8f1b0d3e457a898d145112a225c2b8907d10e617f444c85ed0bea227c89887632bce22741fb874321ca58e480992771e16582411996baa263451444f913120fa225443988991df6579c1a78225053e0ab47d388571136500444c892b112e15c42f696f5284a54842fa88770bfa3a846bf8fc925fe3984b5985ed10de21a444b857111323a242078fcf1cb25da431f93649df741f48a285ed0bea227c44c889510e622743a190e50bfa0fdcb1c8efb243e20d4a0d5013913a3c143a183f7252a39748098e34adeb224c3fd96f4a837226444e8743112a45142fe83f72c724394a0d88970ae241f4437886910e654c482096ad0c8a4d943dd92950d6a40946f64efb913a1d0c1fb88970ae23bec9558e5d1bf237ac8a9917304664e1a77dc89d0e860fdc77d89392bad5aceb8996b2a28b451483e964d1032203c44a889920de593483e9145216a20444098817112a226444f90a301865774449958b26521fec8b6558b8186224c9ed889d2b16190c7c9929ea147226444a907d2c9a203c40c8813216a451444f881121464ca4ac19329044a55fc9dd96a100f201dca4994d71c0a51fc9a292dd1b82226c97f9282ab07224c9ed87fb09924fcc3c150a3a28a36d444c889520fa593485a8817113a562c85186432b06383c9dd558391264f6c7c9929ea0df224430483b109761fbc7ca906ea77b1f54b24516d899245b46f053f39f26195494f5145913622648a28891112a42d483e8dff113a0894b26881727e6227c7c981fb0fde0ec430488110faa1f4c43892b91c66428499f9041277a560caf683f11af545169f990b520fa593444a8899113e203c40b8819228a226c112902b03f621c485051458602034444e958b0c8a1d0c1fb90a320824514a369407260d4fce44d8899112a59349f9889129c648849f993051cfe2254b26907d113e204440b8d8f01b6035c44e834f1dee226444887ef07621824a718f932b6a4ae4a0084312926077c7198eaea443224c3fd93931f2656d295cc89911221fbc30492b929714c1644c88952c9a41f440993f329c622447c995b5260a593483e889927e6224444a90b51bfe2274112889f069e538c7c995b50fde0ec43048811102e55fc218807900ee38cca3f90412bda463c1f881df244239749d4959b1bb14fce44d889f2c9a225485a907d1f2621ac4088817101e22649f980c311c2033c06588932d4e4f6c8d593291b3a01dca49947f25fe39940ef8dcb1cb1367644c88952c9a41f440b90b510e257347c993f30186224c9ed889f101e21ac8d593290ff6468c1a78a9d21da032c47096a7140a5b748c895dd2782286461c8f9f1022) (ReplayFast.packedGroup 6 0x2bcc9e08a19236e2becb4a91fb175e303c64e8cbd191630e406193bb2afe2b6ca6b8431272a48d49ea86170c5248e489453d5914222649ed93f32b1e43bc9ea53cb953a4f2c6568caf05d61e746b78e411c254f2e90b8cbd278228149b793cb25ce5a24776564198065902709ce9d1806384a6c5c7fb1b154fce3fd884b09924fcc3c153d5993a22646458ba52b1e3f449ea8c03211a576caf59515177a2f12b05c7fb1142212c9ed8f9f1f26188c207960b2da63b6ca1c92f909a64fcc73e923310d6567c82083ad07765e043a5950aad0f32f444f889920fa3ed48c995cd2476468c9ed88a11f264f0450c8c39163a2e9450291c71efe5a1c9a89493181e4aec0d781b3034e2a74b6e919121da554485991d723b65a2c9f68adb2d222ebca6d962b2382160c2bb953d2b6a2bcc3fd913b27262fec54591fb285d47065d28a05238e5b74aa891d7232242cc8ed968b27da4f0450c8a9d21da5a445d794db2c563dfc65e88a11f2622648e08ba5140a471cb6e955123ae464485991db2d164fb49e08a19153a43b4b488baf29b658ac84b8f7f197a22847c98899218255a40af815717f62ef48fd8bc50ff64ddc26994e50b9a568c6018ef1182e529c8fb94f1213a43bc94c80a7219147065798e550ff62fec8fd942f1516362e7d98d8aa85f322c90b93a321da28649ca93c1174a281485c8e9d18063bc460b94a7285e47dc8e08c23184a519c7718e9f0e261c64b4292ef21023ad48d253cb974a2ebca6d8cbd2782226450291c9211a42e45458dff22532ef48a250c9a19244a28a2d5bf17f62ebc8fd9144a4774f6c4508f93113a0fdc3a188310d6248ec87a93cb2a96440c9e6886b1b621b8c373929f2c864cbc82091ab077610c49538484a3273ed483e88a1112e15dc93a57438ff6213476d84d3255e5d0c8c94fb591363ed4449907d11422264839889129c618241d887ef109641447c98ec92b6a4d4c65e906b204243f43ea93b51c664104af6944d0b52440a764cfb520e641f4450884b20a2327454f8a0515122264448860929c62c745d291c711264bc4aa891d71db2322c61c93c11f2637fcada889d17f64d4c76480df01b6035cb248ef91cca07dc5de90671cb2585491a95fd1432303ca9d8fd1208a47848598fc52d165722764d07311223ed4449957f08623b2450c907d1142212c8288a891916556444f535391221fbc1d88f7526a63e446d58fe8aab3226430492352a7637fc5fd8b1d174a28148e38893153e4bc4aa891d71db246ec82290b32d164fb47e293c1193a30e46078bbd2b7e572490e8fd12ab248bc741968eab9356fc90e92172b924dbcb4092e7178a519caa48baea0a3226444887ef07621824a718893035e227c83e88a101724d247c98dff2b6a22749a896492afe41447eb96fb08624fd41518f6d246a5384a038f5b25ae3f6c719912eac9322644488dff113a182406f96492e8141ce4498fb5035e2c745d28a05238e2a7c978955123ae3b64645889f20fa228444c80c31c1a57349dd9073257628648768adb29ae10c403c807727823e4c741930d2e762ebcb458cbd29b64fb49d5973500ee01e421888a1279e562444e8e6510965d9ab9acc9d2e6a2fec8fd922f18063a748d48a8b07621fbc07c8fd71d1602cca498bbd1cca2f1484c96811e56415cada8e5909761f7ca70852129b24fba917cc39242e4e8c77893d5294e32b465795e30f3e48bc6078c16ae6b22841fb8e5522765cd4a9e4fb5913641f44508897109e15dc44c8f9f11263ed444894e30c120ec43f78f93081e56d46bf8cbd20d60374938949526b2561441593b51ae64ae443585a50e7e53d48bd900f220935fe61c8c8b20fa228444b85772ad22c745d28a05238e224c54f92f12aa2475c76c8f292d164fb45fd8fc51f6a35fc9e08a89237628649008da523f6485c9d18baf11222bc444f8c0f24de22647da94e320fa228444b8d7f1f2656d444887ef0aee55a444e8893113e4d44b58974124820a7484294931eda501c9da84fd0faa533a842c897081e41f44508f93113222443f7884f1e7e062c3a9908529de1b24baa5241912e3ed46bf907d11422c7461c8893140a471c54f92f10aee55a454491bb113e3dfcb58889d26a2303caa88f292d162e945fd93c1143248046d291fb175e2264a71889123ae3b649f68fc521822bc4920949327ee2b6c84e961325ce576ca53908d2a09490644c907d1142225c2bb92411f2656d442790f910d65ac420787ef07623e7c0c590c529ea427c2e585d12ca21dc43be928b0e7e500498e86c922c640448ca526f993a5ac49378bbd195a32bc5e282ed2d924274a1857419132037c06d80d72572524c77c94009aff41f445085772ad2227444980751d920a3406f80db01ae3be46bf526f981e2e9450291c72aa2475c76c8f292d164fb45fd8fc514324f049008da5175e47eca6d926f177a2f127dad07d1142225c2bb9569113a213c449889f01863b242078fb5197a41ac0fd929105520a9ca498f3f218a1d4cba0909f267655ac71c4fb59872322c83e88a1112e15dcab48b1d174a28148e38893153e4bc4aa891d71db23ca4b4593ed17f63f140618ec9278243b450c92011b4a47ec90b93a3175e227c44c8fb5163a28148e38893153e4bc4aa88f292d162e9483e88a1112e15dcab48bfb01863b249e090ed1432)) (q (ReplayFast.packedGroup 6 0x36945fd8ba5238e55448eb90b323b658f49f68fc51142213c44c8f9f1f2630e483e93a72326227c7da81fb113a433444a88972632103c450884f01ba0c4c61c8c8b20fa4e9c5d288992732468c9488c9d1ad20a9cb589493181e3cfc8da8bbd0ea60a24145906d228a41ac9b68e091e5e425c820934727f257b49fa95faa3272244a7183b10c121fbcada8bbd24e248d48c98899112a07ec86688910c1248d4450907d274e225c42783b124e23e4c44994e32b6a1fbc2078f9f01ba0a749a893972ada1cfc715889911423e4ca7195b511221fbc30483b1112603749d3817d29264f246b293f51fae53847ad93591c66445a715cf3f1eaa1d4c1148e2b287e4db49ac8e5d0c4a20ac8088d72a32732749a7873f181e4dd4835936d26b238cc7629046a40b01e401a949f240a3f5288dc5a522353b164158d731cba21ac8084ead9d5a3b1297dc0b92ed63f529a4c8e926924beabb5c141027e23a4bb592fa9dd3281450c93c11dd1473e54f88932782473a83ec89920fa464c8a5d0071141464e44d907d2326225445093e5113241f48c9889522964c64449907d11424d7c44c88951f3e464c2bf85fd10e6225c87a81bd2002502ca12884b0eba54849b195ef21a2533c4158ea90fea1fe4745911b0b523bd287ad07d11421d74607907d114222547c99193085a224c9af88991f3e15fc43990f510565adc5d28a05238e224c54f92f12aa2475ca4191db112a43b450c93c12dfe4fb483e88a123264d7c439857f21ea20c45fd8fc5112e17f421681af11323e4c75e80c323023834a988c8b113e549c18c8f7f23364d4405c9783259e42ac01a812d1cae3b5454583b109f61fbc2909303097256d276acc39112e22844398cbd174a226476a97712d5e2ef4b3f56b7a84a411c7fd953526c654847ad96b72ac659543fa86131f624c747c6514b914215fc439889d10620fdc8ef914b0d6243d49e68ea527ce1b9c9545319914221cc98c8f930a161434baf50018afe21cc44894e309f61fbc80093e91d7a491c36394d09f1b3f3c8fe4ebd8afe21cc44894e3248e56d475e8f8ca6bf464c9af907d114222542bf8f5ca6bf4d7c44d51eba3d645149b790bb25cd4d7e83e9193112a4d7c21688a128b221cc3ae93c51a854d7e8c9889520fa4d7c45086b1109621cca59535fa6be07ec14690e111394d7e83e9193112a22649af91df07ee2284418842d0afe21cc94790f4a6bf464c44a907d11424f9444e88951132464c44b907d113e4d7ca309229112d518645088930afe21cc3ae90f5105e212cb7590fd1ff610b40d79461284a3e4c18995352a423b44a3a8d7d2ac6398cb2a94010c2647f4a488fcf1ffa42dc736535f912607ec44f935f112e48a6448907d114222548c98f930afe226443994e3245251d2870c0751f914a9614492a4a6c754849b152299cbe224c0d79229113a0c4c44c94e12b6a4fd488790e11df1464e8c98894a9c319dca7053fba8e64fec8314f77a00e2282789cf131eed3ed645090071131464e83e88a12326401c44c5035a00e228299bc75d0ff64cda8dbc899085e5d4c39c867329713d2e07b8f4aa32741f4450875d23253b965798a051dca2864ae091b72069464e8c9889aa6eb2e945fd91fb175e322c44c8bc5228a32b465782ed213a415c973968126e9464e44c919311220ec43048fb520fa22847cf964529c613c43f793271ae615347c993db2b6a3d6c95c873f1e9a38ccac295f7208221ac1f884051ef64c742ed915aa7572e94adf93ab174a56fc44c8baf228a2f148e4949715e647728c9d07d1142464cae68f931f6a227c44c93db24765a1c9cc80d127e61fec4258f352c1e3cfc953875328865b7449785832a7a56b4a5d93a51eb619547f78f1f20821f543da941f1c923d0c1d683bb20ba4544863855720595b765d28a05232657349e08a191f6a2c7444f96871e6a5b748c88a9d21da41f44508f9311324f6c91d960f15b65a445d792bb0366468c06896111e7e0a248368753181e4a9c8e3955123ae42cc8ed968b27da4e6442587fb193a322c61c8e5517f63f1481e906b26b2572c8fd9743242e2bcc9d1939523ea42e45458fb31fd6435281ec89f2d0e4e6483e8e5517f62e9450291c723263cd4b6e955123ae57348c890b323b62c74b4593ed1f8a2a748768fb501a2584464e88992476468c9e08a19191630e495d8f3f0366303c1448adb20da5a445de9144a1732a7485c8e9d18063bc460b94a72bc632d48e28ee325de423c6588ca11922418c9fd9472ac1f4e6442581fb01a21fec180807900ee436417c960f1cb239f473184cf207a386ca498ef911e64a0a79ac1fb1e6a4f7c9485687913241f47da91932b9a4f6c4508f932782286458e8ba5140a471c65e968710961fec9f98d8b15163b94ae091b72aa2475cb0590b31db224bc2c185772a7a56b4b45931f15e6195482093ed17f62bec3c18fc52d2a2ebc8fd9641018614b4297957f08624a82b20ca9d177a2f148ee9640ac1728148c995cd2782286444c907d11423ed47c996871b162a2c8db95c11dca4f6c9f987fb193a32f46458c39113e2c745d291c71caa2fecb058af32b563acc57d8c0f2d165a549f68baf23f63f1490b93a327965a1c83e8e5517f62c7450291c711323ed48c995cd2c1622847c98d8b15163b947598ba52b565a2c9f68fc52b82) (q (ReplayFast.packedGroup 6 0x4d6cada928b2d624af6a5c92bd1bb2387c2d491a0a4032c7450291c711262a7c978955120fa480456d930d2d162e945fd889927223ddc44e813f02824bfc86690ed2782383450c8e8323f6227c9a48c9d1872475c76c93ed1f8a322c65e8c0f230236d46dc8fd1177a47aa8c0cc0f11324e449008f771872322c5fd8b1d174a28148e38893153e4bc4aa891d71db241f456d930d2d164fb47e2889d027e050497f90cd21da4f047068a191d0647ec90b93a3175e227c9a48c9d018623a48c08cbd20ae427497394a71d46305c6019681177a2f12900c89520fa4e9c9009265163a224c50291c7153e4bc4aa891212d162e945fd8895240222649c8889715b62b946d291fb018606dc03a818f236a0a3444e889f234600dc450884f23ae3b649f68fc5191632f483e93a7206a50047a8933f1aaa08a40fe92ff1aee303c8d08d631aca37f4b98921f1fae3aac64e909d025203dc18d8207208e479c97391491aae08d48369403227940d64498897240200dc0db8bfb163a2e9450291c7153e4bc4aa891d71db24484b4593ed1f8a22548608af11c1a030c44f88a1113a226481a90cd00ea51440c7934715b62b946d28baf23f648bc44a907d274e22641d887ef01f24d3c7ac84792e9548be54591bb2ce2576c74e8c03245e32747d78fe5202a0b547a5522f913240d46459391197a48ba900d201112a5ac445052019132227c44a90351872322c5fd8b1d174a28148e38893153e4bc4aa891d71db24484b4593ed1f8a4f048768a19240236948fd921727462ebc44b840f1142213c8608af101864e4465e907d274e2b6c8e795db1d3a300c77894a7181e305c7518c9d1efe0c648fb909d210644b48c45349a6a24d229c8c89511324e44a718fb5113a227c1a782a5112241f40a5814d21d2050c44b840f1cae225444c94e311221824a1d842f236e5cb49de8dab24bd395e1128855231e22643f783b120fa052c0a690e9112a395ca498e5f1e7e3d247c5875307d65c6472c8e1f24994ce644a889929c6224430493392e59463e44b840f112a182444c83b1113a41f49d38e6503be419c941918f1d1a410495e933f282244fc389977ea57b22643f788950c120ec47a983eb2579493670e86f2a7233ed483e814b029a050c44a889f054a4e44b6788929f6b41f444e8fb5249a5d1c09f88a1112a3e4c9d388991f3e45749ed9645140a471c83e889d113e3ed4926974715b634ec5d2889503f6433445093e5163a3b6444c93db22ba04fc60791f302823e4c9e08a191872322c5fd93a701a24e6418091a3295232749f990b310965a2c9f68fc521b23cfc7ea875305120a2c0cb906d24a6572c7da889d113e228444a81fb219a3e4c83e924d2e8e04fc0a0889922ba4f6c06883012732212c86c8f3f0516468c14493e51faa065c8368bfb140a471c56d8d3b174a2c7476c91f3295242ccb4593ed1f8a4fcc64e8c0f2782286461c8c8b06265d2492c82a7293e5dac07f80af02b60544545909d20ae2bcc7728b071dba2ef48f39613175e47ec5e293a32bb64b9cb4091f51eae529c601920720c6578c9058c91196a553aae5ca9d21da5a445d791fb242e4e8c8fa95cb15164d6464e889f114241ac5de9374a6b346849ac8f131e0616949bb8af3272a42e2789c89511423e4c44c915d27b6572c54587fb193a4f9458e8c0f27822fec44e8a051e262bcc9ca90b8a4a73ed40fd889d219a4934450889f112a3e4c83e9747027e050444c915d27b6034418093991096436479f875328864f947ea94d717f628148e38adb1a762e9458e8ed923e652a4859968b27da3f149f98f9f2782286461c93a724a64e643fd884b112a22648ae93db27e60c0406893e520fa050447481fb06265d2492c82a700f24d2c01a95711faa48d4bb58e8b266e1e0c8208e5d2e42563c1dd903328c1494e54e90ed2d222ebc8fd94db242e48d492983ad2b1e4dac1dd84930c2e1cfcb148229234220ac75690a8ac8b2244a7186092c8a13c4ada8f5b1cb24c9c6b992b91cca153499f873f29264b0c7a696eb234221ac85455cb8ff6212c7d984f11eb63964ae5865529de37bc23990d4a4a722844258c9d181e43bc72e925320d6572a86cc1fb00f2524c77c90d91cca077c941966b05f151862929150ae8f5b3c44a524d9f6a07ec44e90cd1432322c44f88a1112a41f49d3889911260c4c06e924d11d204fc0a0974720fa050444980dd062607ec866889511324e6492c946124095d1ea71974710961d74a1b9067086210b47328ffb0caa367c3df8783006a5b2aa1bc8991142225444886091f264d4c42594e32b6a1fbc1d88a8920fa48d49a7873f286e1b24835910f2ab150de44c88910fde0ec44508f9f274e50dc8d093591c663b12926cba5140a471c7da81fb113a433450c93c111264934aa891d7153e43b490090b323b6228444a8899113e3e7c7c98c3919162fec83e93a7112e58f4427931927da2c747e28da5232610c42158f3f0ea60a241459271181e22847c9842b1d4a10c444b9319081e213c06e889d2732468c8da8c9d20da53bc5de914520ce41ac268930b26da4d6488d52719122538c1d886090fde419cada8f5b24e24db49ac932110563cdc6b992b91c3a169439f8dc31fee391483c5193912a3ed40fd889d219a4f045028a191126493454f90ed2402227c44b9319163a) (ReplayFast.packedGroup 6 0x5004b2a861329b21fd47438e6d23f9452e8508899112a452c83e86730e72050c44b943b10ee350c6d8943b10ee10ec6a18dab22ad4286850907d1cf24c32850d07d261a22740a5814d214243347ba8c8b261a227483e8143112e227c42a88931c1a225485081b700ea4d1c0a5814d219a4e4444c8bfb163a2e9450291c715b634ec76c91f31e525a2c9f68fc5153e4bc4a2591fb242e2ebc8608af1197a4e9c2079007085e5d4c91a8fd1236e4b1c72388931d26534a8dbcc9d1d1a46dc8778a8b237659c4aed8e9d18063bc48f891f525a23b8c6d491bf196a578cb178c0f182d4286850889527222a24a718b1d20fa4c340a18a05238e2b6c8f98f292d162e945fd8893153e4bc4a2591fb113a2ebc44b90c115e2473caed8e9d18063bc49e08a191a763b649f68fc5242e32f47ba8c39294e3a146079169182e4fea7bac89911221fbc44a8609076241f40a18897081e4e9c8db8f751f2a21548bd50a19126030ca718b1d112a41f49868143140a471c56d91f31e525a2c5d28bfb153e4bc4a2591fb113a2ebc44b90c115e2473caed8e9d18063bc42078d3b1db24fb47e29391197a089496390a120fa4c3444994e3163a22540a18a05238e2b6c8f98f292d162e945fd8a9f25e2512c8fd8baf112e430457891cf2bb63a746018ef1081e4f0450c8d3b1db24fb47e29217272232f49d38899085e5d4c42a8c8b23e23a348db90ef15165b1c904962f22d23f0c6079206a14330e4850889f23462154a498fc904da46d4607828b182e41b4a698c9d1e4e308c5de9538a9a74b1c112889301860a7c18c94d322fe3b4c76580351ffd524e986889d20fa050c44b94e3163a225450291c715b647cc794968b174a2fec4498a9f25e2512c8fd8baf21822bc48e795db1d3a34ec76c93ed1f8a052c9c88cbd29264d4460792f4a9c741f49868143112e052c44e889511320cc419b83352112213c8038f93258e538c58e889520fa4c340a18a05238e2b6c8f98f292d162e945fd8893153e4bc4a2591fb113a2ebc44b90c115e2473caed8e9d18063bc469d8ed927da3f1490b88992722401c61c94a71d0a0cdc96390a1109e422419a8331081e4f0450c8cbd0186303c44f8c8b2346527c64e96b12bc62ef48fc8f49163a225483e930d028628148e38adb23e63ca4b458ba517f6224c54f92f1289647ec44e8baf112e430457891cf2bb63a746018ef11a763b649f68fc5242e22649c890071872529c742840f06620cdc19a884f293e327464595e323f2052c96380c3177a5ac444f8c0f1c1a422465e93a7086205f4a4981df2d4655dca9d97071eae4cfc9038d5d282e5c6a7a4cf491f9246d4145906d2e36481cb638f5715165d94a5c54e39122538c44f918f1da6524c72f8f491f9239647ad94990ea64422a4fc89f1126030c963814b0632534c7699493006a527c7e4826d236a3ffc145963701e203ec895530da0fa4c34450889d027e050488a90cd200e2262866d2ff2199445688a88a12722225444c8f93240241f4986813f028222644509391200e4bfc61c8895222a45747c993db2782286458e8ba5140a471c56d8d3b1db247cc44f8cbd17f62274a5491a321665a2c9f68fc527e62fec58e8ba5140a471c83e930d15b634ec76c91f3295242ccb4593ed1f8a04fc0a0889911424e4480392ff1872225488a915d1f264f0450c889f1f3e32f444e93a71efe4d4460794931f921d4ca2192fb153a43b4b488baf23f6212c6c58a8b285e2bcc311840f26ee3daca7785cd0b9e172c1dd8e7d1cba521c7e78ffca7e732749f98d8b19162a2cae09691175e47ec90b93a3181e47ac44c88a1272222546458f931b16212c64e900718724f6c65e889d20fa4e9c5d28431030605e403c94931df239940ef8e591cfa3c0c7f18bbd280e4a0c8a28cad057a353c83f9679267e4daa8f5cfc905120a2c8f58cad195e41b41768197256242747ea92e70186529c54e8ea323525c928f5ccbd174a2ef48f552019b1622427fecffd2b214bee0a0945706324bea986d1152d9e225288acb1d174a28148e38893153e4bc4aa891d71db241f488a8adb261a5a2c9f68141027e480454491bb112a2244304889907624e44a71889f11423e7c65e889d274e4d2497f8c9d1eba1d744258c39219a28649e08f93276656d49a995cf21f221ac9ad873f181e2ef46459559275610c4227844d0856419c65794fb1ea23d6c6d78e1d0ea61a1481494ef0ac63f7c8a8535b91322254a7195b511221fbc30483b120fa4e9c9ad92bd2515445644a92011122182458e8ba5140a471c4498a9f25e255448eb8ed9272222644508f9f197a2fec44e907d274e225c890968b27da3f1442791151872376499f873f208a06dc86694b7181e07f40fb8d5504523be49f191a11aca37f456d882b1fae32745728c8b208e36945de886b23f647aca23900f1fe253ec975916ea08b4e449008897222a30e444a88a117f62c745d28a05238e224c54f92f12aa2475c76c91212d164fb47e290c115e22a24448889f197a227450c93c1208a2ef46d28baf23f62f1490b96c918063bc4a538e8515b63ba4aed92e124125ac49e08a19151228149fd8c8b1d46324464e8d6b26363dfc8df8ed71fb137669008dd8a22b228444a911528761da499c4dd99132225444b88a1109e22443f786090762538c83e93a71f26)))) (q (q (ReplayFast.packedGroup 6 0x227478e92fc9ae701ac448889b113259d444987ef1d1e225c7d995cf258a2284b01889d09e235cc44c889100d6226c7d988a12cea225cae792c52c06227444f88930fde3a3c0a184f110ae21044288f1d0ea61d2c8718fcd2aae20dc77f8f811a821a0c96d4d73a5fa593c3a8874b2c4e20d441b8f811ae53c7642889331082215c44e8f050fde224c3fd84f11e3a5284a2493230c8a555c3a0873d1f02401426787732a554b1644988910fde3a3c45081430ff613c496295a5113e1c94393872b0ec6579c83d889cab9f01ac448889b113259d444987ef1d1e573c7d988a12c06225c44e889f02860a9496a95990d663842accc06b2c06227444f82a503f6566486b8143233a227444f82a521ae07ec0a1806b10ae3dbc77f8231045e3f34ae28faca33b4bf43a9919d04de08c4117828127b1384644887ef09e2384498f53d9a7b258d49fe88aaab9f59d4449889111321fbc74795cf112e3ecc45081431c06227aae7c89d2b9e1ab439989151b464a527d6c1432cea224c278806b27b23eb4b1a8d8d25fa227c15293fd2be93ece44d889100d659d4449963f10963ecc44c87ef1d1e3644b0196429f67212c035889b2c7e2244b3a889311321fbc74796432cea224c44888991f6643bc7c995b4a1df407444d806b04fe4b0c11182272cea224c44888990fde3a3c8778a8927e2375454e94832c7e1d7487e8873163a5a2c759886b10ca30e442587fb15e6225c60790db272607eca8f92272e4e4f64acc875314323f54bba92fd113e5984a6b819f03322fec8368bbd1d7e2b6c8b291072ce24b9ca538e85174a4ba4b348c1728e63b5c6459251238a3b8c977908f25b2483c64e920b053a4e5c90393fd264a3d0473a95db1eae2f445e9965f1dc254ecb3786a51d6e35642a49260ac87227441896272c9d58d60cc96349b7b213c2bb840f1b79467644e96f1233a3f326edcddb1eaa590a991c89326464354802909720d13ade9998eb6a01b224c27886230ff6134c42a947b201a526c6c695451b3250f46b39232a58b19cc96255cf8fde3a3c6ed566195e6225c54e889115125984b2995ce9bb7376c44e55f5abea4caa83dc89320f63f026decdbd1b7236d431192aa9bb71ccc6ed549b912613c43fd907a9f834bf442b8fc129353f46645953b1fa25762747ce8f11214aee45092bb2b2a3a9c11681612b655dd6b298a1900c25dd47ea82010066021c89b5669acd23534b6c5661a4862a7444988911512436cb2996609ebf3d7cac9545590aa224ca2a94872b2147c68b28bbd23e140168028892adc32284425875d22765b82b6cd6d91d2d41ee83d890f1d7535366a6965f26c14aae9558e5d098e1722847ccb1211d47c6adf921d25ce47c48fa92d11dc636a4a1195e3294e58bc61c8c1710ee59a458e967cabb348748fa92e725a2529c77195e3284636a26d9cdb32bb1423e65b908ea38b32d48e25423996a508a907cc91241d4b4665e92d0ac47588c45054438ea2510a958cab3156a4ac482a4d799af2228283ec89b20fa225485088911bfe226283ed07d238e4e9c44a8143113242848ef9468a74f428445086b1112a22648e391df07ee41f49d394b127ce4a3a8e3d07d238e428444a814311421ac441893a7109646828e3d0a1112a225c8e3907d1cf2525a8e3d0a1112a41f49d391c70286228441886b1109646828e3cb1d112628148e38a9f25e25544890968b20fa43a4a258ba5175e536c8eb8ed927da58ac0a5889f112a225c8608af121ee32f470690a107ee22643a192c71d1a42ec86f90a121763a3461c907d21d24b1c58e8893140a471c54f92f12aa24484b45944b174a2ebca6d91d71db24fb4b158adb0296225444b90c115e243dc65e80c31c1a473c44b885520fa2254850889f21d23a3414f889301864e9c44c8331066e422441886b11bee21ac7c9840f2d62527c99791b3086210aca6b94c52011473e8e781b700ea00dc7f3818f01ea3f928e7cc8b153e22545d28899239e37fcaed8a8b1d3a422c75a91e91ed1437e64e8c8b21be428485d8c3920fa4b1c58e8893140a471c54f92f12aa24484b45944b174a2ebca6d91d71db24fb4b158adb112a225c8608af111320cdc35896151432473c9e08dff2d62576c5458e9d21163ad48f48c0527463e6ca5395e323f2303ca758c1720822ef4a3993d719225d94650931b2ea2483484350dfa1be06dc03a8fe7268e548c7a950df991630e483e8adb174a224c50291c7153e4bc4a258baf163a428444a8899239e37fcaed8a8b1d3a422c75a91e9180a4e8c7cd90df181e305a746d0a1112e215444a83f711321d0c83e93a7081e10bc74692971e425cac9eb50e9912a4284a4b8896a1ef41f487b813f028243a444f88930626030c902973aa1ef224c18980c320fa43dc0a6814b21d24c4c44f50f7a14243dc44b889520fa4e9c3e59568a1ef225c44983130186428444a907d274e43dc0a6814b21d2227c989c301262543de450883121ed42868509391112a41f49f288a102865b3a9c8d0a1112a224c44e9391229641f49d38187030a05fc0a1814d02964b1c44b90cd085a3f243a9861b081e3a6cb9194251f5e21548585391913242849c8889511264c6444b889f114221cc7cf914b113a41f49d38187030a05fc9a4813f284a54d4823875d26c654842168f930d923d6cab190d12812) (q (ReplayFast.packedGroup 5 0x4de43598753051a23d469b80d127fa5a6269bcf391b7744ec44987fb0a0a36ec1fa8405209234dcad890650bea17946f38fa2a6f3226c03595d511323d54b60889d1ebe59d44498d3f0a0a4de444f96c1113a226c03595d5113244ec69f967511261fec7aa8f5f0a0a58fc0a18f011f9a5954b728ff29f9b54d47b7889d28323f3478292fd2c9e487c41b88350ea624643a59623294a09aca28967b0fce550a780d13b11261414a6683bb1e0255ec6eb95b524cd5756b60889d1132575469f5379912e4de4b6692af080e4efab60d6c11a7e01ac44d963f2c0659d44498e4f112d5b06b1f81431a7e01ac44d96032cea224c7d9819b1132227cb60834f294a57840fd80d1054a4ff49c08195266a4a927afcd3f2cea18744494d3f9a7e59d4b6788929a7f3eccb1f889f2d8234fc85d8f5f181e2c7444d819b00d659d454e889302865ba4a97945325124f0c0c896a724f656cc50c90970366058c1b0816106b6559c92194831d663274a3b968b20da3a9cb7b506d97f22264645906d2276224c3fd88570d5a1d349668da329ce1d34449959d07464e12a73d4e70992528c6f0955d200a0ef43b18ff92c2e154cb78962126fe219c853506d98724b0c13d8ba520da4fb48b293a323ea4b447718da92846578ca5392e7243a2ef4adf4d3f9f6658fc7af8d3f2cea5b3c4494d3f913a089403581432a5e227cb7b8d3f25753d7e7af93db288636f444b53dbac7e226c7d99675112622749ed92749ebf49d4035889b2c7e3ecc0cd8f5f2cea224c0a196e92512064484b93db113a20c444c8ddb07761fec89d957b2362419c9505443906201acb1f8fb30336226cb3a88930286514c9ed92890322425ca2188990ff6132489d94a32bfe4014aae83bd10ca5bccb10929ea4eb225c2bb967524ea224a9edc06b02864a24a29960310e257fc44c563fac7e225c45085772cea49d4449563f913258fcb3a889d11264f6cb70563f9142226c7d9819b00d609fcb1f901d2586088c11394571faa44446bc4f5f866e3d7a6ded6751b7a224a7d9cfb32cea526c4484fb3913659d4448889309e23ecc3fd947b11321fbc7479405113a44ec42a88932a8a103c6cc8efd281a554aa02d67500d65014b3a900ca80b580ca0288a10aee1d7442a889309a613c43118db3290e5154ae392329f672264035889b1f662284b3a88972b9e4b14b01889d112635cc3598e109ae759d4449889111321fbc747806b11363ecc45088972b9e4b14b01889d1e0a227c0a187fb09e235cca288fc71a823c743a8874b1fda2274449885710821dcc77f90051f0e3f342a690769fdb593c7f696270eee20d441b8f8e9e3b) (ReplayFast.packedGroup 4 0x577c4348c9d1e02506485d8a192ca64d5c9f6916527463f4441a9535080a4124999874b296a546a6c9cd3f2cea224cb1f889f1a6e0a9444d806b2baa4b0c44c87632bbe17cc3fd8d93055a3d7cb60889d1e02050c9bc89391eaa141472e826b25fe36ec0d8919900a23a0403f905922f2024c32293d12982407a6ddc89b00d657549618ba52cea2a747758fb32c7e5b0444e8d3f2832227cb4f835b050209ec1af92b11132224c69b8e5d04d651446a08a8b27e2356ca4191db19160a941b08c9d1ebe3c0460790bb18722fe450c965326ae4fb48b293a31b763f42824d53511261fec282840520923e8ca0e9333099e38fc8b54fd19fa22ef4adf4e5d9a7e59d4449963f113e34dc152889b00d6575444c87632bbe17d43fd96c1113a5064b4f832d1ebe3c041b081431ede4de449c8f550a0a1d4c1468e5d11363d7cb8b4e5d9cba55d43228e5f209241642088e81290934deb1f889b00d657549618fb3028634dc13581f72de243c40419198ade334fc44d967500d6575469b826b03f65b0444e96f12c7e3d7c44c8f011e7236eeb3a963f2d82227469f9419113e5a7c1b08f5f1132050c7b793790d66224c6dd86e91fc64c7a69bd6c1113a34fca0c889f2de259d47d9963f2d3e0d6c44d806b2baa4b0c140827b06be3d7c44c8f010286))) (q (ReplayFast.packedGroup 3 0x22749bc86b3113e34fca0c967511261fec44c8f5f0a0a58fc0a1969f1ede0d8478095d511261fec282857126ee55142e78ff92ae95756aea96552dca3bf2aeacfb32c7e5b0444e8d3f2832227cb4f835b113601acaea92c3050209ec1af92b106c23274b3a8f5f11323c04a9a8c0f02863dbc9bc86b3127242ec5d28c3917f22a744498af31dd634dc3b182ad054a577c2fa88691b2620d4645970128a2224c44c95df10d21fec2828753051a4124792931ea8a309aca2892ff1a822a2c9f88d5b2906476cb3d81b100a25e2456d969d20fe49e4b8a93ed23e159ee54e8eeb27e2356ca4191db11261fecb3d87e71916) (q (ReplayFast.packedGroup 2 0x3eccb1f96c1045e08c4a2b8225113a3d7cb3a88931a7e141444d819b00d6050c0ca94cd0ff6226489d889f1cbe3c247318143044a22741188f0928fe447c0ae8efe9cc7398c78096e52df93c06b3a8d3f1ebe58fcb608225113a226478082331c45397e0fe88930ff6397c9439372ad8359d444996cf2d82) (ReplayFast.packedGroup 0 0x112a41f4b3a88932d9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080400000000000a000000004000000084010000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080400000000000a000000004000000084010000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080400000000000a000000004000000084010000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 76, 86, 91, 122, 157, 159, 206, 215, 228, 231, 235] 0x8900080400000000000a000000004000000084010000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
