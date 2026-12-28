import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c4f897)) (.fork (leaf 0xee1cc33837) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11361f26a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xe25bd24e)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x10c159) (leaf 0x144858)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11f88e)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13065927a)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfcdf23e2)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x160eba572)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb5563234)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1398c2)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee5d53a8)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd55a3246)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13be70280)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x108e0a264)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1706d929e)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(bitC h 43 0 5 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 50 4 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3cc6a8d3)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x118e2a26c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xe75c738c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xcd593242)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x136e664ca)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x102dfe260)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14d86a)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x11d80a)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x10ca17) (leaf 0x128649276)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12d82a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15aeae292)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xdc5b1360)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x141e7c4f6)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x10de14266)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x153876)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 8 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 23 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x115623444)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x128820)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x120890)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x133e604be)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xffdf825e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x14c8e8)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb956b236)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x124e42274)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1576a7290)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd8daa248)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13ee76282)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ae0e41a)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x176ee62a2)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 2 5 (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb155b2b4)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x138840)) (leaf 0x1ee37c6b897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xeadce252)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14f69752c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xd159b244)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba14426845) (leaf 0x1408d0)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x105603262)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14e8ec)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x11e88c)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12c651278)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12e8ac)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x15e6b5294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xdfdb824c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x144e82286)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x110619430)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15587a)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 9 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1021e434839) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114621440)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe35bf37c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10815d) (leaf 0x148689510)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc758730c)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x132e5e27c)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xfedf625e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x161ebc576)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11b806)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x122e3e272)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xf05d9256)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1488e0)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x124818)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xde14427847) (leaf 0x13d673282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x109e0c416)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1736df2a0)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 14 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 43 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 50 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3cc728e3)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1298a2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14685c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xcf597242)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x137e684ce)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x103e00260)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x168eca592)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc05792f0)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12a64d276)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xf85e925a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15d6b3294)) (leaf 0x2023c470881)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x12681c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x134838)) (leaf 0x1de33c6384f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x154878)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 8 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 4 5 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 49 4 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c678cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11762726c)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe65c5388)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x14b68f28a)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xcb58f240)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x134e624c2)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1308b0)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1656c3298)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xbc5712e0)) (leaf 0x11318f)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xf45e1258)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1596ab292)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xdb5af24a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x10ce12266)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x152874)) (leaf 0xf61cc1d833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 44 3 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 48 3 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb355f2bc)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11ee36270)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xecdd2254)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x14785e)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x123816)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13ae6e280)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x106e06262)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x14f86e)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xc3d802fe)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13d84a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xfbdf025c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14b866)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe0dba24c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x145e84286)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11161b434)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x185703604)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 0 7 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 24 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da394568a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x113e2043e)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xe2dbe37a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x147e88288)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc6d8623e)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13165b27a)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12f8ae)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1616bb574)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb6565234)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121e3c272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12b826)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1546a128e)) (leaf 0x1ee3cc6b877)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd5da4346)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x141852)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x10960b414)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1508f0)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 50 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 1 6 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee3cc6b8d3)) (leaf 0x20220430841)) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1378be)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe7dc838e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14d69328a)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xce595242)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1376674cc)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1035ff260)) (leaf 0x1141bf)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1686c9590)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbf57723a)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x1021041c831) (leaf 0x12964b276)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf75e725a)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14a8e4)) (leaf 0x2023e470881)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xdcdb2362)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x10e615266)) (leaf 0x19e32c6384f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x17def42a6)) (leaf 0xa213c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 4 3 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1368bc)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xe5dc4250)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xce19431843) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xca58d240)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb212423809) (leaf 0x1346614c0)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1005f93f0)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x164ec2298)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xba56d236)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12c8a8)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x149862)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x142854)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1338b6)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1776e72a2)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb255d2b8)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11de34270)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12a824)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x15069928c)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xd259d338)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13a66d280)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x105e04406)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x16c6d129c)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc357f23c)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12d653278)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x15eeb6294)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xe05b924c)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc214426811) (leaf 0x145683286)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x110e1a432)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x184f022aa)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2b3))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x114e22442)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x148e8a512)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc8589310)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x13365f4bc)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xff5f725e)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1626bd578)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb8569236)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a844)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1566a5290)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd7da8248)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13de744e6)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x151872)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 50 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 2 3 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3cc738e3)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11be3026e)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe9dcc252)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14ee9628c)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x122894)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1386694d0)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x131832)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1696cb594)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xc157b2f4)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13c8c8)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x15deb4294)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xdf5b724c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1438d6)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10fe18268)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1816fb2a8)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a8d3)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x117e2826c)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xe6dc638a)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14be9051e)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x121812)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xd214424809) (leaf 0x13666527e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1025fd260)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x165ec4298)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbd5732e4)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13b846)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf55e3258)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x159eac556)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xdbdb035e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10d613266)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec1f83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 15 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 3 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [29, 31, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xb4561234)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xeddd4254)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x15269d28e)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd45a1246)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13b66f280)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10760740c)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x10716f) (leaf 0x16f6d729e)) (leaf 0x7a0d416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xc4d82302)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xca13422843) (leaf 0x12f65727a)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1606b9296)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12781e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x108153) (leaf 0x146685286)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x111e1c436)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1568fc)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 5 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 50 3 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15787e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x113e2026a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe2dbe24e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1448d8)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc658523e)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x130e5a27a)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12f82e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1616bb296)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb5d64234)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12163b272)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xeedd63aa)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd5da4246)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x10960b264)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x150870)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 6 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c6b8d3)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13783e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe7dc8250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14ce92522)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xcdd94242)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13766727e)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x102dfe3fa)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1686c929a)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11d88a)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1021041f839) (leaf 0x128e4a276)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12d8aa)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15b6af292)) (leaf 0x2023f470881)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xdcdb224a)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14267d284)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10de14426)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1538f6)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 23 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be35c678c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x2b9))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x13683c)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1288a0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc9d8c240)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xa212423809) (leaf 0x13466127c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xffdf83ee)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1646c1580)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb9d6c236)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12c828)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x157ea8290)) (leaf 0x2023e47a8b9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd95ab248)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13f677282)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x133836)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x176ee65ca)) (leaf 0x7a0ec1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 7 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 51 4 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 6 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb1d5c2b6)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1388c0)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xeb5cf252)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xd1d9c244)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x139e6c280)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x105e04262)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x16bed029c)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xc2d7e23c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12ce52278)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xfadee25c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x15e6b5568)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xdfdb836e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x144e82502)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x110e1a268)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1558fa)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1021e42c839) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x114e2226a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xe3dc037e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x148e8a288)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc7d8830e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13365f27c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xfedf63ea)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1626bd296)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb7d68236)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12363f272)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf0dda256)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x155ea4290)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x124898)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13de74282)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10a60d264)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x173ee02a0)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 14 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 50 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac738e3)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b62f26e)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe95cb252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1468dc)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x122814)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xda13425845) (leaf 0x13866927e)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x103e003fe)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1696cb29a)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc0d7a2f2)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xa611421803) (leaf 0x13c848)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xf8dea25a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x15d6b3564)) (leaf 0x20238460881)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xdedb624c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x143856)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1548f8)) (leaf 0xd219c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 49 4 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x63e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11762744c)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xe6dc6250)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xcbd9031e)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xd212422809) (leaf 0x13f8ce)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1656c3584)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xbcd722e2)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf4de2258)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x159eac292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xdbdb024a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14167b284)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x10ce12422)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1528f4)) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(finish h)⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 7 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 3 5 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x11a804)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x11f637270)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xed5d3254)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1478de)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x123896)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x107607262)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x14f8ee)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xc4581300)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xca12422843) (leaf 0x13d8ca)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14b8e6)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xe0dba372)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x145e84506)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x111e1c268)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x15687c)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11462126a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe35bf24e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x148689288)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xc758723e)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e8cc)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x161ebc296)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb6d66234)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12263d272)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12b8a6)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x148860)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd65a5348)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1418d2)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x109e0c264)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x172ede2a0)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 6 5 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 50 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 7 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728e3)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11a62d26e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x129822)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14d693524)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xced96242)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xd613425843) (leaf 0x137e6827e)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1035ff3fc)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x168eca29a)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbfd782ee)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x10210418821) (leaf 0x129e4c276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf7de825a)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15ceb2294)) (leaf 0x2023e460881)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xdd5b324a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x142e7e284)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x10e615428)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17e6f52a6)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 8 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 4 4 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 49 3 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2bd))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x116e2626c)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe65c5250)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14585a)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcad8e240)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xd212423809) (leaf 0x134e6227c)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x130830)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x164ec2582)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xbbd702de)) (leaf 0x11018f)) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x125e44274)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xf3de0258)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1498e2)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x12589a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1428d4)) (leaf 0x1de3ac658ab))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10c611266)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1776e75cc)) (leaf 0xee1cc1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 7 5 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb2d5e2ba)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e635270)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12a8a4)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x150e9a28c)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xd2d9e33a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13a66d4d8)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x106605262)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x16ced229c)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc357f2fc)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12de54278)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x15eeb656a)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe05b9370)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x145683504)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1857032aa)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 6 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x2b5))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x11562326a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe45c1380)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x14968b288)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x120810)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x107147) (leaf 0x133e6027c)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xff5f73ec)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x14c868)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb8d6a236)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a8c4)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf1ddc256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd85a9248)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x13e675282)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10ae0e264)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1518f2)) (leaf 0xf61ac1d82b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 14 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 11 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb0d5a2b2)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11c63126e)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xea5cd252)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x14f69728c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xd0d9a244)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x140850)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1318b2)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14e86c)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x11e80c)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12be50278)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12e82c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x15deb4566)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xdf5b736c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xc214426849) (leaf 0x144681286)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x110619268)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x181efc2a8)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 0 2 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 9 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6a8d3)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xe75c7250)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14c69128a)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x121892)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x136e6627e)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1025fd3f8)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x165ec4586)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xbdd742e6)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13b8c6)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf5de4258)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xdc5b124a)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x141e7c284)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x10d613424)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x17aeee2a4)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xb4d62234)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x139842)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee5d5254)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xd4da2246)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13b66f4dc)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1328b4)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x16fed829e)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11f80e)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xca13424845) (leaf 0x12fe5827a)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x160eba296)) (leaf 0x6b056)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12789e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x146685508)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1358ba)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1887092ac)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 1 3 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 42 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36e2674c63319d218e26edc11906b937663c1852f1baf1ca43894dd58ef604340f74dd38a2214546dd4dd1847206ac1164dcf9a22135427a84ce9b9b067c1184dcb84621f641154dc98c76205431c4dc782fa1de26e2c69f0d42341a6e1c73f0f05370633986790f1d36ee3208dba9b7f198c32e878e9b7b33ac3128dbb8c8a342a6dcc2a71a0936de3bd84011b6b01dc0f34db3819e03446844db18e7e1dfa6d7c5ed0be2341a6d6c77b03de1f240f54dab80ee1dec3a1877e99d71df43108ceb0c49358e2f58d629b530c3c6d3c5eb0ca9369617082e71a11368e6058c1a9ab335645254da19ab229226cfcd59148d36766ac8a449b3735645214d479a8e257a6cccd4712b9365e6a3895a9b2b351c4ac4d939a8e255a69acd3512a1364669a894e9b1f34d44a64d8d9a6a252a6c5cd35129134e669c89329b1334e44984d879a7224ba6c2cd391259360e69c892a9b0335244914d379a6e234a6bfcd3711a135f669b88ce9af734dc4664d439a8622ca69ecd3d114535e669e88a09a7f34fc44a4d339a7e224a697c8851a5e34cc43b4d779a5e21ca6bac76f0b7135ce3b984529ae31dcc2284d6f8ede11326b6c771051935ae3b8807a9ad31db40374d678ca2206432a4d658c06358e33b864e9ac3343c23885f908d1357e06287749abb297452f8d5b8b8e1dfa6acca3f1a2629026abc1790ef1355602587789aa71a8c3528d069aa305642874d4f8eee14343fd850a9a9b22ac4568d2988f21df2695c4870efd34e64938d11125134d64a289471a631de408d811d0ef613a43c04d2d926a1f0449b4d3b92c2258c6a0c1510ef1351e4a98d1912a9352e48989110f7223a26a4c8d71a92351469b890d1a96230c46988e31a9234dc6a1890d1a96243c47a88f711d2237c4688d471181352e47f88fd11721ec445d4d499a92352c69b88d51a8a231c6a088b71a7a22a469d8d2d1a6234d469c8d2b1a52306460b88389a5334a44234d2b9a56215269ccd3910bd34d669a886c9a6334c443e4d2d9a5a223269dcd3b1135352e46b88e69a9334dc6a28d4311f223ec47488d711c6234c4628d47916622ac3d688ac9a5f34bc4308d0d10c534be69788649a6f232468b88ca9a8b350c6a088b49a87350c6a28d371a6634bc4438889110221d443b887110ca33044314d459a7e225a6a1cd3d114935066a08d3f1a7622626a0cd3d114d34fe4478d15112134f644e8d0f113d34ee6968d37111534b66988d2d10f534c669a8d3110d534d669c8d3510b934e669c8d3b182e305441b4d3b9a52211269ccd2b10a534de6968d3310f134b66988d2d10d134c669a8d3110b534d669a8d37182a304c41a4d379a52210a69acd2b10a134ce6968d2f10cd34b66988d2d10b134c66988d33182630444194d339a522102698cd2b109d34be69688571a5e34c46078c0d105d34c6694883c9a5f34ac4254d2d9a5a34bc6088c0f106134be694883e9a5b2134695c771109134a63b6883a9a4f00243fc800a9a4b00243fb800a9a4700243fa800a9a4300243f9800a9a3f00243f4800a9a3b00243ef800a9a3700143cf80069a3300143ce80069a2f00143cd80069a2b00143cc80069a2700043cb80029a2300043ca80029a1f00043c980029a1b00043c880029a171dcc3b7878a9a131dc43b687889a0f1dbc3b987869a0b1db43b887849a07002c3b580089a03002c3b4800899ff002c3b3800899fb002c3b2800899f7002c3b1800899f3002c3b0800899ef1d740054cf58ea6002a679c751001533c6385800a99df1a140054ced8d06002a675c5cb000d33a62e4800699cf16ac0014ce58b52002a671c5a700153386278800699bf13bc0034cdd89da001a66dc4eb000d3366248800699af123c0034cd5891a001a669c48b000d33462338002999f11940014ccd88c6001a665c461000d332622f8006998f11740034cc588b6001a661c43d0005330621d8002997f001c21c8004997b001c21b80049977001c21a80049973001c2198004996f000c2188000996b000c21780009967000c21680009963000c2158000995f000c2148000995b000c213800099570024212800a99530024211800a994f0024210800a994b002420f800a9947002420e800a994310640044c9f882a002264ec40b0011326e204800899330f140044c978786002264ac3c10011324e14e800499230a6c0024c8f85320012646c2970009322e14a800499130a4c0024c8785220012642c2750001320e1398000990309c40004c7f84de000263ec26d000131ee135800098f3099c0044c7784ca002263ac263001131ce098800498e304bc0024c6f825a0012636c12b000931ae094800498d3049c0024c67824a0012632c1230009318e090800498c3047c0024c5f81de000262ec0ed0001316e075800098b302340024c578116001262ac0890009314e043800498a302140024c4f81060012626c0810009312e03f80049893018c0004c4780c20002622c05f0001310e02d8004988301640024c3f80ae001261ec055000930ee0298004987301440024c37809e001261ac025000130ce0028023000d30c60028021000d30be002801f000d30b6002801d000d30ae002801b000d30a60028019000d309e00080170005309600080150005308e00080130005308600080110005307e000800f00053076000800d0005) (q (ReplayFast.packedGroup 6 0x3d360b087769e97058c3bb4f499a22133a7a3c1e90ef53d160f5877a9a3b34741344f4383da1dea7a0c50d0eed3cfe28387769e7b34943ad4f3b8c721dfa79cc6330efd3cde38b87829a4f349c3af4f358e221e0a799c7190f053cc638a87829e5f1c4c3c14f2d81861dd2795c0c10ee93ca61ee87829e4f12c43ba4dc99b921dfa792cd0f08d13c8e25687749e4312cc3ba4f1f895e1dd276bcd27083534f61ba83790f19361e6c38d3d1236352c4888913123a12f447f890311da235c76b4d3d9a7a3c7c69e88d71dae23bc46c8d7b1d8a35346bc8d331da635dc43787a310e13c7e47488ed11ae3b5a78ec15d0eed3c6e3328d669e331e0c3a085371d593c5e2bb847709453c5628c8dba9e27193c40b86549e231de408681871bf935a66948d689e1f0c7c6824f0d818e1dd2785cc431a113b4e76988829cbf397c5ef4f099cbe2f7269ecd3d121135366a688ae9d8b3b1445e4f078dfa1b9a74ac1f503e6342413f8e9505853c0e5dc8bbb1e060ed43c04f0583961f0c0e74f0397721c145dd4eff82023bfa780c2b71b4a0ac408083411dff31cc0e64efd955e0ba45584efb93d215744f54ef99602191c5814ef793d2157c4f54ef580ee1dfc33d877499cf19446738e849de7289476d8a229de327dc4fc89e913d627743ed89d49ddf0b0c3d082be9ddb1dec0f68ec906ca313c7484eeb83021de2774cedb0b2e1de43ba83b30096355a773c1150ef136fe6df86549dcb190c31f878e9dc709fc1b783469dc31c542f7877c9dbf0ebc09d83929dbb13d427d8d069db7094c12c877b0b3e1dd276cc1c1037e3412697c485095935260828e709b03191c3be4d7f89fa13fc6834d3786c21e0269ccd0d087d34d62fc85f51a0d351e55782ed156134b6329881f0c9d3b5676a8d2d1a8e34d46c489431a7234dc46b8d7f11be36046a588f09a6f36046a58d3711ea242c6a489249a5b34ec4b64ed5930225fc76a896f1a5a25c276acd89127e36446cc8d3f9a7625aa6c4cd891a7e34f44858ed51a6e23da69fc9211a7a241c47e88ff123e244c3dd89109a7b3b5447988d71daf35f446d4ed59afa35fc4704d7d9afa3b5476b8d3d1a7e3b4c6974ed79a9a22c276acec5117d3b4e3bc8881009a21fa768ca311a3a28ca767ca6b1a3629b2766ca790bc629ea72ecb3b1cba2ce26a1cbaf07422ec272fce5f17b60fc45ec4e5f9cbe1e0a765cbfb1a4a2ff26a2cc031a4e301269bcd7f11ca34dc7628d45118535fe6bf8ecb1a9a350a765cec51181357652f8a5d1aba0a2c3c04ec983ce1dea763c7831c0a37cc3884ec5917237a445d4ec39222244c760c4c90986342a631c77902f2318c0be4ebf9a2e342275ec7830bee3a7275dc6f70dc53ae6373881b0dc53ade5c7837f17213ad62ff846f08d13ace30f877c9d630be41798d089d5f1dec0888e829d5b1e0c38888210e2d3aae0f7877a9d530f843c14df19b4a34240208df09d4f1e0c39f86970e213a9634886931a0d3a8e28487769d4312dc6854e9583e207cc0fb8d0905de3a543c64e9f8342068c6824e9d8e4a1a2438c4e9b8b8a18f274cc77701fa061c0b14e97817615ec01a87769d2b0e5417882c29d27068c0324e9186de0dc46844e8f812e02646824e8d85b60b7c3d38e1d0ee9327668d8c9d19360a7a745c77d0c4a20443134e899b4a0af2743c22904661f742b64e858c421df2741c1f303d93a060f381eb18ca39fe0fa8d089cfb1314263878e9cf71b2c36386c50d92342c25f8e7989821e3a73bcb8f0d9a2e4273acda505b939ce73983190dc139ce370869d0f0139c60e487ab039935d63be8ceb0c420a046ba4e6f84aa04dc6e54e6d86ce1f1c1b04e6b8196342c68d8db29cd3132c266878e9ccf145c28d878e9be718446f94ddd8e7e1d0c3c08ddd0ef539962e88d069cc7183c2e886509cc318443284e5f97b22f6c395877c9cbb19f43bf4e5b8c061dfa72cc7c502fd395e31b877e9cab1a6c34c8d069ca726744d94e5193d207e44f54e4f8c7a200431b4e4d81921dd2725c6290ef9392631e88030c75391e1f981cc9c8b0e043c64e438ef237f43e38dc69c831dd412a80ca9c7f135c2674e3d978634845e24e3b8faa08a271cc5cf0cad38de5c78b910da61b546854e358eea38ce12d80ca9c63032c3ba4e2f8efe19ec6e44d2b8eea1ebc0624de99bd234ac3ba4e2d95a62b9a68fcb471a3e2d22710cbe51c4138ae1f783de9c531dd412a80c49c4f154c3bd4e25877e0a3a711c3af05b1382e7058bee9c43382c5f64e1f8d8e1b143c74e1d8d021dfa70dc3131c21386635f87809c2f08ac3e9822699bf1ddc2848cdf0a0d385627c86e69c270ebc16d4e118f0610046fc4e0f971e0dcc5c84e0d8c961e3a705cbe91a462faa704c53f0a7a341a703cdc50e2137fe3058dfe9c0b14ec29c8d069c0713e43734e018f021a5c35c873f0efd37fe3048d069bfb060c3bc4d6d9ada356e6ad878099af335c6854df98f0606946fc4dfb8efe18ec41286349bc715ec6f14dbd9b7a1df26fcc3ef07c537de308853b08d137d630186770cb137ce3078d069be30b743f182d89bdf17543724ded8a6e1e0a6f5cd23081937a603c877b09121dfa6f3c255046137961ef87829bc719a424f4d6b8ef61dfc2448d6a9bc30a941508d049bbf0d0c1a58c6d06de34226eec77902320eac6ab4db98552) (ReplayFast.packedGroup 6 0x4547b65045857a1f84160504389e638fa820c57509f215b2713ce27100e3e4a7dcc68b1f7140fe36486cb1a1540f63bb818b00663e7a72cc7791cb2371a7dcc5b11f713c3e18e8f0ea07709f468280f9064606ec81cc1131ed940de19483271a0940d63bb839f02063d3e7a787cb1e3940ce0c3818b1a1139b673687809d2701a474950318eee00cc0c58f4ca05f1ddc12180f71e3940b63c187250d1e3cba815c02b02a63da2814c5e10c9d409e333877ca04b2da45bf4d4d96b62cbc6a65023960e2c6a810cecd15ed3f0e56d8af69f972b6c5784d9b956a2b2a6cbca8b153d3b3e5458aa49da33b447674d9d93de280a6aec9ef14113bce7e089d89f9b270c4ec4fcf9386277a6c1cd83136534ee69d898e9fa725d44c74fd79a7626227ecc97513113f6e7ea8b931fb62df27eace5d1fb62e0272ece5d1faa3f645ae4e5d9cba2daa7eacfd51a9a3f5c5984fd59fa23f5458e4fd19fa23f4c5844fd19d9a3f445794ecd9d9a3f3c56e4ecd9d9a3f345664ecd9d9a3bcc55b4ecd9d9a35745504ecd9d9a36746cb8d9b14a93b367668a8c9b3b3f246ce8fcb14353f267e38fc914093f1e7e28fc713e13f167e08fc513b53f067e08fc313893f066c18fc11369360e6c58d83133d362e69d8d8b131534ee6c98d3b12ed407e60f8c1d1a1a011c6f08026a03b1c2422c501b8eb2115a72fc7570b753b2e3ab851e9a87098403e4d7d877e0ef26c4cd891af93b166c489031d8a350c48c4d939b12364c76589049c7b38f472f4fe19fc2397a7f2ce3d1fc940667f08fe4a02f2e345cf501597162e7a809cb8d173940465c58b9ca01f2d8c5bb500d96c62dd2805cb251a65402657f8b14a00f2bf458a500595fe2c4a801cafd162540065698ae89fff2aac5604ffd955a2b027fdcaad15853fe66c28a969ab3283c6ac4ff7942235627fac9e713f53fce4f289fa9fe3279c4fe4fef9376273a7f6c9bd13a13b5676a89aa9fd73b544d44d7d9206364a6c4cd891afa23726c4c8d911dd368e5f98da29b0f2fc46d14d9197e62fda6cccbf117ed3fa67f489929a7f3fa44c84ed59fd23b544ca4d959b2a25e27f4cfe91a7e36646c88d871b1225027f4cd9512f93f9e6ca897a9b472fd46d14e0b97ce382a72fcbd71cbd3f965ea8e5e9e132f4c7844fe397a23c2271ecbad1c793f865d58e3c9da72ea47694fdf974e3b4a6bbcba51aed3f765d18d769fb72d9c72ecfd916b134ce59b8d329af32cd46bc4d1f9666347c72e8b409a3f347c5a74fd99fae3f645968e5d16793f6668f8b4a9faf2c647eacb051fa72bbc7e8cad91f9f2b247e6cab31de72a746aececd1511361652d8d849b1b29646c64d8f94ae363a767ca531b2d3b366cd8ecd1d9e29446ae8a609d9f3b3c5374ecd9d9a29f26acca211ab1368650f8da09b3f28746cf4ed1943236726cdcfcb1b363b4450b8ef3144d3b467688a349f9728047e4c9ed1f8f275c7e2c9c11f8726c47e0c99b1b07261c6c5cd3b12e5364e48b8ec49a77350c69d8d931b1624e448a8d829a7734ec4b24d4392023b2e46c88ea9af721c46bd4d4590de35ea6d1cda31a8a3b2c6004d459a8a30226d1cda31a863b2c5ff4d439a8a301a71ece3d1782350c5db4e3d9c7a2f2a769ced3177e350c5da4ed39c7a2f226bbcd77177a350c5d94d779c7a2f1a699cd331cba2d12699cd1f16a535e66bc8e5d168535e668f8b509a9b353472e8b3e9a9b347c5a64d859b0a35346ae8a689a9b3b3c53b4d859d9a2a126c6cd8d1b0a35745334d859d9e29d26c6cecd1505363e6c78d8d1aba29926c6cecf14e5363e7668a809b2f365c6c78d5d14c5363e7678a709b2f3b3453f4d599ab2365c7798a2e9b2f3b4451e4da19b42365c7798a2c9b2f3b4451d4d9f9b3e365c7798a2a9b2f3b4451c4d9d9b3a365c7798a289b2f3b4451b4d959b2a365c6c3893d1b1d365669d89689d8b3b146ca8d8d1b0a24ea762cd3b12cd35ee6bd8ec51a9a35e46998d771da53efe5958b290cce1df270ece1d061e1dd2735c4850eea37a423e8e6a9dc30fbc1fb8ee09d3710042018e9b0f013a06740877a9f7b34440a5811301e13eee11b810303993ee668985d90b8216b27dbcd0f00d201927dacd11062e03e40784fb39a1e024403b80649cf71ddc37984df0a193ad66878eb49c7f344471f4e939a1e3a4a74ece9d0f053a0e3bd810d1d0539f636286c71cfa39ea7d8cd1304fa0c5413b4faf9a22052408a80f09f5b1cfc3c087430e8a376c3bd4df79a1e37da7d5cedb0b413ea611c8dcc9f4f14ac6b04fa589421ffc2534fa384521f341164fa19a320dc4087818701fe04ca7cfc77702be1ef40b04e4d8f060f943ec83de9a5734ac7264ce999d21dfa7cecd17011d3e6e1f187829f330f943c14f9786ba1e027cac54f0ef53e4e2a8877a9f2315343bd4f8f8a1e1dda7c6cd130b593e2e35d87809f131b0c3c04f878d7a1e027c2cd230ea93e0e68d85cc9f031ae43c04f7f8d821e02692cd25082d3df668b84929ef7189c3be4f798c761dfa7bbc6350efd3dd631e877e9ee7188c3be4f719a2609da7b7c6250ef93db668880f09ed7343c0324f699a1a009a7b3c17f0ef13d9668d829e9ec70d7c3c04f6186ce1e027afc3650f013d761b187809eb734640994f599a420f1a7abc17b0ef13d560b287769ea7057c3bb4f519a2a01727a7c15b0eed))) (q (ReplayFast.packedGroup 6 0x341c2ef864ea31711b4292917ca0e304fc0a18d049b5f36bc8384c53838e314c0e651898ef6274c77d918793ba27ca8c2c02f2307062c0b350c1a1821df273fc1f31cfd460630086051a0d45fe2ef86010ca145f630284831e493bde4f489eb1dee15943c74d3d81a6035469e8db29de327e477889d313b945ee11787b5044d45e60db81b91e693a7639f8e9ca2ef387472d8f12a2eb02747b450e98bee43a28b9cd051d1e3da28b8cec519aa342a8b7c5f71c8b19943284eb7971e2e4475b8e449ab70a2c6ad514ba29637aa744c3971d113a561cb8e94a2db19943be516b8122024c682514986e60e0c3c08d090da645228b4c3030f19459e8918b70a2cb0ebc6ab4e639cc619442eb8e08a2c7045c69b516188ea342a8afc3831a113d7e3c083ab1ebd457679587b31e59456e6f48f38a2b314dc8abc7430e3545560258e22a1e3387433d90f10ee9454e0208d2aa2a315dc23b849e9d2b41140188e949acf19546b38e8ca29f14b4394871aa27b44f43bc514d806a3c728a5c6470efd3a261518e88a29334546854d6d8b863e327a3c77b1e861ebc7a34e259c4a35b28a3c04b0ee9451612181c6a28719a4328514181f60d0a814c64f2052177c704513f8b7e395a89ec03f2277096c6ab4de3888e378a89cc6890e7e1c6a626cd5f189a3caa89bc78322321dfc3018f30a26b1d0479a4ea1896a3a82899c6690ca531ae0e38c6b039544c606980d50f1944be079810b1ed944b63bb84dd0de63cfa895c777020600b40a18f1c9c0f1e0c3a08e069ee70fbc8574f678ef2043c0c38f66a17f1df485f8f729b2b35ec4c287790eee25c48508d95131a268283dcf0320f53f867818fe09fab3efc6a290dd210a35ec7ea500b9f7e402a6a6cd451f7e35327eecf031fb939766bd8d451f7e43748428e5d1709347e7df8d1e9fcf35ec7f34ed1a10a3b426c7d0851b1d3f1e6bd90dd1f8e28226c6d0851b193fe68428ff89a7f35ec69f51299af6365269dd0dd1af634ea7f4cd7b1fd13b3686e90851af63b345784ef39af643747794fc59af643747e24fd7a1ba35ec7eb4fc99af643747e45127a1ba35ec7e38a029b0735ec86e8d829b1735ec86e8d8a9b2735ec86e8d929b1335ec86e8d889f8335ec86e8fc113bd3fbe7f58fee9fdb3fac7f650219af6421486e9020a0333c0c80c4e3d9e0638f27f2cf031fc93b4e7818ed29fbf3c0c7ef500f9a8a403a806cd45201935e67df8d789a673efc5938d32a24b35145af51239a8a2d82890c1171ed9447e1278fa8987f3c7461f8f4aa23b05240a68d04a2373424748827f06894466849877ea22f1e0408c8f42a22b39444fb51138dd61bbc3c74ea38bfa17fc6834f8f8eee3e3c4028ea2a2231ddc01a82432069430633290c0a21f00ac822510d93d208244f5510b85163dd2884c2e700620b02883c7830a6e1d0c79a510588fa395a881c2391f45440648984bd122143fe0a7824d045d43f61278095045943ee86e8d7b130a360a87cc6650ca143de3478f32a1eb0b8c172878ca1e719dc32d50f183ea07cc6f890ef9b4a0a1416f50ed80da3a12875c5d721d3198432850e780d607d40e750e59dfa2af2871c9972142145c3bb4ed59dfa2ae286ccf03171242ac80b8fe51fbe436e7058fe31c42436a870c3ef035639c27f5cd7b1fd643844c190df21b23b52870cd3f1da9437e850896e9a8b2d548248b569af724d40828936a1bb43746bd84491a8943763bb8d45007235ea86dcbf91b4543666ca8fe8a0cf419c3be50d788fe3c9286ac3a90725434e0a781510dc541de04a9076a1a3244c06b89109b9f341c72a84e71b9d433e347871aa19b1e0c30190c6a1971ddc6838edd09aa332a864cf27198e3c8a863c7830e863cc2862c7fd0941430e25c84bb0f1d430623b8e84a17f1ffc72550bd805200ec7b450bb87560e4a85cc14f04aa385a85bc77900921de41d98119029a355a85ac2871ee142ce338877ca1630bac68450af88020f9a856c4851e7142ae5cc8b9b1c1e2de45c150a9932e066c4cc4ec593d215844f54d4b930a3f626c4cd891a963b12853cab9214b2a3c55150a3932e144c4cc50a1932e063c4cc509f8efe36ec7278dc90b7e11ec6854e4f9c9e1dfa69bc7811a6e1f8c7af509d96da2e0a84dc5bf1a1542664df89c6a1233b748484cd593d2158c4f54cd999b233547b75097836606d46825095834e06a468250938e7e101c3c0507986da41e2669cf7519a63ce2848c4d11e91422e2aa908aa11b42343ba508f83323d62846c2551e55422e2ad878ea1132be45875087961e2c82842ca4d0502293a841c2891ee141ae3bf880308fa41aa665cf3f19963d02840c6ed0dee1e3a83fcedd0dc541f65c38b98a0f740647ef8e0b1fc636647108d86a0f30dac3c65077847a39ba83ac5591a1541b68368780a0e7271c4ee507188e23c9274dccd308fa3a6c3bd506f8efe1dd42428f3b19d2335c793506d86d60e947af506b8efe36ec68585bd1ee941a62368f24a0cf36ec68585b31ef541963ba84b508f63c9a831c77d0b6e1cdc742506189023c9282fc66d088e417623b8587093d416e13e8d04a0b315d4826856ca0af3d1c3e28f449ea71ddc7a987bf1ea941560a08d04a0a739f481f905188863e92827c24d0465413627b84f31a0d412e18b83151a094126353878306561a743c0504781ee) (q (ReplayFast.packedGroup 6 0x364e6c98d89220223fa7a4c4fd1e913dfe70c88151efd3b8e13f8ee30f860d2a943c0cf01b646d2758caaf1d622ac2942cd9f13e6281a6e6c2371b994a0e9418f349f6b045c7da4d9fa46e367a768d2371da1368691b8da09fef48dc7fb4d59a46e3562941c80b1e65430e38e90c2a5030fdc799527f849a089a93ec6690ca1455e3019156a4f707840ed8d56a4f304641b452778cf634b293ac66d088e127a6ebc7830bee375a939c77500964232938c7830c063cd2937c5770ad949b634991e0a4d704041b88348a4d33be4576509993ee3bc477d9098a4cf17dc3be4f9d8efe1d2c2418f9ca4cb265c28c8998a16339444f95025972a2e5c73b8b65204945265c78b910daa45226a3caaf1562351c85852638e4a44e2833ccbb197e419a71cc6611c7149862b8857d0f1d497e0fe8f429a93493c6a45251a4a21df292ecd1b1a15496e03580baa4b31dec1278f4518ca3b2290ec77f1b76487423e8dc8a4af02543ba525583e60732929cc6d069549468b08dbca43f1df4320921ea36f01d48db4e139b4a384a71cc6771c71493e0fb81f10f19479e3bf91e70bb63592926cd191b4939d603a91bca3cf1dfc8f383d107b61df463e8c810cca47043ba8da90ef21dec12d804b20ae3a0c73a524b8bc24862924c5311ac1491e2f08e08a47b1dec0f981111e8d491616f87a705b5321629785311a0d479e3be877f23ce1d0c3038c850bc2485438d8df71aa532168b7877ca4870ecc02582d4a2d30c148b451e78efa1dfc6fb877d0efe181c8f3877507921c943868d1307aa0f6c387924307a231ec63e8c81190a4914082923d1a0e17848b751e78efe19ec24286550c2a479a91ed23d1e9149062738f48a48b0d0c1d0923f248943a62ea90e8a48b48ec3328da91aaa0b52921c77f24861dd46fb8edd248a1ddc3db82372481491676e8d7f0eee1de411b8fa29bb7376c3c052438efe1d0c90c867b090a1b6c90a865523ce185438d5241a48205443bc5241845e37dc6bf4df58bb637d291fd20f070e1b9a91ecd3109ce1de43c083b31f2d48ee2ed8d629bb70ecc6ed521b8f061a3c90d5239897e131471b5237942a445c5094fe99fd226144c65149971e45245c852358d961df481f84751b7948ce3bb8575225948c61cb827d0575376e3c084011bb548be0c681890f1948b62378f249f3b1dfc79c881d1eed315662b8c5518963e72915c6e910121b82914ced923a63db271dce3b0455391669a8e449be737cc327504f833e413a913c2391d1e08a2706c6491c1948960e68c5318de3692911cd551aad4886306877ea43f16d485f521d8efe36ec68585bf1ee9486e2fb8ff0a433180c33d864ea42f27a410289eaa42b177c2f08e049fe31c94891507f8de641fa7facff51fe227a44f589e113aa1f6c4e9500f8bc21b8a6c7c239035608ca891c7831e5e203c7994faf81f63eba878c67721e13bb677687809a6734cc891500d9a6640326cfcd9f1b1d34fe69f89a49fd33fa44d35123a246403a6c2d12316e536366c690851b0a2a62909cd8d152948466c68a929af32c8c6bc4d5188923542907c3b90ef148363bf874f080e1dea88bc2450b1e1dda85acc25216936be6598dae99631e0c0d69134996b32d46585137880244da849c7430ef61cfc8499116a1ef43dc3c1520b8a5611c47925047826a411a815c2a92055473665b91cca0c318148305149870a4522904c52909aa13cc7a44fb98bea3ee2871d0e313313f4e7f38fd29bef11bc2418df6a40f199432a4f0d8eea01d478651b18baa47fc8d852059a2234128e7c525239d387e70f8e7d0b06128a901c5e10bbe341a900c73f1e65465e3ba8255232d47fe1ce839b0f1947f63948f30a3f71d0c79851f98a5a3cba8fbc09b1ed53926724877ea3eb2c846bc51f3880e3cca6ecc7830d4a37628f8d0490d2e3ca28f7c14d1ed301247b451ed8f0617846a98f34a16b40dc85a51e9a3d21e0a8f5c68f0e4a3cca8f4c5ef0e52149c86351e78efe17bc3a18f3aa3b717bc8ed51e5888e112415d51e38eee110489651e189b23d228efc6970f0546963c086c90b7e3e1a658ccb10bda170c8d251dd8e6a3cf28e8c74b23a21e028edcd5323b547660d591d8a3b71ca48eb51d98472072a8ebc52722ad47568e68d06a3a70c841918d04a3a31d3c3a18e4d06261e0a8e7c47122f947366598caf0a46373a6d3c6651b4d472e04d809d1a09402e805900ca39339dc3c051c78efe3be43be51c5809a1de28e1c67b0ca947068ce877f0efa19ec8dfc6650ca946f63ba8f0d0f4e38c2625cc4b189e072a68fcb0b224b449458f8d1ea0af30c4614877b1cfe01d482b51bb932e399c4cc51b9932e06744cc4c5981b612f43ba4e298eea012c7144c5598aa31640e54c5798a2315c0e551b7986230a43bd824f1d0146d625187fb094946ce27c857b235e15b28d8c5e321ea0b0a78ac9971332428c78a51af8a6a14cc68351ad9226244406d91010ee9464e6289192a3571ccc79e508795f2421c6bc51a98bb6193a8d3ce0f1c6e1e028d2cea50b623e328d1cd312085468655787e71561408e8118d4ca33f193c8cec6070efd466e2ef8d7e9ccb450c2eb8e64a33339dc5c18b6516d9465e0258f2ca32b012c3bc519398ae07228b2c779029e45928c8c6650cb53d2e3bb8f550f4a3d2a8c7c78106e2044469b518da302) (ReplayFast.packedGroup 6 0x1e0c3c093070d9a474c9a8538d8cc2175432c538b8cf619526a2c6651a894e267ef8f08a70f1ddc01a823d043e195469692c7204e178c6d282c0a70b01a48e94f838b7e16d47c15383a22e3d4a9c0cabb25bd4dfe824831323f14af63bb823d027e4af29bbd37713e54cae853932a9c43244c07089109e1338f47ee8e0b1e1236447108da2a6fb369477752cf813a4b3a9bdc911261f038c9875379a45a341a9bbcefb13a94dd634386e69b3b36747684ebf971e2e4471b838507063afa9b9c09b013a472c07c9228a56700cc95952ab826a4aaa9b8c25b1e554c5601682bea56344946c28b872562405c5b68b651cee4c529b7cd85170d35ce8e28d729b3b4cd46ce52ff8a464bfa9b6c3470fde0d029b5ca8715363bf46cd4cc99992127a88fc095223d4da64b88777268b1de44c290a126894d9e551934ea6cb093c6e65363a58a39444f953618cc2175432852bb8eee00d495d535f805e3d529aeca0b1b414a4e0819292a6b735fc75286e6a6b3268496d5349a6920aea9abc6e5104e1b829aac13f1f694d4e1fb83409fe31e0c3478ff0a6a30e7c96a534f95724b7a9a6c7830e5214c4797534b80d636929a4c2c505714d1e177924ea68b3f647295343835e06c468253418492347299fce1d059a19548139308a67b025488f4f6585c23d9299dcc8d1a114ce69808b90a66f394c4e44e858d5e1ab474253359ca63f32999cfdd26633c24710532fa24a2a3c5858aa315ea4cb655c932ba5be2b7a76aced525bd4ca63bb8237026e3d2a8b8cfdb1a3645c2993c0fd1b494b164e492c4a2571ddc11b912aa64b346c7615317a2ce2f3c98b52c593a646244ee92c4a6472bd468f53218e82485498fc7250e354c765038d9ea637394c4e489dc9ed7019c7b5531980660b9c15f5317970e4c565cc8fe59fbe3f92989c7830d2e1d0490a8eaca6231e0c6428dd6a61f03943c64e2ba0921a5c715530d833e0fcc0fb8fbaa617429c96f530985861e94160530787de040c1cf91d306854c16824868726070e7c965507ba022459c83ed07d20f54c061c183851a114bfe27391e0a0570114049902aa55706ec955501ba036113a80fc02b203d4bf633b85db0cb145061f79140a5f71cd4398878ea4171204905514f8d2e1cfc8a74d9b9b2e366a6b6c5af1ad94be629185251a0d4bde65c877f1b7611ec717515da2ba1dd28fcc7830e5247e297ac0751a1132c60d5819f19621dea979c7810e824b4a7b6c0fb1ed94bc6901916ea5df09343bd4cdf8eee111c37c8cdea20b1dfc3229104a5db14d49734cdb8f021ddc36584db1efe336c6a752eb875e1de2664ccc90945429e54d8a871dfa429a974c665093d4b9e241922ca5cb36ec23a8e8aa0c711dc83152638bde498a76aca9b15222a8c76a4d278cfe349a879c5eb21e54b8e90f9250a5c316c47425119a23210047994d77a22e15ec9634fdb93d24abc4f54fbf80ea3aaa6a2d2030cf6196a86ccd171a153d6e0888f5a9fa31b747974cd999d633646854d7b8d9e1b443c752d38f024b4c68350c18b62430286ec5eb0cee195a812c78116f22e0c8124fe39fc63882842c78307d20fec7cd4d4d87d20fac3c652378bd619ec90352a787ee1c941a1519da33a235c95392371a9a421486e8d7b1fa22c6a958d2b121b143ee95388d721f541ee958907a9fab4a9c46b919d246e3f52781d19d254e235c91b8f031af635147df908521ba3f6c6bb4e5da33a4a9c46b92371cb9366e8ce8d9a9f8f235c9538fc6a00346748004e2da33a38b269dc8d71a753b368ce88d7254e48dc7664ef391ae4a9c7794fc591ae4a9c7e24fd791ae3f5a7e4c8d7254e3f22893c8d7254e449a6c1c8d7254e360a6c5c8d71b15362646b8d889ca74a9c7294fc1a54e235c7e04fefa54e3fba7f5d2a71fd626ec4e85021a33a4a9c46b92372041382e9588e0a9c434ac471052dfa33a2b3a96ed2a713714b6e95389b6a5b34674568529787ee0fbc79752d7a5ae4a5c16152d78cda112c24f50638cda418a879c5db21e54b5608183ef06994b4e72a84e71f013e663c18f990fae3ca294bd0b3252d41d62ab9074a5a3199432852cf805a407a966c0751e594b2e08183ef0685436e0848f6ca1e719948794fe5a5623f9486d52c99ca2274a963c77701fa3d2c63781cca58b27d44df8fcca5871bcc27c86e2a29b0e84379914d0eed40b63c185f720594b066ae8d9ea57b1ddc01a92bca57f1f9415c52bd8eee03e495dc39f1e394ae637986e6a56f1bc434786e2a56b165c2909040986f30dc6208e42a5670e7c15c51a1a3422a6a958c77f25621e045f0874d17c54ac65f0920d17c54676562919d158d3fb695389b91fd93bc64f18ef0a55f08241028d08a55b04f43bc52ab81f240e2954c77d0bd619947b752a7935a06b44d751158ef627544f09114a54b0d2c3e18346a547038479652a19cfe3c1294fd167170d4a762ec85dd1a0d41560a39054a53736747684e899a1200c47445299889200e43bb52978072127a94ac9bf1ca2271c8c3529387de0732948c24f028a08f404a84130465439e081824321cd4a3e2f7877e9e9b40cc07f8f4c9eef1dfc72b88231eed3e3668391811f193ef607d8fbc9d473a8c3be528d9cfe3aaa6c9c8d71b2542c64e489dd21614a2e9088aa69d671df433684771d654a26294852b1a0d44066d2820121e9)))) (q (q (ReplayFast.packedGroup 6 0x4cfa779cfc91de63bec94d53b3830e3d2a9d8c3b30ef14ebe20985f70f054c561529314a75b121479d536795363bf49b34f9f9bee3e7a913d095244d36466c88da2a7573cec4098e56a75315dc2b64f2388fe3c8a9bdd37b122535e65858d789d8b3b1476153a7a4262a9a75ed2eb1d794e96181924e9f6706f47d953a3922639a44884d87846e071a6cccd991b0d46268c4931ca7431fc4794539f9b123f629cecaa727372af496e539995d63f2a9cbcd89207b48dc47f4f498d2614cc26984e11e9149be290926ea27f04dc89f4ebda67e0ecc3bc52d596de2e0c5cd8fdf1c7a36446d193311fba383c5ca4e6588de3992876d0ed038d4d260208f50a6c726fc4e38fcf26c54b5e57d8b0e9e132e547844fc9937e3f1494d92c9224d3f960de8db6a5bf01d48ae50a78cf619526cfc6451ef14d1e92782f5268d440688081ff21e93a0661880751d0136de3bd825b1b6d35766dd8e8aa4a332f465c92509f7f151c2a2533b8e86433a7cfd1db0bc243e26c6d21522ad48a68e592370ee94db656f936d16d9309e6138c2324513ebe18b81a71f5d3fde7fb8d8c9ab335646c64ff99fee3fe2800cd591ff136467058d909b33382c6cc52d9a5b24002962d2d915c94b7696c8ae29a7f34fc96e4fe99fd24b726d0ca0d1b414b6e4d192da9d2f445c74b52e78be24b9a948c1b72521451e33b8e1d0cf6451c16c4daf995a36ba85acc2121694b362c592cca5570c8c95552ff8d1a4bfa80fc093203d418e831877ca47f0e8491f4d51820a3542821c5330d1a139c8214d71a38a35c29bbd377258942c685892c4a59f050c9674e99805e03440c5803f1ea14db68928fc316154cfe9b0933e992f325464b936ca2a71dd406891529e3b06c4990c069038d3a160348fb29d8313147725067893a419c7604d7b9af62e42670c04101c2357a7bfc78109c63dfc6708f48a2bf0fbc7944d95961e2bac57c4fed85063dc26facdb31abd4cfe3bb933f0f021a5c9828782a67f1e0499f877f0f061cfc6fa8ead0a7a14fc90192d0a67f3c6c99f4f118eee04d48174f6b80e63daa986c66f23553b4609c81351a09449e8938ed0a67f4cfc8888778996b32d46bf5339a6722e3a966c66f23b931663ba8c5925994cfe3bc87a91bea1dfc3bb920f25a248dc2f185df0bc2369c99f930d073e4c6478887771bea2c5c3bf923725a2178c2ef85e10ef24c344df8fed241e1b9c33287a91b2a1dec09b81a50eea096c3c0877722be1aac7bf8d311bfa055c0aa83ef038e34a4742515f8eee08dc81a4f1182060fbc1a08f11027205dc0ba93071a1e06c4901915f0ef63bd47968eab232607cc73f8da526413c463bb839f07de040c1a093190eea1ea49078f1107de1ddc08187810e964bb411b92d31e3a3a646ad802d05ba4c1c6d281b118a53c463bd825b1e2206947cf802d260e3bd479691931b4a4cea8afc1030f0208dc2738eff18a6457c7bf4f9f8ef6096c3bb9319057e3e7c1708da502de39fc7df4d958bc2177c3c092ed235e480c92084e70d523dfa7f6ca9b1dfa2a1c4b891291fd23fb496e8d9525b627347fa88e91b264da44e48ef11fee3fe47ff8fcf26c628346d09211154e2af496c900111fe1dd43bc83a7076e1ea44c28777214237d45bc87810efe3be45d092ad1afe343c23792ed0ef6275412d8f111ca206947e68d5d1b3e429c96f8ae5200a2bac57c8b0f23ea34cc7f288e912e21ddc6c29125073e040c5858af515c24dac7688fc9235a08dc2b38da525ae3c727f2cb87202e3f94983839f005a4c6481a9349057e3e7c64f8da5268e05bc7df4fe59cee4e1c5cc8bcf1fc94c36332877722a200e411b9034a527176c3704f438a4215b2627cec9189e3d0a6e6d2d7057d39e64f992c09c6f2e3c5c886d1172238dc91c86cf1cf14dde9bb90b0a68f4d1c73f4e1f95d62bd27c1cdbb207e3e0c68553879c12498a873c105038d3f1e7e38d9ea23f31346d251798cf619529c7d03f1f1137d66fa938ea03b40742d24df58baa19b4328538f8eee1de409b87810efe4e3c1268df5047a45e43bb8df5006a1de43bf90770eea19ec32a9027073e4d228bcc7830e7e1a5c8bc911f1e6645ec118877507ee1ca433d90e7270d37d63bc938f0eee04dc3c0877f246e19943ba8df50f02387c98287769c3f4e3c0db877f246e1dd43328779049a1ddc09b8e1f046e373489f809d0136369c650840f2726194470e85e30f524a4c986839f23a607cc0fa81f121ea4c6499d92d49beb1e0c39f86971bea45e475e8f3307ee1ca43d4839f1f7640f40f981f51cfe040c6d2916f0682178c6d49321991a0b7299dd33b05b9387e3bc938f049a1ddc09b8dcd0eee1dfc91b877501361de409b92cf1c3e4c1a667cda51a120a0c16e4e1f8efe19946d386790ce611dc3c0920f1c3e333c7c4862d1d15333e3158e8aa71f1de43c0877f0eee1dec9c78137246e1dd49678ccf0cca08dc34b86511cde4c8404d9306999f4c4c8b7538f8f061ddc3c09305271d46a633b91a8a71f1dec3bc877f246e1dd433287830f021d2c3bb8137241e4b3c11b8e6f0ca2026c6d39307271e3dfc7c484e70c56480c9738ccf1d1544fe11b81ab045d41d63a590751b7644fa83ed01120f94e4633686f527214b2e8e992caa72b394c7e752f7997a4bda9c9c6770bb6193a70fce1f0dde4e462c591dca71f) (q (ReplayFast.packedGroup 6 0x17bc3bf53afa8121e0c9ee87290a5a0ebc0a7839707264ebc7e892d0a82f3a44a09c2851ec14f76a04878327ba0ebc2fb94130eea012c12a941720920c74188831f0fda1e0478c8de31e321dec3ba87830bee45ac3bf90eb1cea1cfc7778da51d5a3ccc08081f3035a44026f1c57b0cca3c6c9f88de305aa45543bf877b05ce39fc17187810f061dd412a804b0bee0ebc74e873f28063ab41fb81ad1e5a1dec0808dd527860d02796cda51e5a38941844f2d87ee19943ba8c5900ea3e9479691e518ae327c18354178efe5024a0b878322de17dc3c185df248e3a9a9e1c07727865012875c7830efe1cfc2fb90eb0cc245dc71c8e6305aa45749df93f91ab637a485f8f24a82f1dfca0b85db1ac5505ea0b877f0f023ef4a04878328261dd412a804b0bee4f741d786650caa4fc48a38de305aa0a1c1cb82e71bba4a9474892291899505ea0487830ef614dc2fb877f0e8645bc6fb91eca82b04041b88344a82748dc3bf4deb87e637aa62ad3c118a950460809405068145160819144a7f31e0c6e293f8a81f17ac3bf540d993e4792732c4f709e634d47324d678bf6359aa05c0fb1ce150260a7831b075e104c1cb8392a80f1dd46d98d0900e646f2929d25306853dae7b58d049bc7378c8aa540598e2319c0c24f6ba68645ac7b5512f85b2378e64482d49ccb39946f14d0da1261dfa755cd5b0bce0b529f0cedb27c14d2e080934a9e87165c7a14ddd80961e0c3928e9d23f61e043bd8119050e39fca0186951bba06b47048eab1a1a01dc03a8d05278641248974ddd8f063cc40a78ddca8071e0c7978f33035a424aa00c0491a094ffe6d58ec89bf7184c6fd53fd850e3eb29f7ce2d20054c3637d930ca7ef11bc8da53f59d0636929f9c2e51ddd3d163bd81a507f63d12837ce1d1a593d160fb8f44a7bf0b8417393dea193432483753fba1464994685502b8aea13747a04d1d82d23472880c3f71ce14f7e9ef91009c9f356c74651eb8b223b92882c77f0e96441285fc6191cad44be897924d850a34229eec2a327b9375e3c1852d1bad3dee3c1852d0e524efa62ace7f18aa34229ddc77518b24eea7afc1d303b207329fcc73f1d593ef60d08fbca7d315ec2b651fb8f0614dc8fd53dda7ba1e0c3bf85ef05020ebc9f493f90af609fc7af904906220cc419991f90f021cfc75681ad1ef648dc3bf4f7b8eea012c12d86651b4e4fc48a382e71cfe0724694849f1ef6128c221924d1b753d7e13e87e104fe4fa49ee87830efe0a047af90bf246e1dfa85fd0bf0a7a14fc9788782a17f1e0c2f78ea70f0617bc3c090bf0eea096c02583f724d63ebc8e5923b1b4e38746268df0a17f42fc798862d1b4d3d7e3c185ef06723a743c081191ebe48348f54e9f832634226dac25b1b694fe69f493dd0f061dfc2f793f90e7e47f413f827d1d3e412418f833106663ccc75681ad278239c473f80431c9e1dd4815916b1b66470c6824e9fa7ba1dfc9fc93e904fa09fc3c185ef0e7e47f474f8fbd27f64f743bf87830bde4fe433d93f2a7f71dd4025825b205645ac68280771c6a03446d98e7f2782375429b8ee0a38701dc71a4e4f875e1dfc0d68e711cfe010c9e081f51b4a4f4c39f85ef1c9e18548e153f38f0640a47534e9f835a3a9a648c04305b14fe63c0831127d24fe43ba825b00964f743c187810efe17bc1d78c910a5a1ca48fe91371f5a4f2496f91471fa234b2648c3af27d232449fc87752056096c02593dd0f061e0408c877f0bde09f474f8fbd22d6341403b8e351b6607cc9e090931d560fdc29b8f30a7f34f743c1877f0bde19ec69693f90fc209fc3c0831127ba1e0c3bf85ef0cf619548138d2d27e64fa408c93fb0f020c4408c83390e4a4fd47af81ad226d4fee9fd8781062204641d783f70c2a49ac744806b03ea4fdc9f78f5f241a442a9fdd3fb0f021e0c36e9118a7f74f2469b8e89066a01ac0fa93f6a7f31e0c29687291fa14fde19b823903894fd619e833f278239c40fa8e88a7e74f743c1877f0bde0ebc15a914727194fc670e8654a3fb1e0c29691fc9d3b1e0c2f78e9c9923324464393eea3d747ac3c153ef8f0204647ae53e9a7ba1e0c3bf85ef0ef64fa496853ed9d4e1e029f5c0af18d54fa636e9106984f03d40838c26a49b316492653e7a53a358a9f2c67b1e254f8e23b8de2a787054c9e153dd8546104c9ee53e19a62355a9efc207040634229eec31b075e1f840a78392a08f06bc8234f5983223d629edcd4b27b3437c9ac52df8eea0b1c96f8da49f1f043c0c24ccd88863e946668f8ea0a7414c73e847523693e467c88f95101a1dea7dbc1b11f6d4f5e901865a991f321c64782da98ab01ac62a53d589023ce29e9cd5b0b8a0b6a9e8cd5b1c254f3e3bd840102323b2293cc40124f14f366438c8f1d19461e4e3918726393b7e1cc8ede9a973f4c6a592da9a5f165c6974df58eea318c6fa4d8f882602546c74e758eea033c73a53c9a7921e029e5cc87191e0b5a9e4c10f06e234da9e0c1f327814f1e6438c8f24894f1633a8dbea787052c68253c1820239c26c7c14f04aa363a9dfcf31105a3cba9dec9f31b413efe39b84d91f7e49b26b9d0490dc138667c488071c314e76908939ca037406c6b953bb81c23422713ce270ef54ed60b88d5ea7634ec49da85eb0efd3ace40e8eb2a7732af496c53b7a5363bec7e453b5a5d6) (ReplayFast.packedGroup 6 0x40e43bc513da452479c13e8f7307ce420c7b88fed0f02483434b871b0e461c7c89e920d0eea1de40258d511a62074c0ef8f811e0a465c9078d29250e316a6a8ceeb1aae399c91f82c91aa20afa89ec69709f207349538f5f1cfe48fc89e50af843a088411294570efe0fbc8a78781215e479c8909228a4c71dfc931821d0442515c10c821528be1dd411285eb26c20e7c6d38e1d24765154a31827d1b9a17ac9b0923b073e09f498c86650aee3ab48a892990ef20e7c3ba804b287a4c0a6e6d02507de040c8af81f503e6071c63e8da51a5249146e6857b1d79518e91492ab0ef14c0e62c8ccea4c70884a2b945f0eea026c04e945924c6088410e8fb52452479c7d852638f02498c981903b0ef1518613d8feca24303ec890545fa46e1dfaa2cd45922dd460e0199182a8bb1e0c34b9200a8b70a1c8e554578efe1e0c33285f728ae1dd48b794590caa387464f93dd0f023b9e11082190ef2012c1d993c31aae0a1c7739228a8b314fc29e9202a8af48dc3bf5455a8aa17ac3bf5455812a1dd433290a70efd3bb63bd81191dd9436e07a90da9a73178469c4d3d9a7a0ddc1bd9130a56f175495b5017a02e4b52817d02f0eed514e5bc835b16f535b634c8d6ca8a31754a274dfd8ef2012c1db8f56a8871de412f94429ed302640158f689dd71de477587a91bf9513e27c8f2ca89b512c76e94490bc23cb2a25c6990bbe1ba2a24cedd1caa1b9aa23c78307fe1e0c20881b71f3551163ba84850cf6165c79350d9a14643648544ea39a523a8c79254438ef20edc025830d05b236946388c671ead4c462ef85e12621386670c87809a4b08fc69254418d1e51029d5d3ab0efd4e362f5938ca8831c9c79b543f9aa61e0aa1ec18701fe059a9ddc91327762442958c77f15d63be4958543b8f021004189918ea1df43bc68450938efe424c79c54398e7e48044058f349d5334c48b25399a24a4e6458652ef8ef234c427292ef1aad43f687e87cf26794c7e3a1931ea7431e0c9d08ea8a63f17bc347931ea86f3b943be5435814a23a2a19d2391af541363bb904d1e7d42f685e8d049bff1e0c6ff8ea6a82b49ac3f09414a2bf457c3c1520da41a1e043a6877e99ab394466a877aa04b0fbc0d58fba9dc30fbc77087829a7f34fc4cb8fe9225225c44b787d11331309e3be877f0c8e0bfa7e0c77d0efe17cc17d4d6fa53235ba7dfc5231f7d41d683a877ea77712f49dd52df85964b7a666cccd0eed35162f58d449ee706947b95091996642427b4cc211ed135de2bb8d769b07360c7e0533b8c064cea712c7031c49307e60f8c269a5f34bc3ba4edf85463b7a96ad2d5204949be2cb926ea4a332fc9284d6d8bda35b28a7c5ef229d3cbe90783baa2430ca40dd91209e6f1e0c79b88251e5d50c638c87829bbb178c6ee4fb185423ec286bc61121ad47e676d91f89d573874755530d8b1a4c32742c1a31d094bb62f892eca41717c49054d819b022c02900d2010f0550be6168c29215150b66198c2f215140be01a902ea8573b6c2cb8ec8a0d318448344f4f9e9e1dda9d7d3af0f0542b63bf874b2159430e39090c2a8531cb4399878ea84f483c373542585ba1ea416f4db19b623dd27b0c7811ec21f247ae501d9f5640746b84ea1997e3a827d0c1f31f4136066c08b029d431dd47508d0b08f63c8262dcc5b18c2369471c509189c24242a11c189032e353aa10cd092066066c6a74d639ac61e0261cc7811a6e1f8c7488eeb1872355aa0fcdb303f644c2796cf2d0dc950763e58f56a83734c46ab51fba3f61e0aa0cc6f3006a1dda9e1c3b300964f0c921528da51a1dea8fdd1fb1052441a6eecd5b0bca0b527decde91b593ec61438fb09ac70a146ed50bf8ef6422c2908e269d8b1c0c2ed922a9d1b387474687a905b940e60cf814901f640e272dce1d1cb6193a718ce311abe1dfc6f48e1d0e86180c79c4e4f9e76393c72b51638f0210048b152b385ce4aca779cef31d8a4a6a86bc53b21ad4fe677c877ea82736cc69e9412a33b4f1c1708eee9d9b3b34811919d277f3be456b54178f02505c6844ddf9a1209fc6ef4fc19f824c72724c77f0cee39228add15b1c61398e58691249c73491416c8041008e34241418d04a2ef48f46f84cd79992335a6e6ceef1b994d1e0f981f5268e0bc417b8d08a48f34246d282852489361e0828d86993f17dc78d5389a4da480a89cc7270c0644e2812cb7916de2e0c8128b9b271138969078d5505aa4f0e3f282d69bdf37bc796c82b0dc54ac696e8af9161e400c8fa8d3315be2bd458592b0a80734146f08f69a23a3da29edcfe70ef226144c693daa203271c88a89e3213144ce2ea91329d5b11dc33284a2a6c71df433285eb255218ac32a52b99a824ae29bbc1930ef13d6e6848e7f1eb53f066c98fe7131a4d644e48fc126ee4d8a875c52b1e49378e37986e29e331e0c1f783131e513f466f48f3aa24f27548934d7b9af62e3a9b8c77500ee4dc29dac17327693a7e0349144a75b1dfc33d93aca153265c4cc877921523a7a8fccde909563caa89ac7830a6e44d29d7c5371e694f763c186031d4d49c63c1873f24e14b263c0904b1cd93f1e3ba8e9120f200fc12580dd1abd43f611c819f21f946ae33191aaa6c7364c7f3898d26b23f647299363137e3f147e392c92581415682a83990725502615194090f064f749d7904923f2))) (q (q (ReplayFast.packedGroup 6 0x4d462fb91bea85734b433285e11a6a1952790d2c32086480a701c6f31c0541562fb90549e3f1dd478f8f211bd250aa6f9c5df1be54dce3bb9373205d41563328654a6cf197c32a4fdd8bc60a8c9ab5009821a061c77552bfa8320e8495f5439a8721e0a872ca9b24262a9c7fd90e51c5a4b7457c90092016404458791f522ce2e1c5cc8fdf1c7a36649988fdd172a2e0c5b6912516164d9c57a537387420e6437351b7a36e1dea9d8c287248531fe63f87789d5315ec9755195a32a3aa2a24c4850cf633a2975c4f90ad942b633d90ac9e97462c6bf93a8a58f199497692032525515e3bc804b0ef2045463fc3b31aad4afe95f8c7ea7ab18149ea522587ee4892773c287248951560c785130eed49c67049270992336941d98c9121dd30fe6d2828505b5498e3a592ed25a5457e6258c57232d4ca66198c2f0eee03f48199328986b0ffc917c3b71dad508ea11922f0f1a06746a74c6998d2073c6328c6f1dd531fe1d094190575351e54d8d471ffd39ce3c1853d24e137fe3c1853f27b94fb6370920f1aad4d9e5479366a527194c4118650a5ff13f497f51e189fe4632902c5db2406333c9024d278e8e166c3808d26a837506c8f05441a8821e0a911d20f24454d9e9b38ade9b9f373c3bf92930f060c8419191cb0eea48dc3be4dd583e63752949c77f2526026c3ba92370ef94a4e3bf8dcf0c064a4c3bf86031b9e19ec925902927da344418b83231bfe1e029f6cdcf0efe180c9f692290ef94a4e3ba809d2096474c3c092931d4d4fb6190831527d94a4e29f853d0ad6373c824809d1e1e4a4c9018e5b1ce5320e2ef85e1251246bc3bd925582024952949c703252539ce04d8221043239cc9078d551aae31748e58c8318fe0b52641cc83186a341295dc77702064aea6e7cdcf0bc61df433286510bd61dfa951c775007e4a8aa28c6f928a1373e6e7877ca1ab0e5c86a51438baa450a992d1ad21464c948544e15a1023852633c3a1072e1b9a630c397075e0e4a634cc6918c23baa638cc7118ce3baaa2fc2bf25323bbc250506188da41826e7c21d044a373ca2f90e926c217ec8af545fa8be1dd4931877b0cca30fca2a810502061ddc27c877f0bd64bb46d492d1240617842998ee71ace1e02a2ac21d044a51541109457042a517c3ba8c3f07de4b1c931877b0cca026c04e8c53038e34a43bc8f4b0af6127c94c844125d63444722920325da1dfa975cd051a2609f49758da50efe0afc6d392ed1b520e848a38ee7241e51243c04f4b8442515c10a945f0eea089496394550cca026c04e8777206a3d2c9d89373253240cc0b78d05093e09fc82a8faf0ace4d443c08c8d19264c1492287032525373ea2a92630ef60854a2f87750ef219948a89299187e40d4220877f0a4219948bf92ed1b9d359e72a9240987f43cc3bf53b18eee0e7c13e9351276230fc6848c8d1926359c7b852c78442515c9638c1f0ef14b1ea2f8775013a026c6828d1324c61dec11094570432515413e92c722de479c2f08fb121061dfc976877925e6012c85752c7813a026c682827d1a32087411082150cca08949638221042a19948a892990ef23d4c2908d130cca11043bf923b25da373a7a9cf530eed4b1e1f7915f02024b1c6bb8eff18d61dfc2fd84f9068a4d446948ccd1ab942be9078c629ea7061c7a94dcf9b9e1e046d48ee6a4c7515410e822128ae0854a2f87750cca026c04e822524c61ddc2bd90af1c223ab48a884411cca1bb437b8ced08ee32cc65b852920b233943bf8da70cf23b946e08731255133b627c84770af619947228d350bbe19549448ced0ada339467b90810efe1cc47af4e65a8be1dd404e809b1cca085410e8221044a5154a2b945f04321dd404e809b24c642bc708877727c64b3427c8a870cca454422084770af63ab48428bcf11d2364c7f38fe91fd625bc6a589cd1fea2c5c47f8d1304fa4a24975856d0efe2bac56a8ba119ca3be491d8da707de2a6c70e86790ce63ca47cd94471dfa31f4200878116f238946bd86e728921a1c9768fa716ca275488a8de90c5e3fe49548fff0e6238b46e090031a42402c83e916723ea2c3c57c92dd157a2a9c9088da121621de487d8e8d235a4dec6d2839d1baa31cc1a54e659a0a40e43bc4f5f8c864aa2708cbcf0eee15ec332877507de37e48af8e11281e511c3bf878115aa3d7c56a810501f604046828d1318fa31ec7324f5f839a071c6298f5f03e634a46b48f6d093e01c46828d7d1a2631f463d92eb09f2195497e8e651c3a14147128da50dce3a3471c8687192e3cba732c77f1df22de43c08aeb11d2364c4b78d4b1fce3fa44e689bf22020fbca078e511fd63fd43bb8665162e23fc3ba8f1b0caa194454d8e1d1cca2a1c77e8ff909f217847128fff1c5a400c93a8443252a4a643ba83a10de6479415f8f0100ea315c8cb8778a52b4bac5d086e728921a1c9768b6513aa402c94a8da124222a9c55e92dd25622be49b38b0f151e47d496091671f9a41f464f90faa4eb1ddc2bd8665093e34a478281f51b4a3a343bc4c9f9c423afa975c39725d60e4a732c7770af6399437c84471e7d42bea2a92630eee15ec10e9457042a42bc1f78c9f24ea399437c84471a52439c79f4c9fa8ae42bc1f7821d0442086410a945f0eea19942fb8655044a026c93187770efe19cc33c8c9f27e251642bd84f9227a) (ReplayFast.packedGroup 6 0x15dc7b8549783ba0794795549586363182a49cd071afe490292fc77b07f6497a85dc14f2175405e6c28b87202d52461d99098a91f08c43e7822ca5eb1dec97a928ca91b4e7c99a52dda7364b748d0d1a11545522e7e6929aa91339fc9468de9212538ce3ba8077009636cc0488e32a90f3da46825485a69e39e4852547d85c251f287ad0f5057d520e170827f057d4e5e38f8e689d2b104c18d83929acf17846b39202a68f4d1c74a4fb38efa34d47454d939b264b6c4c292cc9aaf355c3bc519f89f244443bc4e0d87f60ffc87a4e53806241127ecd395250a4c74975ce5126d142663bc804b04aa318aa39d129281e3f9c4b788fd11d2090c64b4d4ba6b2437c6c45041a66a437c7e65345a41e0ebc3734d9f8efe11ec6cf51658ef209548b24d699b9e08ca815d02b0eed3e0e65f8f829fe71dfc6dd8f76a22b329c88a536993a64cd2723c78d249e391aa3bc3490fc20d12858c77b13aa3944831c9dd277936266c492db130a4e7a759ceb30ef9310e7e99337188625ba759c5b70e6e3acc8314fef9fde42c26accfcf194e3fd4a408d58a40b178c902541b8d1a506aa09d4130f013bb677687809a77503c69d52dd957e4b72962cabf25894b6655f92d89ff72af49625213a4262aa2908d2111ff5393e9088aa89b4327d46d0531d93ea4c7269fcd3f13953fae69f8fea9fd33fa44e54ca79fd227327e7cfe91fd543ee87d8fce9f9b43ec7e64fd3a1f627226c9cd931fa53f9e6c98fe69b1336247e94ca39946329a641c1ad19053d2e2908f4a9d4732b475150758aae41d2702ce050f053ed68388fb498c30a8c63053aba756393a6cbcd970efd431e0d590c6a6eb1c0c9ba4dd59baa1deaa24d4490efd42b6856877e9ed30a947b45091996e42427b9c3131ee544d689a8782a5074a0c3c1513d984244f29eac77f0cf64f526b6c5d31ad942c67fa90b09ab34d746ac50b1a16235629c9c6f90baa1b8aa07cd891fcd4f6e9ed877d281e4e4c3bf4d778ef627547288d76a7b74f6ca3b91291fd24da4a3b91291fd23fcca3b91291fd23fac6b493db268a1ddc95a904127b64d143bb85750a4251dc8948fe911fe36246a59473139a3fe477890991392274c3bc8dcd1b1e1dfc975918b09f242bc4c285990a9615247ec8e53132e2664a1690a324ca42a428d8da51a36342c2398e0d00960ecc62d828502924f0c16d8e1d0bc637848cf80691f6538363c091cd2406513c37b8e0d1efa12549494d69937e272c7fa8ff92202352c6c48d6911fd3fce3bd89d51fe639447fc89f713c227346a5877f272e1df29b4c77511fa36246a59473139a3fe48808ef1222a26fc4e492b526d152063bd89d31df635daa3fc28705b541063bf91e90ef94d169ed947722523fa49a28d8911fe165c29082392752410495692baa68b352ca3989cd1ff23bc49a289c8a8fb09fc77753dba8ee44a47f489ff200251cc6a5877f272e1df27f9c9d50ef63fac7288ff2a8e73fac4e68ff4a8f70e7ca1e51358d2e44d2a3bd4771fce3fa4a3d877b13a651cc7fc93db213327344f09098a8f751ec4b7897128ee3f9c7f48feb27b627347fa8ff9220244544df92b50eea50743bf8781239a4b1c3be547ba8ee3f9c7f48feb13fe40047fa93db139951e681d9306a8ef1dfc9cb877ca8eb14f4978547393a61dec7f58ff31fea3bec4df89caa8630fdc1f79430a76f17bc3bf4c3b987634227e2cfc5276d51c63349292a8df355490787791eae1f2c911546da0ae3242893c1a52781456e6af8e1d22b548be12f830d245d45061919140a76f4edc89353eb9b6602a49f5546b8eea012c9b85469997a32e490e5343984a30749a18e9ea8cf1bb478350bf8b2242fa7eacf511a1131ce6398e709cbb39747ea8b96a8cb50243be5303986230a411c8e7f00d6067c7824dcd8eea02541278e74a8c71dd404a9152a83b1de41d9811918b6096c025941ca24300dc01a8f3e9b2f121433d8f38a173025485c50af8a4215bc8574c43a1421de2863c1ad033e431c3bd4c3b9876310c6955221a4421e0a9c0d34f270246846cb4ed7861a0ec476b4c5b8ef2012c1d9913a9bb71e041438ddaa50f34140169402a27b309489e4d5183624d0c89ec27d260d4d9e3399366a8b30a8c0a78c609f6b425c7da8d049c0b1d0c7028f34a18b431425250e78ac207e43bd51658ef2012c8b251fd8f0617bc8fe4c9f8eee1bcc6a74d57a83a355a960c3551d914ac654d8efd1ffd479613f8d089cb3483c3818d551cb20b543bc82d9191240ca94ac0691d2d4ffe906874327fd49d66828d0f00d2354c94b9144992f04dc6f352fd8d2e32c292dc0cf24b535a63bf92370ef942c6880935ca0131de409b9008a4ff447493f507da0121de2690c5730afe1e3aa23c5c31f193ff63c0828506de3d82823c329208d3fee7fd8ffd23422a9a794c04b075e0b52966cd931fb14f8e08c8c7ea2771de408c913a9ebf34d475e51918bd6464282cc98d26b13c8e3ba8f231a0d4fde33293f699db15042a18f24a51f4a3c88c4e658e7e17bc38d4deb848e09443c64ca7994e493c6f54e4b8efa17ac7254f8b8f023e1c4158f8aa1ab0a8c86a4e118cca43726aec66b252535de4f089f6a2e338848b85133a286208c8994f538baa4a4a95fc6f1257d42be2c8856ca1b3499486c4c1f8cca3dc623b84a8a60b1df481385f70ca9)) (q (ReplayFast.packedGroup 6 0x387402583b327863d9c1428db329354a463c092910ef94bfe790852122721dfc97f8f210a4244e43bf857723164ea409b90af047a453c2cc8d5d24063ba493652ff8f024bfc2bb8cc323164ea409b90af047a480c2cc8d5c9dd334c47744d5da3163574949849b0cbe126469c8ea50dc61bac8a69113211604143978544a56b36cca4e4f21a2721ddc3bf8f210eee4ad43ba804b09f215d489685210efe0ecca53918b2752126c9f0938925253c863c0868723163c82a53c7770aea13e489685210efe462c9d491e3092e3a94a538fbf0ef944e63bf944122721e0473384131dbd399e3bb94090ef944e62bb877f22721dec73392910ef9399e3bf8e6722721dec97f925d00960e6409d82a3075e3d0c6e7877d239e4f9c901919d20de09546fa5291a39e32d289cce6724ba1dfc89c92910f0549763bf877524ba1dfc89c878308261dfc733813b22724f5c3c1525d9a9e1dea733c77728121df28f0cd0f290d4ffe18a904b212e4ffa85fd0bf0ef5353e33d859724de462c6a791e09e9b1ddc1cf94831e9945463329150a47350cc2609238a97723fc4c2939e9e9b3d3468453d99fce26349ec8fd72976399a951d2a31a11428e851926524b946867fd91a125893dc648984c912213a661738e989ae313e437b8f2ca4d70fbc9358dde9c8700fc721549d9b4a52746844f238b2e3c8a663cad52735508e1f79414a4d70fbc935547b847a00d4a3d50e793d6439c4f450eb986630c4758541b985230ac75854418f0614b4a2053d9a7b2364a92ed25d215141ee8fa8bcf20f5407e09c901ea35715e437791aa996b466c65a4edf864a3b7a83acc871d79355e8e2920f1aad3c6e8c091a8a91b1ddc4b790a329194f5e126823d1b9e06dc1194d4b931a352aa4acd231cd152b64ea94ad0ef552ee7e990df266d529e09b814f0eee480c9614daf849a373c11951398a5a44e2661c77f0efa453c6a78665246e50ac2f5865122fe38746619203251236bc6f48dcf24e5353e29484fd2751399e4ee94aaa0c334640c9851ca29f15a48a7501d95ae4e6a96ed34f2589453e8a7877f28e31754a38514f8efe453c3c192dd0bb6359296ed14f0efe4b748f4877ca5bb453c3bf91c525ba1dea9f1d3c9282d4b763c18edb27ba180c3c083b325ba04649f18f571b9e052410d901d0eee13e43c1860326ce166c2c99061214e48648f692030cd61ce426a90811cce353a80ec775203a378488e93b1294e1df280ec77527ba1e0408c87830c06343c9b893ff23da396a8a7d14f0efe43cc3be514fa29e1dfc80e91c5044652ec8a7949527ae1df2a5dc781062652ec3be514fa38a3b6c3bd901d229e3c6c3bf90750ef93c6e78d8687203a525427c86f309ba4b0c6618687268a08943bf8edb238a177c111840f0822506c6e38d07230211b483090eb0eea37a48fc830b1e8a508a78dc77b203a3b6c8e2914f1e36331a8a7c78104464f8a78dc77f21e61df2663c77d0efe41d480e84f9044a1df423b877b0efe3b6c8e285eb0cca331c8bc929322fe19541118f1b229e1dd46b88cc31c3a339422a949b23f231347b88f171cbe3e9c610832104fa03446ba8e55240a0fdc631923f24a552c6393933aa03b40743be54afa74e52baa5ed0a31d85407680e949527ae4074a5e877f238a1e04a5885fb0b2e1dd43328dcf1b5242349e18c49050e3dc496854b18f0240742cb877f25da52c466091db1d0d407680e8137279e0c8480e877b0efe47142f58dcf223a453e91b91bf1c3a4dc29e7c7770efe4f3c8a791c10ef60fbc7cc53cf8ef6407476d87811bb64f3c7b951c18bf613e43bd877f0aee47143328dcf198e470478d92d1237e1dd467285e31986387460f8ead26e2526c8fc929901663dc47d38c7b18fa395415d8e2518cd4f3e3bd81b7223a31249e754bda1e61dfa909ca8f24254076a4a901d297a0c4c9eb8780a97b52f480e949527ae4714a5d877ea7af165c3bf93d7203652c63ba8665296236a4a4c54bda1e61dfa80ed01d0efe41d63328cc70aee48dc78d901b19ca307a9ebc77f0bd64f5a992d337264a3f4a9ebd1cd0b2e1dd43bf92ed08ee3b6c2bb91c50cca373c90193d7198e36a46af944f0ce647e4a5886ed0a0a41d49598544a977165c3ba8edb0cca373c6d48c4d1abe165c3ba8edb0f023ba41d99491278630dc1ac94169d0f06ac78c501d8ef613e43bf85771b9e06dc80e8e869ee31dd4a4d91f929623e9c94c92031a22500a80ec665198e15dc91b8da71e363874672949b01623ab2a4ac413029e5252a56d337295933de99b9394a71f1e04669938ea0c7271c8314f1b8bd63c6c91b8da719ee407296ec1190766355a80dccc12035484e90992dc998b1bfc37686e4a73b3bf49ce54b18cca15dca589150998f331c6628f709adf00d494c92e8a037331480d8d6ea9730d5c1ad8d56a96f373c4ff52b38b32164497d5259836e4962686c77b1cfe343298cd319293e4aca740c77b18523a02a5ac0b501723c1261dcc4d187536763bd89d51ca23672a59c37d254952c606b8c1e9af70fbc62a5239a472469c2638d7aa95f3bf49cd51879ca2461aa56c9dd2957394494254a987fa0fe43c654a78cca4fc26dacdb50ef552968d690a8a94713f437154a18bc63874327549f8bc6409c328549d8316010c7a8549b9b9e38a2a4ccdcf1c51393e5478e4e9ee3) (ReplayFast.packedGroup 6 0x2db468f8af515aa2b7a92ccda51c1a49628eec6630b1247729c6c77d0efe17ac87c4def8df217546f74d598efe50ec97f877520ee1ddc8e68d592316480a6acc77d0efe17ac87c4dd1a5fe1dd412a80951ba152063948697190a39927e8c77504aa38a48de8e1d1fa1374e6e98776a8773bf43be92ff0eea02543c0877f0bd63be457582550472372c0a681491ba2103c2088d8f17422c5c47f940f20ee25bc6c48ca713fe0c4ca1d83ef0ef652046ac935d271a4bfc3ba8255012a1e0411c8dcb029a0524a1d877b07de0c4c3be877f0bd605446e8840f082206ac6c783b323fa012c83b94b1198a3f1ca0385e31a7a46f47b58de51892521c14392c905b63e5c83c93df1a394e365b2938d0bd646a29c6ca9b25623f1c70e94071a7a4e342f185e1237a3dac543928b2772400c8058fb11a1e31248ed8e4c9f63521c56a8fb127360f548434f6b87de05340a4840f082206ac11c83b30eea012c12a8095241a0f2c8ad8fb11ab63dac88e82db00d24f7c9ac8da49a7b1e04189840f0822025405f8d3d07963ec47db911ca80f38743274fc78f020c4c1d991fd0eea012c12a80951c524f0c6268fc701a2034c69e8287050a52a488e940705ca0e6c7ac4cc58eee1bcc26e877f0bd619dc2ed865926ae331433187070bd239246e9cee50b02374c7a0543b8f020c4c1d98ffd2876375a651cd1f26de383c65151fd8eea025418580d51c5141fe901907e9c7b3dd47bb8e1d1c79328e8088ca2a17f2d9485f4ed396ca3b4a6ebce33206d4bfe88892ff28121df297fc77d0efe48dc97f5087a10e43ea97fc77d0efe1dd497f80cf1b9e38a470e8da6a1f72d943c08b7b1c1e43ea97fc7750efe1df42f592ff0f0647a46eb91fd1ef61dec824920d0f0204648368d6127920ecc69b80d11f5a0db491d92df1c3a518a97fc77525fe4dfc1cf8e9928a2178ca3e947b1a1151463be877f0bd64b429bfc77f0efa17ac9b052ff8eea1df497f877f0eee15d4025937f28a2504c12d908b1c3a45746f480771f4e3e442f185e10c9a473c90181b71caa34449048dcf1c523da4a3194871a62034c06a80d723a6481413e81f31e8e0ffc1fd91ff24a6517c1728d4c9f231dfc3be85eb25a1422e3bf8da70ef9473e2f085df239e4752a09d37f0eea012c3bb877d0efe1dec290874b239a373ca098d71289e1bb46968e1d0ce619e4846908b1bd23e447c98cf9256637047728f850d661ac4915537f8f021df497f877f0bd64dfc3ba8dcf1ea2387471480d101a603549f183f907fa47fc9354f518efe369c3be52df8eea096c025938d25be00c47a88195231a0c3418582cf0f1a0c14822518d9922178c3274eeb95be368e803900b15ea44948fa929f202a4d3c6c892db1b02368a713cf911c4e34c476d8eea9ecf0ecc7b34f8fa0663e3c6845107a0920c4c8834e3d9bd249ca809d0131b213b4e76990ab1fbe4b6c71e8d90a417437c82c4d99a2fa480a69dcd8921be34ea98bd089202247d498b50bf96da42fa83dd0032112402c83d4ca3a69e2e646518d98a1f7459c98b4ca39fbe4b6a85fcb651da642ac7ef92db1b3238f671e8e0ba02a459c7078b789b47347c7ef8b6d21553fae5b68ed2a663401c57a900b1fea40448fa9019253e36445cc90139fbe3f8a6c2cd852025459e8b390129da7459c5c4512595f62c42803caf9200d3fd657c8b109f9f3f3c7fa5019979a40627f1cbcd1fc54d3e5e79018a5b72f3c7f14f259a523c92781cf031a7e44a44c692cd25b6271c778935d25164e6c57c8b0f23ea459c5c389dd250a2a3c551934f15be2bd4585912516da2e0c5cd8ed326623fac7fa8ff9242238b4801900b202a38f46d18e0b17f133e667c90bea88f511c68354939caa524a652cca519453a8e6598ea2a8f704dca3d53259b124c9261ac25d186952c629394b0a4b349643bd5491a9221de286ac31121a93f4e7e990fa9ed330747b44fd39b263f4a6b0c7830efe17bc3c0877f23fa4dfc90693e2a6b304040e853e38f020ecc9f14f1983563c6269dcd3b26b1504e8e792029a7b1e0469e83b32826043c69b52919c5a40126edc781064e376a97fd2ff28e21dfa7f2c77b02323f9297fd2ff0ef61dfc94884f909fa13fc3bb877d1ac219ec905918c9ac31dd412d804b283a1e0465a852b1ac237a48ae8e1d28554a463bf92910eea48dc3be50378f0240dc6ed8d04a5231dfc94892370ef94a463bf92ff0ef64a4489c901f0096096c2ef85e125121df433293a91b9e36a48048dcd22a64dc48fc8fa7240944e689c877f28824bfc94885e30bbe17842ed87770de640ac6db87810d0e380c380934528ce15d426e8ccb2512373c919856d19c61df42f591ab1dca39d42558e2e9ceb39d417091471b4d39d6671803700961dec12d8e751f56168c7659061284236cc6d28fd49b6f012c3bd825b02320ecc62d8f5703260ecc3bd84010232096c0db8149029a36dc6278d051b4a3b9a948c77f252244e49ab92ff0ef61dfca208119080215dc94981b7093612548968f1f283a1dea78fc7750cf63c7c1268d56a5231e0494891390d0e378c3bb93570e063cb490792ff0ef61dfc12d8d5528de043412d94192526409c95f877d1a5a41bc33d915d27964ad2948c7750cf634b43be52b580ea4ad297fc77f25fe4a4497f84ff09fa3c8409e877f2316353c78d918d0eea))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc6c4910113fe4d747f78dfb174209540d58b170d2e0fbc4e3874116f22d943018dd3079e0c84191922f239608b470b823b046a350488e8d0f2406359c2739091020a380470e830b1d6e2bac3be8ef9243a3dc49328d8b1fb22b548724e018eea012c7958c4503924f7ca1282d91ab6483c7004dd38c061de490a87810eee1dd48a18a8711d23f9c4df8fe911fe25bc6c4910113fe4d747f78dfb174209540d58b170d2e0fbc4e3874100962de45b28dd323ce0f4491792e70292350488e91cb1a1e3124575877d15aa08b49018d67211a390477c823b046a42440828e1d0616464c90e94691d6e428c7b89156a5cf1dd43bc8dd323ce095470b91cb1a22480c6fb877ca54f4d443be51579b163f648724dd38ef248543c0877503560fbc02583e71ba635048ab8e1d254d455e8ab89d303ae525c10681cd1e0a0414694917d1acd455e4b788e90ef21e0434b8dd3130a4b343bb8dfb1a82519c90a91570c063bf454d8fe7137e3fa447f8d8913fe3fbc7ff910126ba450c543928b27722e8458b83ef138e2de45b293670efa19949738ef926a21c8c38f92f11ace19e48dd93a30f1e42440828ef7272e4ffc7ec858528ee2a447678ed515c24b1496b902123ea3c245c8905128661b4c68a916123694a9e9a8877c9ba71de43ba81ab07de0f9c2ef85e10bc609543c087411c2e3bb46e9903903c6472c911827d21064b4c6fb877c9ba71de43ba87770356095411791170c064d9c70b87810d2e48548ab9143150e27fc6fd8b171ba620241d0877d25ce4bc46b38d11020a472c13e92a69ba725bc4748985259a274c3c08697242a455c2ef85e31dfa2a6c7f389bf1fd223fc6c48fef1ffe44049ae928b27722e843bb89c70ef21dd40258b7916ca1df49738ef91b4e1c8c38f8edd0cf246ec9a294671de64ffc7ec82d91dee4e8c5488ecf1daa2b841739021258a4b5c8288dd29ddb38749a8877c9f1b318c6d282d89bf70c6ca2c5143a286180c3bf4eb58bde480294bcda70bde4a5c7708ef50c623ad277ac6a525e14e5e9cf89bf11d236747e48d8d1226244439193969e6f3fa47e75013872e0a8c13f82e105853bae5bc8b65295e3baa855cb6525ae3f0c8fa8d1f253e2db480a90ab20254ffe47f93ff0ee93c962418f249c0f32cc29c8e0699c3360468f4f0d9e1a3384684534d96f22d948d091c720f54ffe77993fea51f17dc36e90f89e1b1dd406d8f0ca7ff3bf46cd52839c423b0c68d92f4a0a348e48288ebea17f2bac98590be9c37386c3c151e9820a359aa4fd49f0571398e5b290071f96402c73192d5238e408a8b8c77b049e067c6178c31236e1f2497a50bf96ca2b54a578adf200e2bd4805912523ea42fc8e38d1e9b433bf49dc4ef3937e23a496693351de5342e2f591a8a5cb4b9468552eba77a4bac6d05485a90a2b7a65dcfc50efd3bce7798cbb22e1354e6a98e04a6233b0c7e651c99c1e47227e2c60323514b5680a92d4a2e326fc94d91711f8941de3c187430bde3cc2721c18b04aa390a960c3512581425e84b907728721dfa84bd077212e41243be931120ee425c824877d0f0647a43bd877f0bde4a0c126878102323da49ff8775062a0c5ca4387eb07661ca49478f631ab637649a68f37035a3b246f4924b0ca23bd46fd8f8ca3d341dc3be91e90efd378e3478de2a12f425c3bf90770f061df477692491b953bb677692ff1c7a4cf43ba50979ed241dc3c1877f28721e047768119049a0ecc3018e3d250648343a18fad050e425c6278c389ddb41dc3bf877b23d21df2924c48124914ff612a94569c7b41dc3bf877d23d21dec3c185ef1c7a0524a1c878107663ff48d493fd1856010c1738eed204e4e2c719911d1bc251fa776cc2b00620b9c82285e31bc2486471953fda0ee1e0c3bf91e90bde37643bd94390f020ecc0a6872927fa1f3477691370a62480c87c510b9b76442aa1cc7830c061a5ca1c4e3da0ee1e0c3bf86030baa49f2809d019202537367f18d90a7fb1e0c0d6909727fa3cc2769caf51ba54aa61f58d24a8770cfca1d4dd39af23c2694f8b991fbe401468f900b16da36145c18f089e07474c81c4e5d9cba3c0aa0fc0951bcd482e9058d929e8f2e847ef5077a0ee1dfc91b877ca71b053c0a88f2ca08316542ce878ea94b4cd4a5290409ab31dfc2f5878f1dca1cf49d64dd1a122342a651cb7b0f022baca57908923ea34cc56f8af51945372e9258d52a0ef4bfc3ba8255012a41dc11c8dcaa8770cec7775077a5fe1dd483b87772876374420981511bde1df43bf85eb04aa02546ac938d0bc6176c2ef85e129023d1ca0f877f0e8e1ddc26e87370de61a1c8ee94671ba64aa2a0fd41f1c5246f470e8de91da637227a3c77d28761dfc6e892ff271a177c2f094810bb6178c6ac877520ee1ddc20981511bde17ac04a8f470bc64bfc3bd8dcd0efa1dfc6e885eb081e104ca1d8775009641dc3bb809509ba1bcc34386e728ce4d1438091dd1ba638f47e88ddd27a6034c05f92589e8f507c7698fd0a55311dc954541f8eea1dec6e6840f08221f6406980b3015a411417082e51b4a3834a0f810d1e8d3b4e3be877f1df22bac77e8a8727b64bfc4ff88ff0eea41dc4b78d89281e44549ae921115364a2c9dc9003162e2d9480587771e2a3b4ca568985273d3b4e5b28a87162e104c5d08a8f2616468484491f51da6) (q (ReplayFast.packedGroup 6 0x398c16c912f0efa2b5463191b69cff0e7c081877b033e1df42fb8e7f05c209fc16e877f191a4d4c75a4e7f9cfe34349408fbaa4cf499c6f051b79dfa2a6c4748fe7137e3fa46bb89ff26ba1dec72889d511fe36244e389dd250a4e9c9cd82e71e6e3fdc9588da1162e067c3bc877504b6012c5b28da52776471c03a91b721d23f34802919726164a6c80580d918a22b7c9b592a1215608ec7064e6391d23f9c4df8fe9228635dc79b89ff26ba3fdc9588a9b0ef639444ea88ff12de36244e389dd250a4e9c6d087771d2a2c5c0cf87810d2e2e843bc877504b62de45b2920f24561754543930b151e46847318c2b185e3a0c99c877f15d61df456a8ef915be43941e693309cc7398c54d88e91fce26fc7f491431aee27fc9ae877b1ca2275447f896f1b12271c4ee9285274e3a543c086970eee483c91585d5150e2a3c98591a10ef23cdc7fb92b11b422c5c5d08efd0eea096c0258b7916ca1dfc5758ef9200e422480591f5253e3b343c0877922861dfc39f8a9b11d23f9c4df8fe91aee27fc9ae877b1ca2275447f8d89138e277494293a7150e2a3c98591a11e6e3fdc9588da11d2a2c5c0cf869717421dd412d804b16f20b8496b82dd15c2356c9b58f811f124a6c6988cdd25063f32766d3bb1f9a4a6c9b58ae115ea347c78492d5171e2e4436990d9130a3b32731c9ff22861dec72889d5137e23fc4b78d89138e27749428e950f021a5c3bb920f245617549858ad715be2a6c4748fe71fd235dc9ae93a7150e2a3c8d087791e6e3fdc9588da1162e2e845bc92d715d626145b28b171fce26fc7f48d771e6e27fc9ae8ff725622a6c3bd8e5113aa23fc6c489c713ba4a149d38da1150e2a3c98591a115ae2b7c5bc92cd294a4a6c9b58fc3224a47d494f8e62a5af2d946168c310efe4ce45758d8125ad3a563bc814f22861e0434b87791d2a387482a877c9d2b0e5c1d782a31d2a1dec0cf877504b6012c711912f05ce34343be85f71e660fdc61d8101280a50446ea9477056601dc1c791751e1d30ee0cf877504b6012c6d28c3b22be026c04e82131e1d499e8e59370a2871de43c0914324ce31843bf853727b93186081877500960fbc89e8c6123ca04e47688d5104aa08dc0e38c45188e3caa630ce1d26a21df28f2c3ef073e040c3ba8dcf046e06ac93992cf2306071c6229306a4cf1e043bc877522861a5c081839f026e08dc8c192cf04aa012c93387790eea450c3c08103073e04dc11b9183259e026c98391e50ef9499e7378c9724ce31840d481a7212a31346f0827d199e31c41a051e5a62645ba983c23702060fbc0d591d3260e314c7ca91e498c3396c90a93dd0efd317607d8c5d28ed450e3c0914318c21dfa7c6d20f1f1931869ee921522de1df2787c14f1e1e3182933c3f724ce448a785d147225e3c2a8a1c7770ef2450c1e983d708263bb4112821704461dfc29b857b0f0213e42b685990b221dd412a86970e82012c301915926ce33d41f78f950eea09549698e1d26a21df2969c775009631346d292d29ddb1dfc7768e1d1b4e1df2776d1430c061de43bb83ef07a60f5c2098efd153623a47f389bf1fd223fc4b78d8913fe3fbc7ff8b1722024d743ba82550f021a5c5d089c70e82012c5bc8b651dda3cac6268de91bce083c0a48d411f2a37bca338da5150e4a2c9dc92d32456193c75d920f1c4a1c0433982d9130a356c77b8de11cae2bac9b889d3286e277467f90e32745379e3bc877504aa012c7768f2b1bd238a462691430c062c5c207841113fe1ddc1f783d307ae104c77e87810d2e0f344df88ff12de36244e3874116f22a6c5b288e91bce445c6e3877504aa012c7958de91c52104c3c086971b1a177c90a87410efa19946fb93510e461c7c9018edd0cf24244a338e691f4a46d422184751e49371e915920f1c4a488c6318dc724f626147c68d5b1a6231044e98e571f162bac6848d8113ba4c0413f94770696070c157839b0efa27a48a58a871e2a4a149bd93ff15aa3972969c7810e82178c2f085df05b20b749078d5b25a637dc3be4f25a1363fca776ceed07de1de43bb914307a60f5c1ea82130c061dd404e809b043e09543c0804b0bc648542f085df1e4a341413e90830efa37dc76e8d6725e604149078c531f193bb68b7877c9e4b344407d92031e4a071a8a1c7810ef20fbc3bb81ab1bf6450c77683210efe13e46e785370eea0954025860319c2084488e8d0f254e38747958c4522da071c8f4865099c3180c9b3869722b214dc75485990b2213e46e7877504aa1d040258cf50bc63382776c7770ef21e048a1877f0a6e3aa42cc859103561a5c1f787410c06456477682111f2a47e42f1916d252547e630193671bf61a5c6e791f91c3a4d443be51f98eea09540258c4d23f23694a1282d91ab6483c7bb8cf31c293bb630193670d2e1dd48ac85371d5216642c88dfb09f2373c12a8741009633d42f1860326ce373c6fd877504aa012c7768c4d1f1a483c70a871f0ef93e560808eff28ed33d672d944f27da3cac8fc90811a62078467a8f9499c3338470e93510ef933866e7877504aa012c6268f8d241e385438f877ca7474a149d193ff26163b345708ffb15ea401c8928ce1201647d480b52d7a5ae3b4a8a1d14322de1df272ece5d26164db28a1c77f0ef248542f187810eee1dd48a18a8711d23f9c4df8fe911fe) (ReplayFast.packedGroup 6 0x3c0a9bbd3771ead325e11b8c969cc7398c70e877d0bd646fa731ce630bc64a4c332877c9cc71de47318783269a51c48f287770af6373c3ba804b04aa3cac6f481ab29360fbc3c092632976088c10b840f082217842ef8f8d05ce038461e80dd01be310416c9045074e42cc3c684a31a52072c927820b0ef61d2c8d78e269f1b1e043ba804b04aa1e0c6e78c4d1f1a47943bb94bb09f215ec6fd94711e5637a40d5949b07de1df42f58665237e3e5413f8d090202495464181cd0ef64abc637874b1c4d3e567ca86790eee012c6d28e95199e3c2c1d38f3f2092519c91f934528be1bdca4a930e9e7f1ddc95294770742041407d944d1e7e343c77f52638ef2398c3c187810eea012c9a682551b9e3134a5d857b15d637ec5d09471150e526c77e8b1711fe2de454d8b6511d23f9c4df8f371fd225bc6c491011ff23ffc931942f05ce38840708c3d1b163f4c82292eb21664a2c25193b90efa3be423a9149198e41ea931c7790eea012c12a934d1b9e313499c8efd1536398c3c19471150e23a47f389bf1e6e3fa447f896f1b1244047fc8fff138e2bac6fd8ba129362c5c5bc8b650bc2177c3be8ef924c6485c94593b920f62b549cd52638bd61e0c8df8ef926722bac6fd8ba128e22a1c77e8b1716f21e0454d8b651b4a3c2ca12920f1ab62b54716907b27364a2c93190b098cf45046f04effa532500a7cac1011f2a3bfc1a0904918cd479609b91e4a9774a4c332877ca42f485ca1689bf11fe36244e393bd29764e526fdc4131bf54d3673187830eea1de49a68103073e4b3c11b81371cde460c04d9306a69b3bf4731878303561de43ba825513fe2c5c1f7804b11fe2a6c4748fe7137e3fa44b78d8922023fbc9ae8fff269a46b48868c4d22be3f4c04d809d04264a147879133274e36845d090bea69b3bf454d88e91fce26fc7f489ff11fe25bc6c48fef1ffe44049ae89c70eea2c5c7318b7916ca4d34a178e211b163f649d38da122aa0a8c5d08aeb22662a1c9858a8f2342368c570936b130a3f228aacefd153623a47f389bf1fd227fc47f896f1b123fbc7ff910126ba4d34a1789c70eea38846c58fd9274e3684173877922aa450c5d08a9b13fe23a47f389bf1fd223fc4b78d8922024d744e38d8b1fb24e9c5438a8f2616468458b8e6316f22d945758da315c24dac4c28fc8a69b3bf44df89ff12de398c3c18b6526724d34209914318ba178c5758a9b11d23f9c7f488ff1b123fbc7ff910126ba2a1c94593b917422c5c5bc8d812006402c808934f1b224b6c7ef8b99253e47d4844939b15ae17ac87c4c5d9dfa2a6c4748fe7137e3fa44ff88ff12de36247f78fff22024d747318783269a450c543928b2772104c5d09339162e2de45b28c5d1de64c2c54791a115d63bac8038ad720163be498b4c5d8ef21dd412a804b1cc61e0c9a68c5d1e5637a477e8a9b11d23f9c4df8fe913fe23fc4b78d891fde3ffc880935d0f02450c543928b2772104c5d08411081e4ce458b83ef16f22d946d28d091b023a5416c94251a360e9c6ad8aeb2006402c808934f1b224b6c7ef8b99253e47d4844939b1ff62b5c98585eb1c2e27544e9874b1ca2525c0ea8e57250a452c9bd8fd298bb06ac1f7804b0136027410991d31f2a333c74a8c5ca28719a42ea9292a69b4ce477e8a9b11d23f9c4df8fe913fe23fc4b78d891fde3ffc880935d0ef22c5c731878316f237ec5d08aeb22662a1c9a6928b27723bcc8a191f12736178c56b85eb0cca1942779c9bf1b12271c474942d1fb22614966534d950e2a6c9d38da126162a3c9a64f0381363c0c8e54e179b12271c47489dd250a4c748739310a3e334243bc87811cc61ddc57587831bf62e8477e8a9b11d23f9c4df8fe913fe23fc4b78d891fde3ffc880935d138e1dd412a8b1700962de46678e95225e47c462e86f91c2e2a1c88e816b25164dc44cb898527721dec4e992cd1de6450c7ec8ed51ff547c66d28dfb03561dd412a83ef0096333c74a82d9241e31747958e1702a244743738c4923e131760d583ef013602748e5911d23a631747b6514396ca4ce46c0907a9d2b36946848c8d2849398e7318e950f021a5c3bc877522861dec12d804b1b9e1dfc39f860326ce1df4332916f26a24fc48bf85e30bc219e47958c4d1c1237a4732922d0e3e466c9789431228e509490793451ab63dfc72b8f891fe618646788d21199150c634b873f0c0650c43bd819f1b4a04347419255042208ec11a93ed1c1a17842ef9270a5ab23a47f389bf1fd235dc79b935d1fee4ac454d877b1ca2275447f8d89138e277494293a71b422a1c547930b2342401c56f8af5224a403480890191b223f8c7ef8b99253e36046bc4e6391d23f9c4df8fe9228635dc79b89ff26ba3fdc95887811d2a1a5c5d08efd0ef639444ea88ff16f22a6c3bc8b65162e398c09b81510eee25bc9c98d89150e271c94589dd27724a149858a8f23421df456a8adf0efe2bac77c900715ea42248058d791a3e4a7c78492d5171e2e4481186d50da63f2c761948b26d53ce69e98f389cc7398c3bf8e1d1b4e1df2731d1430ef61e0434b87790eea096c0258e6302060e7c9b292cf046e026c8c194791cfe178c8b7877c9cc73a543c086970ef21dd48a1877b04b6012c3bb8e630bc60a8491592230226499a731d1430ef625bc74a8ba10ef21dd412d804b16f2))) (q (q (ReplayFast.packedGroup 6 0x17ac34787251b1a43e28e5c5eb0cca411c64b8da90ca2472c2f193b09fbf23a47f389bf1fd2398c3bf877d1f8a48dc47f8b1708262e8477c8aeb206e3bf454d90b715aa2dec3c08779130a012c12a920b2202516c3bb896f259a3f7c11192c718fe1a4c29991a29fbf27fc7f7935d1fb23ffca578e2d200a42248fa8d3326162b7c57a8fdf0e4a4a7499d530b8bd64c2c2ea90f8a8b71de412a877d0cca1dfc81b8fc50f0204dc7219047292236a49e1945b2499475e3948ef523ad3ece2f0877d0cca480c2378fb2a5cb4b943be532591d24c92860c77d0e6e17d48605037a06e1dfa847c3a505ee423a6dcc3971b7242ea997ca87265d40de685877ca16f42dc7e24e118bb6384285bc77b049e1e043bc8c5b216e3f940a49036a8db1e0c38e87391e6548f691e946ca53723a44b792cd13aa26fc94d4d1b8ef6067c12681191a364a346868de919d141de6e0865f0cb545c66149170a1a70a8c3ba877922ca095462093b1021e04548694fc58efe1df491b87750f0617bc3c08fc520ee398c3928ff10d1e431c3bd9119049e48f47408da51b6b1dec127877918b642dc1d9804b023205248f28db51a0941de3bf87831f8a1df491b87750f0241dc3bd92870f0617bc6ec87290bbe17849018c8520d2369c3188f30a0ef1e0c394852720ed478e3bb858723c54a1e3bc8c5b0292093c85b86030c9e396c33d93c3050e472ca358d04a1a7472c926529d8ef214e429d929d035a1d0c301868f242a193c72d867b27860a1c86986f30eee4a1c04d8c96a1a71de49e182871ab6012c12a90d327fa472c75f8c371abd4a7694e8d64a18b43143bc4ebf8ef209549018d9721a65244926545788824172a3ac53f28e934ee69d8778a50f1de409b93fd23964a1a86ac14f21a9478e27d91e2a64b4b349924c5f98be515a8d3c7830d1e3cd2862d11d18b548e691c90c5088a431494c91a71d7e11cc0c5938309453f0e8508776a77f347c9df8fc2a5f71df477292faa9471a4ca514e43826e390a97dd2fb1edd49be6bf926e9fbf347c9b79015269e364496d8fdf23922e627e1cfc32731387e70f91249e473c8c3ba50658eea19ec83253ada75a1dfa886d10d19a9398e731877f21e61df294dd29b294a346ca4654a5937e1dec4ea8e5129493f664748d8b235a26fc474896f1b26271c3bb8fd9297a32fc851548d92de23a4a469310a97b26fc474896f1b26271c3bb8d8b297a3f62a52d4a52535398e3be8e63246e1dfa731c77d1cc61de43ba877f0cca4a3c3c183ef062650546d4877504aa3ebc3bf878306260fbc1d993c3050e48a49398e29249a30f406f80dd05ce423ca018c491e32393420794a8a51f1de4731928f0efa30bc91b877e985f040c09b839f046e460c1d98775009609543bf8c2f1f5e45ba617cc2f18663e3a620cc2918563242a44d4890ef54a3e3bf87790efa48dc3ba804b0cca17dc73183b31f5e09549478315239631044ff92d127e2441c2f193c3189a1dec897834f033e45da620ce630efa1de491b87751f5e23fc33288e91fce26fc7f4896f1b2644047078a9b16ca4d746208e2124fa362c5438a8f274e4c2c8d08da926e131063be92370eea19946d48b65162e1df477c8e630ef248dc3ba8aeb1dfa2a6c4748fe7137e3fa44b78d931fde3ffc880935d0eee4a3c82483111f5e31048b78c2f18663fec37c94709ff72a1c94593b92006402c68c8ba1062a472c47f8e0f278649cc6ad83531bd22dec80890191b223f8c7ef8b99253e47d48448ffb2616385c6c589d51ee21d0c7f9528f8ef21df491b877504aa398c02586650bee0ecc94789ff296e4b4432a93f11c5245fc2f185e1189a3c2c704929728294a3e6208e630ef23ebc3be92370eea23fc33288e91fce26fc7f4896f1b2644047078a9b16ca4d749478e2124fa362c5438a8f274e4c2c8d08da926e14a3e73187791f5e1df491b8aeb0bee383c5b2916f185e50541fb945d15aa2dec9f1920d1e664a3c77a8ba11bee43a496a5371a46e1dd41d9804b05ce47948e58c2b24fa30a477c8b1711d249cc64882a31bc236ac9b84c418ef21df491b877504aa398c02586650bee0fbc1899415188252dc96893f1189a178c6484c418ef2398c3be923724fa2a1c6fd8faf0eea012c47f88e91fce26fc7f4896f1b2644041d98e0f15362d949ae928b188238841738d8b23ca2a3c98591cb234242f41738d150eee48dc93e877500963be42fb8b17076623a46878fe51dea1d0c9b88e1d1cb6178c901921505b642448854c418ef2398c3be83ef062650547d7916ea17b447485e53718eea2bac84491f51c42345477e8a9b1fce3fa44b78d931fde3ffc880935d150e4a2c9dc8ba104aa012c47f83b3278638a493993711ab631046f489d31fe63f34873929b26d62b8457a8f0928a63d5a8b7d2370eea0954332916f1b52178c92693b124514dde0879376a11f0dac1cd908ea17b378485e51e5850e0a8416d527d8efe180c2ea927c987f30fc68453ad8c061d0c9d654718baa434ca488d08a49b1dd402593c3189a4932731ce630efa48dc3bf534da42a47b26c5c9bf12de364c4e387771fa6362c942910d137e3f649428cd599aa428a731ce630efd40d6019823720694c1e09b823702060e7c8c193069c2f26fc47f8d89138e27743ba88e91c2e4a1498e8d1b1fb638847e64f03813a) (ReplayFast.packedGroup 6 0x40243bd84fd09fe4ab48c0877ca0131dfc65290090a5214ac90192930cca1df2804c77b0efe32942bb8dcf0ada3b6c8048f0d0ef946067a991810ef20e7c2bb84770cca3ab46d392371c8a35bc8bf8e1d0eea178ca41928926f2096c0258de920fa31649514f0d9ea6199491b92930eea178c1cf857708ee19947568d6f1b52520c7864feba1123faa70ccd331a0539f673e8e189cb342dc6aa8c4d28d6378472c4feba01647d48b35199a3323fac5bc8e0b1c1e3732681cd0328ad417e68f8d3323334dbc80a90191b223f8c77891991e8d515e5b29332994b1df43bf90b7194a1994a2b905f239a462c9018e44a0bf1df43bf8ef915d62b54652905f150e27fc474898524163f9c88a935d0ef6437454d928b1dfa4e6c84487791df6012c6538fcf200248449f786650bd611dc2c38cc9283a417494c91b528ae42dc12a91dd1b523164673927f162e4a4c32a936723ea178c33c8d331c6e3a2c10f8151029238a4795946b280603842658de9199e4bec68c86ed0dfa36f46768e549d1719543bc804b0efa11dc85b8c5b16f240449a78d9125b63bc494f8b650d0e1cdc74592351b7a4d8c3168f8b1f12483c977527fa16e1df423b87790cca3bec3bf94390bd63294a2b941d0ef6339c6d481b720ba4a648da905f186a49fc85b877d08ee1de43328efb0efe17ac6529457283a1dec86e8ce71b523be45758ad520be2a1c4ff88e9130a482c7f3911526ba2a6c9458efd273642246538fcf200248449f789d511fe161c66491b523ba369c58b92930cf247d42f18e371a6642149d88b7920224d3c6c892db1de24a7c5b28737243e3acc71093d8a10b1dfc3bd8efb216e1de47819438a4ff3e8c714946b01c6039493f827d06420a8484291ff281a43d2673c77d0e52339ca4050dd8efe1df433285db21b9507691b877e9df71df43ba92370efd32963bc8ad50efa27fc3bb8137194a1dfc5758d0b246e1dd412a8ef9130a23a44b892cd24163f9c65387790eee428499b8fcf26ba3fdc95893ef246e1dd40258efd11fe2a6c58b8665216e3d4c9498da71b522a1c2f1867925164e6c84491f51a663bec77e898511d225c4966920b1fce329c3bc877721424cdc9ae928b273619e43328da9009617ac77c907d283a2de49c88d83122246b49dd8f0b04fe4cfa77dc77b13a63bec98d928529724e42759c77d1df22b54759932f1a054e4684491f5214a4e44996907716c94e463bb8665216e42248fa9333253e347c80a8af5269e4cb46c890a525b62a1c7789391247152e65bc94b927854016802926925b132963be90b70e521a5c3bf8e650a5e14c49785167a53e459c6e64cd78cca335c9fb53339fd6382c9a793331b21373680c8ef11b99395637386e50bc23952999d2db1de23d1c7078b792139401e80393329d130a1464e50b78efe42dc3ba92370ef94cce5ca9332a0ef2bd468f8d03a6de40549a78d9125b647247784cfb99f6340c83b4f0b9c3a19dc7854e078f0632bc70353fd8ef205249fe520b9fce482c3bc4d4b8ef2503c6a54f4797363d1a778cb991e8d401e5b78b82a6672e84999534f97424d3a80ccba120313f865d08fe0a7734ee480352d9a5b2401a716ce2d200d400e9dc9002a00b4b648025337a66e3bc29c0d38115c1346e68d8778a06b40d43bb4d539aa61e0a786cf0d0ee94dde9bb8778a92746bca494f4b9e961dfa809d0131d1132a66548ca4a6ab06cc9aa51dd8dee47727ebcd3b130a3f5c6218779272a437c7e94f538cd23d4a85bc77f216e1df48e58f67276e3e7a7b3c7791ece1ddc81b877f15d63f7c8e590b712de2c5c3be923711fe47bc4ff91e316ca3f143c0831328b22e844c287811c1e23a47f38d93194e3f3c3be8ef915362b545bd93251de24d747fb92b11c5a41eca578e1b2311478e8c5877d0bd619943bb858708ee1cdc8f186f325c2487c752925125f2341c8658dd0a3df1df43bf85eb0cca42dc8e592371fbe40dc7e28781258e4b448a88dcf1a22178c3bc92991b524ec493991ef28060fbc76c8c4927413d9e3bc8fc51fbe3d9c12a913e9c4324448d68e211d8602f468c8ccea5c31df439b92e09ecf1dfc81b877d0f0219943bc8da9009604dc7b392371b9e390c7ecc2552499472e4748fe7137e3fa47318fdf0efa1dfc77c8aeb206e3bf454d90b715aa3f143c08779130a482c88081ab239625bc9668b17246e468c33288ff1fb21df42f586650eee1de402583b31b9e15ec9688da90bc60b6462093e89fb327fc7f7935d1fb23ffca57930b1c5a401c6518ba11b52434a9f4c77709f21de412a804b0766398c3be85eb199a4fa49268d19021e52449bb92e31eae084473d9224a7d313e49768d450b2e14cc9f451cb84aa06ac11b91cb026e35a27efc77d216e3f7c7e2877f0bd6462c8eb8477246e23fc3328b1708262e8477c8aeb206e3bf454d8ad50f0223a47f38779130a0ecc025920b194e3f3c8608b6521221df43bf923728b542463bb896f0b0e4c94778909113fe4d747fb92b11c5a400c80590fb23ea4224a57939b23124a2c6ed913b150e431410f8151088e337c83391c2a1231de412a804b076617ac33292371b9e088c96894911b5246fc2f1949b189a3c2a860c77d216e3f7c3bf85eb231611dc33292370e6e4304a2d877723c6161c37984dd25f23a9468390cb0a8a424466c51a38efa)) (q (ReplayFast.packedGroup 6 0x334c76d91c518c540fe73190b7207e1dfc7c48cdb21354ebe3c19015275d36263bd8e5113aa26fca078fe91aee362284ec697216d406684b9438a02b1d0c3bf52eb8e861dfa7ffca871dfa4f6c7ff4fc3a77a3f0c97552bb84721ddc83892baa4b7025492d5063a516383a6c4cd8920c54dbe9b79015203242746c85275a12e425493a53bd937e4ef488692eaa8331ddc12183a128323d3a689cd131e454d0e1f7934298db31b46394e639cc650e6a1c91d51bf61de2631cc6327a150e63bf9439216d32f63bf8cbd19714efe9df877e9fd74fbc7f54e0fa7de4e6c70751918cf646429f9c39b27e542767f18ef1213a3d1a68fcd1f266a521284bd0970ef1479e8f3827d2169383e805908923ea1e045bd8e0f22cd3bd677a86651cc1505e36e9218a38f17ac853549f806a0e7ca3e827f293d4aa6182839d081e4aa297bc5eb25ed4d260689348a24b2bd456a8b171c5a449470c91c71a3d4d2601882e72691463e8c79416a07b40f49cf51c99b6638a284ed09d23922d928eac77f23aa178c3be85eb25a147568ea90b7194a398c34392cf1a321e0c3a0877f27ba180c90a853b0a7243dca3687210ef24ca4379922b0dfa1c049498775090a430c33d8cfb20823c9a82fd4af214a38b49968af5224a35e482f5293a89a480c9494d19a59e3464976877926521df433291d5216e329473186870de613e42bd9043289e380ca33900f1a6a480c7d985df0e024fdc2378cd7236633bc675859128514bb697692cf0ef21dfc56a89ff11d23f9c65289bf1fd2398c85b9329130a482c880935d1fde1df47dc92b11df22bac9f791d50de6433c77e8a9b285a2c5c84c896f259a43cca57908918d2012c6528e630efa4ca498690b70de6095468c8687076652449bb815125724e3464f94670e02135c9018fb327ee3b046dd4c6996f2386468f8af5265a42947a98a86a133329473190b726521bcc12a81ab0d0e04dc11b909918d2509c69485010a064ba2867c6870e8217dc39290cf242a1ba4949d38d241e4262976c7750efa48dc3bf511fa23e0b62739c6650bd61952967d1d5216e3294731877d259e1bcc7399043289e480c976877e9ce71df43bf92371ce64b3c7dc85eb194a398c98691d5216e19943438da9252619548bf867927fa34cc27a86d71dba3ecc9fb862b1cf934ce739877d259e1dfc7dc8a9b0bd64d845438ad51dfa2bac77c8b1711d23f9c65289bf1fd2398c85b8985241644044ff935d25164e6c8448fef25624fbc8fa8d3323aa468c91b86651b524ff45bc8d031a3e2bd499690a50caa19e49b388ff0ef2012c98686f30d0e519ca138ef705b24a146d291ad1fad4ff63bc804b04aa32449d893fd245231327dccca51cc61bcc8ea90b71f7219dc2e293751f3a3b72879ccf729554b3e3be8665194a398c8ea8e73216e1a1c96787790efe1d2c2f590f31b524b1c8538da71e92139c7ec91a525ca34542f5804b1b9e09547148c4d1b4a3424785907528493f667398c411b9e3f62967ce73194a1ddc3be86651cc6475490d81ab259e08dc3bc804b04aa325c89f809b081e10443bf92371b4e4a4c6d485e107de409481a915f27be3424902914704fe32cc7af54aba9564da498e52438ef2012c921835b18fd3f6e875941b1fb539ce3bf8775246e1df2a42d48515e937fe3798687289e37fc73985df20fd47568ea91330efd47563be8ca51cc642dc8ea8e9d0efd47563be86650ef21dec85b8ca51cc61a1c0d291d523163844025877f0bd636a4666877d23aa462c77e8ad5194a1dec72888e91fce26fc7f48d7713aa402483993bd150e2a6c945939b15d61dfc77c90891e6e3fe49088e2d0cca38446d4877904b642dc7318687162e48dc6d3917f252647d42f185e11a664e1c91e8b791a06347c9558af5265a429494294b7026e40ec72c8e02a07719946d485eb0ef2012c3bd825b1b9e04dc967949b265251ac6268f0b20763af2666c77709f215ec3798e0325864c3466693450e02178c6ee912f05b2414c91e82e925ea34647c192e4a5eb0b9c3bd825b1b4a4bd482b8d31241a3e1a91ec77b034a100491e4e19a3ea3862708c77d0eea48dc3bf518ba1e61dfa8eacca50ef2398c85b91d523161df4708917116f22b5477e8a870ef639444ff89bf13aa23a44b78d9320e64a1454d90a5265a3f9c7f48d7726ba484c79b8ff92422393c80289851cee2c5c3bf8aeb246e3be457a8ff511fe35e468f929b1a664dbc9b58d851de23f2c7f09023200e36428b8c77b049a0694200917127ea36d2708ce110efd462e3be8775246e1dfa8eacca50ef61de412681a50efa199411b8137046247548c5804b0efe48dc9498da90bc60fbc1cf81031e06457c92a9183199d47563be8775246e1dfa8c5d23b0efd402647489852415329665290090efe462c3be86652525462e3bc918b216e178c2ea85e10bbe47547a5949324de373c3bb8edb020a0e7c09b90310efa1dd402587770aee11dc3328d6f1b5231347a65009994a40243bb91510a5214ac6b84cb999723a828a8cca520121ddc27c85770ada1dfc6e790b70efa11dc8a886650bd63ab46d3923723ba11048bf936719ca387433c92fb28ce1a6c9bc8de924e61de26b8d0b7194a13e49018f2d0dda35c43bf85770efa11dc33285eb1d5a46446a28e1d0cf219cc97d87790996526a804c77f194a) (ReplayFast.packedGroup 6 0x4d1c86b8775035635048f086e30bbe403c70485e3284e3ae48ea877f278a4aec9c9809504724edc1f792470f0239946aa873f0ef23da412a93850bc61dfc3ba8da5223e38bc8a38da90c2a3dd29c2cc6d270a31aa923c3ef062650546d28e53248d47863bc86970f021a948f08ef4a78b516486b87750356350439291d5278a0c8c95e8d8d0ef640e43bc53c5a8b21a3c9a390d70eea06ac6a091d5255208e41f793c5256e0e843f0839b247e0cec75c86e321c23c74629931f0ef6449c0f881f71b4a38e4186830b22d246c295bd459268e435c3ba81ab1a824f1495b872523aa08e49db83ef2256199c876947d1dde0b9c62a91a30ef544aea2c934721ae1dd40d58d41256e475411c83ef2256178c98f947d0ef631549be82e7221d44ae34791d51bc61b8c8959095257d4f16a2c934723aa178c6f08de326861dda876c281067e43b26a0d1d50ef2350488850d7a46e1dfa9c5d2032716185c86b51e19f5e51648ea85e32406479c8f04d019a024f1295dd2bb0eed51663bc84130636516279cc04b1bd201d46d291471e7150be13e8eeea153398c05580a701aa493c7825347a12e50e29d2d3a5268d38be2f18d5b0bca491298fd215263d4df61f79097212a4c0c893937c9d23425c9818e909e4747147914dc58f0637149004dbb9c121e0aa05c1a12815515603492a0a6431e0c34793aea12b08e419e833f04fa42549908d04a4cb053c0a881371bc61ddaa0cc6f3283141ae8358778a5774d0c95d50a18d0e1e0295dc777227a4aea835c77d0efe342c83587830efe17ac850877724ca26644cb94551b7638bc47f877504aa40648548c31285e4ce48758d8115d62c5c79491d50a3625bc8718a9b285a517497e93671d3a1cfc34b871f0e4635045438fff16ca37046e48db1243a37a46c4928b2006402c8b38c311d221adc96092270dcd459e5bc916723ea422456a939aa85b50b48548c311e52475471787750efe17ac04a8255285e1e041d9924d248e38742f1864ea0d738bc3ba8f2923aa0254835942f215230c4850877724ca1dfc4cc899728aa36ec2f591b9032e428c7a28f791c3a38a406b80d50ce619e402581ab1a820954871942d1b4a4aa492687811a460edc20882d7186a356c882877a9a471e3469190811e5a178ca1291471ab6483c0b79105289a497c2358f7c9e8b47543ba809504aa37a423e8f45237a49cc06a830d25521e32835c1ab0efe17ac850877724ca26644cb94551b763ca48ea8e2f0eea025412a90a91862428c11c91b9285e19dc9548f791bd241ac74d8f451d921dec0b681691c6a413c20891309ef337247bc8f3b0f02356c9068e911cd938be8508777215230c4851899713324994a2a942f1c5d39b61898e6c9c5f30c43be877f08f619ec6dd85eb1b3e38bc79d8d5b0f02483474883b327c63d8c18981190f064bac3bd50a98efe406479491d521421ddc9328999132e51540cb91b9285a42a486c93030ef6512473590190f060fbc03591d9040e08e40d58c571896025412a878300960334185830d25521e32735c775246e1df2a24c77f25d6180ca24877504aa02540678e290096387473553678df217543308f2d09f613d469a8650a44f0e847714d4189f23504a0f4ce98c061e0a735c77f1cd633a2a0fc239283d3ca6794877d0bd61dfa794cf29029e265c4cc90a10eee146ca2a90e30efe489c0d593670472363c6d787750ef6121433d917b21921d2439e8dbf0ef94d9e3bf814f23520ebc151936720ca1dfc85b93670e9646a415183af21421ddc7318687029e49944cc899728aa095402591952486387490e877ca0cb1dfc85b874b21421ddc3ba867b289241949fd5243a25e490c8d290d8a6cf1dfc9b38e63216e42843bb91650e761d1c8dd930d0ef945963bd877f1cc642dc34391650eea19ec903877ca2cb0a8c1d7877f029e42843bb804b22ca316c69891a527f64364170914727a6334a913c77f1e52053c4cb899921421ddc28d926521c650b43c19227075e427411c8e050efe505c3ba90b9226a43543c04e059c0a1dea84ed0b71cc6427415192011d4e1cfc379946d0e42370432786df0db248543bd8d1b20ca334c6ad8e129a3742843bb9265285e346c9fd4e05833e36baa0bc7832496505c33d8e05196e37ca913d1a90efd3ca620987831e52176c6b2877e9e531df479492271c3a481a68dcd1b207d384e0258c5b1c26345c81f4f2988261e0c301877ea44f104c3c192270c061dfa913c391244e3ca43ba899707160b540b682df08261e0c1c790a10eee49944cc94550efe3eb433d94171e663cd41fb81ad1eba427c3be4f5d8f061dfc7d690b71eba324c8af5227a44e356c209878307160e4480c942d271e365c3bf8d5b0f0642843bb869719621cfc90083f722be30c464490a3228e334a6cbc7811f5e0a141438e8f21524c0c3bd92eb1b2e47243ba515fa03208e48508777285e42a486c8c5522be51243bd538f8efe104c3c18997133242843bb851b24ca438ca1790b71cc61a5c39f920127ba1c8438e8dc10c9e334c90a86d927f6346c9c7522788261e0c301877e984b30746129226a2f73b6c2cb917a9b5f053c6d790fea427484c7ed939a9f8726fc7e14fdb9fb639e2961c68725863cb41d0902ea77b33dc9de4c6d98da0404a3b4d8d8d1e36346f150658efe475468b9065197a)))) (q (q (ReplayFast.packedGroup 6 0x1df2645c77d1af651d46458d7b0efe17ac6b287750096096ca3a827f27e6178ca50944f22ba0e84379807718cd4fce6bd9475268e1dd46b2877f0bd64d8491d82e104fe0fbc27c804b034a51f49f983a1073a493c1db934520921a1c66791bea49f51f41ce827f27e60b840259245228e0b641418655061a0c2c813924f1a920b048878e712816448419d916b1a0a42a494a4c8b8f020c4c6b14ccf87de30c461987751c3a3a346678c8d191651dc07d916b1a5644c41fd8ca89acb35ec3bf87770efa17ac9b0949e9af751d49a38239034a35eaa3ac77928ea425c4b78b171aca2a6c99091d51f9e4714025877511fa1dfc67493e50cf62a1c7ff90291a5e3bf49ee8d8925161df477c902d15d62d9456a8e0e9f9f1dfc6b28ce91f9e1dec89a8781275e51648248ded219a0fdc8fd932123aa50548538c410f020ecc8ea8e1d0c9a19ec77091e09883193c6cc861d0ef9429e89a878123f64ebc8249097282a08e432a8651214e38742f18775276231046488255249a45748b58c5f18953f3e0cf824d19d24c848ea90971aca3f3c70e94a11e26193c814865504724f748138781076604648f68cb31bc63c146948ea31b323ef28f6c3b3269a47b49068e83189e394a7e7d4750eee425c674932112de44a44df8fe91f9e35949e28b651a1a37b48148d770cf623fc6c48ff725622bac9908d6521d23a9c3be50e99dfa2c5c54d877d15aa43a477c8a8720c534366b293dd0f020ecc84b932123aa08e47708d0d185631042f1921923c1378e0fa81f31ca736947298c3e9dc30a1417082d69a1b34347708c54a78b33a427c93c51bc61bcc6ff85e30bc2177ca138781225e36ec6208d0d234d4c86a3a877728121df2a3ac77d28ea4c847da877922221df4a049354a6434c847da8779263244d49d7878120920ecc7fe8fa0a6433ed43bc93190ef6405489a93af26423cc43c0904907ee0e7c081834304fa3ebc74f94869f6b42dc9ee877ea6ab1dec8ea93190efa43a4753949f0f023e863bc8fa10efa43a498193551a114c66674877ea6ab4d541cf8e09263209f47da8c1d1a1e49d465792f10f053ed69aa8fb5007a41c26b2c77f0bb6359268fc4f904861dda728c9bf22523fa46bb877f1df22bac58b877b1ca2275481e8d1f20b24ef499a8e1920e64a2c9099088a38f199c8e3535f8486062c9af4c259df21dfa9a0c1f12681527e170949e9b733ebc1888db8a5fb06ac97e4c2398463092961d2c323a941c601a90709bbf377c7314f619ec242da999d33323314c1e84b93069a1b40546864ec7a02a3b1a9a6d015269938ae71591dea3e710048f951d9a12e4762870d09721c13f0e80c8fc2a607425c98152f7a5ee1dfa69fd097137e3fa469f947313054ef64df93bca69f3fbc9584f618f023a447b05011a0224d3c7788fe31b2150e64c29019137e34fa84bd09728713f8e7f18c5725b53a9e7538782a3c347843c15265a4ca1e0a9a6d34d0f05405680a8782a4eb49d43c1512598ae44926f1cde30f05386662b8e18a69f315c9a7533398ae4ccaa3ad4750f054eb69d68782a91352243c152fda5fa1e0a686cd0d0f05486690c8782a60b4c143c14ea39d461e0a849d0930f05492e9258782a1d343a43c14d41a4321e0a6fbcdf70f05485690a8782a05340a43c14df998ae37e27cdcc571f3535966b28782a1af14ec3c14e098bee1e0a9e2c68f0f05379662b8de4a8b31a943c15173a65a4c8e991877e9d4f315c2fb877f28ea3a9a74fce63212e06a474f4d1fa25241648398b170efe2bac77c903d1a3d340693085711a014c8e5758ef9264541c66f0907122e5315e3be8c570ef1377e06780d11bbd315e62b945923aa4d1c3bf93c52576382437c83a121ae1dd40d58d41255202549db83ef1ed24e148f0827f05c251f48a08de100d2476472d927328b24754167830d017e32747db913107b252ca939d27328d637a46d5877b24d6412418983d31ae61e048818e2522b2356c32886151cad49ae6188c2d28b249ac9528781191a1a5c71286e09cb7396c71451e18eea02546d98e5b1c51315ea2c91d5268e1dfc9e292bb1c121be41d090d70eea025411c81ab07de178ca3e87791ed2012c9c28db31c5239046258e1d1a123694018930520894e1611c81ab07de4e12704d459268e435c3ba81ab23aa025411c83ef1c12315c62591bd04aa1de2704ce0928b24d1c86b8775035635048f086e30bc6509c75c91d50efe4f1495d9393012a08e49db83ef248e3824a2c91d5268e435c3ba81ab1a821dfc9e291e11d721b8c2f19427012a08e49db83ef0f423c04717924523ce0fbca2c91d518da0f4c73251e7a3ce51648ea8775012a355439f877905b23da412a8fa3283e456c1ea83d3029202a46d980bf28c247dc68251e78f02479c1428df127d60b443bc945923aa1dd404a8faf04aa500c7188fe4a48f491c3c08d550e7e1de412a8fa3283e0f541e9814918da369488f8e2f208a456c0538db3017e09fc7f691f7290d399688187789c1351649a383ef276e06ac86b87751a821dfc8ea93c525764784a1386e30bc6177c8078e091cca199c11c80951db63c0432a91470ef13b6e62b8c4b237a3b6c7544e65a8b24d1c86b8775035635048f086e30bbe1dfc8ea809504720fbc732930300d6315c629925b0ef6451474b8105006e37dc8264e65a8b2) (q (ReplayFast.packedGroup 6 0x512c81993c72612199c32a91470efd4d5e9ab85d50bbe1784777877723aa411c09a90a126e53bbe99493451ce64574615949b0efa47546d293cd293a5004777930907424d6c2fc8f22987f526c8ae8da5268a30ac3be8c3f05b61e043bf8d5b1f3a32d28e2d1c50092012c6898d04a80309e4a008c8ea93b00d4a4e8d09288a1dfa791c77d0cce19529e6cda5228e1dfa9e3d3c7191e4f347914fdd8eee00d46f0839f1e214d16739877d23aa483c9a28de11fba344427c84ff1ebe1de415682ab1e214d1690793451b321de29a2c7771c061a1c3c083b30ef13666907915d07661e043438e0323aa00d4615949b0efa366405993450efa13f4963877ea68b4d5c9a285df0bc250648d7810501fa49046d2949d1ebe50ac6438e8c9b330ecc3c0868726c2483ca4d877d1b324c9c237944b1afe1b9a6ccd20f1856526c1d9878126c21a1c993944b0dce1ba427e84ff235e36643bf5327a3aa00d41d09419264e0af2739cd0f185651d4739877720863ebc3c050438de6410c901944e9ce739cc3ba877d246e1dfa739d1d528ea4d1c12180690362343c8ae8c2b29361df4332877f0bd64b1c9688e7322fe36a465784fd0d26178c71f94930ef204146c3804b2832073c1f69427228e44bc6d293df2066319412f8dfc9c7f1dfc3be866518564574963917f1c7e17ac96885e31b52526c3c087792652324271fc5330d2613f465790431c7e46cc3bc81371dd21e028aec77d24761dfa615cc2b0ef647548ae877f1af61df491b877e9af73b1c3ba4c2b985635ea68fd1d509f2347c3bb92ad276535ee3bd8d7b23a94576a4d91d522ba3422a4dc77f0efa475491b8e730eea3874067949b0ef13a9e753877ca6c31df49b08d6d0efd4d869b08f2c9b2b3be46ca50038efe2bac8014f2d8ef235fc2ea8f2d0df244448ea54878efa3a743bf542f9bc250bca435307a12e4d0c9834e2d9c5a49a494853618efa17e49b04faf83560c4c7d7942307de47549548f9b21c2409c77180cf01a2377c3f08db322353b8e3bc877f0efa48dc9a383131f5e508c77183ef0efe409c0258c4b1a1247549a48195211e02547cd90e125521df42f58e291c820c2ca548de5189246a48f24c4ba3aa025411c877d0bd6312c33291791c813b8e6168c311dc6446e9a383131f5e508c1f7911b01f647548ec80691bc23e6c870877f296a02dc7a990449dc71df43bf827f06de0a141898faf07de3b8c1cd91d5204e02547cd90e1255217ac64e866522f23a243bf877d23aa409c04a831307de30c433285eb22f20a1413f8f9b21c232741b78f650c8e32ac63a81f1184e46f43bd83011bd2350c6b58c4923a2342c79d8e1d27861de2744c78d061638a43bc4db39bbe034c06a8db307363a243c650278efe1df491b87749f3706ac20883fd1f353ebe7d781ab23aa08e481385d50bc64d1c1f78ed721c250ec9a581c69f5f1df43bf92370ee94d2e05b80b52089438695483ef27be43849a591d89daf095c20883fd1dad47961d991e51f5d409e3be877f0bd64b42a22c0d101d251127d7cfaf290d45ce56a917298534d9c3be4ec78efa467e8cf85e31d8d467e8cf947524762a6c2f593611ffe2a1c020934905ce00c40688c2d185630a48229027238e19546d488ff05ba37c416c8d5b276a3264711877899334d2464c920f16f21e04813941b0d0e509c35786ad0d56392c3168f88a837506c56a8a9b296e4d1c4df940f1fd24344a1a8d3b22024d74945939b012602448e983ef269230a463b81031b1642945758c8a98ef02840519347038a51dc63b8c9b288645a29dad3b50ef1322e99691249d8f17ac96853b38eee03f49d9501da222398a9dcd11d283d4efe57a93bea007400c9dc8ef9203932b656b8aeb1c59461e3bd89d5230d32ce2ef8cb326993d5695684f91ea932ce6598cad1d8d35ee6bd915da2ba322c3bf515d8efa1dfc2f5915d0baa5284a4f8776a9431df48ae94a10efe17ac2ea949f12dd5286a508d6528ea1df48ae85d518ce1de46b192f7062649e297bcb79130a309456a8a9b1ffe2bac9f78c3125ee428c3bf8d2709f238742f585d5150e177c2f090eb28ea4d1c32a8e510cba198c8d7874b0b2e12142b68f3b0ae2190c30b8ee52102366434d8f069acb35943bc4d638f020c4c6b15279850a0ecc1b79278a94351d4a50915d18ce30cc9f9934715361df456a85d508021e045bc877921de0b84a128d5b12de30947ff8aeb27de1dfc2f58a8721d630c44c28d650cf642b46cf90a31ca14fce3bb877921df1df43bf915d0baa0b84a509425190e4c248e38d6498671dfc633915d0baa0b84a508ad50efa2a6c6188c3321de1df43bf85eb18ce45742ea82e1294251d40d2920f27e61f8c64382d3191a0a0c3c08eef267e0e8464a84f9284e395482486871c56343c1f7839d1bf2458c6508fc11a0a0bf48878d7d204e471c7978ccf0ca94fce17094a1284a1de2877c2df21de44bc6ad8c8716f24fcc3bc82e1238a30947ff8aeb27de1dfc2f58a8721d630c48a3804b1a5e1dd48e38d9f2612428c4b79475268e261472853f38eee4c248e393f298cf1df463385eb0efd319e8ae85d518ce1df4a04877898cf527c3bb515d8efa45742f5877ea2bb199432854a18efa178c96885eb0efd458e82491630d0e03eca3b53f39aca1de2645d23b0ef935966b28c8b2812) (ReplayFast.packedGroup 6 0x4e746ca900d1a96398c6f4877f0cf64c0c9df86549a9726146a5918726562bd46bc9333162e4c8a824c77f0bc641246598d0f260a31548a387789a1f4124659877f1a1e31567318de905c60b8417282e7212e067c11c930318aa36941fb83f507e63ccc9008deb241a3abc3c04d0f9bd241242ea877f0bc6343c6e193dd28ba33449d591090efa1dd430a867b0ca9343e687910f9cc637a43c0819f0472425c981910f208a412c0188ffd18aa463c1fb91f2a09337a473185d50efe178c82491df0f023ff4950934b1bd2398c9818ffd0f02425c0cf823905ce0b941718da518aa3a447b0918f02020fd47ad8d5b058e0b2c90684051c8e31e49ea92571a554a866f48e63212e067c11c8f05254243c401882e7260a41126f4c77b1bd230c43ba877d242a51643bf93ad1a824d1c9c58782a42b30c43ba8de90ef632cc6a0877e98631df47318c311bd2425c3bd93810202485490d91df25fa448c1fb8e7118de3194a0f8778a43730c490a877b243637a43c08f31035a31ac1fb8ef52245507e73191df012a08e412a941f291e0544370920f1aaa3d5a635ce63212e08e49c08c6b282a01a418a87792772398a798cc310ef6486c3c08371020237a480a8f311e6a0fdc8249476a42b1dec90d81011bd24054989921519661e04798904906e20fdca3b4c3199761de4025877d1bd230c46d2934d0cca19429a6ce631bd21dec989934d0f02343c8f24c319cc61de43be8de90ef630c43bf92371bee4d348f04d259cc60c146924de999d21dfa692c3f51a494d067318241032a039c9a04dad9b5a37a49a39092a2131de48848e631d4e519487e5109a2124444731947521f944469c9877ea8cb398ca3291109d4f398c753933d1ed205243bf93931d0a416a9c9ce631d4e4cf409b877723be05449c98a87153627fc80c89bf287241ac4c2819f012a51cc82c910126ba4a2c7ff896f162e1df477e8e9d207a2d9467b94ab214a401496e900b0efa3a745b28985207a4884753906b13fe26fc5758d9523ea4ccc6cd8d9d262643e279ccdc31e71442673191091d4e1df4a049110a213398c742901921fa4cf411c819f0efa04dc0a88149223a477c70487771bc24e4c884877f1cc6477ca2e83f718aa51f41708283247e4912802d2dd2009398e731877f216e3a743be4feba68e3faaa43d347290d370e9a38dc2a8eb4d1ca3a5381a68e51d28f0d34723c151669a39458a3bf4d1c8ef4cb3a68e32ca932d34724c937169a38dc4a69b4d1c9a65015a68e40529b7d34726dd3bd69a38ef50f05417e9a3905ea75b4d1c9d65489a68e5222703d3471c0d32ee9a38cbb0f05354e9a38d52a8bb4d1ca2e5305a68e4c12900d34724014f769a393dc9d3b4d1c74e5313a68e4c4a925d3472495486e9a3921a9a834d1c6a05123a68e448a6fbd3471bed48569a39214a4434d1c9104f31a68e3cc2a1fd347287d33a69a38ce8a1af4d1c86b4e09a68e382279ad3471e693cce9a38f329b37366c9c053478efa1de49a38dfb23a94d1e9a389bf2872261472788ff1a9644043ba877918462c5c83582391b1e02547538faf1cde27fc3c08b790eee25bc7f7935d0d0e4d9c762939f150e2a6c8798efd2516429490893f915d64b748b990889c9f48dc3bf5211a422393c8015173a2e61df2802d00519594aee54d939ca77f199c3309012a7034e049df539d950e4e72611cc23268e4aec7314c238efe308c685877c9847308c3be877f15d62b547319347137e2a6c77e8c291bf61de2614cea71f5e27fc5bc8779130a50e48358c291ed22a1c7ff930712de44a481e9059266e33dc7e190f3295e4294996912498471df43c08faf0ef250247d78e630826053c6118db89b2b36543bf5089a1123862753d4751d4e4d14a4d91d5268e3ebc9a187810486040c1f793610ef200d489e839f1da250f48c28d0904fe4b2c1a08c9326293fae3be877f15d63be47f54ea79d4e1e047d794749d4f3a9c3be923b0efd3a9e9a28ea71f5e2de43bb9347130a526c7ee8eb123aa30ac54393db137e25bc8948fe916ca1df454d8d4720d6416458b91011d8e4ce4612877f15d640f49de928b2006402c808929f23ea422456a939a9d8f30ac8ea949b1fba36940188ec70efa47543bf91c7233e1dd2763d0450efe178c3be91d51d8e49dc3ba4fdda3aa4d1c9a28fdd1d4e1de47b493849fbb1e047d7947498574d84a3a8faf0f014d163bc934518561df47ee84f90de6528c96387810d0e410ca338e030bf214d4380917d1fba13e461592c70f02410c3438e030e0214d43be85f928ce165c2b685710afa340467e8d58a2fb1dd4025877f0e96120c8be8dc90c2e18fc321861924c23cf48f5856c9b9337247558f76a58f3ebca3a54a398563f74379877d0bc6528c963877e9fbb3f748ae877d09fa13fc69a86d725a145768ea8777006a51d4121934522ba30aca4d877d1ce6344482381351e2203dc3c093b307424d7c9b0868725863694684900f0bc6177c9e38d35279a3c8c9844e73a3aa1ddc9a28e7322ba30aca4d877d1bc24ca46d293cd293a500469685d526123c8c2f5877e9a5b34b43be4fdda3aa51d43bb8e731fba4d5c8ea947522ba39cc7ee8777006a4d14615949b09fa13fc68f93cd293a30b461f91c51e220e84a4d8d1f1b4a1df427e84ff1a6a475401a8243208e03dc3c08f5526c2))) (q (q (ReplayFast.packedGroup 4 0x32049d854639c3a4e04a31867b0efd518e7318de90f020ecc3ba9463267a3a140a6911d20960a1c7b052659cc637a412692651f5143f66f48e63270243f43ba877d209246443bf4ce98c9e41268248ce90efd41262f1938113fe41243be8ad51a4a176c2ea931320920ecc3bc53138f022de49898779287235dc9ae92bb290e2d946f48e6326060edc1d3933915363ffc58b8feaa67337a47318b8f17224ce41c0803105ce4d048b44d259bd2398c9c0930320920eb41d185e3212e067c11c8397071617541c683891a4a4e9471d8f050142027c809923121b63a3a824c5db1cc637a42f09049287e1dfc2ef8d530baa178c84b819f047231543be8ad51df24c142f185e10baa41243bf85df1aa61df456a8ef90f0250fc62a8e2f0ef237a47319245050a093c3bf819f0096451c08c8dad29120b640f881f70062423c1869168a60b1dd433d9305221e4114034947d1ffa0cb419781c6a08b398c6f49097033e08e4822910f006251528b4d16920893be66f48e630efe3be49c0943f18aa2a6c7ff8a871dfa2bac84b89bf033e41ac4ff8dc507ee4f0474e809521fa34fc6bb8779130a2c5c9ae8f39009651cc9c990591d26461c8f28b7920bd3a76731877f1d3a2d9454d8fff15d63be49f79381212e26fc4ff877511fa503c7f48d7726ba) (ReplayFast.packedGroup 3 0x4d7454392bb1dfa38b480591871cc637a49c0824d212e33a47d481370eee43f4a319049271a1be40cf83a1260605248ef877d1c1208e480a8e0722463cd41fb90d727823694a1780691e0a0754749877f27261dd4328924b0c36511a8c3d1872656429470f91f522e64dba674ce630efa382404a8ce90eea19ec3bf533d9cc64cf470e80950eea19ec3bf4e1d9bd2398c99e8e1d076643f4a3191df270209343be8e092092425c0cf92651f5240740a4930324561ad479983f727824f346f0946b0cf61dfa99ec77d1c12412432754638efa3824824864f1cc637a43c093811c3a518c3bf867b0eea025499e946b223a)) (q (ReplayFast.packedGroup 1 0x398c6f48a9b162e43f456a877d20924e0484b89bf033e41ac4ff824d28c62614a1c933d16f233a4a3992651f5241645b28137271a44049a787770df2) (ReplayFast.packedGroup 0 0xcbb0ef2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400024000000000000200450a0000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400024000000000000200450a0000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400024000000000000200450a0000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 79, 84, 86, 90, 101, 154, 157, 174, 219, 235, 250] 0x4000800080000000000400024000000000000200450a0000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
