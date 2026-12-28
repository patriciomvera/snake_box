import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xee1a433847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5702e)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232463889)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a25449815) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762dc59893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1822f45d89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x10e1c5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0xf61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c456831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be344678cb)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x110a1f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xee1cc1b833)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da394628a5)) (.fork (leaf 0x14224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45a899) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722d452835) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x620bc1682b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3a473867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844e821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822e45b8b5) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea1942a845)) (.fork (leaf 0x18e31461883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742a84d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239462865)) (.fork (leaf 0x11218f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635469893)) (.fork (leaf 0x108a0f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2b45288d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce19c31847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6a054)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1941a825)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f85d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625449883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1b1) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x19222424809)) (.fork (leaf 0x1762cc5589b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xea19422825) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1722644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2023045f8a1) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca33462845)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0x16224446889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e3346584b)) (.fork (leaf 0x1ca19431845) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c728e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1622b41882d)) (.fork (leaf 0x1fa2f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xce19431843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x10f1cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b839) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7)) (.fork (leaf 0x1722dc5a839) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da39471865)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbe16c2784b)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3a472865)) (.fork (leaf 0x10d18f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1a433827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x10d19b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6604c)) (.fork (leaf 0x1f22e45b899) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10d1df)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xda19416825)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12e25449883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1622b448831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2344580d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722d41c835)) (.fork (leaf 0x1161bf) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10215d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da39452865)) (.fork (leaf 0x1a224447889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0xee1d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2ec598ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1b432863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ea2d452835) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15626c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2644a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0xe618c29833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762d459893) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5)) (.fork (leaf 0x1722dc5a899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10e1d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xa213c2684b)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca31461845)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x11518f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x72064)) (.fork (leaf 0x1822e45a839) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d439855) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2cc52835) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023846f8d1)) (.fork (leaf 0x19623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13625c49883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227448821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x20220430841) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca19422825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63d479873)) (.fork (leaf 0x1722c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba15426845)) (.fork (leaf 0x202304588a1) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xfe17c2d84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16228448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32829) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xea1a432825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x114197) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e2dc53897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac32863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62d459893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1541a815)) (.fork (leaf 0x1822f45d8b5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0xee1bc34867) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e42c839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4e01c)) (.fork (leaf 0x1822e45b899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1a233c2884f)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5b036)) (.fork (leaf 0x1722dc54839) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0xe619431843) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x102151) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1da1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1141bf) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da39462865)) (.fork (leaf 0x16224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xda19431845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2944a835) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x202384688a1)) (.fork (leaf 0x19623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc35867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc79873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xde19c27847)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354628c3)) (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239452865)) (.fork (leaf 0x11318f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce19c31827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6b056)) (.fork (leaf 0x1822e45a899) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43584d) (leaf 0x121892))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f851) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625449883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043e871) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x10e1e9)) (.fork (leaf 0x1b22644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x2023045c8b1) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224446889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc29833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11620c05803)) (.fork (leaf 0x17e2ec5983b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a473869)) (.fork (leaf 0x111197) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19231c62889)) (.fork (leaf 0xce19431823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62d4598a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10ea1b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e434839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x87)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf61ac2d84b)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a84d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d2394628a5)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1422744d88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1722dc4c839) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1141df)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15a29416825)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625449883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10e1f5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744c821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3785f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa33462845)) (.fork (leaf 0x10c15d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea39462865)) (.fork (leaf 0x14224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12689c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xca18c22825) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d639c728e3)) (.fork (leaf 0x19626c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619c32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d61bc35863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62ec5583b) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b62744d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b859) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x85)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba16c2684b)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b472865)) (.fork (leaf 0x12223c46889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023846e8d1)) (.fork (leaf 0x13623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xee19c1b827)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec39863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1341680d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b22844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xd219422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0xd619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x112a23)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822f45d8ad) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5602c)) (.fork (leaf 0x1822e45b839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba16c2a853)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2df21c6c447071715bc29e43898ae22cf45c1438392c20e0a1c3c3ff07ca0e161d883b304750db61b689410707259412b43818d3e2df21bfcb830ade029411e437d81ee03e412a437b97ca1d5a1bccb23162215121bbcb2d17150dd647c88fd047d0dce5c18247179e090a1b8c423171625844ad436f919a2e1a1b6cb89127a07e44a0436b86ce0da61d483a504750d9e18982f886cb0ebc1d6823a810b0974040808504aa00f402980f486c73f847f842f385e6398a1b0c2f31cc10d7e1798e5e86bb0bcc72e42a1854236121adc2a11b050d361508d8086930a846bf4345854235f2161c2c31aed0cfe1618d74867b0b0c6b94339858635c219bc2c31add0b261648d5886670b246ab433185923552196c2c91aa50c961648d508647002c6a442e585ca33fa190c2e519f90c7e1728cfa863b0b9467c42bf857e337a162c2c5199d0c6e1628ccc858f0b1c66042bb858e32fa151ccb105460aec651430f8546327a186cb77103d0c2e5bb881c86132dec32c430596f6180a181cb770be902a65bc80a885bf0b7c40d8b8c86032c44324875685ff2cb417ec837147d0bee47d8b8a85f30fdc1f242f7800e1f443c687ee85eb39c4739883917150bce72c80011cb506b60d68b8082932de40a3814885e32b4c5c342ef81120202176c9f513ee08fa175cb551525064e0c98714809b2e141a8804d06b10ba65bf8713182e1c42173ccd719b20266325809917110b266a6825f1a9d0b0e6b58d6d028f2e040a386dd17050b066ad8bc71ab90af66c38d89055f05f45c042a19af209946bd429d9a7634e468a8bc11a2d002e0058d2b1a6d002e17382e905ca34041718cf30592338c1628cd505860a8415782bd05820a740058fef1fda3192005c00b18e50a7614e8c8085830b0464542bd857a3262157c2af19510a861508cb885870b0c66342e99a06344a173c2e505c60afc6938d291a2a345c6818d0f19fe33c466f8cd717763362151c2a3191a096c64742a385463242172ccf504c233da171c2bf0592338215fc2e305ca0afc15d82a3196632d46568ca11946327464880db191d0b961638cc285c70b1466842c985920b1c1618cc485930b1466942c79976000c65e42c59992097466542c385420afc65b42a1855e0a8465342af857a0abc64b42bd85820af464442c185820b0c7f68feb18c50b0e0058c7085830a7463f42bf85420aec65242a1855e0a8464a42af857a0abc64342bd857a0afc7f58fe918c10afe0058c6e857b0a7463e42bb85420a8c64942a1855e0a8464242af855e0aec7f48fe718bd0aee0058c6c855f0a7463d42a38542320c15182af1fca3f8c62d42af801631a2151c29d18ed0a8615082a31fce3f9462e42a3801631aa150cc79053b2de463a400b96ea319a004c009182a002a14ac0091826002a138c0091822002a135c009181e002a134c009180a002a003c00917d6002a002c0051752001a132c005174e001a130c005174a001a001c0051746001a000c0011742000a12fc001173e000a12ec001173a000a12dc0011736000a12bcb7b16ee2e5212acb7916ea2e4a11fcb7716f62e4211dcb7516f22e3a11cc00b16e6002211bcb6b001508ce5b2800a84632d04005422f95ce002a116cae5001508ae571800a844f2b84005422593a6002a111c9cf001508864268006843f212c00342159092001a109c847000d07e6422800683ef210c00341f5907a001a0e4c83b000d07163fd800283731fdc00141ab8fda002a0d4c7e90015069e3f3800a83471bbc00341958dda001a0c8c6eb000d063e374800683171b9c00341898dca001a0c3c6e1000d05be36f800682d71ae4001415d8d6e000a0adc6b500050566359800282af19c400341558cde001a0a9c66d000d05463358006829f19a4003414d8cce001a09ec665000d04ee3318006826f198400341358cbe001a08ec62f0005046e3168002822f18ac00141158c4a000a089c621000d044630f8006821f1874003410d8c36001a085c619000d042630b8006820b185400341038c26001a07ec611000d03ee307800681db175c00140e78baa000a071c5d3000503862e8800281bf173c00140dd8b96000a06dc5c90005036600385c70009035600385c50009034e00385c30009033e00385c10009032e00385bf0009032600385bd0009031e00185b90001031600185b70001030e00185b50001030600185b3000102fe00185b1000102f600185af000102ee00485ad001502e62d38008816f169400440b58af60022059c575001102c62b98008815f142c00440ab8856002204ec4290011026e1828004812f0c0c002408f86020012046c2ff000901fe17d800480fb0b24000407b8586000203cc2c1001101de15e800880eb0574002407382b60012038c159000901be0a9800480db045c000406b81820012034c0bd0009019e05d800480cb02e40024061816e001202fc0b300090176058800480b301ec000405780f20002029c073000901360378004809701b4002403f80d6001201ec069000900ae0328004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x39fa317ce890c5e3a2418b8e8a8c5f2e145c388591d1518b679484231e5518ae316862b171a3e2455f8f868c5b2e14316862b171a3e1c5608f888c5b2dfc7c384e71f1118ae7c384e31f1118a67d8855d1f5d0c867e882951fa50b967ec80091fb50b8e15f8d1105ca18941718cee857f0c8431482e7057d18a63128cec85cf335c1738b7d012a336211ec23d1705189e5c081bf00aa06c2312cce5014e339a311cd391a761ab435382568c43022c040461f8bbe1a5a30ecb850bda268c236461b84ae186613082548c2f179c38a4615901e2272165c00106220b2a309c21f04ad17f646e85fc8c232b345528a9885970b44165460f9536312454a46038c861d5a300ca631491149e5be840107ee149c1c745ff9eda12847b745fd91c6095a2fbcaab153117d62e485d68bcb051c05387610479177642a8aa915310e761ce88db1709175e435887107c917565c68a23187628922e9c93b171117461cf839504a9173e5c28041073e0d4a123c247170517364f089e3047d172e3878b7e8b9321541ff8b848b8f07440e9823a8b8b2e141ac804d171a11e4238809700e209522e1c7cd05362dfa2e0c83712b516fe34e8b7c8b7b074c04045bb90d221bc11f406380c62e022dccb8d09a210fc23845b78936127412a45b588a2113c11d45b39712250461d89428b6324f45c445af887a15222d6ca1f171908865c5895b044225422d5c24d0489169e127825481af024c06b45a58d521aac5cc45a194a6293c5268a5104ae1a8c3528b988b3f3db452a8f6e8b3b25e44bd82568b3708645db821c89c7138c5598b848b2f04a421c458b8d5e1ac45cc45898c7a1a5a2bfc7230e3e2e6220cc91b083115f65c2839304ae200444d457b92ea25bc12b45798aca0eea2bbcbcb036515d63c28b988ae7295c52e8b98896b12d45c24561965a04f44ad455f92aa2e2a295c9ed13d608fa293c6451711148642e88948a3b0e4c44b451b9b863762287ce0d04a6383a20ecb830db21072013c027007e00942874515928a2e22213c43d084d144e21b83a28a1f13fc5c0450d92b6308c4ac415596fa00cc0aa86948a172df40a9814f0d2914262538b968a0f2e040db8bcd036114165218c3f148d140e209889688ab05ac22a44ff856203d227ec6c70d7913ee7cd826b1f3913de15680f4844304f411044f18556115a275c43d0a8d13a67b68f6f14c6299412b4029971620dc596802889bf0ad407a44498f92112226dc257101e2512266cbbf01dd13261f38bff07c5130e76a8ee4895f3cd41348f3688633eec21840279702009c01f802509470ac407741b983722e12244cc010a89119e3b68b8288bf10f429f445988ce3f12218c4671f8510ae5278a4d173110a621b80ac8747155c2a342e18a8e2f7c29e427b84f62f7413b41c9970a07240fa889282bb2dfc3e4815c82930b840a4423593d208a659786d9147d06e645d88af112d057637d80e8829320645c640e996fe1c3c0c5870c815312245c2403382a200ca01ac6fb16ae2a6a019c1b904ad00c659684a2805f1b3412b402988a62542013c149095e03a40538031006600bc5be804b006a009c014802504b62e040db81b1179a02a411a822902ba2e1c2c68b7f170a2df412d8ab108660e8c22b415d95aa16445bf8b85156210cc22b87c90df61054387818b02ba2e1a212c55b03aa150a0dccb8508620854449415d970a2154236889715320e4c0ae81b90c6a08fa1d1cb7f0f920e8c31e8b89074e052a1d1cb7f084a10ac2148b8c8297156c2a14149970e2e2c4e080e9014e00c45bf8033170a00bc5be804b006a009c01480250006096c5c081b703622f341d18837085e0c1430285bb0e5202a42c888550866115c22f8458815b15bc21340a980360064007800d015205240568509029512be5c38b8b01d2012c0138025095d10c60a88430896b095c1c9885110022262259ca9918b22a5a257cb81036e06c40a38bcd15b20bfa252cf6d093e3dba251c83712a1122645488b3112d11b65c288951886224a235c9711731119e7df82711f81119660183ea88c71d2c3a4823e88a724542294461969e2dc222fcb8511ae2adc44b445d8df62a6a22dc11d047d11665bf8ab116fa1f2420a86fb0d2a1c3c0c581ab0e4d0bfe4f482fe88af079c13b4433934610ca22ac1590e19114e489823e836f06dc5c044498fb6076c13c441391aa235c5cc41f988262e120aacb8502aa0e4c12b81f9112510e623a8bf108ed109e0ea8426886726b44da8b89074e0f92218c1f904ad08861108256885f2e1c4648c43118d10b640a8b0d143d0db61b68b8888572e14363823f10a2202444a4429887a109e2ac8544884b2dfc5c2870d0dea08fc4288895100e20245c48b8d0aae0e9c2a1441f838a08fa20ecb2f0ec5106648c823e882f215454b413182621b4c5c640a7814e2e0c32b8b8a882b2dfc3e486fb080d104e428840f900e2252203cb7f0bda2ac43864403971a11c423c8071093609521facb81028a13d40d643df970604e412343dd8e321c7c1c143db84be1b1437b86bc83e3097c0f381f117061b6c35e43d5971620d44a843b992b231044ab43ad97162cb447d8950874b2e2c4b18b2912a50e8e56e81b183622e021d0c8cb187e233a1cdcb1116260eea1cbc9f113e608fa1c9c8d911a6095a1c8cb8710e22b4c463438f8d36) (ReplayFast.packedGroup 6 0x1de41518d088ef3341468e42e59f920b921adcfc705c90cfe7e48fcc86673f1c7e642c5858a36e2187c2c51b6d002e162800b1b750b1e1878d9e858b1de4199835b067e0b1c1628d668ef30c3c6d1476d861e3682172cfcb05c911667de84588c533eb4314476b9f5618a235acfa90d691da67d386b489f73e1427d46719f0613ea312cf810c4918b67bf862486c33df41b0435f9e4e0d7a1aecf2506b912be79184af0c5a3cba257c4af1e750bd673782f4869339b41a4433d9cd60cf219cce6906710bce71f82f2865b38f4196431d9c760c7218dce39063519066fd86379bca18c66eb862f9b820d166d68337857a3662192cd3f05cd0af631582bd068a0cdc6af8d3d06490af615e8d8a8c5734b41b1cd051a310aee64e82ba8643326c15d42e586c60b941908fd685cb0b947ef436386c618ac1908fd48c570b947ee44fb89f63e643158f8e89f713ec7d146258c4a3e5c3158f8c8c4b13ec7d0436186c23e543158f8a86c313ec7cf435f86be18b4799435f895e3cfa1aec35d0c5a3cc21aec4af1e790d361a6862d1e590d362578f3885eb0d341ae82f51cf50d763188e86869b18bc749434986920d3417a8e78869b18c474243498c5e3a4219ec33d06920bd473b43498c623a0a19ec62f1d1d0ce619c833d05ea39d219ec6311d010ce63178e8c85e70bcc19c86711c950ce631b8e56865b0d8419686711c910cb631b8e54863b0d7c18e86711c8d0c7631b8e5286370d7418d86711c890c6e31b8e50861f0c3c1a682c71ac60cf2187c2bd1b1d0b9e173834906720cb46b042e7857a363215dc31d0c4a0b9c18d82bb061e19022f7c5ef008a2df23b3cf1f08023c7234dcb8713822e2a1a9c03f170a03e4029810716fa0d4c200869a8ecb21545c345718ae217022dec25d014a16f208cc25f02ee04fc08c4601905a180234ec00110ce20cc3ff43cb82e20f2a31cc3fb0d3918ce12e86390c650a5614a8b4716cd020612e80870101105e55884168847108c4bf83e88ec7097c21d81230231149e1ff85268b570974052808089d7155c27544fd84be13f22cbcb8d093a165a2d2cb83027216aa2d0ca4d149e16942d04759937627041f5446184be05d40a0811880130024230458996fa19d42c44699954a2b2c54c45a385661f822c2cb7d0d32307c1c044d384f22f5413e419d87fa0a5426985850b45066e5bf819b178606723aac545180615023a9c54717c6150222ac45516fd133626680f2887310e45c647518ed62e0a3a7c76717051d363b48b828e8f1d945c147158e2a2dfa1ddc3bb17111cf600087fe8e7728845c6473984e22d12394c005109d1c9e4638b868e470a542d146978d2e2df234ac69516f91c7e34c8b7c8ce70984339471b92862e2238cc95917151c5e4a98b8a8e27256c5c54711927e2e22184c0a706111c3e4a08b8884d309a44ea470d913a2e12385c89b17090e861d08b868e1323445c34705919e2e1a381c8c9170d1bce4658b8688e311c45c646f184be04621dec3bd17110efe1df8b8887870f0c5c443c187822e22288c25d01010d461a88b84805b096c01641b383662e021a7c34f17090c1e002830688f311e45c6446f88de2e3223ac475171911ce2398b8c88ef11dc5c6415f84ca057a135c26b0a2106be0d78b80834306845bf4197832e2dfa377c19d16fd067e0cf8b7e8d7b097c35e424184822e0a121c243170509161228b8286b30d645c2435786ae2e12376ca2517191bae3898b7e8dd31c345bf46e7944e2e32372c89517091b8e14a8b668dc322645c246df92ae2e2a2f9c951171516a60048b70877328745c6433187722e2a18fc25d0c65011e00485a8808b011c0228b850be62dfa163c331063e350c14e8d451a5634bc68d8d03058d0c7e695831e8dbb073c36ac2ad05051b4e77d857b1df906660cc8b7e8d872df43e28649071d0eb65c5883707591aee5c08139037606da216c42d17191ae6220823a8d6f2a6c6228a928c831904657431f863e34ca314c6291f691ad63148fb285cf0b9c66d46258c4a33a2359cacb15351a7e5c48815135e24f2310c897170907660ec86208d3b2e241ff8405170a20544a246939f222b547c94691825601d410e462184ba0ea4310468f9c1a1de470746879df6259c77e407f970a0d4403f83528ce3390c1598e408cdf386c70e8e0d1c1e38045f38df88cdb3ae446d8eba8cd71d8c5c1435586aa2e12334cadd170d199e1c285488ccb0b6c5c446639556183a30ac3930c2a095a330c591050506d60da8b808cbf0fa45fb83e28cb32e3416d856508e1195e4b1895f1731193e47d88ff071519365c682d7093611d2325c55708e1176637b86fd047d0f2e1478278864707bc0f6823a85c705c413c42c9825e166a161c3cb12ce2e22160c6ff0e0208fa15fcb8d087a133c238413184b61762097c12f02622dfa150cb830db21dcc3b3400b8582192c15082c3058a35a4164800b1a060afc6858323053a347a005c323053a0b8c6918d350016352a325c2bd1b250b066d38da50c9636541608d968c970b146b2833f06b60cce15e8d90858b0ccc325831f1a6a0b141718d248c97351c18f8d2b1a650c7e1628d211a060b1e1518d06858b0a8c15f8d0c85470c7c325864d058a0b1c32082a28c9b0b9c66e464b8c4a33aa320ccab00c632b231bce4d000e393a318ce7d000a))) (q (ReplayFast.packedGroup 6 0x266a06bcb7d0086102c06b42e78aca0b9a3a3c4590ed210c44e7466b8e8e30cc33549d585822a4a215c505106e10ac56d8a3e93a7214442b823e939b0a2c2c884d292e7215454c494595522a724a1c80b0b591dfe34d89bb0991002e190877f128636a40e189cd0015250e187800a8387070c6ca49419e8227bc7a143219ab604bc6ae42bb92820aec2f7832092832dfc4a082bb12e62df42f8832092832e141908049057524d64a08b89126a25145c247679e3e3c744e8876712862e124e8c40d16f9273e7e782e4939b0b1c16248bf917e2e224e5cb7f006e134438cc12d033107d60fa82150e31272659789e91605271e10a81f50e2d271611f852b0db60f6a3a6c74d1705270e5aa89df1605270610a81f50e2526f601b802c936f307438f49b5983e14524d9c21503ee1c42028c02700a200b24d7c4f5098d255e5548956934f20dc525499d82f62646158827a931b2afc4c5c4e31719261e31081f70dc9261610a81f50abd10364c289b5081a2e124c2c9b3171125f601d802c92f70444086869492f3152c2a4406d835a01b43ff497780e6095249ec93d0e1924762b78548920b0aac48e40099656002209ec5f3120a1c4c09e825692a33dcc7ba84a51ebe3d82401c8030e790e7e1cf834e85cf024c4a841cb9b7a072c6df42a39c1a1e0c707429d85460a74173422f845e2e624b9c321008a0aea4b7ce9b1d5925ae6de871d1b7d0c0636587d30601070e6de81c31b7d256e08785ca91cf239c5c349599ea63d824abcb8d1562138c4a78b7e92ab0ccc1ad49539bc637aa4a8c12d042d1e1e70687871c1d167677d859d1df9053e0ab814f0e1d253e096847680132b5c004494d95622a520a8c51502a216c20f2c8070e79078e0f181e5047517ae5c285eb16fe13445c68815157e2302379cb870de630f41b745eb970a17ac56286e0928f1b1411f49459cca0524733490392062e2a4a1cf1d08223c7a4a0ce6505be399a468c49911a124fe389813d0be51afe35f86bc8eef1dc43bb493d98361c2a49dcb830ee6226a49cc2b101d51dde3bb8b98926f3bcc78249359cca0b747334927856224760bd827692370ffc1f28919862a0c441914905970e2e2c4158713042a1c22481c8f107061b7a22bc2ad08ad23d65c3839304ae20ac38448f19716308c32988c891df0fec1f248ed8dd2042c37548eb954a2abc5cc48e99eca3dca473c83715a61c22471c2c304a9234e338862d08b21da4199843106b5234624b8b96919f20c440489e10e7923363ba8256919737ac70046e18c4230dc370463f8c7e0c7a3a6c7750ca61d32464cb8b0706095c4158712918f18ec18f48c584ee2f4c13e48c38bd6188408985ca91831b94086870c89b72e241b683830c8e136a45fc38304ae203c38d48bd83b622ee2ad853e91732e2440a8b210b6122d65c285ed157a1b92459cb7d135a17b4458cb7d0c921f4c34b48ad855a03aa454c7c310f61eea16ec2df05ba2e22334c6690e4d2036406869c914f2e1426a804306a122961208bcb048522760f581e90ffd226e36c875091332b5c2d442238446089c5cc489783ce206a113c227045a2a5a3c0cacd15462a723bdc3930f021dea44acb0d0aba07542a1489383c2077c3ff488f8bc204c2444cb7d0b42212c412c5e70b09201640288250e7921f6155828290f71be437a823e8bc7178c09848798242050437848778dea13f2438c6ed042616b2432c9db13ba08fa430c8090e79213e3e186fb0f75185630a8b84909b119c615874c908b276c42245c78476171c08c484b94a2294c12b409981322df22bbcb7f037e01040cd41b1970215dc0d848498df62aac54f484786262002422c80b0d391ae621f86b881af2df414b80d6856f0a9c15b8b968ef32e245c282dd158e0c2c3bc8ac8908707ac0f4823a90832e1401d881e907f0b4411d8123088a07a441ec13f0de120ee226844b047520e65bf84e1025a209e0cb8bd10331208e0dd81bf04a9208604983ba903f2e1416d84e106a1207637d8ab10c1d206e155828f02c60a0a40ccb7f008206fc37746638df6198a40bcb7f052e04840cc4801807205fc0164411882226bc5c447ff864e0ca411d47fd93ca279c11f477b88261dec1c947fb93ca1fe6418873c85bf0b7c40b8b848fef3d447b1434d9e8a3c841a647f59dfe3c3a3f9cedb1de11fc676d8eec8fdf3af476747ed9d323aaa19cce991d5d0c6e18d83388fd7384c71247e99c2638aa1a2c3451bf91f9e6f38dfc8fc7379c7014337866e376215ec2bd1b691f866cd8db48c830af46d746379b3636ba318c62f0c823852317c3450c6e37fa1a2c3450c6237a21a2c3370c5e376a19bc325068a3712192c2bd066e36c2177c25d00260d9417742bd864a0af46ce461b873e238447283950c351de64e488228c1b2724306460b95be182a32dcb3f0cb5181e5b086068c572d7c535462996be20821b1cb5f11e90a8e151877885cf0a8c69782e70c563502192c2a3064a0d8c69844fb89f618a23b5c4fb0ed519c6338876a8fa33da47bc47cd9ed63dda3e3cf691eed1f067a58f5c8f7b3d2c7ad47b79e320d7a3d6cef71e151e7e77c8f088f333bdc78447979daa3b9a3c8ceb51d8d1e3e75b8ec88f1b0bd475142f39c620bca3c5ce3305e51e267058e1e8f0b382c710400b801637423bfc00b1b9d1de669783248547) (q (ReplayFast.packedGroup 6 0x1cc44e444e789c6139c5c68bbf95562dfa354c6a30d5213a25dece37053638d2162c2c51b5636ca5ddcad3170d2ee633c888e976f1634477c3a711dd0ee65c686d1102a0ee462985ac976b294c5c4884b0c8a0db236ec28902e21b725d9c10f04ad2ec610b807704312eb616c846e97532e040b381ac838307040de8b96974f277c2318b02974b18f418f4ba3971617cc626871697431a6c4dd83ec932b265418b83e4973f1a6c1f14b9d953a30bc5494b9b8b2a05ec1414b95970a0fdc16d804c96f70c8c58386f090fb073c43e43d59716244c1ea496996fe179c5bd446b92d211aa5c9c83717151e26098888f0f11245e48b8b8a9723204c3b64b8f97160e0c12b882f0e252dee0818a2696df0ff45cb49f58be21b92484c90913e92d860a68b6e964b2e241e08bbd07851e260248b848f0b1e243c28e0d1c1e38146fc8be71bed053638f814d0d2d293e145893583b60a0a3e0c55d161a2ba2230c12508c10d7e5b08b8c867b0d7c3e0431d863a0cf2163c2c71b950b161628dcc8f83293c3e04349949e3d6217ac349126a0bd475247db86923a8214fc3491d3d064e2f7819285370a6c5bf829f0fb62df22e1c87b0b861eea4fac0c51649216606188588f6f031c4fa85bb0f1a1edc39e47fd818a1ff2563c595051605ec43e48219712159441042df90160b7a517c851145d246e5f1891a919f2174467480d93b62032512c4cf09c2138c5bf86fb0c1d225e2c888968ff7244c3fd487982c221e2400c31910010e8e4f489d713de0e8c5c642ef801a0bba45ac0c7116926f602d89bc91a723842e888e511a526d62558ac6936728945c04009937e002210ac1f7171208544da89b28dc31b845c249018e661b1437a86bc908b2404422430b82920c2a186c14906191f8619087e081e3028c0784497971a138c24b466b8cd62e0a43ac87510e608fa4c3cab1130d137634d89bb07d1136626e84d9172d14362868b8a86bb3c541ae4b798b762e1a5bbc9ef13d214fa5bac28d050a2e5a24bc49708f12dce5c588fb16621b7a5b8c5ed0bde0d425b7c98704ad2db65bf85df14cd2dae36486bc96d316442a14b67963e1b8a5b2c40717092d8e29f8511160d2d862398479025e138c3744b5f83ce2472593c8b5047d2c1e2218445047527165838b8c8bb7176c09848b5818602fc39689c48f7b205445a40f381e22ec407947678ece1ef24dec16513792c8e5918b27172d0f361e68b8b0d0e2e225a2c9a1171129664eb8ad3109112be7808a591e2212ba5a1c0a31705229601080191706169c05188a4968336f40e68dbe967f2df41c78c170b7d2cf63a0873f047d2cd60d18256879b3bec1e68efc965734ec0808d3896372c6c3714b279d720e7475d4b258b9a202c39e4b239d763ae41cc87f5970e19b45c2439d873a2e1a1a6c7f5069924464888b8a963b21cc1604b178dfe27b45494b159342266a1c8cb87106e0e420d0cb7f03422ebc0cf4b1381fe1a9c5be4b0b8e5e195446342fd95a60bf2573c6770c761cbc5734b078da22aac2d6485986ea18fa18bc317170e21645c24b05811e0952580c21700ca087257dce011c2d27965bf85ed13c92bce4dd8b8a8b4f09342d34af1874e156c2a44aed971a1b342d64ae98ade07543aa490f9216243c11f4ae7921e195418f466f9c3a19bc6fb8e0095cb177c09842a385461e1c12b45099eda3dbc2ff850894ff0e5c53f4ac7895209545318ac695c7293c7ab43bf97da0efa570c64504ad2b7e340867f047d2b7605385f295b7029c2af4ad9937617ca16ec74316622c0a0a4c2dd02922e1256bc13f04791cee39d8b8c81331f143248696812b025404c4ad58e6e2c44581473b8e76309c3734ac98e862cbc58142df900e0b7c15f8b84958f000c12b4ac5906a1cf255fc2a9036d2ae65878b0284832e0c1228bbf048106ce5c081b3176206d255bc121156b0a5c10b4ab3824a11c2550c85b10c12a3e5588a9e8b8326ec2e04a85905e157a540c9d914ff2cb45814a7d859e08ea460c0ef00ba03aa22dc58d06cd071607681c508b51c3638688c1042a095a1cdcb0f07360b6c5c64a7b970a0b541ac4a6b81360952533cb7f0da22aac374445f8aae117a52ec559123925061b488ee91a7099412b47fd8ffa21823dbc2dd17091e360a489d30e791db65c489b50e211a4e34988d28ecf1d9c3db434d92821d9c1a643618d260d82257c767095d0c86190876c863724d418d433d926a0cf21a4c93506910c3e49a878c858f0c8418742bd86420b1a15dc2bb06420af2162c32105890d1619082bb068918be19082bb0c5d190615d83210c8118c615d83210c623892192c32105760c9214ec32105760a72338c6930ce113ee34984fa8ed71a4c3b546258d261892316c6930c591f064a087c08f7b25043de435d8ece0d721afc7671e360d7a52cc9411e8d293e4a08f48949b19d433c823e82930b7c0a48b88947b19d433c82ec80970664025819e947705d40bc823a830b051412241838306061411d4a358a1e386a518c257109620b45224a2f90660792484c907121208fa513cb7f0e2a309c2e54a25835e2f5c0db483996fe010c14b883894473ae430d8eba944338341338e0e943f16645ab84d2943b0c4418a823a942b194c2af49fb9716259409b86de93f32dfc2ef89e58fa61ba219bc2bb064236ac19b49cf9376) (ReplayFast.packedGroup 6 0x2e7a470c8e104ad08be20d83ee844b089411748cf970e21ac5c588f713762ce44cd87270e1217cc544810511e21b6417e48a78a96159c2a347ef8eea1dcc3bb88df04ad1da622c843112a90fb63b4843081572e140558b6f06b102ae0578b6f172e02ac1f647978a9615a42a247958a9615445cb40ad8aba2c842384097895a12dc056812d0d26025c25c82fb147a2d5c3ca8b0317162cc436e8b828f2b1ebc04b46938aba2c342384097812e02b439b869311f62e2a349cca51715025e056809711f62e2a19bcc751a060cda320cc7b0d250eae1d587ee8c630eac3cb44c38756130a15dcd0305750d166818c75068918be6818c750c5d146e681864089e7340c63a8630864b340c192429d9a060a7223dcc750a35002e63a800b1bc237d222ccc7b08b110c663d8430876f0eac768435598ea377a0a1cc751bb902d61d58ed2812f025c2768b80812f025c05a80ad096e12b43a58749186e050c64640b5815a04b42568b57096e27a41aa4097876e02d40568743170604b45ab829b03ba1d243a587950ab2025a1dbc0ad025a12b45ab84b713d20d562ac8471161a2c0c5968b8a812f12dc25684bb177611c423d821d042e025c04a83b7081a2de465140b5816a2e2a0a1cb571776277c5548a9f058228bc5c3409786b2013404b85a6816b02b425b84ad1776329405a88cf170d02d60a18095015a32943a18b83025a12dc25684bb17762e1c0ee8559191a327c57a8aff04322ec460680b5049e325c5c284f30b6e2dbc0264143815a32940a18b87015a12dc2568bbb119d050e25d84ad06aa229c5c280ad16ae04b425b84bd09722eec6468c9f161a025c5c38c8b1426103402683510076050c5404a13961a277c5c28b57095a12ec5dd869700920d441fb85b11016284c6508a80994b2d5c25b84ad17ba3232467cc8d15fe2aa44678ca09947277c5868a9f142616c20a1c55903ba1d0c5c185a7043a0a4c14c8ca3070a050c65286f0994715241f6856d0ad2328a652c14705fd328e0558b9699432d5c3a4874b0b76319e1608a9e917326b445c435586b210345c288a718ce0d52645c86b1915327e096855908f525ee29586db147d11f64bd8702815b11f45c580ad170d11f65c1847d1715327612f8384993725ec1c1825703ee1c6a23ec4b7095a2eec0968559191a11ec6068b87193212dc25c847d03b6151264ccb3913ae325e41b8a48809f013c0164be18a8e2f8429f4c9396762e8a056c4b7095a12e45dd80ad084e04b42ac8c8d167611ec4eb8837192523363b988cc992b048c3784c9394aa2922648c0fd06dd323e01d8bf2991b04b42ac8470991726845ad867d139d32265ad867d0f75321e1c2853e914f2e141ff88a68e8f31ec3b58746990b143c6fb4c8395561bec54a4093961a024c5c447e98fd20c72640c063035931fe5558c2698fb2aa44ef8a9498f72e2c7db8b3b1f710eae76583ab1d962e2c47f8ecc87572e241d58ecc983316dc460841b08422342133c38f18320e02131c26704c6095263cc1691701251e2ef894698ef048c41e4c759ba607746ea4a35970637e47028a3498e7155c1d3853e98e30ffc1f2445f8b1a0e9c22f4c33986614f25e4c479179211d2637cae31ec921b6433886d047d31b65c68a510dcd31ae5c682db057d1fae3f5831a98d32e3416d8c68809317bc0248b7e98d3155c23c4c6780921a5a632cb8d14a21cea631c5951209096670682591c1d31862ca86dc98bf0fac5fd83e898bb212c5c64c519716157c628871698b708fc487873c98a72de43794c4f876a0f8a625c125023131262d382469853340c6144c47918a2dfa622c29f1d61310e5c489ad0c92174a620c4d708f130fe2ab843d08be2f842a3494f971a13444a74c3b87f60fa261cc7b11c4530de42e8863047d30d65c68aa90dcd30ce6038542985b1ccc39a823e985334ac14e4c279536312c54c4c1f8dfe1af2523ca451882291a60ec17702fe0e12171c17302da0e12029c44715d100fe14481db05c500f601f805306a900ae01e802b06a919365c682d70c9a2f2423c4b6f87e62dba60dc04500861c2a60bcb8d04aa0b642014c159d72174475d4c13863a385c7144c119d72234c75d4c0f83b6164413c4281839e0a02605c0630e4d2ef6091847080cf0eec03383c28287050c3b1431d977a0c7218dcbbd06350cb65de832c8f172ef43c542f3977a0bca602cb8d0aae10dc23c44e7931a139c5c24c0188162e225ffc9e917fb2b4c54e4bf990aa2e141d383f70bad2fd6155827697e7016c0164bf197160e2417e4bed8a9a154c0e047238aa61c8a5f5c28910f92fa65be89ad0bda1a5a4f1cb8d0256127423b49538d0e3baa337ce1b0cde1a3c4a9454193c6198a059c0b3016211da25fc543097e15025f3cb8b167219545d14b3589ae133c2ea49619b7a1c946df482b971620ac4b0850c91cb3ae44728eba8d1723b459a86ea8d131a2c3448a2697cb155439144d789ae26345c24be391ca1c0a5eecb0d15012f6e38a8c1b0dd51efe3df87cb17312b865708b8897af001412b4bd597160e0c5c7865306612e465c682bf099e01c6038847895c32b841b644f7971225845c840699706028c15684f700d2090a5e9cb5915912f3e128824b172d2f3600b801107092f2e0be84f0978f051c12246338ca218ca4e1c9c317192f0636d86bc9393)))) (q (q (ReplayFast.packedGroup 6 0x101e5bf85ed156203a2058c0b1004a2e2c47d803f16fe12dc25684bb097a12e45dd8b8113d226bc27684f9170e2cb42aa82ff106e051c5248189124e2d5c37d83d305622e3430d8a63094e12a43348693025e101c5c28c6116ea0a0a334cac90a5a0e9c5c1824115c2000c2d3461b97922e32058cb81007e2dfc25e84b90cd22e2c01284ad096e12ec25e84b9135e2cb44f48b8705fa20dc01f8b7f016226743a18b570df61eec478875d174502c65c58025095a12dc25d84bd097226bc59689e9170e0bf45dd8837149206240a388fb007e2dfc5c180b10c8a267415a83d3171a156423c861b136902c601f8b7f004a2e2c47d84ad096e12ec25e84b9135e2cb45c380b109721bec49340b18aaa27a417e8bbb106e29240c480b104421a6c1f1466985361f2413c461b849e2bfa1e9cb5707a62c34434886f174d15565aa886b139d009601f8b7f004a1f2425e829b181d0f5e34d8ca48177298c52040b196fe179c1eb86a114f20444648402583b612e425b8025017615541da853f0ab22e345c08b8b097612e45dd8b87016226722aacb811716009405d8b39097212dc45d803f16fe12b425d84bd17762e1c41b899d0df602dc0848ac7171a156429f847108f20ecc1d8812f024a08ec203825b17e62e1429585ef032600e454486010b0a1b645d941099716259450a40bb89ea2e0205bc7410cd100965c584b9096e009445d84bb170602ec1da864f0a7a02dc20683e4816f2eec01f8b8b11f22dfc47e85d9097212dc5c183b517c215645c68aab13ae2f3c2ae8c6d016e00940848645123e095c2d688cf0d8e2e0461b80aa82132e2c25c84b717060ed45f08559171a157405b8c4d004a174c40a80ab170102ee0848b82815712e425b8b8317c215645c689d70a9e15545c584ad097613b40558b87017623c4416410982122e021f9c837170d04265c5803f16fe12dc25684bb097a12e44d78b8712b60fcc20689ad16e20d441ac8b85021200fc5bf86fb18c5042630d89ad170a2e1c5c584ad096e12ec25e84b9135e20dc45d8b7f17762aac4eb8bcf0dd204bc363883d195604245c3896917c504261c18109195e0cc42b885bb026e0b8460588470701186e5c684270ab211c45c8812f03261ba46558a7914e6239c5f881870c35211e4238384995f2e2c1c18109195b19441984cab8d3632924adcb87095a12dc25d84bd097226bc41b88bb007e2dfc5dd863d0c8a256c5638b8d084e15641c4853f08e211e41d983b1025e049411d825b0a562fc452486010312095c34585e714f21c545f4c11302061bca563cb87106e2dfc55589d7179e04244b485e711da172c363811318a5042612b884b09ee0424524495b89721bec5e543f3895a12dc25d84bd097226bc27c84ed171622ec01f8b7f1776256c563869717d2179c5b88b8507e632ac3cb8b7510f932ae5c68aab13ae31ee2d98bcf07050f5e1eb8b7e979f2dfc52986cd148e061c174495b89721bec5e543d78bce256c3504025970200944d084b7095a12ec25e84b9177626bc1eb48cf96fe25a42f388ed0262289c363810f047e18f435043d7970e2e2c41b88ce87a7275c42440259706009425c84bd08ad04261c4855d0a8900965c1802516b600fc5bf8bbb021221ac5c3410993ae2122012cb8d007e2dfc3e486fb096e12b425d84b903aa156429f8471025e04942038b8507a60f5c1c28b7106a2171401c80250b0a0404266409d985631ea01fc09d007e23ec5c5409782120e3a01fc097171a02745e784b9097a32ac01f8b0d13be2d5c5818b31171532ae0ee8743051209e2630c41b07e60f9a5e7cc61170527d64eb86790cea2e2c59c8a89106e1b6c4bd85bb06ea328a416c4ad096e12ec25e84b9135e2e1c5c5883709f22e0c5f082e103aa153c1c48bf11746051c0538bce813b12e404e803e8ff310344d083e482430c8c29e409d813a2e1c04b812117191b762dd87f88cd319545d2412197160ed425b84ad097612f425c8b81135e275c4fa8b3905fa051c0908b8b097612f425c883713ae322c5dd8c8f0dba2e143348be7145e20b2090c121070927d65c084bd09722fac5c1482d8582328236ec69b07ce10346478bf3170a2aa440a885513e902c659c80b0813b076c04e40b193ae322c17e883707c61b6c34d8be7174616ec32988e70e4e0414416409d8dba12dc25c853f0a7a02c45c38097171a155404e8b8a99530ac4330409d970602dc25d84b919160e241f183e50d36027425b84ad097612f425c8bbb170226bc27681c1172e275c41b82fd17ce051c36d85bb05521c9c03189b28dbb12e436e4bcf89da0adc5e78246994f0e0c32285b2994b10344d083e68ff3202c4f087f89947202c3fc48b98c9222e2334c4bb097a2a3453b866900c625f40168b850be226b440a86e48ed313ec35a876899432aa442a8a9e8243077c0904c9f91f62f72645c8f7191531ee06780d51059092e125824698db2e344098c6c98eb202c419873c981b13dc5704bb1901616c25cfc7490e9616ec231883312112de670682631c1d2bfe05182468bb717ec16085db047d20b64258a490a0a20b436c8256824304843784a8996720bf245dc3a7117517a637085e90c292986096869292f315a44bc404f804e013a04bc097097200fa52dc0fd0d29284e52d8a61173125ee4bd823e92ab1ab412b48f19376) (q (ReplayFast.packedGroup 6 0x31c484445993da1ccc48f443b8876075c23042f58f160bd2187c78b061d0bce179830e867f116419f433388b20cca05ac0b50c610d5605a8ee0858f0b1c1aa42c5858a0d52196ce2f0659050e6e481429937326c5c44ba796ae2e9a1afcbc506bd17a62f48b8492b72b4c4ad4c7593b631d2651c8f919452fc62b78bf090b302f442c47b7818a1eda3c6c0c5018e1e323fec0c10ff9339e21a816709a226ba303c4450c0d11d64ee84748533139414c48b991722e22133c26716f9064e09781928e7f1cfc4ee86db10ed339606180bf0a55338e2958c9088df11bc5c64ce1874e30ea52fca5f0e71337e04385aa99bb15742ac869f1719284e5098f6e983f1b5c5238191183d336e2ac853e99b31bcc47380630d3603aa66bccc1191f0c546474cd5811616f2669c6db151107a60f481eb1439334610d8f72999f2dfc0b08816873f195431f409f80820e7a041c09f01052c6e4d88b1a999b291c5248b3b0bc92fae0b18bea9997036c393416582ca13ce0b0823a863713cc18d4cc98486091c0a38bf0991f0594647421b84363db2663c6cf06f533165ad886b1525330e5c181d503fe09125cfcb57173e327a660c3b31981119611e805f048910062008465194933061c28b070c0d1fa670b87e8805700ac01e84cc97570e0c4258bab04ad32fe2318c9e83e715c444a40b1816207ca65ecb57193d32ee00285a685f30e9c17c42ad83ce0ab4330409981322df265ccb8d155220542d64cb79096292265ac55919672c1c29f428185120a02658c9bb11cd32be33b867b047d32ae070823e84ff0a240ed827e950b2ce44668383150932a60d18a408c831f1c3204c91986e0f4c11f4769935a2ab43b44c8d960e2f8263dcb070bdd31de4b2871a88f711ec3f147d7855a079c46247698fae2d9a1b0cf710c5a0d843b44c6393ae2e325d5c82f10261ca235ac19f17561bba1dbcec1076d041e69d81071a7110c627d836108b21ad419f843105c90bae4f482ea978b2e3423c8bc508e531562ae85570b6130d61588282984f058463b4ba5974a08fa607c9d7184d18667b68f6f09d212ac25486188c0f05843034a3183ce164461940cf81b2033c06a8a30981712a423c419d9536067431e4be986923d924e4c0490d2d0c160318304850f0a1c141472d960e31ca23ac72d139111be23a8c0708dd239658382ca91c33ae475d88e511c1025e04b8696936b29944da4be38aba1d525efce2d06590a662c083fd05312f7641d8ae89793371c0a1463d952e315454945b38c7a16ca5e1cebf076d067618b84e703392ece0ef81e104752ebe76e8eee8bd326b42f44b91953230c454e45dd90aa177210dc9f51edd086610c8bc304352dc623d8dec96cb208c0db4aff88f61f9a563c6d914ca141255fcebf076e3b72559c81518692a3e4258a448e8f2b8c7d28746863b38a418e494588f637b47004083810614423a3cf651ee618b43a3435786ae2e121acc9d712890a6614c8be486af0d645d7835694c72e342ac812d09c22c1c2384a6193de275c514cb8d09c217ba474c7c715c619064748640942b0a240ed8ca893eb12a425582548bd30e4c2f445dd93ae17745698c311289177656985dc90932d5c4ef884893931b6c5b5480180b620024adc9e916ae155637d8554816320dc5f883890161247e36086d7183d181e0f48c768bf3181c2fc48cf8db22994520484796222722416cb8d0ab22aca392cb1f16322e622f7cc8d171912f64f48b57165a2b5225cc569095b153c2a243ab8fda0eaa1e9c807158907ce1108a48833b2e141ff83508177204c51440b994c22e32055c3a7187d00fe41780ba804b009427a8b80804b0f4c25c84bb004a20b433e8b8b096e06741da82e107122e1c62780b90cf20dd447c8675007e2eec295883705fa25ec0ac841501562e020cec4b909760094416867d171619d401f8b7f0df619e425e8449096e12b45dd8b81135e13b427c8b870a5620dc2f781d517be077c0f08b8313ea2ce4544897b02121b645c6861b08e218045248147000228bc12b812f03e6129c11d8b850bce067402d8c610e2a2e5c3928abe8bdf009441686790cea12b425b84bb097a12e45c089af0a562e1c1e98b8b007e2dfc37d8449177622ec2f78aab158e27d442380c90c8a25945c1855d18f615144678ca4908f19e433a852b16fe1bec5558ac709ee2f3c064864512ca2b84388868d1016211c37445ef970e12b425b84bb097a12e44d7883716fe1bec2248bbb171a186c2ac85450a7e11c41c483b3076204bc09581250c020bf4524823b031212a42f78bf300a229e40c9825504c22fa412b48cf8d3615c22f7cb7f0dd22e042f78bf2908f1b1c526482d897226745c04563821e1a521e9c3d309ea2e020cecb8d096e12b42b18471033a04bc5b243d383b62e045c384f909da27a4012803f16fe12dc25684bb09722eec17d899d05622d5c33e86fb0f5e2e6c2aa8b8518c22dd45c58b2d106e2f7441640af825e1c52012c025097226745c04025804a27a405784f5170102c60c48a48815f2e045c384f9007e2dfc01280b1135a12b425d840d06b202bc4d08b85096e12f425c8bbb0562076c5c582fb18c20a0c596883707a62dd4416ca49171a129c30d4829814609523a0c1250de119a641488028aab215454740b183b600fc5bf84bd097202c414d87c904f1) (ReplayFast.packedGroup 6 0x5722f0cb7f0bb22ac42f0416b82d632aa5d6cb7f0f862e1420283fb16fa36042f68a4d1ac6188253dc69b18bd25de16c8bc4910f222c1c988870299057e12681bb02bd238e4fa8bad04a91c362c6856f0e190f3677e83cd11c5012e0258976811f2e2416a8a7b011e2c92410cb8905b62082167c2cf0775361641b8b869b072dfc3e98a669b032dfc2f0c6c513c906e633c888f0bc206e26bfcb8907f602241dd4bb990c60b045dc4bd195a6275c5ce4ac193d22b020cbcb7f052e04b419f8bd1032d0efe1df8a96835f2f440d74d7d93de10f456989729af72e2c59c8653174535e60a381ac9aef2aac5548b7f00862e126bac67d01ad31266248b828b5702242d54d73971626ec5968837121a24fa048c091043121365c187770e5621324a6c6fb12992b065aa8ad310d62e724c5cac1131535c62c283810e3e025420283ba9adf073c2ac8b070b22321c6b6c1cf02ea35ae092883c8347068c0c882e89acb20245624403971a095416b840285932e2c4dd850c85872e3416882be84c70b0c164818f1aca098a6b4c9bb0061359e56e80f495731cdc55c4d65800615ea2e0c5c11715358e0a683928493051415a82489ac31a0433f8d5f872e08fc20c869c9abb2e342688bbd977a2e324e4cb8507760d4404a89c89ab7019c2e24c6d961e0a4e4868a80843b0a4c10e45b9971a04b42dc4a95855631b21dfcc57152906d65c0816303690ef65c483bf077919be6f58a351c0e19ba6accb87137621ac41b872698ff0abc63f4ab395662e326abc559086e14fa6aac1eb19bd284e5098f6c8d6b1ad45bf4d53810e2ad26a8c421083607026a4c23b0ffe2fca534cb7d135a16223bec77d0ef527464fa8a688ca32df43228d48863f194418f4405880a2742430c83310c10a9e0068365011614420e5cdbd1b7e2e040e582a69a9f029c0754d4d96fe0a6c09681989927176454f433f867e2dfa4e5cb7f052e272a575cb8b106e324a271c4e1170a215427184d117fd14165758aef0a09352e4338ade87730ee45c64d4996fa26b42f686949a8f23ac2dd8ad3153d2ad60968ab49a8b17b42e54d43881a0f92671c37519c501c603884709a830e5c5e04b7b85622dea281cb8510aa140a693c2b31a4d0e261c48b8a98cb23b40174813971a204c6324d3f971a2aac4eb8d369a7b130c3cc4abb8e86327a128cabb1635090e5c181d50ad2094412147cb8572011a0dac1c103691b8e3e586e29a6f2e343668a530ba934d632387569a67191c1ad48c391862e1264bc9db192d34c658884da9a5f1b1c4764d2d9766336a3decb85135a1ef45c24d2997162ce40844c6d814e346a1dccb210771312e40589c49693051c523402f971a212c3768c6d005d279e4fc823e8d171a2c37643b9971a2af41dc41d183a2312a216cb8d157a1b1c4f3842c935705ec2ca84c6854f071c12a424b854e092a371c9ab0dc52c2605280728dc72d2458486e2823f047c09986309a331a6c19843f5856a0fd2514c4db070628a2039c17f1a3101be0378073036524f649e8b849a4f051c0d64d258d7a21dc0978476895b111c2564d2397060ad468d487983be21e2690c5690b49347e2f38585021e289a444c8890b42191459f4d1d8bce15fc2e54aed96b62bb2040c1e101012bb64358a588a2b2bb428a4cf9964233e268dcb830ade051411e4185970615bc0c24afb95f60c72689c3971589166e2c78d1280eb2e34095859b00ea11da0bbc17703be05043a046bf8dae1afa68cc1770475345e2e38b829a2705ec1588a4e9a23277c16e4c6790aa2aa44eb8c6699cb33945f84d0f93e228ba686cb210d922dac32487c5028e0dec12240f181ee03c2196ce17065931ee63d8b8c948b139c2708c6317210d2e5248c2b14890cbe197834b07c917e62fc83048d9f032c367835a9a17275c04e4d098f6a1ee45494cf396fa19e4679484d909a2e0a683cc4d18850c6e18d83451a0d19b63368e969a0f1a3c3f54c85902a17ba46ec1ef11891fbe46e87ee987b0ffc1f2471986d2321205ccb0d01710d864a88360867f0a5c38c42a38546000c5bc42e5867e0b9236fc6df187a157a682c7c51911340e1918cee97a70e5c5e94d018aba2c445f04af190020e1a386c1d515e114560a8870d0a290a06155828099ff1f6c75845ab83d616aa611cc2308cd2a864328aa1047d33f6596838902951b9e26b84d509a21b9c2d681910e1931de3228c7699f734ec2c58d3899f308fc43286c90b5933de191828f050533d6340867f15be219464bc80b15890d6e39588cd0ead0cce5968c96819f0ccc1ad409d813a033a679cb7d135a178404c46738c8e194c339448d891a121c29e4c09981214fa678c9ef18e5328e4f08ca299df0a3c0b18c3499db0a7431b4ceb9d860d52674c3a7190b0fdc1f2414b874e052a610cb2118192dee1918660895b159c2564ae18bfa2b8213fc16304fd28560b18a1495d33bd478244319ee210c2317c4370ab22ba2103cb830ade0754574820704810c6e6f1862f0fd6321418d4b37825e11ba1bfc1eb06fd2b86355826891332cdc44c4a2998421c6a0cec63d033a21bc2e649678ace153c3aa46dd8dfe1b74160437f97060ad41bf491f81a6032457040b78cea02da1e2c967078924265c6843714511e2e1c2865e8bb719e405e85da880326842004631802e004c5bd44618182))) (q (q (ReplayFast.packedGroup 6 0x1ac03283c098af058c4c84ba98b2a2672290caa9101214822bbc0c1017a15da152c77718ae2262143c2a5050d2b6621e85ac90f3051c5d447bd970a2df42f687c90f7a29a461b47239b120f322c1cb8b106e2b62272c2910b061394391444d889a21e246bc53f13de10f44e1478f8f1e3a9c758477b90aa20dc6a08d968c6f02dc6714575985218da056c0ad0e3503663e2864916420362056c149015908e646b88d5047215d43bd478b991e1e2a47acb8710aa23d2289c3a70a2536a66748b849b4f197c5c24da58ffe0f8a58ac8f7162935166d98bc898af1f7c3bb485798da2e2a00ec021004600745c6855710ad290e21b8b5e93b72cb447d8b0287e70fcc5c54943971a276c4a14a419486315c5204987970a17b44c34407970a217c5bf8b851562101a5b0ce051c351b3e5588d44880f2df45c289a30bda101c3678b609b472d5c1608d929b4334fc12b4133826606da350c6490d4124d637f89d7047a3372243c4871269367e425834a96372b4c4358b9088bb2aac22e47cf969a1f3c58d4c898f9232226cec1050e1134465ab8d1099131bec6444d9b95ce0b046824d998ade12226cbcb391af302dc4bd45778582364223ac4e7155615da11ec6ff08e9017e11e824500be208a1efcd7916d5093612683de9b2716ec4ea4d9195a633126c7c08d12ad103e4d6840e8f1b27c4419878c93cb2af436889e49ad31b3c12b4d1f9562347a6aac4cf135d302e27384cf1535207e5c2840b0086207a37acb7f0dea3602503c4cf004a131a46dc8fb11fe336a325c58905d90e5646d83951709062e0c581950ead10e60a4812f140e192c5c64129971a155c4fa82d9087204a412a42d9971a0b6460545b9971a0b442dc43f5970205fc02d83f49a9f049400b8bb30ab22c020b9c173063225f26a6c411165a30ca6a4cb8d086e234423b4673919a0e0c33982569a8327ac1e94d1f90be347a2a2c411167215140f38b829a4b2ce441b8a409a3f1bec5ad83be9a2727ac4398a9c939b076c4e64c5b864615225fac6fb055e2fd45c04a9995a616ec54c4831847e20c462d46df8dbe2e2a369c6d300060f32650cb7f171a1b4455588710bb21a2a16ec45305b9318e6318b808f0f173465045978b2e1e1a687c3291379343618989aa99eb0c4c6384cdf8646218265cc0051045328e27684f9172d321620d83f118bd318e2c7817105621a7a604c45107092f66046894e90e32e343688aab10e113c651d84f0976f139c1df8a9f099e318a59dcad3066507964e981e493ab27a44e1cad3152525de06080bd12bb27a456989d4926b122c0d6471d8d961c7438a446b8ca611ac4ae45e38df2178a447c86919452186604854290af2e3421b8787971a09542db89768dcf15742ab89c28dcb2b4c5c346b58d52284a34fc289126918e62088b39084e2e0a2d6c149190914e65ab82ed1299099e1c082670a3301245c242e7852e0b9a28acb7f025206ec35a444f80a208ea216c167135d104659d8b8a8797215c447428f8a1e1e1c5c141998bda1f243504151851e0664228844f087a2e3458685390a6e163426083cb033213040a88853170d0f2e5db83e507c62e1c34f869b120e02541d680a7022a144411f823b085a2dfc4de8b80851f066414780bd017e274c5c3428f898205420ccc8fb1715055e0ab884a82a314e40a8843d0b1a27bc28c819916fe0f2c5ab85370a7216341e5843d171a2c344f78ac91aaa2e0a0cccb8d102a2c341dc8abd0b5a021c097828b042d0546228844f087a2e3429c85370b1a08ec12d815111f62e2a0a8c86107fe104421e8b8d102a1b941fd843d171a2c3431c83ff089e27bc208881502a2060c0cc8ab10a2906665bf8411102a0a3c3738045033204bc65c46e595521b92430c86103060a2c13c486187ca2d645c38b8b10c232fa5d6c0a71ad22e2a515c29b0f8a09e2482c90514550b1e1fb8bac857b0b1c6de82c5057a365c6ca8bd91b7d0c0e5c28049060533763998d0c98cb31945bf41b983722e12664c6f51a492a165428b8a91c7238c5c64c919a3e2dfa514ca29171131f647b8cf486e70dcc6644c7786ea32425c9c69b172610ba52ec1d514b91c36223870c811f023c5c24c47817e3502461c0731a911b3e4618b7e81b303643674bb9818a344a2edc0c10bb5178606385e094f726ec53d477d817a2ee211cc2390ef90fd61fa8b80854f0784153486193b62182611c7c91a99092e5698b86823f092c5c1400f801e047a0bbc44d02ed291626a8a44873f23f41cf4ac398ee2e2248fc0d5123d18c62ad8cdc87a723e41e944bd91f612f22d5c00f0c611226244853c875f0ebc2d547d99706308c3a846e38566353a220cac30dc5074622081d084a31f641284907920e343a0e9c1d319bd02de47e80b68847101421143cd879a3bea559cb8507ee2102516c58d062633a200fc023003e072a515cbcb0556311a230c9e9171a31f41ac8b0d0e022acc5158a2d08c22e9a0f1c1e3120936365698ca09b1715745878093156d319e5698c66809711dc025819e988f2a646628aab188d18d65c6812d1b150c7e31a831e9b17138432c4827904e2dfa167c2cf17112bd65be87c9012d0e260ee838915ea14f26c4c2650da522264448b7c95af2e0c1558ad68e272aac017437786ee1c4a6c3c29b0f9209f26b1c7ff176d32ae5bf8ab10bda) (ReplayFast.packedGroup 6 0x1ea407386ff193e114c5c48ab91606157404980dd1ac619fc6ba8aa1170900de00e800d16fe35d46678d62806b2e2c0768bf9173e2e22014caab16fe35dc00e8a7909ae16345c58b9f18fa096c177816d102d00765c08b8715a62e2c41b8b5713d200344a1801d0df620745608663173a00d45c28b8d062e03b443485c909ce15640448463010e1a6c0ef8b030be6046c6c9825f043212f4014825f171a2e14299852300ea00dc16882d704760df402d824a806f171434988a5025e311a014c5f5070e14ec02d803900ea01fc1be824a803b2e1c5698b57001a2e2c4a18b7f00862dfc5c38ad316ae27a45c5801d10aa20e45c2401d962e2a4c5ff897708a61ea40c78c79170e2b4c4f4811d16ae2e1c5bf84e3001a00745838037067d00764f4894316ae2e1c5698a930f522e2c58b897708a62c0c5ff8b7f09c614542ac8837001a007415a860700522dfc5ab84e30a2a27a407c80f7180204a45c48d8f017100a60a8806300aa016c217823b0d3603c412a8129059a02e45c4401d96ae2e1c4f4878117fe250c5698a930f522e2c58b897708a62c0c119879d00122dfc2718837170600745c18b57170e2ffc4f4894315a62a4c3d48b8b162e25dc2298b0304661e740048b7f09c620dc63b80b90212046c0a48239032e1b7c4928c1a803b2e2400e869b11ce24fc11c401d97062e2c2298837003a0df407980a70b0600a467089b90a662134173411d9b3a2e12021cb8d0bba2e1402180d7062e03b443489bd173e2e241d38bf90a66145c0ca8ba7023a0714160819d04be29f2125c2b102a108665c68b8517120b6c1d38d5a83bf2e345c2891711f619946ad41958126362c167823a81af17745c28ad316ae27a45c58943162e2a4c5ff897704c6114c3d48b89160628342798a4d01ad063e5078a808253305c0948b3a82a303bc34d8d6681bb077c55b40af8aba155c4ed8b8881130fac29883e6810f14bc29b83e4801b092c2c88087062e004c00683870eca2e12043c24b07661644009800d17160a9406f836b054a037c12583b301122e242c88b8b07360ebc1898b8b0b220ecc1528b87106e02245c4815101be037407388fb002a00344a18087176602042de89b7014e2e0c2118a7b137e26e436f810912c602bc5c1874301ba039c5c589430542107436c87930f461d3c55d818f032a094c5c687150ab20862057c39307060dbc38585eb159e052440a85ad12562dfc31884410f7e11c42bf80ae875f23ec00a800d13d22d5c4a6846116fe15645d986b287370ecc1f18b8715a62e4a1b5cb850cbe0e1c34d8390854b2e2c0448b8911f6250c1b58b5705490dae5c68b0d192e2e9a177c313070d0a9612e839704960ecc5c58089171223ec2c88015001a250c56a8087176602042ac8ab5014e2dfc1528b8b07aa0f4c34d8da6854b118c11f887b14fe1afc15283ad170d0a965c5869b0846197c5c28b870dbe2594494893c84c723ec64b8cbe84972e2c0448b8911f6250c5c38583014e0ecc04040898b222e2c044869b19c226ec5c34089801a004c1b28089014e0202044c3af17061d0c044824b16ae27a42c8825d002600345c5894307aa0b041318943171624342c18b8684c725041b58391170e239c5c280df115e319c2df80290f06235454f8b8d16fe1b6c55685570d060a943a7408996ae27a4044800d00260d942c8825d1716250c18b88ef121a217c4c48875163a076c5c2874905de0ebc20586e71606029c5c1839b06621b6c62389310e9e098c1de424b96ae27a45c583af17061d0c28f84bd1576276c5c6855d0d062dfc5ce824a8a3f2d5c12e8b8b0a3e1a04342800d00260d944a1851f075e2e0c3a18b8b121a1b9c0a48d7e8d0b13cc4ae8b868d0700540068bb31aa5147e1d78b8316ae147c4f4859104ba2e2c4a18ce1170e1a6c4ae8bff106625dc47384f312262b2434189c111020c2c31486848a3f0224006801306ca164412e8b8b128619f433c8941062e2e1c670895d10661a6c279891306ee26dc0a4892d0a3e35fa359c4bd1aa6021c2de8b8d15762e0a2c0caa50d650fe62c083f907d132560a38c949b3b2d5c5ce8838980314541be401d971a155c00e82d906952b2639e8a0d159124f61c9893c97732e345698a4b147e127c23c4b0195be35840008149105a08ea519c4f9008d250e5968b8a91372e345b586c914661bb209dc13b109508e61c98239113513ce06384531771107e5c68b2112850b4e0ed8754822f045c20f4217971a15645bf85ef025a0b4c5d98b01042e012c04584f2968b3674393456196fa17b40a641c18d362e2c014883708a615820d9cb810382059c0d9491190d624441d38b451335209e33e82768fdb156c2c684470a910ede1db8ea70fd920865c4840b10410b3e60082ce804f009c11d434186820d0c4134c938b220a0a0f0cb8d03c22ecc1688a62961f275c2fb4add97020ac413d49b795ba14422bccb89011615e22bdcb0f10c10f262bd8b8a878f0f241e381c0931b0c4c2c684c68b7f2ac45698c92834326dc2df419f96fe06840cf8b85131a13444b94c1188222cb42444acb9a7634e45958b1318211e0e5658aa3153d094e3c1825317052ace5c684e117120b6c5de83f715660da46ad4d9796fe2aac1744d89876a23ec29f4bfd970a26b44c343c18b222faa0d7c1af035901ae4358bfc80cb)) (q (ReplayFast.packedGroup 6 0x17820c8c8f9192d003e0ba800e831f1cbc1cf418190a6273a0b6c149140d055609a859119de340c1d8891a82830c4c2c68af0806300c45c5413d922a2c2a09ac03902f204a618a8bf2823b0a74190411b96ae277c3314109970637e42878b6081f32e0c6fb868f16c103de5c6883f14c503ce5c5883706ed03c647d8b8a81db2b4c1ac40e782821d8a06ec0a708221b7a06bcb7f170a2df42b08cab130e095a044c3a919a9021e5ed8b7e8087259409b86de803b244c5c5400d92862e2c0068b7d0cfa19d433c8397170e20dc00e87a90f661e740438453047e2c0c021852f01122c345c480cd0ffa13cc5c28a0d145a2ffa044c5370a5e08fc5c58453170e20dc1cb8b8d087a10dc17e8b3b15a61bec00485bb0f6e02340a3823103122e045bf8bff00ea05a4271823304561a6c4dc8b990cbe0fa40038b85120e22045c48c5307f20fc403180b9025a11ba021c01d001a2df433a86790f662e2c0438453047e2e1c06b800d16fa19d433c8b871716021c229801d0f520e5c3d9867d047e16340448b89074e116c5c289d30f1a20dc3fe86fb00862dfa06bc6fb0b762dfc06b8b87171620dc3db8042819b0c5c4e98da881732e0425084a9094e2e5c15c88c116c902be4408883170a188446c839302aa157c09b81350d29022641b8c9f145e2e345c28313170206043db8a06810f1bfc00e407f893e269a03bc013054d010e5c684e30bdd00d632e860b060900765c3800d16fa19d433c839717162d5c5698591006a01fc0218b85003a0c5c1898a92803b250c0068b7d0cfa19d433c8c25170e164401a807f1716010c5c2807716fe2e2447d8b8d16ae20dc00e8943001a2df433e86750cf230945c38591006a01fc5c58043170a01dc5bf8b8911f62d5c41b83970d360ddc043800d16fa19f44a186750cf230945c38591006a2e3403f8b8b00862e1403b8b7f0d3602241e7853b0a5a14dc41b8b8911f62d5c1cb8a250ab21d0c2318b810f6e22942e2408793b62494043401d87c614dc00e874908c6364c3db8093170100761d98bcd0a6e2df46528b57171a2e2c47d8837015e2d5c1cb89db11f624a4046823f04be1afc5c08385003a0ac402d80ee815f157c05380af018e1edc6c98183140d02be11f825f17020e1402d893881273074503408d90d22b12044cb8b171223ec2ac8b8715a62d5c41b839716fa1fe404381dd0e861d245c185bb00ea02242d78d9281132fc42b781891675021e5c58b8911f62e1c41b837715a60e5c4ed892f1252021c35f823f0b762b1203bcb57171a2e1c1cb8a2517162e2447d8559106e04b403b843d057e0c4c161894f0f6e08fc12f8b810f16323c216869b070a078411d8b3b127e020c4da407796ae2e2c5c488fb15aa0a645be8b8d025a2e1c512855915a620dc4ea8d93062e097c3a48c6113b62e043c58c8f0d3610841c281e106ee0f943fc892f010e307c35f8d49043a01dc1a08908810f2e2c5c38837127e2e245c78c9b0e0601be07d8a5a80872d5c1cb8b8911f62e342ac8b8715a61adc4ad890710aa338c4d6843d16fe118c54f825f12ae138c56c85ef13b602345618b81056201bc021842d07262cec3bd8cd9168626d2037cb8102ce12ec19488930ffe189c03783850106095203fc00d16fa19f433a8679170e16445698b57072e0e9c5fc8a93153e116c5c28ab118c62dfa01bc89d123900d60068b7d0cfa19d433c8b870b222b4c5ab8b8b0f0e2e7c01a8b85171228b431e40298b6e27d459d401d96fa0e0c49786ad0bce1a52006cb8715a600a400e8037001a133c4ad8b84808b2e2c41b89f1145e21445c4877f00e90036014800d12b62e12006c089010e2e2c00e858d106e011403f8037087a00344a18313012617cc08d8b810e4e037c400823f16020e1c3db882c81271a6c4c7804a81132e2c00e858d106e011403f80291286352c4ad8b8500961a6c2f9811b0b75021e00e858d006a2124014407f922e23ec0e284531712037c1fd8a7b0e4d012e1ff831307cd00a6022801d0b1a2e2c0498037003a2dfc268843d0b1a00345c5807f01121a6c6708b89010e2d5c0148559097a012c5ec85ee8127245c48688fb08a62e2406f8ad3145a30ec5c98b84811301145c58837128617cc08d85bb171620dc4a185f3003a00dc21e8b7f15a601140068b57005215645c0811b0e4e037c687823f00021edc6ae823a810f05b41718da480972dfc14b812d09a210f44e5804b1a9e0e146d2407f806e0074022843d171600345ac867f0d022b7c6b083970002052403f81dd0e6e0b9c2ac812d05be2e2203fc0af14fe285c6ae8b811a1e08ea022c9f30e92097c00e80370b1a00345c589430ffe2d5c5c080871ac62e2447d89db00fe1a6c1f18089179a0e1460e840507fe230c4e58b85008a033455880f308da029c49486de80ff2e2c00e858d006e097c00687ff1702021c6b18b8913e61d245ab89db008623ec4a1807f012620041c3407f971620dc03f409390aa2e12043cb8116ae097c00e800d0ffe1d2406180bf006e2e2c41b8943121a26ec4cb8a7f008601fe5698075968a04f2021c7490dfe1b5c4f9843d0b1a1afc35e8b7f032213442168504806f2d5c5c6802993b22e2c41b801d0b1a00344a18ad3006a29645bf8043170200742c6803514b22e2c26b8aa91aee2e1401b8b89173e02fc0144043953e) (ReplayFast.packedGroup 6 0x51c1de449597120b6c2ab83ba891f123c24a81ae88db029c49c4439937e26e44264419997206da202c3170dca2a4a1fcc7df0fba1c9207bcb7f1702275c5c6852b18f20fe45be80b717062e1412e8c8f01ed0fe641c8b84829f2e240a78d3487e32e34583847887bf2bcc48843d5817e03041ea43bd887a111c5478b8c8157163405542d9962604dc68c84cc85531aa427486ab14250a961de8b98846b2e1c4198b44845334c45c4421795a635620f1cb2b039503e607c8de30cdd07065bf8bfd1ad106f63e286a0818b155c5f040b9950e29bc31040af847e0b045e0407395a22ccc2d4404b8b22118a022c7ff19cd00de5c28b8d1712155c1fb8218803b03145c6843d17022e1c2c68001003a2e144838b89074e155c11a878d006e01145c0801d170e2e144ad8ba8808b2dfc268842d178a0ca4241851e806f00745c28b87006e08d441989f1165e1634025832915a608a4022404b803a2e145c38b81018a00dc11a878d10a220cc4f8873d165e2e344838b890aae0e9c21e858d0002085c006804b00e60abc0b38d7f16fe2df42f687c9038203a45638c4080970f7c5be80010b1a2e0410b801d170a2e1c0628b8d009613444ad8b7e809700042c68b81042e003400e8b85170e031401b82350f1a214441989f10e7a2cbc5c689071712155c1d3843d08f22b4c5dc81811492051c16c81e300ea102c34d842318be0fe402583f1015e0dbc03182a516fe02e415481bd136507065be8b8516fe17b46b88b8710a2070426b888d08e21584097857d021e021a1efc0010b1a2e0410b801d170a2e1c06282350f1a2e344838b890aae0e9c6bf823b018a00745c28b87046a1e345c689071712155c21e8d5d12b62dfa0e0cb850bda35c45c285ed170e214441980c1018e0ce420289a3084621fc1f48705038203f425a4339970a158428e42a5970a21442f685611ae203f42be42358182031c2298b8a842f0c8c49341e3853611243e28216806f2e2c4898b83170e2b4c00e8b850f1a214441989f10e7a03145c689071712155c1d3843d170216340008b8b165a00dc5968ad3171a10f42c681e30312290c51f41e38b1a2cec11a891c806f102c03a80450d360ca444e8037096213140258c5f07f2078c4bc8549167611e421c8b7d07e215b42508415050e2e5a149c18900e908d61fa8842803b03145c6843d170227c45c388330b1a000418984cf10d22b4c00e87b705262e1c4198b81018a2e342c6801d0f6e2b4c4348313087a08d45c38833170203145c6858d003a1edc21e82a516ae00342c6817b171a133c189843d140e2e245c583a70aae0fdc0668d5a854b05ec0f24235924e05ec0f382a503ca2e0c11a8b2f08150a4e5be83ff10022e2c596855908f20a4c532818116762e0c4d78b0907bd0a4e5c58b87081611b403a41818db2299452540cd93460602062cb8706720a4c2c68b87018a031c0668a2d170a145c5c54339971221a429043199d3a0ce2149cb87018203140638d5f05262e0c20c89f117022cbc5d48bd314062b4c5c388671066292c36c840a85270a4c0ee8b87171626ec6b9884517120e9c419886713e22b4c5a2884b066610243f6429397162e1c06380c1108a2e240628d5f13e22d541498a030e1a2b4c199417f863205fc152440b970e102c5c541e5945a0c4c5038b88815f2e1443f80ae809703146708b89009607945c2452181e231d228fc55718b514662ae857a8a2f20243fd4515970620a46244505862630f226ac4d5131913ce4708b8689cb30543fa44e399da2bfa048c24f01210cfe19f8ea71d5905c60b88289050511ee2c7843d098d11de09786d1171a155c63544738b762e72237c5f10a310b364f7843719a5050e16681431b5615d2236c69b0eb2300c1f34463856209da230ca3b051621f20d7c1af1701066e5bf84e103351106619853d171a27bc2fb41d3943a0c541c281d282af104420481570e2d04ee09d8408883b2fd4587440f943a0c541c281d2881726ec03a4409882215bc524430794a6212c1c18647060d02ee12b884b01750e6e23d8c13063a143c1cd43eb9792070c14e43c795fe070c16f428182c60a02183cb8916421c4216ac2d5078e0c1a1efcb831086348a1eaca4d0f92187a1e9c2ef14690ef639c897112da095a1d7c58d183a0f8a1cfc7ef11990e6e6fb8afe872f2e142f689a30c410df623b8bef08e50dde634807114d50dae5c18df90a1e38041964259862e172443583e4803f3a5c5c28ceb067e288c756801f04b23a6c5b88afa853b0a740a18dab19d90d665c48355902a2c8468388b8868327741ef42bb823a0aea19fcec506a902d676280b4866f1f6c3c743218fb63aca14fc29f0f1d0c7670c831c857b0af46f8400b857a002a162c2c51bdd0bbe1628df085cf0b1400542e3866e1f8a16fc3370fcd0b3e19b8dec859b30a43f042c398520c8214ec29d0fc100de5fd8036857f1cac6cd42b98ee62a12066c86d01990a9e5598b84854b10d46aa429990da20c20f2c0c703c902366488b7c8087010c5c5407d93d6023203dc07d00f6120423c429783de324a131cad3181d09361268b828497103c5c24239965a1512119c9d71b1908c621b8a5c843b1d146234161817e176a073c16101cd078647e863283bf14845c241a183422df20e2c40909c9067642e8d40832f03043be41958186))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c48557001e2e145bf811d074e2f84099cb570df627a420282f8823b2e340058b890aae2dfc0078b8303ce2e1c5ad867d0df621ac1ef8ac111ad002e5c3800b02c604cc5c580b70fbe1f746458b8d001e2e145bf86fb023a27bc21b82cd02e62d3415e411d801604741d983b1147504765bf8133001e1e9c08e41338016058c5c683eb0886002c0078133076628ea099cb7f17162e3425e8c07088627bc3248b850f8a2e2c645865f0d361bec5c187a70f4a09d45188a3b11ae1014575825d01c609640998137061203f401a43eb80160fac1d983b114750fae5c584bd17062e342ac8be086433a6c19041a99a861a5a005ca15001500e64be8cc080172e340078b8517162dfc37d800b13de10dc01c87dd0fbe02dc45a81a916b62d3415e8b8680731e9c01c8b86857b2e2c59c8a89106e16ec3ae8ba30c221a6c32b865f076a1b7a0d4cb8b116a02dc5c3817395a611ca099c3e50ff20ffc59f4039801627bc5bf86fb001e183c5698b9d080a04cc1d38ed70f4a2e2c6458b8d001611141c285250a6a0ed445b80e3170610dc7af89ef16fe19245c282b30f8a018c5f9804900720ab407e86970b0a0c1426289a903521824138865b11d60e1c11b88c70bca0bf2099cb8d16fe002c4f7800f17162b4c5ce88b7170612f415981e7055a28c42128aea80172e1c3d38133076a2dfc00587dd0fbe003c0318b8b016e1bec41b88b5167216ec29083bf155e195c286855f0d3611b2099cb7f0016003c3d3811d9716322c05b87df0fba1bec5c68b85106e22d42dd8521077e2abc32b865f0d3614340ed88da80171e9c5c38b8d17062e2c00583a70aae12f45f0400b971a2dfc0998b830df619245c28b8b05661f1476b87a503ce0a0c0b9800b023a0af45c1856f028a330a15ecf5f097a1e5c262411d971a12f466d400b96fe1bec5c18b8d0f4a079c007850515a62a4c5c584bd171a0ecc5c18b8500160c546b7400b97160acc1418b7f0c922e14031857d05662e345bf81330f8a2e1432486fb17062e2c0b984bd001618bc5c1400b9ebe1e5c7d283b505063b5c7868dab001634ac08e8db307d60af43c28e9707a60c3c6ca8ced0d0e3d3c0078f7b1dd2018c34d842111ce3a9c0e9852b118e0c7c05384e901ea01e41a0896b16e20dac14f8c4509861e643b3864115c60d747828ef319d60a34591457d89461b8c20080d110b20f5429545059706079c5c584bd19b513165c584bd1f4a0ed47868f4f1dd21a1c7538dab001634ac08e8db307d60af43c28e9707a60c3c4518ebb0f22130c3cc8767116e038c18b8d9519da19240078f7b170a1f14031830518c2182432d8387118e0c7c37184e908421904571835d1e0a3bcc6758c4506d62dc46de8dbf039a2dd2212c0a703fe0dca1c3c3b5062e2e2c2dd825f08b20e141c1802d026a0cc4133813706110d061c182570ae20de410a41d38766096c6b74173820603ec07e8715026a04bc41e81d3070d04ce5c58c8b170d003e2c6800e8243040c07d85ca801f1e9c00740379932342c2d08672801f05ec5c28037171204840078b8682430c4c17c400f806e2e240078b8b00c60e9c09089ef088e12dc6938c6d15120bf45c184110849048601b8b891716003c63683a7117900de5c3803716fe0acc34f4037801e2e2c4478b85006e0c4c590864905661f1403186d10df62aac0ed817105060be44b489f914ce365c105820f08de062c01681210b6a12dc12e8341047d048659086490f8a362426284f70ff20d6c1d883b31a2d00de5c58c8b170d003e0f5800f16fe2e145c68b87087a133c5c582b30f8a018c1898d85140e052416882d70b1e00dc1da85af0242018c0b9412199820e145c1813302462ce440c830304aa33dc2d68150806f2e2c5c28b8d170e003c645831300c600dc18183e50a0a04820f5cb8d087a2e14267857c8243103404c4037970e2dfc645831319ce10f450381490b1e12f416886790cea0f8c526817307ca14ac12f8cd307fa0d0c11d8b8303d61e5c6a8819a801f2e145c68b87087a133c5c582b30b060c4c01b869f00c62e1421e8b870626133c4c6802502420ecc1da8b8b0292163c41b82d705a219245dd82b30f8a003c5c38b8b106e0c4c37d87c50cf219d45268b2704be116436288c30a4601241a183050e2a1ba41f3860d034e29e434d87e50b4608dc03a400f8b6e2c2c59c8b2702a2096c06d8353070a2dec00780d10b5a09522dbcb8b170a0c4c25e843d099e263427684f905662e0c0f382830f2e31845ba45af949a05cc64e45ad82021612090cb8b02920b4416d84bd0c920f8c34d87f907ca0d0c0168323024214fc575855d18aa25242e9458f91f201f22c1cb8d087a2e142678c8b0afb0c4c01b457b87921c5a2a2c75d0ebe17ca1dec3bd08c914f65bf887b13cd13166108b8882af24fc65b413b8276055a07ec0fd098912ee5bf86d1082901b625d806c8a6705a40b389d48a632d343b4452f96ae03c4423433f9642275c3688aab0eae1dd405d430381b60c0a190c321067d06f637a823e837726b40de4133837604ca296cb8503f2360452645178a2e2e0a291c10316fe21ec30b4521959a2a9454b451f921e033228ecad3162d145e0ea8cdc89af03f407d81bc860703ec18144c581f60e021e1cb8905b6155c1e143038bf20c0a25ac9dd16d512c64ee8876877b) (q (ReplayFast.packedGroup 6 0x59437d8b7f170e0a4c5ad867d07be2b4c00581bb01c22e0c5c287c50002097439a863b0556079c44b80fd00be0c545c582a7171a275c01b405f8f8a000431d867d02ca1bec5bf82931706002c39a889701fa079c155825d170e2b4c0dd80e100be2e141fb88410e59017e5c689d7006e2e2a01dcb8919162e2a01bc837121e0c7c463884b199900065c3800119162e2a000cb8702ca038400581bb047e20cc2958b850df62dfc0b4886b15a629141498b5b0cfa0f7c5c187c500020c4c0f48b1b171626ec487829911ce2d144cd81f7045a26943bc8cfd0565000611f883300022e141fb886b15a629145c18063006e2e2c11f8833000214ac4358ad3170a26ec48788e7168a20342e7835706a20e541cc839d0076017c20882b280bf2e0c42185430a9a154c15b86bb00be0954050806506e500de5c283f7171a155c16d881f108200dc4e4884304ca25fc4c18c33082201d20b2c2930016018c0b280bf017a038c06d8b870bf606c45c1867d16b61f140f38ad31a0a2e141fb83a70b222e2c4dd8837191601cc10c89d714ce18f41a78a9f112e0c4c55383ef083610840c581571492260c0d0421983d608620d8cb8919162e2a0d0c5a10341062e2088389097e12dc5f681b082cb2d6c3e2800b0cfa1eec39a8733170e2e2c0c5835503d62e242c8890f10da26ec4cd840d170a0c4c0bd8c2d17060aac0f38063171621944dd8b8315a62bb45bf86bb02c90d565c483a70b2236442e68218869f058c0bd8b7f10ea320a149cb87171626ec41b890d165a27a417e8ad310d60a4c59d433f85560a0a159cb8b121e21940ab422996e20daa0ddc7330dfe34120d3c6490f8a30b406d81a8831726ec4368b1482cb2e2c41b8b8510da243c5a28709101a055c1ab84111822174413083bc80171e6c005405f970608ec0b2813f00be06da077cb890c921c6c3b689a90e49002e2c88a15001502a61d3855716bd005e00b8015143a1c62043c60304ad002e5bf86fb00162dfc3e2808715620482043cb8b0152002c0438cab032a062a043cb8b0152002c5c4808716fe17b445981bb19560e0c159806301fe03bc34d80f5014e2e2c054800b17120d545c681a7087a2e1c5c58aeb066223fc170418b8cf22e244d68a4d06ea201c5144087971226b43248b7f0bda1f1458888fb0b62201c0c582290206135c04386c51499062e5bf86cb03161c5214bc71d16fd08de321835a81530e9c0d3800b16fe2e1c15987c500c6215425d86fb15622e340908237187e117c2758b83082202a414b86790cea1e8c197cad30a562a7a14bcb7f082a11dc3e2826d02f60a5c0f6806d1ac610cc06b40a98f8a2dfc37d8ab10242105423b8cab10aa0e9c2f68b8b0cfa322c4d1833f080e1874054839307f605243298b250792314211bc00b16fe256c5c341a7970e002c0d3800b09762e345c38b7f15621bec6be8237170e256c005423783b631ca0d3cb8b19561f145bf86fb156204845c489ad0a6219242f685cb034e065442a82b300c60cbc1da88bf09b628a458c8807149a06ec02186a7046e03bc209869b11cd0cbe5bf8ab10df612ec5c68d7d171632ac3e28121171226b41a78383082a04bc42a85ed06ee2e244d6834f1a3e2e3419787a311660ffc1f28315062234b2197c9ad171a2ac437d88550bda105c457832f113e05242ac847086ef14b43708615015206ec45581370e2e1044170434f971223ec11443458df62ac45ab8a96867f2dfc20a8ab108ee0e5a15ecb8d102a33e2153c5571919019e0338596823b0c4c2024059890a301202bc0a715d501065008b90806f2e141fb82db00b20f0c5ca8b0506ad002e2c8800a801f33545838d6d0475002e5c58057023a2e2405b800b01b219243ef8041001e2e1415987c500c608f425e8133191e2e1c4478ad30b760b04526823f0c7a036c2fd8b4d006e11341c281a906222ecc24681af0916124c17041a9987a06a212cc3450fd104ce06c86490f8a2dfc37d8969067d04765c2804119d2002c00787a713ae1e8420240578f4e015a04dcb8b106e2b4c4eb8b210c922e0c3e28b7f12d22aac3688b0f05d21d5c45188b7031604ec5d5851703c22a6202bc00f00162e0c5c383c116fe275c33140419716002c020800f15ce2e1c5ad805702c60acc34f40858ad610843e5405796fe2aac36886630a82278429e4041801e015c0208b8713de1e846c8405985b6155c033405797162e246458b8680830e9c5c1800b16b6156c42b8be080172e141598b8d00162e2416d8557023a096467483f7074e0c5c1e18067092a0a9c09984e1178a2ef4038837701362874020805900ae02141a741338f4e2e140058b7f04b2003c09942a7970e0e9c5c589ef086e2a2436c875d18560fa456988370d362d142bd41338df62e246748b87171a0e9c2ab831506220c5c191813311ad096608e8b8d001e2e2c12c89ef086e2e1c4dd82cd151215dc41b890f0a8909665ad8259170a2e34270867d00162e242ab82db0566018c5de8b8707be0a9c1fb83d9143a125402b80ea84b319f45bf86fb023a2e2c5738b5b0016003c5c383df04332e245c283f716b62e342ab8d9115a62ddc48c8b8513de27b410c85bb176d04760058b89170a003c08e82bd0f42096215ec7a713de1e8420282f884b304744f7800f1b222e1a08ec00b17122e1431a8b83171a) (ReplayFast.packedGroup 6 0x6ec68280e10a3d003e0f3833e8003003c5c48001006a02dc5c540358f8a000439a800b0cea2e0c0f382ab0b2202f412e800f171219245c28063171623f442c84bd03c2029c49c869b170e2b4c41b803500d227bc54389d714de33645a28b8d06822fac0ae846f1ada35bc50e804880d31f140078b890c92000439a867517062e2c47e885903c2018c05389390d362e1c41b8ad3055612f40f3859104ba333403483b114761b545c38b8303ce029c0ff837280d32e2c5c3883715a601f404d8c5c809305e45f94035971620dc56984bd03ce0aac2c88b850f76213c5bf80f7112e323c66680fd10962e34660809a8003164401a872b001e2e240008b8d142a04ca000c001001e00d45c38ad317122e145c58b39106e01244f5886911f2163c02f88031a52052412b806900ea1a6c32f80931a1101a60828b8b1672135c158892315b63362024c001001e00d45c38b89171620dc59c8ad30e5619245c2800b0f8a018c160897b017e096c071867901b617ec3dd82b101420ecc1d883b5147601a40a88b7b08da034434d8049120629bc49d8cd702b902865c5883716722b4c297872b0c921f1432f81a90d360c446bd88e717460c8c0508b8b0ec22a244f78cda814324ec12b821f069627bc66d406997162ce42af82b907061b643b74035801e2e243248001170a1f145c180350cf214ac5c582b5170e01a45c68b21111e29341608c2d04be1b2425a837b028e07541b98241014e02945758a1d0d36313c3c58ca5029e3282049c313087a024a04ecb8b066215c42f2409b971620dc5698c331a9a02c203ecb45062e17d43fc806e80d32e1401a8b8b170e20dc56986790a562e0c0078b890002002c3dc807300fa0ecc1d88cd714762dfc03480c70b1e05cc0a4843d03c901a65bf83b1076628ec1da8b8303ce1ed43d782b50cf214ac5c48b850f8a018c526825f08b20f6c3628385143a051c291805117e606dc182838308de181453384550e2a18a455281c70e4203bc186800504260954204806880fb2e140078b89006a19e42958b8715a62e0c0f387b90f6a1ebc5c58837001a000432f8d4d00fa11645c181e7171620dc56982b5001e2e243248001170a002c3e280630cbe05946198d4d0d3610245f885a915d6051c0ac80a709fe091c1bd855d163e340458c88d7087a0c5c451860f0ff208ac037858b07061a5413483030e0e0bdc392407d8d36017c2dd837500e901ce4df8072806b00d45c5405f906e2b4c524818905f9012641b8ba315a61c2407e8a4905fa087c0c4825700ea04dc1ba80db070100e621e8a06806b2e1c0078b8900022e1401a8b8d111e00e41608b8305562b4c0aa83ff16fe05a42eb8cf5161d00e65c3800f171200d45c6888f170a2e0c155803917d605a201cc00f171200d45c68b87111e0b044eb8001170a2e0c1558ad300720c5c189805f17d6026a01cc7c50c9203f45c6888f16422e140d487f9034e0c0c4a3838f0eae054c01b403580022e145c182ab170e003c5c484bd0f8a079c3248063006a223c01c8b8319ae05a201cc16501fa2c844eb883715a612f40f38d4d1866197c524869b1096282c5d1813b026e149c3ab85d70ab200ea01ac001170a2e0c5c3800f171212f40f38063006a05941d983b108c100d65c28b83013a0ecc1d88a3b006a287409f81250b5500d604e83b1076628ec1da8b85170e2b4c5c1800f1712192400587c500c600e45bf80350df610f4503814900fa012407183d507ae0ec41d98a3b076a0aac41b806304b6036c1c2813f0b5606dc2348297014100d604e83b1076628ec0078b89170612f45c28063006a1a6c200809908de00b46b7403596fe1bec04e83b1076628ec1da87c5001e2e2432480fd170a2e0c1558b87106e2b4c0f38063006a1c240c589ef0a56096c06d8385070204fc0db829707060b641a0418b970e20dc56987c5170a003c5c4864901fa02745bf80350e121bec1da8b83097a079c0318b910c22139c0c58837170a18141b181a10c12196c302862b17060aac0538ccd061213fc10f80d304c224fc1a98b2913a10686575833103ea01a44b2895f11a623ca0c5c1d3060905a61d883b30582002c3e28b6d009230b404d416587fe30cc63884dd081e2bac0ba80a7067e034427f40498a562dfc616823f0092213a050c23900e9012653b8b7f04be0f6c461804908a900d61d883b31476018c0718035070d02763e2800f171219240008b85170e20dc25e8b8303ce353432f869b1746029c04e831502ca14440008b850cbe1a6c5c38837001e2e245c181e71a9a2e8c05382ab171212f405089ef19b505966b78b82814308141b9409d81fa06a43fc80db071e04dc01a8308801f16440074087919a021a007c00f170a0004032cb8715a60e9c1fb87c5171620dc26e845b05f22fe41888315168a239c1918065171a275c04e8c991b3e2e444ff89fd046d01965c58b39106e2b4c2ab8b7706962a240c4821f04ae35ec329857b0785003e2c8800e80bf1eac3d88a92807707743d587b111ad003e5c18b8715a60e9c5c283f70002079c1b385d7001e2e3420e83c116fd003e5c2800105f20c5418883a7001e2e0a01bcb8d13ae1c4a000c001006e2b9c5c54037801600040dd872b1a0a0384160852b10ea2e1c569883306962e2c4dd8b39121e2a2411a86d9044100065c3803b0b22))) (q (ReplayFast.packedGroup 6 0x8bc5ba43559656041c08c43538b2233a2088c11107010d4631182de84d309cc3fb826906c10b9e5c48bf90aca0b9c5ad83a711ad0b9e5c482db05f20fdc1d3831506920b9a1a7c31305f10d265c483a90af10cbe3588572837716440dd431b8b2a339a186cb8d138a202c65042b398de3dec159430998de3dcc316879f095e1d9c7a982731ec210c216ccb4b05b10c1e651847a8387070c0a143039ef618b217bc86b13850b9e2ab8cb285c705ec0be83be83c72bfc0f183c6839b073413542d9933e1f545b342cf89da26aa163cb8b11ee102a129cf4f04a62e3215cc3b111850aa63ef889885333b7415c8f6d1ede12ac11b87671dde091c1ae8c6f0fa20ae41158f6f05ca299410c86d30531094e12989510c5a086415482e4857b08e40a841c38386351215cc2371dde1d9c12382b885773bbc0778abe836f0a740e181b685731f1c1ae8746856f19f428f40d18f3224dc3b380d0856708ac7b980cf0c5a0862154c4fb04cb1f4413284a51ebd0a66257862d1ea6254214bcf5304a50a4e7538b870f2219b414f427386921f32134c3491ecd099657187cc84a72b8c7b342479dea3c1a11bcef30f5908d67798f06845b0b9c3c2422b9f4a19c210ecfa50ed508667d283ec80cf019c5c440af8a5602ba0ccc307171103260648198842f19f41ef41898e6a0622042c5870109059633c816484270f545be41f786fa2e320f4c1e905c5030e061821c82c321bc0b041f58b3226520f4c143059d07963678b7e83bb10d40e9c4f502a9072e569897281bf2e0c59c80de838f13443ff842c8377076c6ab41b785762f220d8c4c30f3d069e10b8b8683430c5c42983e483330354699406d97061cac036418d970605141bf418b80aa06da004c7df0011039e0f680e6831319d442c41878112156c5ee41698d6a1a9415440c5874e03120b2c6f915c905562678d0c829f21ac5c341418df62ac419740e192d6258407041338b9a312a090cacb063504665c6855901ee100a081cea7170e33fc07240ff970e0dbc5248a3f0312221a04fc09f170900962c8802481f7065c29c40f7971a15644f140239c1e094c70640218046008427240ef8192032c279401b8032006c27240e599d619b419040e39b2a050a070cbd70395037e01d86e3054103461ae8fa511d1031e07283e6817b0e0c04e40b999622e1a058c10301f6289a054c4f5015102ae28081ae8153111c04940a195a6326204dc0e101be1eea049c16709a901f621b8c1d09ea133c4c64069971a2dfc37d8aab0da221c43454065870a08c201acb7f1b2a25ac2714025886e02a2000c591000200d403280250cea19e45c68aa9057a06745c54025804a2e0c0328679000200d45c38ad30ef62e2a012c06300ca2e2c00080350cea19e44d686490f8a338c0ca8025112e01ba012c679171619d46718459032a2e1c15a800d00fa059c21e80ab09a2024c0a48025098e21e4194889d19ca01a2049c383135a024c1d383b51451024e6808c4280fb2e1c56986790cea14ac42a8d0880d33304619406580ca2e0c3958001006a26b426b800b00c62e2c01d8b3907061d3412b880f105e2e1c1c9872914ae2e0c395803b16721d345c3839310aa14c4473869b08da10e2032c0650b2a01a45c380350002018c0f3806510362e2c64588370a6226b432487c516fe10541dc85ed15621bec0cc812f087a172c07f81190356133426f81410d36029c5d183a51666140a034c0350002019415588b316fe05ec34f40658b22019415581630d3d01960008035170e2b4c42a87c50a6226b4324806316fe22cc2f68ab10df6066420b85cb16a62e2c0d5883701fe133426f869b014e239c1d28412806b164401a405d876e3b7201ac0350002285425d4035971601a45c18b39001600d432a866b028e1cd401d8001170e1d341c98ae717120e9c33a863b0f8a018c42a806511ce1a6c2118ce11272128c03782b101ae017412b8163083101a65c68b87006a19d45c58b8900021f140348001006a19d439a8063170e2e245c580ab122a231c0538b8b165a20dc569885513d2017c03a869b115901a65c68557074e01a4569885503ce2dfc5bb8ab1172100ee5c18b39127500d601a8001142a12ea01ac0350e6e2e345c483a70e66000461b855700762e1a036c7770fb101260c38ca8806b00043e2800b17122e2c5c68035170e215403183a70aae10f40248be108be13ac208874d12760e4c473817b11e207bc139806c80932d5c006801d05821eea01ac03517162e24000800b0f8a018c5c38855074e01f45c68001170e21545698b8b171200d402487c500d219e42958d0880fb2e0c59c874d12760e4c473807d13d627b429582c1149a036c3dd8065084602e203ecb83167224ec3a6839310aa239c34d8ad317222a8c556846d087101a65c68557074e2154569883700c6079c0b182ab112e35345bb833f147e017c5c88a49028e139c44381b70d76239c0df818d0d36230447140498002002c3e28b7f032a32ac55886fb186e04841df8b57074e01242ab83a716fe1bec5588be11afa2e1a024cb8316721d345c38ad3153223d44f5869b058e0fa201acb8b006a00045ad89d70092319c5c34035971200d439b80010e661cac5c181dd0cfa2e2c5c680ab18e627bc5ad8b870aee147a024c85b1216359201ac0011716002c5c3867d16b6) (q (ReplayFast.packedGroup 6 0xf451e89f705da1eec2dd825b02c2177c3ee852103b61644674838500aa23c40a4890302ba262c5578497000d015647d859115de0e143b687f912c6257c32b88eb052900f65c68b87002e2dfc0118b8102822df402380290032074c5c58743166202dc2ac8a2500e1001e5c6861b093210ec1c2866707ca15ac2408b6f0596001c11d86570106037408c8055007a13fa03fc3dd0cad01c656981730db601fc6644019971a1bec15887c913d22b4c08e8a251716322c47d81db106e2cb419982ff0ab2017c0a38019171a2b4c5c588fb13d21564199883703b6322c37d811d056205ec2ca81551736281c63084ed09f21edc5ba84a703ee07ec1388ad317160bfc0a3800d00e22b4c5c582ff106e23ec4f486fb0e8602dc0048cd30b861f742a289b91a8d01c65c18569048900664ea859110de21a40068d79018e186c03884a90032145402185270099031e5c68b831ada15645c582b105a20b5c063817904de0e1409588f10a2a000c11040c785621984045805b025201440a88343018e3122045cb8304760e1405285bd03fa0dca023c1410046005c5bf8029008e2e1a044c31706262ffc61789d4808f011c0f58ac0808f011c18b83130df62752023c3531711008e5ab80179702005c2c88c56802f164400b81c716fe2e041588e2302822e1c5c68ad313d22ea44c88ac1173a05e41578175062e302c14c82fb18c23b5c0ed84d3050a0a345c580470046022434d8437165a20dc0ba8179171a076430d82d114760e144db408997022e1c5bf8ba9132205e40ba814115820e1432f404797162cb45c388370d0e3ba468a82c31bc60d9c0148e9705e60b146ca81430cde2f7c14f84c302822dfc56089e915a62e7418b8c6105f63c347bd8d2b1e9e2e345be8f5f00be022434d842106e224fc75385090c4613cc62281e919d63a6c0234089870a197a023c9371d5a0d745e18268804711fc24188d10842011a00bcd150586378c1b380291d2e388c17982c51b2a050c3378bdf053e2e345c08b870282071c2cc837716aa05d40bc80171dae130c1048b8b11f605ec7bd8f0d1a563d3c2ac81db086e0e1448e8a1f1d4e152432f8b831bee0a141468c450ad6159c34d841b1056008c46884d901ca2c8c74d83550c9a3ab416f82a317861fac76e83ab048d005e5c5817502f2159416d801706d20fdc51d808901160f12104c1c717020ddc0ba814102f20abc5c38b7d18b22d545c58b2d00be20dc5698b3b11f62d1c5a7859916fe0ac40ed83851b0e197c34d80f300ea08844b1895f14ea34720e3c209171205045c38b8d17022dfc5d481c715a627a45ce831706a5075e09281d70de108265c38b8116fe2ea456040c38dee030a0e3cb890b320ddc5aa817902ea005c11d812d97120b6c1b1402997022e1c0a081c7041208340148b7d025a26b442a8c8f171a13844838bff0a662574448825d0b12308c1a38c7a825b323c5c684e1025a2e2416d83f70cb20d245834029970205041048b8d06260c6c014843d171900a65c0820902ce05045c684e1025a0a7440c8b87191e0dbc0e38b7d15a62e2c4f48b8d165a017c59d82ff0ab2051c4a785b9095200a430084ab17660ac413082570a2a05843bd429d970e256c0e3420d96ae071a104c1c7170e256c5bf41e39bc62e0c6fc850f03c50766104820d03ed02265c583f706d2076404484dd014e2dcc5c14299932205e438c41c797022e1c0e0cba90b22215456989e9038106e65be8b85135a2d5c2f687c90df620743258b8510aa0d1455881b882ef05dc21a858d19ce071c1938329076634b20fccd951a2a2df401a835083c7078c3f541c1863a315c5bf415b8b1a10f45f04141970228545c38b85028221545c68b81053206fc5be8b7f195617b43e486fb1562072c2c88d7d13da27ac5268339135a2e240ed8c7282832e0450a8b7d170a0a744d682990b1a2e345c08b87037e2dfc2f687c90b12215420a8cab0df62ac40e0833903f2194428581370cf229340a0845502b61e8c2338ce5084d0a7614c8b8d1712076c22f41bf8ab228542c881db16fe2644558817d02f205d46be8c86831706fc0c54299853a0a645c38b8510aa2b4c1a28b7f142a2e0214ecb8105322e1c5c2885515a60a7218ecb9d15620ddc0be84b2853b164450a899116fe05f455884b285332e0450a8b8117522e145c3895b16fd0a3e455816484a72e0c0a282ab0ade11920f4cde31b2a050c6f58b7f03d20c946098a211bc60e6c609828f01c1092e5e683b309e103be74d8ead1ebe3d3c14c8bc30ece006c077872304a5041e5c2885d0495008e6f18d2b053a37ac7008d150046304c18e800516f2041c16f407786ca01dc65a4023853a37ac68a8b7d1c02304c18e802306a1086e7a78b8d04360f3406843778b322642095cb8d02561a440fb436f971a2e2416d83f70c6a0d2435c4367858a08b2197cd3b1a72188c357832e85333d7c7a78b8d02060a62129cf4f171a040c74d89371d5a0d741298c6f1ea61f44257822b1dde0b9476e8219178618b400d8cd086c70fdc1a44361820e188c002851482d32df40b488250c3100664f482ff0666051c25589b5003214521abc46f01d10d366538256854f33a41d38089062a0a9a184c4f704ad09a65d78308848f12943f9824706ba2e2c7748687046e1fc4257834d1ea61d9c134422f96de) (ReplayFast.packedGroup 6 0x2e040a0807119ae36540a18deb06d60bd46fc805116fa00f45c380231716322c1538ed71a5620dc37d87c915a63d7c02684171d2e0a7c2618b7d171a2e040a08007170e2b4c5c58c8b106e15644f78755082201347bd856d09720ec41d983b5054e3b5c78686871dd23d3c68a8a3b01061b5420d8371050a188c01f404d93de0ec41d983b50626307454581d11186281c023804c800701c45c6800700562e2c01e8023170e156402a8141000e2e340158b8316fa2e0401e8b8700462e2c64582a71dae34541618de3058a04241b3807119ae36540a18deb06d60bd40288ad30aaa3a5c14f84c30df604746fc8e0107620ecc1da82b51a563c34774850f0f923d7c21e8525160e3dec2c0860f0b4a2294557800316522ccc67d82df0fd20c8451d804f0435000e5c5883717062b4c51f80030bca022202ac75500aa104402f405596fa001c5c08b8d02822e1c5c18b8b191620dc56985590eaa12e42088bf10ada10240a38054811326fc5d1407180a205040038b8d00562e0c5be8b81007a2e1c0118b8b19160a9c76b82b51a563c343438ee90a1e34541618de3058a04246fc86fb15a615641b3854316ee056c6a68bf10ada15a42aa811d1ef6017c0a38e9707ca0f8c18783fd1d4e1a6c57580a7023e09341b98b6f16460d841278dab16821e440db851b098637ac11483c70f3238043f480ee80a32e1c5c6800700562e0c5c58837007a2e040a080230df62b4c2ac8b7d00a2335c03889ef150e29bc3aa8411011201240d182e902de2902044cb7d17022e340a08b83076a2e1c5c588370f922b4c023808280e30b0c6f182c5005604241b38b83170205045c6800700a2335c6ca81431bd60dac17a8df91c02008c5be803d170e2e2c64582a71dae34ac78686871dd2143c7af8f4f00e210f47bd80890196034c65584e91d2e0a7c26180d106421fa46d5803481132e04015800700a201c429288a517060ad42d283b302822e342228a1d076210f47bd8b070586378c162810906ce335c6ca81431bd60dac17a802316fa00f45c38b8b19160a9c76b8d2b0d0e3ba42878df91ebe3d3c68a81431bd638045a68b531e1a2df43e487b91476013c0b48255000a188c16f87e9066e130c0688102810727bc1d883b316fa35b451d8385143a2fcc12d840108de16242954003971620dc5c18ad3171a28fc02f8a49028e17945d186df137225944b18383136a000c2f3857f0a2a172c38a82d713162cda038c02b17062e040a08b8d000e01440118b7d007a2e1c5c58c8b106e2b4c2ac8755097210445f8856d0812017c0a3805480cb2ac40e5405587620ecc1da8b83171a15646b68a3b143a1b540638c61050a2dd426c84a108f101460038b81171a05040118b4d16a600ac5c18b7d007a2e1c5c58c8b054e3b5c6958f0d0d0e20dc7748d150586378c16281091bf22b4c7af85591e9e0d9c2a18b7702b635345f8856d0ad2102402f8f7b028e0cbc32f81b70d36106c6f58aeb06d6029c17a8293023e130c01fc4d91bc606dc6f58e010a1e2fac6ca82df0fd2040c06885ff0a122dd45b78be48057164401e8007170205040118b870056008c0038b81028200f401f8b8680572e3437d8b7d0f922b4c2ac802b076a0ecc1d88b8b106e02dc694805513de27ac4f6852b149a16ec12d85df02ca08ec2c28063056228ec09281d7057a07dc0a3810100a1015637d802b171602dc59c883707620ecc10b83b515a604745448cd300be051c0b985bb087a30740238741140e01344614051936a3492026c34307cd00ae56985590a7e2ddc015843d1989011e34d8074805715645c580b7005500fe5c68b5b0df62df43e48ad30ab21ee41588a15171620dc59c80b700560ed41d983b11a5228ec02389ef14de14ac12d81610bbe08ec07481250e82095c0fb8147007d011e5be80b7167220dc5698a8919a6017c0a385bb008e11143a0404787660ed459c8b7d070a287412d8bf300b635e423781510cd225542c2402b97162ce441b8ad30a7e2ddc015865e807b001c5c6814100461bec5c3859105cd008e5c3800717022e340238b8d17022e1c0038141004600f45c3800717022e340a0886b004616445698559009605e40ba838516d22ddc2088b8b106e017c163404797060aac2c88559009605e40ba84d3070a32d45bb8015011500f62c88ad30ab2012c0bc817517160e1465a8837167214fc5bb865f04ba00ae52482cd00be1a6c2dd8d7b0053239c5a28612804716445c4812d0e5a05e402540198ab216441258a42802f10ec51d8a1d089d0026168843f140d001e0038a151701001e0038b8d086e2e1c0118b7f028202245c68b81170e005c5bf8023008e001c1588b7d00122e0c0e789ef0b2214dc2948b8b165a0bf447885e507590026597843d0df62b4c4ea886f10d22e2c41b8d78800f2df45c38017008e008c5c0802916fe05045c686fb0032074c003831713a9001e4f48029000e2e045be8b870282005c5bf8023008e00645c18145039e2e341588a25005605045c68023170e005c5128b8116fa00a45bf80470032001c16882d7001100ae30d849b093a1454026802b07a20f3c1184009970605140e78b8d08760ac42c880f7031a019428a8a3b00a1001e0238b7d17022e1c0a08029002e2dfc0118019171623ec5c68c8b03a610ec37d87c90e862cc405b80090ab2)))) (q (q (ReplayFast.packedGroup 6 0x99408f80cf0432049409684a51ebe256200acb8d1e9a167c00a41419706079c1558d1a827b2d1c128412b9ee204aa00ac7c705650046008801511c904e616181c3170104b67ba830282573dd431241279ee60872092cf730605047e7bd822a816b02d411b411d816a1e7a015c52b005502be59e80ae82370afc5c54119965a18e208bcaaf05b102162808084822b0bd4149406990c214642ab8068821f07b40f78a1d06a5040e68a81430aea2dc4700801d19d6040c5658258821719ec572410791ee313a068c0d116f904065c48b21176103fe1a68b8881f721841c5883b0ade16f405282030491039e5bf82b102c619841488287086e138407380fb0f16229c4308421083635443ca88d1033613bc135832b06760f9203dcb8d09c210dc64780fb0646151c03d82ca81f7323c073838481ef257c4dc89a915c103be085856281972d4c06540ed86ea29345d240e597121f043278c0c81bb062c5c040059a2a36542ba8df91bc6001206bc7310ee60c02066cb7f0fa60332068c5df1161033637e8b6c819726fc154401d83b60072044c67d16b60afc48580cc80ab1b6459c8a5315a6275c4d3405185e20d2a01ec139007900ce2ca8462803b014400e8c3116ae2df40198593170a01545bf84bb15622e340448b8918e635f45c34089970a2df45bf85ed0f8a26b46798589011101c65c4865700e1015650a8b8080a3014400e8593124e2e02028cb8500aa014400e8b7f15ee2e1c5c0804b055e019202ac01d0b2623141588b8080a32e045c38b7d170a00cc02a8051037e2e32028c0510187020c5c04055803a164c46282b1170101161588a3b04ed00765c28b7d0196030c6558b7d008a2e1c0618b8500662e045c580cb16fe17b439b87c500aa011401980c30e6e2df45c080d701962dfc5c380d1170a007406e8a4d15621bd202ac00100aa003400e858d11662e241d380e50dea03b431d8915063e1a5c1c9840d0342108c1d040ed90f60f2c11f40e5970e221c5368a790de503765bf88a910aa002c55885e30379035e5c587370cea245409e88c7014e348a068cb8b16fe1cdc5be87c5170a046c0dc881d10aa1bec5c68b8915fa28f43dd802500162e0c58580fa80ab2e2c5968054819728545c04055970e21545c58b7d0f8a0004006883700aa2b4c4f480fe818f27a402f40c3970216444938b85170e2e0442a80450b22118c0be89d4808b16445c28b8710aa2df40198b81018601140008b851716031c065845f01ae00cc5c080c3008a2e145c580c701a2032a06bcb87106e2e246798b7d135a19243e28ad308b20674379842f06ea338c6168a4d0b1218fc441894b0e3503465c38b7d0002117c5c489ad0c9210f43e28ad30de60e4c31c88db1586010c4418694808b030c5c580c701962e045c28b7d0066117c5c48cf3170e034421e8b8501ba2e0c1c683b31956309c02240d190aa2df45c2845f171226b40198649087a1f145c380d10ade193c1bc891f06da0e4c2f4806f01ad03465c080d11705037622f8b89016e05dc04440d794da1bca068cb7d08be2e2405b8033170a33cc0bb808881972e045c28b8b16fa00cc5c68359018e030c5c384bb106e2b4c11987010dfe0adc0658b81171a0d641d3844709ea2184244854d0aa615ac2498c850365032e000842f0d3622ec26084c8818f031c5c38b8510aa2e2c5be803301861f145c0883715a614740658001032e1bcc21780d116fa1f1432489ad19c60dd453481891106222c4a58b9119e21c6a068cb890aae31cc1d388d713de353454e87b501fd032e5be843718e62e246798ce30c6e062454a8b82818f2e145c380c30bba2e32061c0c316fe2e145c38b81156221542c882e308c5030e2c888c505622e02045c85501d902265c28b7f0bda06545588107047d020e157804a80e31c94387405590aa2ffa028c9e516fd01363178f4c807b049c0af403397022854019400f8512058c00740338b2200f45c28b7d16fe17b40018051082a1b1c3de8b89117600cc52681df08662e1c26085dc806700f4028800316fe2df45c284150d8e1ef45c488bb006601342ee8b86806700f4028800316fe2df45c284150d8e1ef45c4814b08221bec3e481e519562af42f6871f0d2e1584087884b04ae035c01988110392218c61b81170e5204544c24051970a000c5bf805113ae2af45c08991055e072c5c34051933a2e02026c4c1086500f65bf8b85007a256c5c3403d970a2e1c0e08b80802f1b1c061400785361f2413c40039702000c50a8b7e8007076c5c58591170e05040038003007a2e045c68559086e1d542b5896716fa355c01f87c919162e3401f86fb07620ecc21b855908760ac400b8a3b143a0e146308bf3186a016c142828d16ea306426c8d4909de11e40c98335039900fe1d883b31476012a01ecb8d17120e9c0dd403596b6085a001c591000500163f581e3000a07e2011c6fb004500ae11f85bb0cd1008e5578b4d0c1d000e5be800717022e340a0803d170e008c0158b831716322c78686871dd2143c1618de3058a04246fc86fb0f923d7c7a783671a560a9c76b807107660ec466b8d95028637ac1b58e0105ea000c01f80cb01a632ac2748e97053e130c01a8a7303a20d5c46140359ef6034419087e91b5600d201fcb8d000e156400189ef0eaa10441618de3058a00ac08483671706) (q (ReplayFast.packedGroup 6 0x30b4200869b01ca016422c86ff017a2daa072c0fd0e060376086811081af28545bf404396fa2e243248101185a2c8427b89d717061f143618097008624d402c40af971620dc5be8015016e2ce42c8801d0a562e4417e89a709ce212c5c68437093e186c0a4858f015e2c9c11f86c116fe097c023878a80ef2df433c86750a56342202fc4bd16fa007436180990ab2010c2378050808710442b7804300be095a02ccb89164219243e2837501da08fc27b80a703c2095c663837280a3079c518875507660ec45838a3b0251005600a8ad3170d005606b8b8b00ee2ce402c8015121627ac4398835147e1b6459c840a802b035c5c5801501ca2e342ab8b7d00ee2b9c0288b7f0bb21f4c59385df003a0b6c06e89ef06be22d443a8caf025a016459c8b87106e233c5c38837171a155c00e82db074e0fdc1dd80950816260c34b40dd81ae2df403b8b8b15ce01445bf88b510ea2c9c65785d90bbe04c43e98059173a1a645a88b4b16722df45c380b9137620dc02f85fb1492087c12b8643029a0e044c086a308d5014600a801d01ca2e3416d8a61002a00740728b8d05b6035c5c5855709c201645be807715ce2e040b18b8d05622ce45c381a710d626ec41b805f151202e45a2897b00a2051c0b5825b043e0374549825716ba098446e89f507e1016607280d717162df403b8ae7002a01645bf88b510ea03e4060890b13d620d45628b39003a2e1c0d380b913760b2408289c1110a24b407a40f981ae2df403b8b8b15ce0054072805916fe22d443a87d3171a10dc2ab801d05b62e0415885d9164e096c2ef810b06be018c241848508fe06b40ba836505d61d4a07ac305061618a43024059971a10dc2ab801d05b62e04158816309c22f1402c81a708fe3202072c0e515a62e1a072c0d716fa01dc5c58ae701ca2dfc0668b2713ae2aac6898c7f16ba2b72072ca151701035e03b8b8b1672005400e83f7021e0e9c2c8835300ba0fa418b8b870d36239c5698837168a035c2c888c505622e0206bcb7f01862e342ab8b77022e03945c68b7d170e2b4c34d88371672007457c80c5008e10dc06b818103ee084424a40e5818e292402f821f04ae194c07c40c381862c3a063c5570b220e9c00e851319be0046248801080ef164407a8015171601dc5c181e7170e039456080c70205045e56983a716ee2e72081c557170e20dc4dd886b15a60e9c6a68b77018a264c5ce40f580ee2e1c0728ad317062e045c689d718fe079c02540e58b222e0c5c082ab04fe2dfa05acb830556058c35d801d038a079c0a28253091e141c0d785d1104611fc16a4079890e366203bc0e5003a00541d383f70b2201745c181e717162e1c569883709ba03d42ab80251a9a2ddc02f8a4900ee2e1c5698591074e079c41b8d4d003a0fdc03c4077816a11140fa8709168a087c12b80f9014e01da07ac591170e2b4c07a8b8303ce2e3408183170839040e00e8353002903e65d1871712ea0f0a07acb8316fe0a045c040e5803a00541d385911706079c5c38ad301ca03d42ab8b77173a0c5c1a940f5802a00745c38b8d17a20c5c1a940e597062e041408b7e81c31d9c0b440d180be24fc46440c7886e3662062c05f00e902d62c880c480f32e1c2cc83a7004a2be45fc84dd018e01d202ec31507c9007e18c805c802b00545be801f0cf619dc2958079170e2b4c43589991739007e00a8b89171623dc5c082b100f2045c5be87d3134219240688b3f012e007c45a8b3915ce14ac09688750cd220d469482570db221d45c588f716fa2e1c0d380b915a617040b989a700c605444b18b510d5e089200fcb83170e00545c581e716fa2e244d0807911ee19243e98097016a2cfc5c08ad3158221ac2c889bb106e266c3eb8bcb003e11046a6856f0296017c02486cb14de0ba205acb8916fa2e3469f8c2080f316445c08c5716fd018608e89530169007e0f3803e802b076c5c48ed7170236ac5c5868702aa2e1c41b815d02be365400a868f116a164400f806113de00fc66d406183b6007477482c302720bbc1168b8701ca03e47118bdf022a34f46fb82b11a5616445698f0d009600fc13e817d02f2197c61980650d36106c2108aeb1d2e2f9c6bd80a7153216ec55587271e9e018c3b380f5020601e45a080e10f2a01845b140e5803a16440f3803f0cbe28c434d8aeb0ec22fc200fc8b516fa1f4c5c689d716422aac36880cd06ea2644694817d18c900560ae801d1dd22e041588dab02be36542ba859117162e1c753815517121a1c78682c302720bbc1168ed71c462e0c1e981e708ae2f2c5ef803f04fa05e408a865f1a7a1a6c00a8d4d003e27bc66d401f97122e1c41b8ba3014e07fc1b9401585860f4c5ef8df917062b4c5be87d317121a1c76b8b8d1e9a34fc1dc8aab0da210743b38e9711da0c5c62287f9003e24dc1ae80151ebe063441d80e482d324dc1ae801482bf164462b8b8082bb05545c48b8b170223ec5968591170e20dc00e8b7d02ba22d406b81210cbe14ec01f415d803a0ac44f485911706079c01f827d0cbe1a6c1d680a703fe0dca090cad3024105565c08b7f0b22315a0a5c9fb171d04b645a8b7d134232bc0688b26815b2e241b683830159048634d804717ce16ea081cea7188a2e1c00e8d150aea040c4a2893718260d744b7812d095e3bbc55f812100b904b65c68f4f052e) (ReplayFast.packedGroup 6 0x19a021c86b170d009601d8b8b005200545c18b8d17022df45c381a7191600040128b8880772e044eb801500522d6c5c58b7d0f8a2e1c0d38ad310d626ec41b8b1b0aee002c28e8b45121e00ec395811b00aa1a744028a0d1422021a01dcb8b00522df400a8b8710d62e040d38001010a2bb45bf803b0172018c05a403b802a00a45be8b8b1712322c5c3401380261e2a016cf4d03620382015c06f08f900a65c58b7d002a1f1400e8591170200a41fb83a705f2017432f831706220c8c5c3869b15a620dc5a2872711ce018c000800b00e21cac59c80cb0562108420d802b15a60e9c5c08591004a15bc5c683a3047a146420e8b7f02c601e45ab897705b900ae01d874d008e17f412b89c7043e237c32a802b017e030404d8da3169a031c430848d00da2e342a68553028e28e40da806880572ce41d3859116fa1f142958a4b028e1b6c22980c7091a2e340d780688053007400a8b8b171200b40218b390e5612f45be8649170216443e28b8715a620dc065802b11fe197c34d8ba31af6029c014825b0cf202640b0805911ce1c9c18880630002002c04d80db19be13fc01d8b4d070215743588257073e1abc10f88df054900a65c38837003a164447f865f0d3635ec5698b7d016e2ce41ba852b0092116436d8029149500ae5c58b87106e2b4c5c08015171200b402182b116721cac25e859116fa34a401580bf04b602640b0805b171a01dc1d983b1070a28ec583832300f601fc34d812100be1c9a03fcb7d171226c44d480150e022e1c5c580cb106e2b4c59c872b00fe1dcc15080df0076029c03187dd0f4e336439382270446252c1fc8a5e80ff2e1c5c488371a522df40b0805b171a032c5698b390e56095c1c186df014e03ac66c8063073e085446f816507f22dfc64a875080f72e345be8b39171219242c8801d04262dfc0738559148a048c0fb88cf015901de5be8679017e2e1c41b8ad316721cac32487c5003a197c02c869b0242017c1c8402b970e2b4c00a8b8b171200b45be864917021f140248077005603f406e86f2805700545c58b81171200b402488371a522b4c5be80b7015e1b6436d802b04ad01c65c0859117060aac0128145171a10745bf80ab0169017e005803a80b72e245be8b2100aa0c22024cb7d016e14ac56984bd0b22007403885bb03da09d413688b5047a1bfc0f88cd316fe2e34097878b00f6067c2a8854b1aa1010e0218ad3170d010e00e801517162e2401681e7097a2df45c08591009223fc32f869b170e20dc021825b01321c9c07d8000808700742c88b87106e23e45be80b7167212f40218374809300545c58b8903ce12f45be8649170216445c3805f04b621bc0248b8d00b60ecc1d8838514762c1c09f874080bf00545c5802d170e00745c481e716fa02dc5c085910a5601c403b805f005a2e245c58b87106e34a459c8b810d36011c5a286d9015d017e32f83b3076228ec03f8b8d19ae2dfc45a802b00be100418a8a1d160e35aa02fcb7d0c921f1404b805e80b72df433c85910f8a016c02c407f847a01ce0c8823e80e320dc5be80b7167212f42c8801d10d216ec021cd79164e08f40738b8c805b2e245c08591002a2e2c00e8b7d1706079c155802d008623fc32f869b170e2b4c41b872700c60004327818d089628ec2434043802a00b400e8043170e2b4c5c58311062a2e0c0f38b89097a2e042c880711706079c20e8beb16fd01c65c6805b07660e1451d8b07027e1d0202dc01d170e2fdc2c88b7d09ba28c41c8856f000101665c38837003a2df40d488f1199501265be8beb0199010e00a8b8b17022e0c021802d00ee164400e8b89097a2df45c3883700922e0c0f3841d17d62dfa024cb8d0092100434d872708520002024cb8700b22e22016c02d00872b4c5c3402d862e2e045c182ab03ce2e2c00a8b89097a2df432485910f8a026401688ff189a23e447e810706ea1fe4616852b05821a6c5c3883700860aac0f38b7d0c921f1436480bd142a03bc6cb4043971a3534619871717e2029c0ac837306f615740ff8205067e05e45b1402d802a2e2c5c18b7d005a2e0c5c08591002a2e2c4eb80430f7211745f58b7e805b2e3402486750a562e1c00a87a50f722df433a87b5003a0c5c5c082ab03ce2e242c88b8b0f8a16ec039802d0ff21a344d8840119ae1a6c5bf858112021b1404e807f0e2900b600a845915362e2c5c484bd1702034400a845904be0aac0f38b7d171219245c587c5003a0ecc1d88cd7070a28ec5bf805b005a160455789010d8a11bc38a869501de06ac1c1807113720272068c83703ce2df45c486490b221f146a68c3311e224fc2b78c9b00021c0a024cb81170e0c5c5c182ab03ce2e242c8801d16fa01643fc840107660ec466b869b14760a0c02440bd96fa19243e28b210d9224d409d8756813321bc5c3404996fe20dc5c182ab03ce2df45c486490f8a039402489ed08b202f4480404996fa1f145c48649106e03945bf86fb10d230b45c182ab03ce16ec07681e1014e348c000870301a227bc53880990d96156437582390091034605381ff06e502661a08b8880b32e0c0f384bd16fa19242c887c5003a026404b855908de0144208856f00b20ecc1d8852514762fcc6b6838480b320dc4788b7701a1010e5c182ab170e275c18b8b8303ce2df45c486490f8a007441b88690086))) (q (q (ReplayFast.packedGroup 6 0x245c3801d000a00040548b7f007a2e245c5818f116a16ec01681dd171900265c18145040d00060218b87000a007401c83130b1a01045c68ad3099e10f45be8001007a2e245c5883702ce024c50380090292163c6478013000a1634007401397062ce40c78d79058221bc09887890bbe1c9c34d80130476048c37781a50b55010e5c38005003a00e4189858d00822e34569843d16fa000401e8b89171620dc5bf8043007a2e245c5803900822e3425e801d000a133c21e858d0626076c0bd82ad08f6002c25c8c6109f22dd2021cb83031e22d42dd872702ca1a6c593858f075e05b2020c03d17122c845be86490f8a2e2c5c3883715a6223c021800500821634007404397062ce406c80a10196342c6bc816106b619cc4ff87cf0b41010601e8b89170e2e2c44789d715a62c845be8649000a00e42c687c5003a0c4c5bf80cd0da21bec5558c2d0eae0dec6c1808d179e11bc05d877503c2054c5c182b5047e149c0ea837304be0f9405282b8807b001400e80390b1a0d3a01cc0390b1a001201ccb8103b600e400282b102e100e601c8595000900e601c8005170205ec158827a8077291c2048bc6807300145c08b87171626ec41b801d16fa00e40a78ad30e4e0774000403996fe2e1c5768b8c805b2e2c5be80cd00e500a6093812b005100ae5c68b21026500a610c80cf0b320b92013cb8b10de16ec1ba86550abd009636887c30191008e76b832112de3b5c5c48937046a0aec2ce4021800a00745be82db0071007e01388c280372e243248a4d194a0402004c005003a00245be401996fa1f242f3808d0b1221ea00bc9ef13b222f200acad31a163682005c01d000a0c4c26582ce800b00740028b870016000c5698b8106220c5418b89d7176600545c88aab142a2dfa00ac0c301ad001600a8017001600140018b8715a62aac13186f70dfa21ac5c58b39121e26ec02a883700e9005e5bf8a151701005600e83531712002c00180171556005400289d716fa2e1c5c080191716006c37d873f016e2a6200dc00b0006223c41b800516722df44eb801b0b262b4c555899103b60ac40be8d87007e030c478886f1af62f9c4bd8a9910c2355c363855d18c9006e0ed801e803328545c0401796fe28545c04015803a00645c580050016000c00a8017165e23ec5868d1103b6164400e80050016000c5c38b8100aa20dc090803f0cbd00661a98b88802b2e2c00a8b8906a6007200acb7f000a002c00188fb161a34442c88c57170100160058b8303aa000c00d8005170e2b4c4358aed018500165c3801b00462d6c0058b7f170600840ea80050ab602445c58b81056a000c4eb801d15a621ac4dd82f700d6022c41b83a7003215dc28e8a4518f211d400a890f07ee0954647808f030e0f8467e80c480472dfc5c18281170100865c38b830016006c5c5890d03aa2cb45c0800313ae2b4c43589bb106e2eb469180c48037002c001801b155600145c189d7003a0754010859319d22e1c18b8ad31722030a010c00b17060754001801b1702275c5c3801f9556198c041860e80372e0450a8b7e802b2e0c0ea801a800b00140058003002a17745c34015970200145c181d50016000c55489d7009605f40e58b86800b2e240028015170e00665be8c8b171500560028b870016000c5c18b8103aa275c569886b0b222412002c5911d2e00645c580050029006e2d2803d14aa102200ac2c30016378c162810906ce0c3c6fc8b830a1e2e0400f829f056a2e2434381d51dae000c4eb8b871d4e2b4c41b8c45002a008c6758ebb0042006c2d38373014e028c27285a508122bac52a88a1007a2efc5c8401595a60b0c0058de3058a04241b3830f1bf22e0c2878b81003e0a7c15a81d51e1a3b5c5c4800313ae25bc1908015157e3aec010801b0b4e3ba40c283731ebe029c051802d09ca169457584091142010200aced7001637e41618de3058a04245c1850f1702007c1908367061e0a7c6228b8912de018478680030b3e2ba4774835d0029008e5c48ee90016000c447883715a61a1c5c181d51e1a3b5c5c0850f1bf2275c6f18b7d004636ac09c40239196304c50a8b7f083a1bec3e4845d1556008c18b886f16a61ee461c808d004a002c0018aab0df62e0c0ea8b8113ae2df4691862f014e03b436384fd146e1752012cf5f179e00b41c18559004a10245028a0911121db447f87f8804b00745be8051186611bc1da86e9143628643b6401f9bc60cb44658a1501c50056777833d002900665c5800500162e2400180f1170e32f43a5874916ae1b746c940059706002c1618de3058a04241b38e97061e3b5c5c48b810a1e37e4001859f1c460a045ef8d95053e050c4658c13064236ac5c58687036200145c5800b00062e045c1828116fe2aac2c882ab03aa2e244eb801d16fa04f40788b2d08ae00fc0be865f1b0e1a6c5c38ad3106e0eb430780f30186029c5a7896312be0c5c0a087f91676055c444802b0afe1a22002c019003e34ac00240198b222e0c7868ae906ba0cf47748eef095e09cc08f80cf043204945f482971ebe00647a64015895e09cc08f80cf043204945f48297009a3d7a005cb7d002a2e2c01480250e562e0401d8c890016069a01dcb7f00762e3400e84e1002a2e2c014802500862df45c08b87034e02e401a8c8b001600045c48089086e0b6c2ab83f7013e) (ReplayFast.packedGroup 6 0x2f3c0074001800e2e040ed8009007e2e2c5c38837002200141d883b3030616445be8b7f0892002c1da83a7001a00741898001000619144b28d2900362e0c652869b0ae20cc4053813715ae296446187b904cd004e00381db00122e0401f8b8700222dfc00583b3076a0ec400680010006001400e807d15562b4c424801e802328545c0400b8022002c5c0401196fe28545c0400b800e001400483b10766060c2c88b7d0892003400081db003a0c4c50a803f0016329434d86fb0049002e0038b8b001a00240ed803f142a000c5c38001032200643dc8a588013001c0008003171600340c881db000a00741898b7d0b221fe400b865f17021a6c0bd8a1500660ac45bf8d87001200643da80248013001c0028017170205ec0ed82b10cc20a1450a8b7f0b22007432f869b06260f941fe8b8718c200545be800d0ff2000c5c5802100462e0c0048b0d01e2277c0188011176a029c3668d3704862cd4183400980462e0c0108591000e00340028017003a0c4c630865f07ca0ff45c0817b142a076c01982b116fe2df46c38661050a2e2c5c3883708421a6c3fc8001000600241c680131946002c56989ef14b21f3c39387b916a6018c4448b490359008e0108591000e001400b8b81142a2dfc5be81db0562361c0bd803317162e1c41b801d0cbe1a6c189800d0ff2000400181910e7e2ce46bd80b7174621ec11f80a704b6084c2ef809501d2144448185b511b6248401b4021800e2e0450a8b7f1556000a00bc007000a2df40068b8b03b62e1c5c0817b191600ca00ac007000a00741898b7d001a16443fc81db00062e2c1a783f719fa005c1f988f7170e2e045d085c1127e05ec50a8033056224c449689330042209c5bf873b15ea212a006c00703b6001400e80030b222e241a78b87170205ec50a803315da2dfa003cb8715a616440038b87170200345c68015142a2dfc4e686fb0bea2c3a00ac59b17010036006859b1701003600680150ab216440ed800716ee2e0450a82b116fe293c1578065170d00565c28b81000e16445c38ad307fe175c410855903b62ddc1458135056220e452782af173a364450f865f186632d434d8057010100364e68b80800f0ec41d9800714762e02003c591149e0ac45c04001970200142c681db16fa00ac50a8b7f000e2e2c0138b8900020ec41d98045170e20dc1588029076a000c00e8317152229e45458a83111e2f3c00a8c09009e04a423786e90d8e16ec5268589016e02342008383001a1a6c6564015800a16340ed800107620ecc0228a8d1716000c0138b89170e223c4378cbf062e00745be803518c22a0c01582b10cc20a141468a1516fe001c41b8029076a002c00a81db0a9e12e411c8d79170500565cb8ca30842008c2638ca51706133c0168d29002900a600083b3076200ac0138b89000a16340ed80031716007418b84471702002c5468b8710d621bc4478045010a0ac46308cbf0cc212b45ba40238b1a10842b68a3280270a14117400983b6153c2b48b68800300142c68027171200ac5be83170ff22e040ed8033142a2e1c5bf82b11b0e00b43308285051a36540018b8b003a29e45458a830eca2a34435888f10de3a5c786865f197e108477480131a7e0e0c0178b89002634fc7a680011bc6345416182c5028619bc0028ea7171620dc3438ed7045a000c2cf8b7d0e7e1b1c5c18df90baa143c1c68009119629447af82611a560cb431182df022a1fa469e896f00461d9c1ae87c718de00a44ac84af1dde2afc2728d21164500be2dd83750b6500b65bf8003000a2df42f38589152229e469785ba805700140bd8b80804f00142c68bf9170d000e0008002804b2df45bf85e70002000c0588a2702260e8200fc00100062e2c447883713ae00740028b8101522dfc69b8b7d0706009400e8005170202a45bf8001088e000c4eb856f00a605140ea87c107ea00bc2e38d29003d00965c18b390e7e02dc6948bd5004e08fc1478baa803f0804120401b81a6035407f4013800a10f466d4011971200040018b8b16fa0e0c0f98c0c801f2e0c15a800103aa000c5c5800516fa00344258257003e102427b845117c500360008b8303aa000c5c5884b04ae32ec01d40098002000c017884b08122252000c00517022ea4000800d000a004c0078447003a02a45bf800900fa05fc17080111a5900260008b7d0cf2004c007800917122e344eb8b210da22aac376841f146e293461684b080271654002400f800a007401c8313000231845c081db02f62ea41588b9b001a082c142828d041e003c267843d08f6004c5c38005003a2b4c5be80010cea19e4295800d0f8a00245c48b8b106e223c52682c10d9208f408c8559170629240ad8a0914020ed466b88ed0331004e16980b31945003e0048b81142a2dfc000800517521ebc5be86790cea1ed43dc817b03b628ac1588b890c922e2c5c38837171a004c59088650da209444098757001e1b440008b7d0cf219d4432800917122c843248b8b170e20dc59c80d9004a0d6c3b88ba301ee1d6c215400f80562aac526889b001d004e0008b7d0cf219d45c6886500122e2459087c5000a007401c831317161a6c62784010036247c12f878b061a2dfa007cba3014e0bf41b9815906f5002601c8005003a16341a74001800200145d48b8080032e0401e8b89000a2e2c0008447097a)) (q (ReplayFast.packedGroup 1 0x44258ad3000a277c1994005800e2e0400483b107660e9c1da800b00222e1c0ed803f00260004001884b171620dc5bf8b7d13ae2aac37d8ad30142) (ReplayFast.packedGroup 0 0x71716000c0058b870026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000000000000040004000000000080000084040000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000000000000040004000000000080000084040000820000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000000000000040004000000000080000084040000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 78, 86, 91, 115, 158, 174, 231, 235] 0x88000000000000040004000000000080000084040000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
