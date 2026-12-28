import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13766727e)) (leaf 0x17a2c45688d)) (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14d86a)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14ce9228a)) (leaf 0x1722d452895)) (.fork (leaf 0xee1642b817) (leaf 0x6704e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a432849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x141e7c4f6)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb615c29843) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x18e31461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722644a889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15aeae292)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22a453889) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 38 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13be704de)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1a21442784d) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1706d929e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15369f28e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21642b819) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a444809) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x19e334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10f1a5) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1448d8)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x110a1f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x188f0a2ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x160eba572)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39471865)) (.fork (leaf 0x11218f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 39 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x139e6c280)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14e8ec)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14f69752c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646a859)) (.fork (leaf 0x14624c41803) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x144e82502)) (leaf 0x1622bc48831)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x15587a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15deb4566)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 39 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 45 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13f677282)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xae15429813) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432835) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x111197) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1576a7290)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x109159) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x149e8c288)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x85))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2b7)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14c8e8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x1a224446889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c6588f)) (.fork (leaf 0x10c16f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 40 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13866927e)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x168eca592)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14685c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x79072))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646b899)) (.fork (leaf 0x20220430841) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1101c7)) (.fork (leaf 0xde1b43584b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x142e7e4fa)) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x154878)) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15ceb2294)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742d855) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1722c454889) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 38 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 41 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13de74282)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1736df2a0)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1488e0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x148e8a288)) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a869) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x18c7112ae)) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10815d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x120890))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 40 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13ae6e4da)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x14f86e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa25449815) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xb215c2a849) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646a859)) (.fork (leaf 0x15224444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145e84506)) (leaf 0x1822c456831)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10a131) (leaf 0x1be3646b897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x185703604)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17a2744a81d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15eeb656a)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ba1742d84d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 39 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x140e7a284)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x10f1d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1596ab292)) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da334658c5)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14be9028a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x4f01e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2bf)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1656c3298)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xda19426845))) (.fork (.fork (leaf 0x104139) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcd593242))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2b45588d) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 41 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 48 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x137e6827e)) (leaf 0x1da2b45288d)) (.fork (leaf 0xde17c27847) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1686c9590)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625c49883) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14d69328a)) (leaf 0x1722d452835)) (.fork (leaf 0x1ae15c29817) (leaf 0x6d05a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043e879) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14267d4f8)) (leaf 0x1822c4578a9)) (.fork (leaf 0xb615c29813) (leaf 0x112a23))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17def42a6)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1101e9)) (.fork (leaf 0x1722844c889) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14a864)) (leaf 0x1f22e45b899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3382f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 38 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 41 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 58 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1418d2)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xe214427849) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1508f0)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1546a128e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x19222424809))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1171a5) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x148689288)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa1642a815) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1578fe)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1616bb574)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3a472865)) (.fork (leaf 0x12223c46889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13a66d4d8)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x16c6d129c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145683504)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x104131) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x184f022aa)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15e6b5568)) (leaf 0x1101b9)) (.fork (leaf 0xfa1742d84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 49 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x142854)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfa1d432855) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1776e72a2)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1a432863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x117197) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x149862)) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2581b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a23346584d)) (.fork (leaf 0xe21b43282d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1458da)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x87))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c4b857)) (.fork (leaf 0x104a07) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2bb)) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x164ec2298)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437869) (leaf 0x121812))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b4558a5) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x140850)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1696cb594)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f85d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ee9628c)) (leaf 0x16a2944a835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x144681286)) (leaf 0x1822c457831)) (.fork (leaf 0xe616c29843) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1816fb2a8)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1762744d893) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15d6b3564)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742d81d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x12c651278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 45 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13e675282)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xae15429843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e635469853)) (.fork (leaf 0x1ea1d439835) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x151872)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1566a5290)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19626c45883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d63346584b)) (.fork (leaf 0xda1ac3282d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x14968b288)) (leaf 0x1762d459833)) (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2b3)) (leaf 0x10f1c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744c821) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1626bd578)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239452865)) (.fork (leaf 0x14224446889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e32c6388f)) (.fork (leaf 0x108a0f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 40 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(start h 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13b66f4dc)) (leaf 0x1de2fc588af)) (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x16f6d729e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15269d28e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a819) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x146685508)) (leaf 0x1622b448831)) (.fork (leaf 0xea1742c855) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1568fc)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1606b9296)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 39 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 46 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14167b4f4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1181d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a6ed2a4)) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x159eac556)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c69128a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x5702e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a432829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c629451883) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x165ec4298)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622b45288d) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 41 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1376674cc)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1686c929a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14ce92522)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xae14c23817) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14267d284)) (leaf 0x1622bc56831)) (.fork (leaf 0xe616c2b853) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc39857) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15b6af292)) (leaf 0x1722dc54839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 38 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 44 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x141852)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc214427849) (leaf 0x1141f5))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x150870)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x153ea028e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1131a5) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x147e88288)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15787e)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11318f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13a66d280)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x16bed029c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14fe9828c)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1e22c457831)) (.fork (leaf 0xea1742a853) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc33837) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1558fa)) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422744d88d) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15e6b5294)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 49 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13f6774ec)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x176ee65ca)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x114197) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x157ea8290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a23346588d)) (.fork (leaf 0xda1ac2682d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x149e8c516)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c63897)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2b9)) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227448821) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1646c1580)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca31452865)) (.fork (leaf 0x16228448889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 40 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 51 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1386694d0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1696cb29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10aa13) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de3a473867)) (.fork (leaf 0x1a62cc49883) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1468dc)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c4c859)) (.fork (leaf 0x12622c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1438d6)) (leaf 0x1822c457891)) (.fork (leaf 0xe615c29813) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1548f8)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15d6b3294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x10e18d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1d22c454889) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 38 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13de744e6)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xb615c2a853) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x173ee02a0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x155ea4290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746689d)) (.fork (leaf 0x19623c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x148e8a512)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xea1742a815) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x18ff1862e)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1626bd296)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10915d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 40 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 47 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(prev h 43 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 63 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13b66f280)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439855) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14f8ee)) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1478de)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf21642b855) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b23544c859)) (.fork (leaf 0x19224444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x146685286)) (leaf 0x1e22c456891)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x15687c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14b866)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xfa1742d81d) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 39 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14167b284)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1111d3)) (.fork (leaf 0xea1942a835) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1528f4)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x159eac292)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778b1)) (.fork (leaf 0x15229c52889) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14be9051e)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5602c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x63e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16629451883) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1656c3584)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x10a139) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(finish h)⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x137e684ce)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x168eca29a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16626c49883) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14d693524)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x72064))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043e841) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21a432829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x142e7e284)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1a616c2b853) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc33857) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e6f52a6)) (leaf 0x19631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b22844c889) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14a8e4)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 38 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 52 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x13d673282)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1a214427849) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc32835) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x172ede2a0)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x148860)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x148689510)) (leaf 0x1762d4598a3)) (.fork (leaf 0xba15422815) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021e43b869) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18bf102ae)) (leaf 0x1aa33462845)) (.fork (leaf 0xde19c23827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x10315d) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x120810))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 40 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 43 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13ae6e280)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16ced229c)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x150e9a28c)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc2b837) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1857032aa)) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13a2544681d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15eeb6294)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d639c71863)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 39 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1428d4)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1776e75cc)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1b434865) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1498e2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2581b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc53827) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14b68f28a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021f43a85d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2bd)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x164ec2582)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437831) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1408d0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x14e86c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13a2644a893) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14f69728c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x144e82286)) (leaf 0x1e22c457891)) (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x181efc2a8)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d88b) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15deb4294)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12ce52278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x13ee76282)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1518f2)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14968b514)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1742a815) (leaf 0x5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e42c839) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2b5)) (leaf 0x1181c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1822844e891) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14c868)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x16224446889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19e32c6384f)) (.fork (leaf 0x10a16f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 40 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 2 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13be70280)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xa213c26811) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439865) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x16fed829e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152e9e28e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b855) (leaf 0x12222408809))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x10e1a5) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x144858)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1642a815) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1887092ac)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 39 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1622bc56891)) (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba35469895)) (.fork (leaf 0x1ea1d432835) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17aeee2a4)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644a889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15a6ad292)) (leaf 0x1822e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722a453889) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c691520)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2c857) (leaf 0x5b036))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15629c51883) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x165ec4586)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1be17c2d81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xced96242))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 57 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e421a833e890732141e383fa890345ac8bd43c387863e9a23ec3c31f4911b61e18fa288d70f0c7d0446787863e7a108c2111d7511961088eb888c7084475b445d84223ad222dc2111d650de61bc8eac88ab0de4755445386f23aa2228c3791d4d113e1bc8ea486f70dec747444d86f63a32225c37b1d1511261bd8e8888870dec743443f801639fa21ec3b31c5910de1d98e2a88670ecc714442f8766389a211c3991c150eae1d58dfa883b0eac6fc43ad875a37b21dac3ad1bd50dfe6ee83b506fe373a20dc3b51b9502b663780ac80d331cc034406798e6019a205cc33080b260c58b440398f20304281813487ff28b464283fd89f212ea1fdc4cf09790fde63e88371a6e20d21f9c445067d0fc63d5883487db0e9420740c5818a0cfa1f3c13918f10f867dc8fbb074f26141d38c8087873e6c0008f9c877b22c445988b5116e0d2450b8a1b19290eee26e84c08773087c63e43af98fe0d441ab8c7d0f6a2292019cc79026a00cc09d43a997462e8463e806119010e8656e8adf06810e4e7018e0501571c8c0558c8286f73a0c1af8e8486f33a8475181a18f6e31f40d087b918fd0dde7488cd11d250dd675e8ebf03950846757836b1d6104be7388e6f1c8e332c724400b8016397c736400b877204bc1d98e2f076238841d78e1107563804108837706f20dec1c98375001645e48bb8d908017002c6cf437586ea36b21c9c3a11b6d0dee1c98dc486f30dec6ea437786ee3792108c3a91be504be1d983b107320eac1d68e431c8a38c47198e2d1c3a387c7098e0d1bf637b4097837f06f237346e78dc91b7a08446dd412f9bba375c0978c7887730ecc1d883991cb2396c7238e49076e38fc7168e1f1c16380c65a8e04876f39247238e31198a38ca1dac3b51b720d4c6dd43b586f236f21d9ce2306d238921d8c399075e383a1ccc3b107660e641bf83791bbe37846ec8dcd1b9e37246de820f1b750ece1d68dee87630eac6fe43af875e0eb41d48df0875f0eac6ff43ad9bce000c6f443ab9bea0d6c6fb43a986ee0e646f1437786f60ddc6e9437b87260dec6e1439387420e4c6da43a187420ea48bb91751b1d0ea60058d9c87430dd46d5439986ee0dfc6e8437786f60ddc6e0437b87260dec6d9439387260e648ba91731b190e660058d9a87270dd46d4437f86ee0de46df437786f60ddc6d8437b86f60dfc8b991711b150dfe0058d9886f70dd46d3437986ee36bc1bc837b22de45b46c3437b801636521bcc3751b450dde1bb837922e245bc6c443798016365a1bbcda506eb31cc6d0400b98de364a004c0091a5e002a1b9c0091a5a002a1b8c0091a56002a1b7c0091a52002a1b6c0091a36002a003c00919ea002a002c005194a001a1b5c0051946001a1b4c0051942001a001c005193e001a000c001193a000a1afc0011936000a1adc0011932000a1a9c001192e000a1a4cc7518e232421a2cc7318de323a1a0cc7118ea323219fcc6f18e6322a19ac00b18da0022199cc4d00150cbe625800a864b311c005430f9782002a186cbbf00150c1e5de800a860b2ee40054303956e002a180cab500150be6559800a85b7267400342cd9336001a165c999000d0b264cb8006858b265400342c19326001a15fc991000d0af64c780068577262c00342b9928e000a157c93b00150a863e68006853f1f2c003429d8f92001a14dc7c7000d0a5e3e08006851b1efc00342858f7a001a13ec77f000509ee3bc800284f31d2400342778e8a001a13ac743000d09ce3a0800684db1cfc003426b8e7a001a133c73b000d098639c8006848b1cdc00342438e16000a120c709000508fe3828002847b1c0c001423b8dee001a11cc6f5000d08de3798006846b1bc4003421d8dde001a10dc6e9000d08663738006842f1b9400342158d56000a109c6a7000508463528002841f1a8c001420d800e1a84002420b800e1a7c00241fb800e1a7400241f9800e1a6c00241f7800e1a6400241d9800e1a5c00241b580061a5400041b380061a4c00041b180061a4400041af80061a3c00041ad80061a3400041ab80061a2c00041a980121a2400541a78d0200220d2c67d0011068e33b8008832f19bc004418f8cd200220c5c5f7001105e62fa800882e717cc00441718a2200220b7c50f001105b6286800882d70eec0024169877200120b3c3b7000905961da800482c70ecc002415f876200120abc3af000905361d68004828f0eac002414187520012095c37b000104761bc800082330ddc00040f186e6000206dc3710001035e1b7800081ab0dac00440d3836a0012068c1b30009033e0d78004819b06b400240cb834e0012064c1a50009031e0b98000818b05c4000409b82de0002047c0d70009023606a80048117034c002408981a20012043c0cf0009021606680048103032c002407f8192001203ec0c7000901ee062800480f3023c00040778116000203ac081000901ce03f800480e301f4002406f80f2001201cc077000900de03a8004806701c4002402f80de0012016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6fc2d0443f93561ae44ec44378fba1f8c1a0435786ae31e2211c32d0629105663e87b50cfd0ede0e48314876712b45418c828763105464043998fe21fcc1a0437b86a61aba1bcc7ed0fce0d021bbc9a317062782063c0c7023a0cfa108cc7f0f5a22cc453413f98f20f9c65d813e8253126c24b8c9281ff4034214900e80170ddc391821106f20eac74f837b086e108c005839907620ecc73f8e81076e04a47198e311ce239bc7018e0501fe1d4463b41299c16387c21f8e311cde384c0948c78887f38b470d8e2b1c82395472f8e688847108c71d843f025e394221bc43f025e10dc72a8e6b00163a02391c3751d910dde76e8edb0e460ddc766472387563a6c22a8465089b0dd476343ab889a1c8c2198e6b075610dc72b47239cfa10cc72f8e6688670eac7298e51076e0eb61bf8e3687570dfc2118e3c86ff10cc391872507560eb438c837e8e4b0e4c70447238dfe386238ccc791bae018c6ec47119f1a001c7c7470f9f8e00147e4470b9faa1c2c7ea8c8507a63f5a385cc81134e3f5a384cc792136141c84c46bba21e2e3488845fb8bf644ec35d91388bf7321c2fd8c888e0f456c1b9915c887b458c0049164886f108c720843d0dfe0ec470e4423886e1c1c1c984228e0f1bfc70d43939c060e4c63b80a71c090b3e1678c7e8e0b321c28a80ce8e0731fc3da892d11551c0663e822f00aa140217acf4505ea3d1a37fce130186385237ece6f1ce21dcc3b683488df7401c80d901d201a403c8008d0b1fed011e63b86c518de011a37ccc7f0f6a24b42974223813a024210fcc83085a0e0c23c40c998fa087c06482228def3224605886517ed1bd64af89e08de72a8c54e8c948de322d445984d8870b00041e283848ddf31445c48b70870b0e141be46ed96ee35cc5b846eb96762c822bfd0ef0afe43c2374ca2b0e2a1c32373c9a30dcb2e0c5ba42bd857a0aec371cc830dbe35dc52846e18db623342be46df9492320a36ec25119250a1663e867f050a20c236dc8cf11a2136236ccc7f0d2602e41a246d7a0be418424f8a9919051b566448bef1aee2fda1f9c44107e50b6616c8c7e8d9b2dc46aa8b788d971aec64346c9991230cc5688bee829b12240a6848e8d8f2b1c56483408d873204281805d081d1aee6068c88897f321407a84fb097d097e12e825f067d1ad66048abd17f11ace64280f5097d1ab63b18c768d57060411581f28d530b7c0c082ac8d4f18cc17182a88d4b097c0484065935e26c41a0406380ca018c63e46a3990e16b428f853c8d43321c28c853f0d3f15d42bb834481c7038c073833e8d3b285450f83488d3708cc40e8c7c8d33292c641469795ee321a34ac2df05ad1a4e16782d501961a4617083448d1f029408f468da1de2cb4878468b952a2a6c1a44689952a2a4454d834910963252343cb8313522dc2342c2a719620aaa340c1830ac519fe4168c7c80cb019436a8c808cfb1dd43bb8c948cf71c543ae461598fa320430a85d50c02103c10f81470cef03241a24671a282198c8a145fba27244ec2fd8c11190519be5458a87069119b631d84708cd7231464a4669965e2cd464a466789b2277232cc59d17dd195e56a8ad3068119562098c808ca73be478746519e8a0b947a3413d827a31e2327ca531905157e4c18bad0abd193631882aa8b07160c649464b98fa08a466b85008c8b2c6c6b58b1e8c871f6c3c687828c83448c1b791248c7b33b418a449fa0be127c830462da1de43c459d8b3d069118ae09f8c788c5330a4618857c8ad715ac63f413998f232e409c462797e635845fc4625990a12fc68784ba8c471f5c5ba456b8f6a15aa061c0c318f1188681890468c3f1f5c5d589a30bfd1876853836d2151186e5d58b7a8c234514308461998f20d4409c4617915a31fa30acc810baa104a309ca330b1117de2fb914e8c2317dc8a646058c0a320a307cb27164a3252288c7d10f621442306cc2d184a3252305c31719d20c4a1c8c39112d2321a304c7e118ba2dda2f5c5eb18fd12f625e8c848c0f17e464045d7987a175a302c47519f611da301cbab16e5180663e85d50a0117fe5ba8d8516e517f6877857921e117ee89c863d227517e64ec8d6f13ad17de8a48371229517d63da8b168be721fc43e83408bd730d42ebc7b511451676518859c8b9f315c63545c784f20d222ddc87b10f20d022d9cd13097915562aa8c848b5f2b4420545a58af2158a2d1c7d716f516765178340845308a463e4595905a353c4174589897632122beca09141632522b5cc7f186a2eb4451887b10f2139c1a0897f162d159e25f8c848ac7150467d85428abf32044fe8d6f13f515565528aad190610ac261455392ca302457b42c5858a320a299c4e7081514c63fd880307ed14be63f8877186a228a296c9a316e5105e20b8c808a5321dc644452786e219c2292c4fb19010c761a8831c8a3b148c2058c88815302a43928c82819f321c29e8545019e15d41a2451798fa067c2e683b88a2731fc61b88a28a230d7c437878b0f05143e63e87b1105914360c18509893a12641a24501844631f227ec8cb09b113ce48b891f192913ae4ff8d6b1405139e56c8adb068113665068a07069112e635f8a0d13b912ce3b08c76896329f425842c5858a293c258ca81069112be3b28c768953050c0a283448947280464042c59906292c1628a4e890f) (ReplayFast.packedGroup 6 0x3d5a413cf411ead20867a18f58903b3c5c795481b9e323cb2005c00b1e0d20460058f04901f398c221437f901e0dfc71c480f9c6a393a21ed153087911968a8843c88ab454c8ab444da2a2455a1d5c3ab1ddd106e1d58eec80170eac0058ef0875b106c76a43ab901e11342328455075a0eac74e480f88363b62406c41b1dad10f68aa843c8bef451c2fb45fba26e17ea405d1350bf51dae899876a901344c43b54641a21a1902384d10b0c811bd688386f48d4b440c352447da12e11f2236d09508d91876849861d0e12428230ec61d215d1d067fd870f87c23f92231cfb708c511767da845c88a73ecc229470b9f5e11421f0c4670e161c3c7d683e11f791c3e3878fca8e171c2c7ec43c39efa0f0a224cf7b089110be7bc842e8e233dd420e4467900e119c3888f730e823e0a388c7111f21201e7ae88059e92200e79987ff9e3a1c6678687079dee116e771844f86ea3b3a221ce7507690dd637f837508b6113c74a8e7308850dd61ba8ec08dff398435dce351c950e4e6e483928903371c1c9443d890210f43839160887b10f48b4448189021aec383915e8d7710f48b346418c82448435d91168c83190489546f58dea447c35d91148deb190489446a58d4a447435d91128d4b1904893447d88fa1c24852447d8c3a42ca236c46d0e12428a236c61d216111ae2358709213d11ae30e90ac88c7118c23583e11f8911ae3878fd288c71c2c7f0445d88ba118c1f08fc288c71c3c7e8445d8e163f7a229c45308ba0f847e0445d8e1e3f3a229c70b1fb91146228845307c23efa229c70f1f9911463858fda87870f0c22887411f1511463888f98889311f422487411f1111263888f96885f11b421787411f0d10be3888f94883b11ac20e87411f0910763888f928837106c23183ad1d32114a20dc3751d890ed61da845d08a2112474b43b586ea3b0a1c9c42f0dfe0e4c20e83b508361c6229ec04518ed148e2918ac3190d1436567878f10de1e0a283c50718f111e645888b5116e22cc1a486f30de90aee64084d90692277c15d84a2823304646438c8301ae047423c850d0a791a2654c86888a4b26b44d185250b111a4e3498c7e81770d6c05d86a482eb0d7c0e8819902e91ff6193818705551cee82f90610dae1cea375c9790dd51fee0e484228eab134c3aa47f7990a111c27c872681230d6c04c809089ff321426787288983130427f8c788feb0d7c28d817d02e91ba61ad86e88fc70d6c05f80908fbf0d6c3524681990e15dc34046b58d6a322234acc7f03261a523eec36d151e2ae22e7c35f039e066c0ba40098012173a33dcc770e9a19ea2afc55f1901147628a851c875f0d341d7436186ae0d82218c48f1a021242111c0ed06b602f4218826504451f6e2498cbb09191f6618a8cdf06311506643815f02d215020dbc36b0aee06541158183036d1f460f78ccd03e104e609c813c8ac7158c643451195b6144206cc36901b11f3e4188c7c8f9b22ac63f47cb914e31fa3e4c8a918fd1f1e4528c7e800f001c49f47c5906a31f2238c47119051f0e000895086df0dbc5e1467995f2321a1b8c371189d0dce1b986788247048c63b44c5898a3212261c4c319091f062608c848ebb1d7463b475b8eb631da3afc75f18ed1efe5288c828f7b2934641437d80020df23ddca4f190513ae2758c808f73281464047b793fe32023d3c53d190d1e961af817488e711cc641447588ea320a3d1c479190511de23b8c828f430d6c0484127824e31da08fc11f18ed04860908c76824b049463b403186a600c2112c22518f915162a28c868a7714ec643479f8a82321a29fc53f190d150e2a18c868f3b0dac0db4221844231f2041c00301051e0e1af878285a70b4c63f42d585aa31fa168c2d118fd0b5e16b8c7e88231044640479b95fe321a3ccc37318c9106620c8c80881f103c640479397e632223c6cbf719111e2e5f78c888f132fe4644478797ea3222386cbf1191104de09b8c78826b04d463c468386b61c32225c0090d0510ce012802f008d0eb622584331cf204bc73d8c791cbe398c72683ad1c6203dc71944339cbe10ca3c2c25b0cdf0d3418f43d5a0be19bc83043cd879a0f5419f4781991230d443b86d48eff03cc077833e8efb13742b3477b98fa064c1158228815b31dc05580ac8ef331e41ac805b02691dde77988431de911ee215850908f5154e2a98c868eeb148419f413b827631e2357c353134a1b4c35743f198fa20ec1f84413951e2a5c64a40739902103c209839700e60d123b8cba30edf2ddc6b88b6e8e331c646ed44338866399a2fdc5fb227d1dae2fd913c87270e4c70346ff8dfe385a3b3c23310a631f23b2cc7f01820d641674763990625945538a4a8ec320bc63e474981f209943a447598552334c1564755990613743a9c96514a51d4688c8ba522351d2e0c280d3055510868068421201d1d261ad843904451d1e7a288b91e8d1d1682f8a8320c11d0e428824f069200141a247419f020d5c7bf473f9ea63d547a28f471e7233cc798473da01a283c807473b9522325239cc0c3017e1cde4518c7e8977321425d8cc309891cd60318c788e67320c21584cf08f11cc626c86f50691089e1138c7c8e5f301c6008c948e5310ac26047278982341425d472580ca2dba391cc87071e18ec29e44ad94fe29ec64a449b83920c9c18d44978baa))) (q (ReplayFast.packedGroup 6 0x2eac4ce85890b3e00b40c381c3054a026419f80d70f4e2e344db49f3813e0d124dbc9b716e527be63e8c7f0f521f3414e87c493d732244da8c89186a31fa39ac18705490dbe64284d709c6134c6418c81191203ac1b785070b1227bc4f98c09065218fc4f889fd190a03ac2698c8319022e844f580c3181e18fc1948c09190e141c63f8c79140231f43d487cd11860a740c3876105461cd44fb49fd8e6231fc64289fd065203ac5008c7893e727bc4f94a01837627fe1a8831693df31fc61a8c888f6f2b744f2436f990a135c27184d31906320464480eb13de16241b78c7f186a32221b7c9f318120ca431f89f113fe32045d089eb0186303c31f83291812321c5ff8c051902002463f836f03760c5c1a88c7886df31f43d4836f0f9a282446181870f6e0a8c39a89f693ff1cc463f8c8513fa0ca407581bb062e0d4463c47dd84ee22f42be87dd192927f663e85eb0f6a099c3e649fb9e8a231c7a349f7821204f24f9cc89136927c66438b8b171a061c3d380d7138a00b401481ec8d17417c345906093df321427c8c7893db061c2a149eb8f920a3439b4009974e00224f4cb8b16e1279e32782750d310a6e6438ac512ca2e0c14d49e592b21f0a2f0c5e118f9278e1a383550ae127461e883cb067d09be1378271067d273e1a38316938b098c132833e938732043db8d690945270619681bb062d187e5c5861e937f3bcc4248ef4937b3ea41c88faa93774224271908a91773ea44b38faa86df31fc5d581fb0f521f3445d829d0542222c64a8b7f06dd26e613c87c88ae315cc2b84795990e2b145c187950aa526de5e38b74936b1e1c6c2879293671ed45d184150437086c3e2497989f231e242cc859101e216c840885d08da25e24d7c0c30911265e4588996935b0d24398895f133f34d44ef499d89f231e248dcc7f1166246a1bbc96506ed02a60548721023d266e3c18340933331e41a88134932f22dc64a4995a0ae41b2049c0930f41264e8369080932313ec63c498f83aa0c4a02fc05f01d126360bc8c9292ef320426c834912ee1ee24c5c4d3097926264b089dc930f10dc5b8495592aa32024c2cba3082925e643490c112de25d686990e721f125c64c18ba10f710ece1d9834492df1c2437a85f71012113430884648ae315c4649496d916a0d224b5c34d18f125a664287c11a0e12f24abcf231e7125564a78d6912a9254e35f895292ab32043688bab0945254e5c5895193b6358c4ee494f99021b445d587b6929b1c4c341494b990a03ac26987c085371a5c14d879a92930c4c66e8318928f31fc3d488b30f99251615082970f99250e5c18965046b276411a89e0928312c41a4895f0f7d125e2d68496927f320c4b28c1d0d3124f63608b9313b124ee2df85a0927331dc55286c118ee1c8448e875c926f1fbc21146cb9222243a31fc63f0d9524ce63f865f033e1d92497cc7901ea0d3409a4925990630743b1492385a6335416a491f868223a41bd491b8f5a1f32487c7d3120d240e0f78ccf03e923fe641838d09321e8a460c1db03ba0fca445c4d91182222a47ccc7d175a1052478c6b706f523b663f82df032622a2474c7e90fca0d02472c1c5067d23861a5831e91bf146c28c833e8fbf00ec34740e5888a03943ef48dd82f606e43d248d98fd62eac5b748d598fe0b8405c82d291a70d2426c89790f7123464ad87c2919f0e6c44e48cb8c2e35343e4489981d62262464c6630f1522fe19480eb04b60c7a45cc33f04be05d2457cb2916560d22291c5230a2a321c605870c915b09943e8c263112502ae0558c76808308bc02087d0915732dc23b48a998fe0b5c65e82d88eeb147c3ba468f98ee0cdc34740e9807603a40de8030914f0e8c1be48a5830607ca451c22b045e1422450c5b9030e227e0f58cdb03d92276115822f0689226e0528470898f03d427c84c68ddb1f845c586ec91330d2c19681bb063d1f7e05f80990fbd225e020822f03e122566448c09158a1c32271c4e3154e320a449c3d707b20cfa446cacd159e0d02445c57d11761362442cacd12fa1f0a407d06d20de127c8299035207d202e17982a2900f432c86f446ba176423c2354805a0ca41e2401d03b20a91ffe81d904e8e87404c814474187c23ff238ccfe71ff91c467f390028e171c44385470f9e963d7a383cf4b1ec91bfe22d8f348d773c7c79a46759e3e3cea227c44f1e1d0dd61ba8eea8ce73b44775466586ea3b92233ced11dc9114620e8741202910761f0870f1ffd0f861f0841d08a2119c7d843e187c23fa220ec643083a201c7bb46438c8220147b046418bda200c7a645ed88b61ffc79b445b88b61c64790445b889e1c1c788444f8886116c77d444386ea113c773437588860dd4769450b9092091c3a1436786be2b3c43e864286cb0d9c1b241618a160582036c50b00d90f7e28583de84af17b412b404f8bda013a057c665015d095633a825482bb19cc0ae40498ce601221bfc37f101d0ed61bf8e63076a1bfc73b444386fe110c35d8e648bf719042fd47098e12202a440d0ed21fd21ce87590fe90db43b487e4869a1d643f2433d0c321b1217686190d690b7421423e4859a0ba41ca42bd05b20e5215682e90709087416c8384839a062412241bd033208d20d6804901e9067402c80f4831a0164082417c4631fe50f0e7b583c2905b3db41e1482b9e86) (q (ReplayFast.packedGroup 6 0x89a5ccc17b172f0cdc152461580c218525c7cb8b16f5102e5d6840a97130d5c3e64b81957a30cc5fd4b7d80e200e40f848ab818204da21dc3e700fa04d20a1c143006605341a2442d99021cf480b42cb990a134c21d8968846b278411a82cb06910e0e61a878a828731e40a180b70275091e7798ef5048e093c1a2421f8a0603042444191885a0e0c455821e819b0a9406682a882ef05dc0c887a496cf05ac1a24a7b811602141514a4b830e26f601e89bb838e07b2149c29505261e9a4b7c36b0691234644688d08ea3320c53d87bc89031d444dd89bd203a40bc80b8a4a875b12047708c7d1d9a28541d68ee91df921663a889bb137a216242dc75112dd20364dd885a88d726f44dd846a8d4b1d44352461d93761872385c48110190f8645d870a8727120445d839307c2400a229c8bb08a5190624083930c823d9222ec8bb08b920be45d882e8837120420d4b6589020eb21bac39309020dd21d5c4810755107624088bb072610723a0c393090222ec3a046ff89020e4c37f45ed89020e4c2f644518726120445d8451205119961c984810cc9190e24083930c852d861c984810c823d7a227c4810726113a221c4810726110a097c481072604ba22dc4810726116c79d481d8016207240dc00b10351c263a887088bf71d442fd46f58ea21bd2433c9bd10cd21764de885c88db26ec236447d9376421c23e4b5f937a42fa5aec9bd21812d6e3a6874f06812aae555879892cf31dc07084cd02450e464b3839119052d563a6874f07412d360ce87a48b2316445c685fe96970cfc1f983a309112d260f6806f03e52d160e781d3067d2d0e641838f099e10ac2384b398b222e342ff4b3599060d0459289590d312cce0ed81dd067d2cbe3288f52965b13d42c44b2b865a07240f64125824a329c09149e592fe2792593c7bd1ac61eea592ca2914560d0258dc5cd03360ee258ccc351493302452444a189422c560b183449143010c19b88a08c0b320c21585090c09129e7a282f31e8d128625084a719252c4e62e87d896230f141e4833e961f322443b8c370f151ca664284d30e512c2e19487d89613070c2114b0398fe30d43da87cc91b3317446c4aff9906134c30247278e4e32121bfcc83206e127c1bf4afd98fe197c0cf82d095f707541a5831a95f30d3406f8318824331dc0908cb102492bde04f82e105591cd631d873495eb3fe4640901b203a2bce210900115e33f8c7f54aefa02e40642108fe30e312bb63e38d590e6d2ba65d08b1712fe2b965678ae387322dba567c9a1134a0d02344c9a316e90c3e1878688959b32141e384d70b6716cc2b34a2797062de2408c5070c49002e240881100163b7c50a400b8836002a4ded0b515ae42da240ce9103123a4a1c9c393144e31dc3628480917722ec4de8c829377422c84489bb15972ab463b49419282320a561c0df06a22702100c1d3065a08044e04ab981be071c5414ab78392172c2d04ab58eee3b32559c03b0b5a2aa60c381ec954331f43d488490f892a7e64280eb131529fe0e38a7e80a7014c01a803089bf137c2708c92914b08ac452416d82de05b424747df98ee1f7c4e24a99814223fc1a24a8b9902128c14284d895130e6c24c87da950f39c40a58e6e857f0afc58f4a85874a13d4249420194fe00ec1008902930b261463e4a8380ba29fe01d80309317262c6424a7d991230dc4da4661986e19842494a7b9a76193a539c5cd0b4128ee63f8ad1186a2e843d68a3b163d27c65c189f094e3277c4f086c5171a07b214dcc8705362e0c4a1896094df2e2c2d14a6d93062c8a535c1d514d30d443054a67870e2992160c9db05822762532c39f06f9298601e80308b2b165463e428d851a1d82049c0b301250afe15f8b1694bf0cb40e4831694b732141e78a5989ea12ea529c6470a4d29463688c7d06a231e24c4c4d913120d22527c0d10689293663e883b0f520fda4d6c4d91359292e8168859a08a415c42c496189b20d244b089e09483290463f4a49957a1e4a520cc351235267e4cf89e0947b109c1a2498f8696263a51dc2a10f9900266178008947320ec1a44a37a1f243ec2fe90db21c51cd60528734946b3d144618f46876b245c448437fa07e414c834412f86fe04bc1da436f990a03ac1b787c109f231e2519c0450d82047a516c3c9078a2712513c481008a0e4a50fc4d912a128767f590009433048c01c811e8143320c050849d0c09285677982331de912ae82f84ab20c1283e1a2889d007e240a4b8c971190125566408a0d12a9281663e87ab163e0a7c3e2436f990a0dbc0758a0504b60dba502c32906320d3463c4a03a19e438a500cc7913fb030409a49f7918e0d224f9c09f0d3d27c66438b8d13d927ae27a89d10b1126ce4d98c7c929f1134232421b98fa10543da821a8e733bcc4288ef486df253c64280eb18fe0ca43ec8c7d062a0dbc6448739186a31fa39cc4f50b12070c4e880910f6a1ce24dbcf1b1e45253e1b78c8501d613d42c483d1079627121b7cc89190227ac1b78ba1190a134c6418c0f1812321c26b8c81141a061c001863f0652138c075894f190a0ca40758a0118f1253e63e86d1129e141c2c489b7171a27c42a187a7054a1d2c0b289f2936f31f463f89db043a1ed43b0436f93d6322464284d31906303c31f83291812321c64080eb06de1f6418a8c7d0fde) (ReplayFast.packedGroup 6 0x271404e82a495932b245fe4b89817a0242523cc87030a15dc2a149b78e8a412a39fcf530e7e1d1c4db4a45862e18f45c4427584ea291c5228234998318ec1524ae1971a2b8456b87a6931f2bec660898e99b319447a7494f8aa2436a440c8bb21b619d47a78f63085e3fac8009017205a40fc82990690c3a118c87388810d761c3c1f087190e861ffc23590d121c643ec37a85fb0bee253c308876b0d4a201e87a90f70d1a431c4034cd5a1de43c459e8ab099a3403480780ff14792e066048b80858b0b146414ccb800a0d22065cc7f069a0b5406582ce977b029c3ae42c5977a0b12663c2e305ba324a662c7ef189a0c9a5cdcb7f17362dea661c86f10e20d0234ed00d0d3a403a65fcc810bba018420747838f661e0a65dc5e50b162dda65ccad116dd32de2ee8c80996b31ac3c54cb38c7e1e32658c0c109f21222656c95f151a1efa45dcf7106763dba1d5c8bb075632ac77443ab87563c02655cef31dea3b846728ede995340946359022956343bc55890f08bcb17945d08c80994b1d3c4784ca3911a266a650c32701ea07243c24c9f8c7e302423a4c9d871a14ea5fdcce7054508c6022833703e908b6118822d19252fb656285f317f51a0e38a868297d303d463c40d997d202245f680d899372de46a88b6e9933075418f403398f213e40194c97a08643e482b90e720da11b45e04c65990a10ac27a8c6499233b343398efd1dfe285476f8466991f03ac196863d8c7a0c5a646cc8509f627443124c65990a0efc632493b864e271418a45a78b4e24ea48dcc7f186a219448d896d0f99322e63e83790cfd31ee4d18c8091c3096c4704c75a0d241ac3a2904b0ffd168e5d585a298e70ca4071831498e3344c642406380c631e2637c7b517462c5a636c3a9077131ae2238c8498d313546494c67865203ac18a4c65899e131249ec95b1279318e5928be298c303d463c4c5f98f203d41fe4a6b81ea29aa62dc63f10cd31567a282ef1e8d11de6418477196e1e8a627c63906e5313618a8cc70635261e604886690572e144c34821905620847a28f471e7a3cc46798f2e96bb321c60586968ebf1d7c136875c918b004400b83f3073a13d4244486799121c346af87888b9f05fc2e7485d990a110459647dd918a1f72037cc870f3e07cc0f6806f0d3d11f623e886688a711f442e442f885e114a20dc41b1e0122ee1d58f0290cf2d74433446396ba435222ec45d1176118c7fa4c0188ba3fc25dac45d1fdd213e07c8c009097127c641868b109e212c39d45e59746179463e45e181ee31e22efc5df19022ed42f04c4b81ee31e2469c8d31901312619488ad054930563638c1497c706cc5f148d183662342623cc8904d20e0a5f8c329138a0c62187c29f061d2cee19480eb03aa238258dc4f51909299e1e5843514cd226e641863b11352a0e06e8a8293cb26844f241d183a22c6a524ca4919112c6658c8c888f6f26a43db49378fd624da442ca2f11092c9e6448c09157a2fc22bfc6b90afd2ac62c38b3a94ff2c9c64140e781ce29fa138c27101f211143f14009956200221c2c51908820e8c1c246738e1619ca622c42b15092bb65768c7e988706843da82d9187f0d3463f4c3b98661e2261ccc79027a331c09b4c2f92ca2e0c4ec4c2b81ea1f02611cc8501ea25a2610cc0f0f0d16fe435870c865716fc2e8832a983f1af44ef4c1b8546061a365c92d10ee1b2a60ccc89144630cc524446da10211b260bc06519010cae1958321192530561a083790f5e21845fe4c1198223222609cac518121e22608ca23181e30364328a7c980303ec19f412398ee03ac0914bfd8f1e1e0a5fccad119112fde15f8348936b26d4644497b80ba04f2358c97b13660d221bdc6b106f52fd607c87a097e7259449e4bef98f204ec655813c901b203442e44438886113c3298a151dbd18ae63c813b195a18aa5f6c07b00fe0aa25afd0690c3b2d7c83e861c829f053c63c4beb98f2018430c4923924631fa044c089011e0aa25f4c08501160aa251ccc77096634c4356483f907e28e25f2ce711cde053c63c4993932611b25f1c6c712ba1f0a5efc73d190120168068d0b201d11ae402846a95ab1fc456a8b6e97b7268c5c68b7897b307d465481f28297052c3b68c7697af1f246a487ca90c7218c396894c97ab31e41a6813a880b2e8420249a78386071c19f4125824a31da1e9c37916dd0aae1e989a71901059e0b38344810f0a9404382aa979f31fc797874715eb3ce47a7497596ba25d237dc6fb15e91a4616f8690979b03ac585483b98fa20ec3d487c48baf175c63f4bc798fe1cb443d85128e0b321c31d838d0e091cfe7aa873f1e5e3ce25e1c31b19820c4a1d8cc81076233f432a47d598661ad2324cc7f069a0b8c32480c105a914ae29588a68b0728d44fd83488aff1f5435740ed81da2e92126d0ef21e215fc2c141ef865a07ba124c249049a324a5d2c0bd0f412cee2c2834516762e925e0cb5d21a52efe67b8474977b1c741a44bbb826a32fc09b467783e62d2433b4bb999061e8c6598472975f0e341a24615975e321a03acc7d0c2a320463e80590baa195403a8600976f321c6048abd175d02ae48687210eb9029e05380aa976721ac6078bfa975f19e46a2879a9753000c2528344974f030c06086f8974b000c1a44b9f81861be25cec9810f85089663e82251956)))) (q (q (ReplayFast.packedGroup 6 0x296c27a8589098a30b46128027008e012c026804f04aa02bc27484e503520db40b68c95017202fc3b380ad0d52094a03bcc810d5e268c5928b9b06be30b4612860d0afa14f44ce8a430b1212ec356802700ee0c043dc4157990a1e9c2a3874b010e2b145c1834516f6055c4d18d1b06fa32041af84f51a6e16222e9cc5d0f0108b664285930b16165c2f28ad10ba6175410181ff045a1b5464084ed186a268c2628c7f11522dec0b786910cc62e0c24981570f3d17062c58599031617040f98c7d122235d2033c06300cd01de1be8077067d1d06644887718fe32146508c788dff34f46954671995219c441b44438ce232a444040f79a7a03dc2214481995219c424046658ce22162329c67110b5190e6548742872734f407b88bb0725190607b8d3d0c81188665488388c2332a4310437581ee0dd22fbc0f71a7a1d022f6c0f71a7a1bfa2d3c0f71a7a17b22a7c0f70cc9116e07b8d3d0c85113e07b8d3d16c10b8607b8d3d089d04be07b812e85bb34f432942d79a7a03dc22d428f9a7a2072005cd3d00163c5c79642598ce217da0b4c6710c21040e654902c81a734f478a40d19a7a3c4a059cca9205d00966448c5d0b26165c2cc80250b4e17046b68c8118fa225443e887f00ca02cc48f4025804a0344644833b1222242448a88d711b62b4464481870b26162c43f887d1a36361c3d386370c7e063c43b8c7f04d216640f686c503e631742f28b7b0f122dfc331828f18fa18341b680690ba2320435789e50be5034664481870b1631742c98ad101a102ce0d7897f17c501a663f8cc700d2324a04ac0b3012a2fd2068cd7b11a901b63cf854f00dd01a606a824b05ae06843e24025990a35cc64481870b26162c2cb85990bca35f4134887d10ee21fc63f8d1b1b0e1e7c3d3828f15a231f43f5863b0c7e346c5528c5d030e1e245378663064e07b40f98b4901a2040c053871d055a0b8416e869101a6142c129816902ae0964036802513ca247a012cc811636122c20b80c100c6009403441038d8a346c3ae8b350206043c478899d00c604e2147c63f10ee31fc1348c5d0b1616642f28ad10baa1e24640866313ca35bc5c58c790eca03040ff8923051e07ca6c3cc5d0bca2b145c18b7b0fd60e6463e85d513ca32026becc5d0b26162c56888d51af718fc38648d58f4e2c9a2a7c54f11a935ce6448c5d030e164c2c58d728c371fac5c18c5d158a268c30d4d758fd6241c63c892d194231fa6b9cad118661e2435a863f0f4d35be62e887d10fe01941cc8b7a927f2a9449f4d6d82f2164c2c5879f030e321a370c4d9138513f637084fd0af9014602880309ad71d746258588999312f466484c49acf13ec07a858892db22cc4b64ce982fa1e924c6cc3d18dd00f601e8ce8923f0d045ad86d30d6e247a228c79f131a063e3d3818f0f3d107669e8ca901ee10743a18d4708a1359613788989ac719447974d6181d632120fac24f03e9357e7a88f1b0d7535765c287e116e1356660480a519052d763c78b5c85d70bac649477195a21dc26aac707085d354e56887809aa316e40f64d4f82fe33026a6cb83158a2dc212bc25704a5034e0b580d30689352e0c38cc09a8f3fdc4028ff88ce319c48a08c41228519c63388c7e903734f478a881a9a8b322462e8ad10f1918265c586089a8712cc69984ae9323321462589910c490bbe17982ef068935063f781c118f9347e641895f1a3d34f678482691e152cbe63f8f311e7a2cba69dcc8501d6135c25e4c17835a32043698c1699a71514669879e9a73055409b4d378efe31e22bfc57f0be534d627c8c789a632f0487346239716188a48cc919000d23963f58770839b07344724d2f8e1e0f82594c0a701d918566438b290c2934b619381ec997b124465e84929a5703dc1238be508852bd678d86511e462bd2694c34d01ea2522693c18303e1305e60b89c282eb05fc0ba4d25990217541e7840e85b31a4416c4d19971a2e2c3fe8187064e06ec68c4d159a2a03de7188e3301ee31e266ccf251e723362690cbb52009347e6418aa50e421b7a4f6cc870b5a27b268ec0e10f81346e4d489ab068134665a4869089130cfc05f84888f37321c5c1879a9a2b397c0974d1183aa2382687c0a7014a1ef2686cba315762dd258ecb1d1ada2c7a685c189030e1a5a277cc8509de3426266856698d3132c63449bb807626ea4b7c4a5152a25ba683c06302793406022804313bd033e6438345071a033a10fc3a50cbe087a67ec49d016e10c267dc42f1e9e3d8a538c4891a1a122a29ec9df14e214f267cc37f0c392a262848a89091e02dc1a24cf795ba25fc6774b238f6a2c8a67ac34d19e7096c18d442f917610ba1f0c8bb07c1112645d8448905b22ec41643c391760f0a20ec8bb08391d0645d874088a322ec2284cf1990e18ec0c3853b1a3a1e9a677cc3518dd158e643833f02fa158a4b7c96f0689158e64388df0d3e158a1cac39506f933b65688ba116f133ae3ba85ab0b411ee61d387b899d303cc02d80308a1b03045ea42c38f5e143215bcbab07a501e616182b70eb101de03b80790911020624980810911339619388e094a332042758a5111a5338663b8aa50d821d724bacc89181e288c3c948379fd6401c37d8831205e20dc821884320ae2034836886908da25d442d46fba00e1bea66fcc7900c2266266ec187064e) (q (ReplayFast.packedGroup 6 0x30d458f82bf07fa0c9c6428c77173a09a4623826504c628b462b8c5113a2320463c80f5062e29141ab82a10e6e099c1a4888b13661af45a889508887415c4c98442846f321411b81c703860fcc62f423798fa31fc3da85e519122b4461a8b1f057e44b47668b650756206c0698e471a2a32440688f2910423d6c1e18f2f1e7a1cfc7b3844908ba3b7c1939075190a31dc86d9101173a09a41318b190f26321c863863f181e061c78d8f2318f2397c07a8317100e29141ab82a10e6e1bf406182670d9e0d2459a873913663d8c22784f90b1210bc1f083f318023fb437d9007016620c4310866519ee1b441bc87610e2a08f410e82370d59199663c904b19021abc02e81031872199453d8ab0973b0c9c6268c7887bf0f7c1ed43fd990a179415582b906ae2fa463c860b038e070c1f983fc857331fc6448ad118fa33bc15c8c350f6a085436a87cd0e6e2da4133821b159108562dd887b042a322a1b2c1a70bca0d925cdc32703762f625c7c08d09212e062a38b67800a160a2f8cef31dea091c1b485c08bd33c9459a4365831603542f4836106ca17c2525c32714952d8600286fc966b3cbc5e78f391abd2cb68678b1da0a62d7a58dcf63085d2bee16e8f251e71124e249808116cd032e06080ca95df31fc0f9820303fe0b440608c7885c7096c31882e30ff90df61ce837c959b2aec513445b88b60f82564ca0517ed29be07780bd026929a62c285870689293607a8a6894872aec37344e589b2139251cc6bd13b527ce55d89f31742355c51349f397421b9a037cc87030e01ba092cc7d125a2932090c12118ee00fc4f981248b6716cc64249fd92ca30244f349cf990a0384566495985b6193a03bd04120a631d403b906892471ecc5fe46db95a2317436d485995a6279236dc7e110b113f636d84fc91e3037c194878484eb135c5c18c1d124a1d5438b8d1b04e9190e64389651706307434b45f78bee107432188bf88423f8a45cc4db06e5226626d8c928f132b4462e8c331765063e38c864282f325645ce4069950229fa029c5930b163224568892318ba23c41348c851912014c491887d10fe00945688c5d0f0231fc63b83370b26162c2cb85990bca346c6c38c8710122acc1b6818702f21e240f9818f0f4e198c31b80e500d203ac63b406980d2164c3f5839918fa000445c406992ba31fc44c88eb117e069c03448f191e232224aec4ed1a11248e0128c770b26162c2cc892304d2247c63f8c8f1909248e0128c770b32108c0758c84923f322461a8b190b0226d2478c70d164e16061b68c8680a73224568891f18ba1e042df805304b631fa029cc8915a231743c0802518ee164c2c5805319122b4462e87e10bca21fc43e88f080a71c345938047190e06140bf8329190a322462e87e118ee03ac63b8c7f01ca162c2c9880902f2321c6448ad10b2e16642f288591902174427a885d09de159c19f84db00a6331c3ac809f068a16044918c92927f2eec63c45bf9912303c2df4923868622fa48fcc890b26162c48f826904b631fc61a8b19136a321c1b6491f804a31dc2cc8c67190923c65c58d1b16f5236e26b856691af09a44328c3f0625235603285d2907315ac1338b02900f20e46898806816b02d41a248bb984a1e22440c25b188e31fa43ac34d01ea0c4a42dcbff136921664d18b8e9077319c642480999a6321a3dbc87510111eae3d58b3d163900960128c848d9f3b7c3678c7c804b165c3db8c89004a0ffc63c40258f6e32240128c871076166458c884984d221dc193831489e313c42658566907731fc6508c7890732ab425e48378fce1ebc564481d93062632404c72d0d051b3e2a786ce900f2ab42b347c38e4224fa3dccaa512ca27623dbc0f518f11e9607d89c48ecf096c57d474b89560d14252d05f094a41823a1cb8313462dea3a0ca2317011b3e16e8ab501ed1abe7fc8c811fda400457746a9a0be41842558ba90d1518364b286988ba725744bf87c28b83212442883488a8f3d141778f4686f71b3c1cc837b068114f60bd87a489d330f42024025804a3212272c9510d7a1cc20d4c4f913f905b6550883b03e500962c5859319120db40128597035231e41ff826904b605b463f436d830e011a012c1a9004a16641938314853b10ac241428d853a0a32180c3f30b1109566358b2c84a7219461a89b4845b2a9459a41a981ea31e20b6cc351369055e51c86ad0d8a07b2028ca2313021eda01ac03500a102be68081ec815b0c8c4e74077893e40d2027c21d0ec1013686d90e3100d012e4048168804b162c2c98c89030e011c2cb8025189631e41ff8b5518ba1c3447d8024808f18fc60487a6804b32240c38025121a32144358c5d0b26162c2cc85e51afa35d41938c6b145628a45118c7d07322b442ea8c8113462dec5c18b8b0f4e063c0f98b490c6e0a2c1164027990a13e43594025991231742f28025145628a464283990e82009c5c589111aea31f456885d518f62dea013cc89004a165c013831107fe31e2013cc8918ba00945148a2b07321d041938187190a17042c5859903da1b145a481f3154a288c63585930b2e17940ab86370c7618c41168c7d1aea24544848027190a0fbc6648c78804f009c56885d2804f2b4463f8c7d0b32162c62e8a2914560e641938b4903da07cc5118c8518d6164c2cb85e50daa198c03b8663190a) (ReplayFast.packedGroup 6 0xc3c230875080df080c31e80fb109e0fcc1d188a7055612dc2ff8081171a2e0c03748c9824231fc1938d4119ea31e2428c0c3132508de55287150d32295468b8c4482430484644823718ba1794568876e8f3f271418f476593460aac2038c80846f03a40908c8918ba0d8c6438187046e17943f58c7d0bba32044d18ad110a1122664381870b6e18dc3d342378bca2b5c11b876f17b61fac24446c78bd219447a7436398ba1794562876f144e1fac4d1848884931b1c62341218bca03a41b18d41038e070c4648c87129e32244c38c8507e6061c48f8b390aa21e7a038cc77030e176427a8765007e07ac12480710241261e64280f518f1253e2ae80e8923f32142928c7891932e0c6448ac50bfe1b9c1558c8519020fcc27a88c90b110d8e19380e9123e253c18a8269130e321c0c38362932710ac094843086c732242a88362930f0c9c4a7831504d22c62021c0431aa1253e64280f518f10d8e5688c350a7e18fc3c942578b82095c1b1491f8aba03a2464c0f518f1219e1e88ab882431334090485198b6264a40dc3a10fc70de43b747658a9a152c2bb84928e4b16e44de46fb9ece11222f7cc8509f203d41f987268bcf28b42d94557929e15744044401838e070c200436d990e061c644870d1af60db42a4853a891332dc63e42d39dfa034214ac7390b0502fe05f87e3052a0b4a228ce4718ee3b3416e80f7137e1bf2200c3f309110f7e4e2853c846f2b5c2a488670c7e14ea10ec5570a962022103cc89158a261a101c17b169907fe1d283f314ca1222080c50b1de903a62f28237066e322456880e9043a31743c085bf0e4a31fc643818710b21dbc4728bdb1a821fcc63e81f303da17cc10181ff040e23246bd876519ce0a8c0808107027d08760748237190a206c10e8ac318f1087664489a30bca08746a081c70386290c59c83f30df62144643818701d61dac63c84bb0f82100426684db123e17940d383470bce11442f7811d07bd247e5f88949023a09a448f485198fe096c6948c78843b31f46448c5118ae268c0758ad1066e17946338317191e0d94134835718fe17ac5818b19147630d43da8cef04ce222c64382bf14a2061c1a489f504361d845a88851043a2f644a8481b846e179440d47658eca31e246ac4ed099a1f02240d017020503a66448ad1046e320446a8c5d0f0231fc4728c7d195e3214074848107963592074cc8109ea12ec07484411ac925be1ac840291ab32046448ad1046e0cdc2f28c8501d60d946a081c70376070c1f98c7d080e0aac4e883cb0bfe099404c80e501222fc45c18c7f01860d5c6438c3513661ed457687591592231c3e34365990a03ac27a833718ce0c5c647826904ca098c63f8b1913a2321c25d83f3040200ec54183651205206e6448ad10ede22046a08c6719091c1e0618d068d07029423d448187a23212203ca5919090fe6022804313b10aae1558c84846f436c8258ecd16ca0eac069881b0bca440463b8d15192203447948821190a41d411b896f142a2a9461f8187191244b462e8ad111aa23943b787810b7e431c7708d410fe21fcc63f8f31165e3c6c57a84670ca220b47b482dd08921aec22e8707085e30041fc8c8918ba2cd21fcc3f913461cf442c8ced17b62b944198b5b0be61c546bd86830a76030c2038aef1fee3f8c8028feb203640040598621090243c42c28b9c87f331fc2f2876f1a8232141fc844118f230743bf8ce487f332046428c5f07f232c463c4c5f990a320427a858901ea31e2272caa509c9311e5ba8d5716f130fe2f28c871912317446a49f3934627ca612cce705a1307663f825d03321d925feca6921e12fde27c877f0e4d2ece3bf8ba4854f0a9c66682a897530b747924b9d84b63462577cc7f13aa1d7419d8c7915de07cc1ac8ce703fe0b3a203cc8915a21fcc42c85f30fe231dc5ad83990d06030c3c08c7f1192350427a8407064e122c5778b4902d61a4259acc8915a21e0463f876f11ee232246acc8915a21dbc3f98b27159a26a42f9472599122b44593887f10fa23543924ab18ede2a6e5708b729327289c5bc8b8d0f4d23563f888d5073125be11b8c7d1912317456888e4900f11144d346fb8df632123eec25b0ff91eb616e86ba8ed713e463c470f8bd23d3c16e84a7048d199682f90610956199237dcc790d7b13e407a8726857331f463f892d0fd6322415c8c5d19711abe6a98c88846f08dc0dd8c85149a31e2322c7ad167a19120b4c76b02d108de642823704b634a463c4665953625ba306c42b0989062e80b8103207d05ce0b9818b03e50fbe2dc83ef03d9109e8068427201d0ff6357810287eb3024306430792ca1e6a11bcc7d1d9a2d941d5881b01a6391c68a8c9101a23ca44108f5b0786321463b85e518fe3cbc3da8f3d0e7e3d9c224845d07fa32245688c35163e08dc3328d41038e070c5b78b7507e6315c6288b8d060e31e472f84f901ea1c9c3e08fe3155a2e0c5da90c707ea0d5c4a4826904ca031c48f43f598fa31fc3da85e515a230d415f8cef1e5e3d6c83a904b220228144c2821b0dfa2b2448d85830d161b3c78d8f25166a3d8c2178feb0df6401c05988310c42210c40683f519ee1b4c4fa85bb0fba1f321facf5b0d761c3c1f09075190a412c6408ff90d5e27441fa81030446403482290350885199611b8c7d18fe1ed42f28c8915a2))) (q (ReplayFast.packedGroup 6 0x162c2ef81550aa220220aac0eb158a24dc37240d597e231fc59d8581190a162c63f8a7d10ee2b14193887910f609a42ef8c7d1a362a945c189650dca342c0aa87ef06f205cc4248c4d06362d240f9800111a2069c06a884f12e60d840bb825697e315444044bed83860fca5f1cc811ff210840d146e59a361b922c5cd23004a16642c58c8918ee160453e826910ee319a5e7c4f90e512eee43b8792973b257c3a8458198121602554c33715512e2658f82bf128a0d2259dc06d00a52cd619681c9156624ea588c9c518e526be19389c5189915962b485eb0aca26ba57acc791cbe048251acf530e7e129c51a4aef86d613622c1c5830006151a45cc0bd086110f631b88b884b3096421e44438836110a1b6cd5506da10ba564c6d3194901a638f8068846b279c11a864e851b0a343e64ac187ae2ecc44945138696144a55fcc0120091006200869c928f31fc3d488b3128d29be5378c7c9337320426c89770da2270a30bc8e9133514f669f8616838b071429e41219e5e31fc78d8edf1d9a391c68a846718ee048463e4a859ce219f473741558e3a2a0452a412182421aec0aa4a839ff232047f6810320023f8c210848094df23a41a086d3125a1052532cc09191111963da82be889b11342324a35848e0b4a34cc7150d31251e30b8d3f128d211e5e78b1a908b21144238c94815731dc55286b7015505566978a35094e29947388e6f0dfa0554002854694cf04bc233470fa00a1b1e80d841a852b1b1c3878f4f05ba001414a47b79fc6040a33acf1b1e4619d43634779a0b241b238cc77f0ef1092e779824b1de9040e388848102061cf47fc871887c33c6c2d38d2f1ac60f8217ac74d0f6d0bae7a28f4705ea0baa532cecd1a5e0f844fd810182023bca530cef30b823bd21bdc74f03560dea52cc015001a3372417c1af036a318a416cc83153a32b22e7c51b04c6173a22ec82d08b90f0e1e1845c8c4320b44174455878620ba12cc25908a9113612c844c816702cc3104a518166411220dc0b32085034e20d80d287570eac06944499ed21122068ceff01a1198e620866318fd055e0ab8c768d07134c3414a2798ba2fb2502cbf7190925c63f9897084ef09dc64248a7914e321211bc237190927f65378c7892bb257464248d790d6235a14ec29d190913c62788c848db72e8436d45d3957e174a129c253191127d64fe8c8293bf06ac60b49d7835e2f8a382c021003a1c120c8c191190523460d788d0932714540df85ad14e5218612d8b3a87b70aac1ed41ff958207fa2abc55721b520de43088368f871f0c6414987999232124c0cd4318ed194e5c68cba8bd3146453341d183a231f21bfc6530bd101de03b837e924b134c492497198fa1b4c496898492df2cdc2be494f8732346c5b9421383121a5a028c21300a231746444051842601b42f28c890d922b44028887f07321dba491c9c312e2018c2838134807b0f2401e40bb813a02ea490c1bb19c9113e0de81b9067d0f8622783e0807b06f401e491f97fa43ba433c92d10be241a37fcf4f1aa9194e37f8cd88c8321a480d86530166325a217c641085d1ac646683488d5b03d43c240ab815631da34bcc871706259434b4213842606ec6428a4d18f116be4ef8d7113ad144e1938cf2897f134c2438968875f096c694436585ba19d213bc3bf097d084e63e806d1912084c63c827701be2b443da84e919023214433836503860fcc20383cb075e274213bcc7f04ee3212109cc8915a231f403685e5190a31e413b8c7f0f6a33bc53b85af190203d4193821304d20994131851313a20d5c42e89a70c150ebe4e28b8884ef096c694421398fe30cc5688b1718ee2a940288c7d129231341ab83af1a8217ac5e38c8b140a247c35886b704261c7413b86ac923f16ec464cc3d13022b4c63748a983e6329c0f843ad875a0342081d019020509265c187f10fe6346c12448a7877e101a3cdc4a917dd1bfe1b68f4e8d7b09e452a45d9990a10ac2e1c4cf0985156e6288b8712422aaa2a9cb1114c1152673881551cdd15165628a26898b321c2a28ccf0a7d12de4af8a0713bd114632b876e885b322462e85be88030dac66843f592de31e21b6c7471e610c3e5c18d0c8617269c18a427b81820d645dd423789f23472101c6bd190907fe43089228243391c766845105ba001437f40e9874e29c205fc103100a10b2037c0eb084501b60378c890bca31740368ad10edd01b6074806f1912048405f806c83474004240406d8fd631f42ee8c81134635041b18c87030e317463f865f064e096c0368b8d19d902fe03787eb01d231f42ee8c8119120d8c62e85e515ae2f6c47b836c80df048463f80e90bca32244648c8500de070c0e380bf034617fc59c8b830aa220220b7c16f0f81068e32f89a30556320427a81fe817f070c0e383f318fe096c32f85e50ab6152405f855b0ab22b5c0e181c707e631fc12d83270cbe268c6b882ab0eca320463b85c30bb213d45428aa5080213142c4851908c205bc1858c870aa61f0c1fa88a90312029c66381a3054902fe2ff8b391706321c0c388df0a7603e405f406f81d2048464488c9190a31fc12d83270cbe179418d8357069601bc63e865f15ae1dbc62b8c510c7a323c07c80fb18ee237c6438b8312ca302437385ff0aa61e6c64082ab09ea08dc68d835f04f60fcc3e28a85098a) (q (ReplayFast.packedGroup 6 0x322427388ca885310a451e41478caa051c20742ed86ae0bb206ec0dd0061202e04f880a92e7321c6428c7900c225c42b88c7f01ea0fd230acc8712c618524a2c0bd059d244e30888428f330a8429e8944884f244c3cc40ff89022a0c21380ff0a8e34ba4b8cc5d1911259e5528bf2823731e40308ad70a421dfc3c083f518fd045e08d8116929f32244358c0f0aed036634880d90689232e61986d482eb09740ba4117822e0a8a12fc33f04be05d2456c35918fd20960ea85a08f332a8c3cc47e38efe130a3edcc8910d630823eacc8914461f523cccc53180a1e62342caa50d09145e6098c888223057c15140cd822203321b8c3590a2d0bc61b88c9485db068441283b882bf0bc4176834481b3027c06c41418282057c208418585be061220fc41f07611a163608b8b1a3627620c2c1850d091c3e63584068ce32b644f245778f0e360c386457199122af43c045459e9e1122228c9ab08a10bbe4618ccb05dd11461cc845089132b5c5b742f5976a1c3a174c901120a2dba055cc770e9e02aa038c8cb18fd01b626684ed0f8101462a28c7f191219c40288d770b1501462f285451912317463f887700e2014403682070bba176c6088a7d161e321c640863f15ae2b7456f8187098a2b842448c850aee15d44d18ab1129e070417a8c77066e283c53d809f05460ba42b8896718f119c663f8545191219c46bb858a8d0718ec341467180e217340284599938a32622c5cc8910ee30d46a24573855617fa2b2c32d00de03ac1348a448aaf006c00c801d141d151664280710376293463c43e1a03602ca1e9d0350ffd014e4d1854480a3014c028428187c217b43a38d2e848716b410ac3270ac9035654d8b6e80e30a0463e8071176231fc2ab82b918fe0354140855704d231f45d88c8504ae32241218c7d0f6a28a410a8ad117c20f4a2abc0250b3231dc2ab88771911155e134806f1909110e4b289d8850301c41408c7d176231fc49687eb19120c3e56885ca857f31f463f87b504360a5639b858b0f990a062b98c7d00e22ec406a8c891446412c83a8c8518fe30d46358f5b18fa1ed47668b651dbe3ba479783ab001631e472f80f5025e119c0688f291e7a208414a86fb08ba155c8808ad104060ffc58f82bf0daa3f8c1558c5718a20c3c5da8b75190e431c5c68b7f030e172c1ab892b0c16252439d81c70386099406388090f4e161414582810c7617c478d8f45206a0b7479189d10885177e6408ff70e7a063a221cc811fee1cf441a9005203602cc421880d0885172e63f8c3518fa1ed42f58b030436162e1338b888aaf0c9c0e485568ae703546448a2914560de463e4565830e07ca2abcc8501ea313445683fe8a5727ec1b0c4a7020105de002896c80e301c46448177190231f406a8a2318fe21dc4968c6b190a13d42b242c599a20da434e42b7899a15c20d3c099158105de06a8c89145631f40388a2918fe177c62e817712e2206a0bbc0250b2e31dc6b083ff18f105be2d68187165501c606a8071048609a463f8c89145221e45f38be1190a177c63e87e30b96320463e8327159e0adc0e48c61062901c62ae81771902172c64485df01aa28ac63e8a2906f205bc63b8a2318d61d942ff8b83190e2e3464280eb12d2136c19688090ae601c20bbc55d01aa32240bb8c87145228ac2ef8c7d06f2268c0d385ff171a154440441a781aa05bc63b8c6b190a03ac2cb852b166905de06a8c8918fa05dc2ef8ad71a46069a0bbc16f18ee03546448c8518d6177c63e81770b2e267425d42958e7e0b1439c82d284af0d5c5f4894882ef28ac514837902ed087654a8d1e82df15740b741a7945628a41bc8c8517d2069a0b7c16f190e03546448a291456177c63e802506f205da0b7c55d190a05bc07a8c7882df009406a8c89145631f4514837904ae288c6428c6b0bbe0a5467f825505560f441e585ff171a08742448809138a25240b78c78852b009488080d5191228ac63e8a2906f2095c86385fd1446412c83a8c6b225a3d6c2ef8ecd16ca3b7c7748f2f18fe0eac0058c81134617fc5c68b7f170e31e472f8203025e3f8c23380d11e523cf4410873f08aa1bec5da836106ae24ac49a89490e7633c40c38557206a1e9c338828b05290df64fe833e852b0a5458d436181aa32245118c6b190a13e42b28c7c82df321427c87db02de278a12bc0d5191232142ef836115ae348c28c851b109e095a1b0c0d5191228a451585df18fa00941bc817684af28ac63e8a2906f2069e6428b830dce17fc64082ab04a905de5628c8518d628ac5c186e50dce17fc1af8c8105560df4427825481ab0354029805081ab32242ae8c7f167603545c68c850b16177c63e81a718ee03ac12b8c7d1676321463f858b02ee30dc4da863f0aa2131214acf1b1e5e31fc068895705290b167a98b671469095e134887b10f2346c49b85fe834f2cec63f8c3701aa2e34642858b0bbe31f40d388770fd6317417a878b16e626ac1d041a781aa31f459d8c8518fe162c1938b8d0bbe069c134887b10f2346c2ff87ef189a31e20d3cc7d1676321463f858b02ee30dc4da863f0aa213120bbcc7f064e177c5628c0906c629f4134887b10f21b943f78c4d18f103562ae80d482e72e7416240d581aa32220aac7eb18ba23644868b5510cd035663f8b3b0b0229f406a8c7d190a31dc43c887b04d2) (ReplayFast.packedGroup 6 0xf5c576429d95da32144408c7d079e3204644829d0c36321a14ecc7909f210ac1e78c8119120f641eb81c5110231f42d685150c3633f434085630a1222e20e2cc4b038a31dc01f8c8509a61a3a0e2cc4b039231e46428035038907d66448a290b5100d61ec8034838b23440e28c8503ea0f5c57641f58b5a072433a8c81110231f45d5874d0e9e312c4798901120a0cfc644817d0c2e2d245be82fd05fe1ecc0d0867f00c604fa0e2c8d11102321433a8c81189623cc4808c8715da0a7421582ab07ae224c5d8835f09ba2d6c49e895b0556072419389c502f62d245c6858d13b2071436281a103ea0fda058c74d0e9e02c2468c22318f102c65678b5b0b3a02c23d0cc0b160d02c64be88d0812f025c05887a0898b1a04262479d990a0f1c69d4123865a18fc6058d59193e31240918a190f3a11c261fc00511391e7e193879e95db312c642862509f231e2441c1a115d922066448ad11102312c4904881864e23ec4828c8918fe30d465a878118f20d446418881190a312c0e4831f0d4627141ec84f90b111ece19f877519d11e0e63f87b30f06220c3e647df98ee1f7c39a4881864e31e46448abd189624140e48351063e22046358c8518960994131889309f216223decc6b08562c64641405b98fa06f41ac805b0ef51d463de8751014e047a1f8cc7d17460fc2211c9a7084530965688ba116dd0b3e61282ce95c706bc0d588f995a22e8457145618ac20ee2417cc33105e356c3c5440d86ae0d4447c4409881a102409a4c3b8c3a127c834455f8da6157a37bcc89158a1bda262cc87068a1a7c2624c219a821fac48188a318f9301e5d08c8082d7058c0b5853a97e71c4c4c049e1912616224eec9dd13c12f5e1d3898319792ec66258d350f811cd619b8734972b134c54c48a9830608ac45445bf99122c942df4b67991216743644a73837e29ca59dc25b06522bda23bc3a508ed281664283f314092cd632889fb18fd25ae031896b0269034e0698ef307562d947668ce31de92ac626b8ab084eb09d46414a6994d2321a2ccc0eb0b31185e4d18b3a86db0db416e42e1835a185a0b9cc83154a05ca16bc2e105ad2cae1708b6681ff03fc640437b835e0dea564c1ab17e5284e5d88c82917b30cc5094335866a22f21b8c37118f92ade1e78ab694432e8459a4799852e1e62036c06d19091fa63f48ac880d301a46414179944205e23c4ca230f112c1e644878d1af21c32566cbd718fd189e3138c888a7b31fc29e87cc884f2e5421341758a4205d202fc3d100bd0bbe46382ee8ce328a4338455b980e156a260c4dd09810ece1d9905e944f028c595482f9876322232cc1af036a322461986588933007400c82468917008c00f824688ef197c245438999060e2424c847689672b446438d4d159a30243f98307160a2c1c4178a2682af12cc19d8156983f31e41ac8c1a8e872e843a14c1d8a1232f2527c543149e07ca366cb8b0fae17fa207cac50d99031608e802d018900de20c8037081d306e63c80c10065305e64381870b721c8a507ca0f1911105e6408417195e10622bbc57719111a8e643863b190e0e1c35149319262002224bc775092d2c562d88c4e8f3b060458a44c5871a13123afc9cb09b2271c3af42df85be08ac3ce4a6994d232741a24bfb830e18ec5fd8d4a8767418425583b2982721ac605878c949f2d245274ae7835a185c3d88ae714d91406137866e80b301642804c0598fa0d443804bf797ee32125fecc7909f6018421d4b15811a2c524b9c515079e25ca5fbc3cf171d1b866408bab0dc1277669989dc97e726ac1cc8ca497e30d341378312819f1e3437b863f019d1666194859897d30e1c29f47e3990a13ec3f14be797422aec64d4bbf866e061c5548cdb03d520964128b7285db0bb45ddccdb04412ec6051849d08e90b6616c8c7e973b322461a8bba93d31f844f44b978c7e1e325c7cd6719091b365c186cc97132af46434b6785ae2c6a59dc3a11716168a112d06b0c3900e60538470805f00e40178136832b31f444e8345032a0892256c929126212b230bc7b10c2d1a8e64381870d452cd664085e50752103c6818410904b36045b843bd904a28441de4b2f811a01f42474b2b99062efc239473f9e462cbc79f873e961f007c00c80b70a12123a570cc79016e2e3c61c4adf8556189256cc5e10b11125632f849495972e345c581f2958332041d284f5197e02f44e84307860e321a55bc2ab1a990446318811086ff31e405b8431011a04da16bcd150e163ba41698f2505ae0dfc16e4ab398f213ec07a8cde95632a9c2698234953713e41f984ba952b283460f4a8384c201c22d3c42b046d0db62d3836c93cb02644f24a3d990e145434f89ec84bf1dd412f48bd917a222a2efcfe30bbd137626e8aca946b243431d80a30676306a1c1cc8910ee0e0a509cc350cc631fc060814c941f21dc3c549d7866e2aca4cbc5091146349a4c8c9a3171a16b4676472f869a09bc4a4429985320a1c62642f18e5e0bc233acc85079e2642217c32904b62be216ecd150e163ba4169846705ba19d478d85a7085e358c6aa49738b5a2ada4b8cb3311e1232e68d89d70681046e08d83cf190920964cb8a130779046e08d8c848b53322460488ca823725c44b9811b0b5a1754412411b8a3e046a21ec5a9067a10f24f2c187172d232e446870c8cab))))) (q (q (q (ReplayFast.packedGroup 6 0x111c6418c8918ba081a25cc6630f1911e64178c888887321407a8c7886672434199439f99020e7c65f4437886e31f221fcc5d191110de2ee83b887e3066446e43d58d6e1ee200fc023003e060444e8b9a84270aa4156863f04250f2647188e70edd01065c68b85008105760ae8c888777179463643b580ca30921d9c1871691010e0c3804287631fac5d18b6e872b18fc2bb43338e362602198cc7900aa34e2197cc7901ea3212192c63f160d016663e822f00b10c8e6a5863b030e028c5a484c4862f0e3c399430d990610ac47f430589ce20ba181c5ab004a1682170c38107290b360bf8b4c855f0d0456787e8854317945d083b085130e9c1d28cee84f30d1444e803f03dd07fe32f8b4a8397138458a40fd8f9a099c39b40a9864e227a01dc5a71909001e642800710d621c44378d1b12ca09a44328c7f01521a1463b80fd181600ec0ff81cb18ce0d5c63e896507e23434558859f0b65072e01d8329063103f6435803b10e221bc68d886518fe09a44c78d4d06522c4a054c9650d0a31dc3eb81cb18fa0d2c5e1400798162b140ff800701522da438640a992ca302c3cb8ac51602001c64281ff055626a44d589a3190200ec3c98c8518162c34651871709ea16cc3128762807703ac07e8938800f25946058797158a2c040ff896718ee0c0c18b82e1154e2a8c54e80a905c2321454e8aa3181607fc4b38c7706060c5c4b28797158a2c044e4830d007608ec11c800706660ef43798c7f055e204c3f08d41191d001e56281ff181609e43cb8917000e204c1ab87e11a82182a13ccc95064a1e4a01dc9650f2e2c0418689c9059a2a745518aa718ee0c8c01d87970e3e224448b860e80770d245a0829f0de6245c4488813014e1c5c19b87e11a82047c21b803b000224ea054c95112a602a460581ff18ee0c0c18b89650f2e2b145808333054209e4150830312ca07fc60588cd06920b6c1948d0f146509e664a8b3f06921c7c13c8a7f18ee0ca40528a328153011464289650f2e0ca40548a3311220a24687890b122e319c3ec832f192a31f418286230b3e16ca191c30d059a0ccc15086b10de50b8660581ff062e25943cb8ac51602250c4cf82cd05c20a841a4871f0d790b8660589650f2e2b1458081ff05c21c7c4b28c0b0f2e2b144578b00862f2b1462b870c860703ac64242e1861a2954448832f060613ca0ffc797181628ac6358a29190a07fc5628b85086e0b84377882b16ea2f8462b833101d60ecc4b28b01060a0c8c0ff8a29145610dc5628b8505c22dd46058797076625945808305062e321419880eb1056315c37784b9175631f41da84fd08f231fc1a5832904b60c621dac1ff145228ac21b8ac5170a0b845ba8bab18fa302c3cb83b312ca2c041828c85066203ac4158c5717c21bbc635832916260ed438f88910512245c20983bb154e08dc63c43bb92ca110c1ea86e2876b321419880eb145207fc5158ac505c220ac21b8b8516ea2eac63e8be118160ca458983b312ca12e43cb8b01060a315c1da896509721e5c5538a3f11220a2448b8a330de62d044c443b5935a10fc1e44323990213d416583bb1286267c21f82cd19460a5c1a4871f0dbe0c8c1da841287ab134c51943c9852e328a1d9cc6b03fe0c5c1708a29145610dc5628b8516ea32141988d3b114e0f241e28c81175631f44e28c8501d62c2a198c2e118d631dc4b3820318f10c8e58086e305b6171a170cc6b0eca31ac63b891d0e420b841018c78862f07fc62e8ac51aba0aac6428c7905fb03d41ff41ff98d60c8c5c98abd18161e5c4b28b01190a0bf426e8a2918d6296c26b84d319020c5c36f85f90d721afc5928cc3115e144413c8c7d11220cec48587f90ece07fc63f432398ee24e448e872118f217843fb82e085fb31ac17e891d18ee08dc63c42fd98d60bf45c98abd18161e5c4b28b01062e0b8411b8c7885c30b84642431792ca2e4c38f8721147e22bc63b86bf14b6181a170cd3505c10bfe4e28c6685fb31ac64283c7130e31e2170cc7712ce33841558ad885a3288c1658c8280eb01d4640417995a605e214ec35706a226ca137c72b150229e2045cc7d044e32bc114407d80fa022c168424186620dca0e2c1c7191d057656287a080070f5400183b28247320c269860481630d5c496831680d7321c1c685751011019e644806b1866019c4408c7d11f6312c48280b100d630cc4408c7d11f624142d6812318661d3c3a6867509ce320432c8b07175a0d0417087b115ce06242998a6d0a3a1692091cad100ce0cb4035888118fa23ec62588f3120224140e48cb50cb22c1c3c58c851316252c12082cb09a60f5c1ec850719021f7c2af8c79068214043c140b1990e1d0455e8cb50cb22c1c3c58c851316090416584d31902048c5d68ae70161019e035888118fa23ec4828c770e9e1d3433a8c81175a019c6448c3309ce1964583834105c21ec4573818914da321c2d685150b49056663f8c3d057d019e642867518f207144408c4b03922bb417e84f908560aac1ec87c10992019c644406b838a220462581c9053a0bf46428aed08560aac1ec83cf05fe1ca43e084c91912019e63b8c790e9a1d3c48088f305fe31f46408bad11f6312c2738ba70b9624bc1a6826f12d62f54033831f0cfe143c035832318862d6c0ae808b12fe05643b68a8a85ff13e463c42fd990a) (q (ReplayFast.packedGroup 6 0x1f2456682ed0f95259e6688bde92c30f844a280b28e3f034438f8ecc884b1094642470d9dbe1c324a9c6c7083625166a39000909f2efc64343b3864e0eca0b8c1711909100e63c805d08051ab60e48327063d1a6635b822c8a1b320c515869882e30f3c0b8850d18f2251407a885d17e1143628680f518f1143646084f5079e16220b8c3cf09fa16cc644895319060f3c27e884f0b5a31e428681710d5a13d427e83cf11821622356c5a118ba096c35686af0c920caa427c51f0a42213c27a83cf128a0fcc2c44953879e13d41978624928b13d463c80c100ba24ba4a1c0e5067d24f663c80f312f51f965d48ab50f210b0e3f282c291b30e8446c439f9902005c00a89d1073d1e9618d87a50c1524ce63f80c11266339c57e467386a219ca49cc2ab13d1245e62e86ae8ce711142208b4501ea32242158c8300c2293462e86af080631fa068c67305a603446558466862703d41a8831287730ee463e49158f5a1bfa487cc7909f631e46408c7d17fa01d2485c36519f62334484c6510c99226e269889a8bb30b4c50a44798b3a11e2212c4f5077e17621cbcc81072e1092455cc7906b222aa289c1bb0a2523fe641842b153122e65828b0d0f8920fe27e831e8a0b104c41f435d8a0a0d72326cf2f0f5918166498cc70c990216641842b0c0a23fc0428344845b08b4641412f825e0b4c0688cab14cd1c3645c8ee901a21c7c7668a66851f0a3c386460f916a183a1bac8b906e9106e80e841a91cf407452840b3a03a02ca471d01b14a11ae660086b891bb300480348d3976a1ae2468cbb5200d11267a88448919b3d4458d40d381a63c9a461c0d31e51002e069800a87570eac79347b187563ca235dc3ab001503de07b86ba8f2303dc79246739a2a19ca385cd150e1504be097867284eb134c13a475983f61e420dec1bd18f91b3e0dd863887db1b3c64142138eb2084a13cc1bb04f10db63f08c208337335c64083ed03362742187c30f18f90c161828c8885af0b5c1b646b38d6632123b3cadb0f6108865d182208e871d9c64243fb87f632123a0c74119111a163428c7887772e8c1dd447198263222199cc0908e10b361998c7683eb097416641b3836607d219ecabb0e85072e19e81ca86f706b41bd488b911632223fac1b90fe902ee07780ba905f111441743f184ba0fc201ac0f3006905e64d48178912306bc56447998f3231fa3f4c9a50fd1204e0758c848f2320fc3c8881290c72af45ce427b89f209ea418ca3110c51c36410870c8e67268c46c442f865a1cca1e1c8311eb6224479483c30df610bc44f470d8e1a0f0a45fcbab0dcd1ace1e386b2917304bc38548af98fe3cc43288562914f073c470489f98fe3cbc3a385629123002c79488209117317456883828a83034c78d800b1e4e20821bec6631a8906f663c84f90e0201540dc81bd06f9104664083970a821042438cc79016e2cbc09b47f583361fd205dc43901751ec63d8840a84430ea42f28c7d0442336c1dd42ed98fa0d5c0d082ec89530e340b5847286cf16b40e685a082131ec41b340cd89520424066486f814a2e62122c24504e61f2242dc72b14ea1a3a419cc8509f21ca20b2c165149d1ee663e8bad14dd00ee269803a87eb2fa4643414398f201841fa40cb98fe31e4060834d0196050a0b2c1650f4d0e26641842b07111a46010801906521a4404f825b0eb102fe5f180bf090118ae134825b14fa31fa274c1a1033606642748c7e8b1f2d8c5a98b6b078e0f5c1ec859f0b1e18ac62e8c888c5729944b289c518ce31dc4b387b90d8a342c6964487814a3302212cc81084a106223bcc790182140c315808d08ed0fee009800d090e0fea336c9fb094e3352187cba3061d0276641809d0cd918be3178a528c730d443cf4373990213642758bad0da2234a19cc639067213441b9483187563454385482f802a004c5d946a7814a1a9a415cc7909f204ea3fcc8c305ca31fa3efd05f152241823ddcc8914461f6a1dccbbb0771112e7fc8c810d7220d445f8bb486bb0d7422543ed990213d41f647b3837629323d0c36914791e5e4e280908e5f0714397459986a216623c6c663186e25123b3c4f9088216223b1c0510b411d4664186e30f760e442c0431d83760c723a0cc2910b50e7e64084fb073d1cce0e4863c8e3f31f476f87770bc11c3639f86fa86170c9c18546f1990a13744b445c98b7a172464940439812010c64346ef8c7e162a367c509144e0d1235fc6cf0d751af64848915192911663f58ba316f5115e22c8457054917065ae8c86846708340fd85c1046631f235cc8311066351c80244679a2a119a335c115027d0cd65058a09066a19ac445460f91661bc430746b19902268c4cd468f9902268c4bb468580c213ec49f461789b2183e51c89608c0f321444984ba8bc33ba416940cb819631fa2eec92d121d171e641864f154e1d422d4c3cf0b4f31742d2cad111c916360e480f51092328463f434386860d3c64942b789b60ada2bbc25b06520c62286cc7909f214322bacc8918ba283a2b1cf3d1ea515862a48b80834732047fb873d0345065660281948abf3bcc77a884d10a632521dacc5d076914762158c1c876b0e641da418d831a08a2288c91518a62aaa287c49f190511c631f8d5908e114062ae856089fb31e407a8c8489e72e8c5914307990e302418344e18856) (ReplayFast.packedGroup 6 0xd640cf87eb0382192c11380550bb617142ac854d0aa2060c0db82e7025218d42db83630a8501c663f813b00e2317463c850310d62b4461a8cb512720742038cc79027613f464284f500c201c45d3899880e3317463f85690276321463f8c3515a2053c43580710e9a23cc480858b07761e0c68d407198fe30d462e86af19062b444358ecd16ca0eb43d8889f0e8e3cbc35d8827142a3b8472f8a6717523ce42a2845d0276321455980c304220d4427a84fd00c210ec4bb81bb093e40dc0a79101209644b413d858b218e41d42128fe311a61844421880d00e223bc3b785e517421f2c7fc819b116a348425a407198fe30d462e86af15a221ac6598cb5121a241c0388737020a221c0d0898101161dcc0bb4569990e09ea174c7eb10cd053e09d8c7f10d6317463b8ad10d5e30d46418cb5190a13d44a5413b98ba32045688ba10276268c64d413b98f221ac6408ba118ba2b442b48c7f186a32d413d8c870b161dbc47789a305d232144c886af09f20d44641832f0c7e06ec4868327030e08544478889114a02a445180710d8a267c061838d02761e6c0a7889c8ad331fc62e86af190630d45688c8110d631dc0dd832d04f6162c65a8c870c7e26444548557172a32122a8c42b09f22a22299c9a31849048e64180a50245075e0eb807c8a033d1c3fc8f448047008c010896683b307640fb869c89cf082c106869c8033006400d896683af321462e8c7700c631e40eb80e118fe1abc4198c8288e31cf436342cd90c632220aecc8910d6057213dcc89186a11c2114cfe30f6e1c4447340cf8e2e289453f407d990a01f40318c89181e162c0678c7e843332242b684c683af09ec63c410b99122b4462e84af15c616fa03ec07d0216320c033410b991201f43a7874d09ce08645d089a305d101f6644886b190601f4486806318ba241c4118c850216322463c84f901ea0d444cc8305018614bc31281a10b2e0ee2085cc8918ba321410c86db15a22e844f98bdb0216321a09fc4f50599042e4868c8910d601f41978c5d120e075c411806318f20c1427c835118fe186421d858b134204fc038852f110e068408581770451086610c8c81190619d403e8c831902321427a82191896050c3a78c890e9a139c63f8c3515be0eea166c3cf0c4908666408c8509ea3224031850118fe0b346928ad103aa31e4640828909fa0d4410c42cd991231fc61a886b00fa290463c8c8509ea320c215890d00c62b4462e858b0dee2acc27e861906a22394483863f190e030c05b81d7020a01c429782cd110e068408587e48a03320427e8142859b31fc42f82cc89d303f41a442cd916a2a0c166430598f213e418244b5a1b61a7466a8640889f322436489a31462113a24bcee90bb1057662e815c8073275401c44959102241a227cc8918ba2b4432c88f8877731e40dd82e915660d44061888307750c1663c83591401097e4c18ba116420a5c202407d91d601f201ccc8313a6133c1c780390eb902ee05d825e84fb3224182853304fa167220dc7f116cd10467f18112873f0e441c789dc86db1204473433d8fc22e2c62e8b72843332041e7890e842f0f1c36c41bd834208820c6cabf0835044e7f5866a821f2ea41b2410b8432085a082cc83020a044c087810b06da11d209fcc791152051463c80e10246042c09f41378aa2150a04dc36b12cd01f6644807d190a254c641842b18f2317404d8c8111de321455b8b8e813701f462e88ef067901f66448c8500c60d5c63c84f913fa254c641842b00fa320404d81b913a2074204dc82912a6317403e8ad100c60d5c4778c8518f213e44fe8c87190610ac640839f089e033c0e8876f18fe0aac1e589d10bca08842c58825037a05f40c6809b0c7e2e342088345016e10ec09b84b50109113e6408c7912f60f3c21d80f3092d0e7e64281d106ff0f3c49c42ed96aa27a203ecc5d105232144a98c8306ae018c4d18ad100fa23bc62e8a27190e26445688ba1190a0d5c63c84f913fa10ac61280cf18fe162c61a863f03a2165c44982ed07720324380817d09d22c7c58b8a69074e2b820e8c32f0b11033e63c84f9018224ba03eca27190e264463c84f913fa10ac2b481d10a02192c57184af0d02228c117847900fa19841bf80ce80fb31e463f80c11156067c32f849500fa233a0e8c99303a2224a0cdcc7909f227f40cd839f089d289e0e081bf184928664e8840692a7254c4ffc9171911254e0318c8518f213e463f80c1125d053e0a789808cd723744a9408596fa02120c6c22b031915b6515894e898f139c3c04437878e133c263419b9902066c21b44af97422b520bbc17711390416082866a842f085c257447199122af423845698ad215b41dc49a1818626623f2c349187e08a236cc2ab077e301c5b744a98952320a34ac6630d2a1b6216cc9a105b114b65c6852c839b0cfc0e689d68e1b3b7c63e870d0a9e1f9220dc6c715e6106a4e4c65119f502fe05f87b6827304e45cf813c933f1e8c5dc847318ee029c556890d0eb9263e2d688a8931324345f9497d913e3c6c39f497b99020f3c03a497789fa2faa468cfeb11a109863ad8261159925ae63b814b0e361d6a0d4c1a918f11e6e63c84f90f35226e44d8c82824b1f4c092496989ba159a2facc350be9256e06f89fe910b03dc3d68be502010b664ad8884816b31fc05a82d88f97))) (q (ReplayFast.packedGroup 6 0xa8c179807f011e145463f80b106ce152c2a6839f1902268c5d58c7f12aa204429e87a90d1d0e7e5388c7109190b2e1cf8c8901ab096c64089a318fa2eac6418c870c76187c0c3832714b2021c24187eb18ba122416580d5070e0e34205448384b625241a68c788817269c52743f5893e12e21cfcc8118fa40dc39e8ff71fc61c2c78d83ab06c6156439f8621106a18446418f231dbe322430f8ad11d9a1ccc2338f5b0df63484295817d207e12a481b8c7d1e3615647918c811912187c76f8ecd08ce2b443998f5b0a561c2c1d5873f0df6320c643863b14b20c9c63f8c350f6a268c5d5873d1fee3f8c1b18621106a184463b8c5718a241d4241840b12aa29b42bc839f11be071c05885eb0f32216a1cfc327190e061c4d1863b0a7e27c41fa839f134e15a2241d03702fa40fc7f18feb1fee3484641904b0232048c24f848289531dc43f387ed1fd644048638c8716ce412c08c812320ea127c829880d08da12a22b4c3351489120e23690c7101a4404643905309062d7c2fe83de890711b4863880d19022eac8808c8721b6119458f84631a6243bc439858506ba17c4226890b090514ae7978f3918fe33ec295890a8907012c0be84828ab31c2c38f4555991230dc4ba4149829231e20cdc19b158631e22a9d035034511ae825849f08d5131e4328c350da9024e07589c5067e0fcc04944a996be433c1ee8a370dea012c254442590e610941ae90ef21e211342c384c7009515467f581190246118a235c84308d514b66068c8888370d7420d42598096096225fc4bf190914760c788028a37440437a45078e7a238a235c80d08d513ae6448c270f75131e001848e8837106c12c44b990aa1de423144a9895209620ecd05303b2062a0f8ca1503e11096439843287bf433c1ef83bb146e0d74212446b932a11aa25ac04b089912a62fd84a390e60f6c2fe90da891f2d7c37a90cf146d120e37a903f165a28da23cd0cf077511c67fb8c810e7a20d2235c86908da0d74698825921f2106a231c80d08da21a4698843386ba43e4212c44d08371bd402543df88c621b21eec46321d10f6e5e0886c87772f0487443b5a0b241ba1bdd05710ad0dd682b906e86d71aec41343638d762082005c00b10410d768968708809744b4025433989ba1f02191c323190d003e00783de8663355c20d4317801a154a17ac4a9190d0b9e2638c8885a711e464442d1841a1d620c1c1831909028600880a0859f0c5c641404980923212067c0cf19050b2e2d6852c800f2e140034125824a31f215dc2cf18fd0abe32e835c852f16c419c41f58a3607d20d9c1af036509ee4d8837a831b063401c41d781a21e420cdc1d7190e0074644886b18ba1b2413d829718ba1b6c4d18a2703350a5e64087891906110c165427b84f6322400e8c5d10d61b2422182d084f700746448c5d10d61b245188ad10cb21e240eb8c87064a320414b89a311f2289c4c7827a852f322436d8c8084f7321464184d311fe321a13ccba10d1108be049833e844f16b44498a7284230e3412341f186ea0b4a0ebc01d02b905f67f1817c838322342e041b78ece0aba0c1c3bf0b8505a627e8482827f321427e813e80ef03dc37f4071990a0f5c3a1401d803a0cbc490401d990a01c4641801d065e31e427c862507ae0f6436740719912060c63f404da1b6412c03b87ff0c3a433c8718a370dea17ec22681690d4a43d402690ef21e201c423541a39fc632047fb873d05e9066e196855683073174357417d9fd6068a0bbcc8501c220ca0a7c8ad126502ee35180ba8247412c091413b958e1a1a091c80f020a415a08cd04b10ae210c82b849f206a044a085cba308c90416471894511cd015636b87df00a903ce73887731cdd028663c80c109f21c62045c7eb0c0501c659e85870d51016e7388e6f0a921dcc332401d803a322202ac8451095012627c8c2a80733fdc6408abf08e1007600e807109fa050a019c4471129007662e8c8115a21bb40dd8c81003a27cc643402f888e253a00ecc811346320462e8ba115aa33b461281050142022c00e890d15a201c40eb8c7906b2030464284f908560154085863f007200bc019866300921d346258b5b15d22fbc4bf84a31642271c4e58a0d052e25ac15d404980e231745688c8117422b540eb801d121a022c0508ced18f2030464284f908560d6401780330cc60ec40828c2500aa042c31f803913e6264407483a712fe2f5c28e8ae5132e1dec02d87130d8a10cc3ae8049155a0f74197855502320f6a074cc8109462c8458b82970ebd00ce63c8c8101d22c3c0a689c713960d141b5875f09b2312c4b58bee805f31e462e8991045e00bc019833103e2312c07780f302fa262419f8001076900e664089cd0072128c4bf8b5a8217320462e8ba1003a321421581d718f213e46768ad100e20304486886b097203a424789c713960cbc60f8bef0a1225ac57741059902268c640810a814332044d18c811906042a045cc811346022c64089f3190d022e62e8c8119da04140458c850856134c0508b8d11520cb413c8557071a1a0a082cc811346320c640810a81173204085401d990200744f98c86803b320462e89a3144e320462e8c7701163214641842b09a602844c888a90246007413c40e989d6128c28380e8811732044d18c810215015621580c109f210c4451865f1962) (q (ReplayFast.packedGroup 6 0x3ec305404d804a321463e8c81175a31fc63c8ca100a500e60c383270b7226f405f4025990a3d6c78d8e470ab23c8c76f8c7d18ee31e472f83af18fe3cbc79c8133190a31e41d78e5f009a321c0c3832720ea009488090c70e163c6c1d585591eb60a3c39f86fb08e202dc81a8611011e00e4640861f18f900e609080390b7226f405f413382be14aa05fcc85070a05fc50240399fda3fdc80080bf207e00e47f185df02d9013686d8c87030e0c9c83a8c85004a4404863870b1e360eac2ac8f5b051e1cfc37d8471016e40d4308808f1fee32047918edf18fa31e472f83af02663cbc8258f39009a31f430f8c80809b3b34090846705962afc01c8fed06f6400440680bf024611b46988873009a177c2dc89bd04060fcc220817e83db20342368d3110e6118c1ae90ef21e211342c38b3d00961aa4247417f838626ba0b6c5fd10060ed4236816d0e8a08fa0b6d04b02321ffc406822507bd057e2a78cfb006b03cc2b04025990a009407a8c78804b009463f825b076d00960128ad118fa32045d5808f186a07241938849016218f436a8b6d0b95009663c8c8502da321c28a8c85011e320463e8c7702be321c28a8c85011e320463b8071006a2a943608b8b134627640e483b7072226bc132802507b20d9a0afc1c9064e0edc2d681870b1a02c41328263076607b444982fd0b42057c012416d98fe32820afc3910d8a321c0c385ad18fa2eac55289a307d6276425b8a9516ae2d4c5a7816d1af61e841a44035990a13e40388c870a2a16ac1e384f104061acc46084d50c160c0c2d089e3068e0d541c585bd0b92191c3188a470a8605fc502803502be12842934173896205ca05bcc85016e03d463c40b7864e0a6c05b8ac518fa32045d5808f0dce1fbc3f387ed0c7a0c545928c7f04d22c62149c5bb14f902de63c8c870c760c8c0c3832720ea321414d829315a2436c8638c7d190244047ad808f026204cc20584f9085611bc23082a319822fec1348c7f05ae30d424183a70922030c05b8acd118e3352099cad10266207463f4323853631f430f8c808527321414980f518f10a4e6408c870c76268c1938c7d17560d843ee83230c7a2fec28c83870fde1644149436198fa0a6c64089a31756023c3388c79062f31fc3da8c87030e0c9c642840b09f211bc23484d1198233c41348b8d0b6a17fc3f783790162182c05685eb178e0d5442842d78e163c6c1d585590e7e1bec7fb8fe31a420a3c2388c810e7a0f8476f8ecd08ce31f4791852b02fa141c1fa904115ea177a14dcc7901ab0c9c0e48c8509f203d406a8c4c8253268c14d408f991204a40478c810c3631f213fce4718ee09fc3d641fb885610da03bcf1b1c8e15647918f3918ee0b5c0fd820b166a01da16bcf1b0ab23c8c79c8edf08ce31f4080888505ad01de37e807685af0b5c2b086fe82d33214215816884ff26fc07b888504161bf2133cf1b1dbe31f437f836105ad04a60948c888267096c6948c84825304a463c8c830263321407a8133145a0f144a4830b0e9210e409887268267321407a84cf0ace0fec25e8435061627144d38263062e04cc3054129811e320463e826717562e0c4d185ff064e1fbc0948cf518f104a6133808f18fa32045d5805318a2315c76f861f1d9a119c4d18b830bfe440409490c50e163c6c1d585590e7e3d6c37d8fe3206e0a3c238861119063c8c295817d207e31e47f58c7f0fde41d464283271fee348462680f504d202c413f8c7f1902268c5d582d9186e0de43968bc7159a207c19a89c284ff412c08c8123093e414c229846d16be433c34683dd07b610ca133cc79190a320c0e4832701ea31341328263112613e43124129811e320463e839f17562e0c4d185ff064e1fbc0948cf518f104a61cf808f18fa31dc63c8c7f1902268c5c18bab0bfe1fb43f78c850c3e0c9c0c38c4d01ea09a430580b1015a0d5420686c51a6607b429b85390b6a16dc1338c85190618ec215840b0252132413f847284cf28ec2b58b0304ce185a206cc811756014c4d18b830bfe1fbc64280f5064e31fc0588c4d04d2314462b8c83081a2ab4205440d93b60cd4581427f992609fc317440b990a10ac024439f990632140e4863b14b20c9c63c8c4d01ea098c44989790c49035611187d10c49023e6448c77011e035443f8c8110fa31f43f48acf11b221dc63f8c85073d03562058c83190e18ec6408c7d09122964193808f04d203544a4830b062a31fc00087ef0b761b4c2068c788913122464280f518f112260478269076f0c9c1db4483975a17d2047c08f0817321407a8c7885972724295408f811e320c64284ff09f231e204ecc8308720272047cc89190a023c165839f994231e2191c63b04b6296418540a38a92151a047c2cb190631dc0478c5d190e061c19385ad0392019c63f8c7d0d962d24121892d19022eac3da8c35160603f43f58c7d0f6a24b4483821b07ee0bbc51a850a811f0b2c6418c770146023c5b6830f190a1dac1ab842b0b12167c305423f90aa2d7c40683de814731dc64182cb190231f45d58c7f03920c9c0478ad10bea25fc63f8c3515a231f4058878b0bd60afc11f8378811f1a8c64385ad0392320463e8cf10722023c3608b8b0bf2321426e893b07b216ca047cc870c7614544f685ad0e0a296419386a3030e07240f68323149e27141b480a30052) (ReplayFast.packedGroup 6 0x322463c8039004a321427d8c7d18ee04dc07a8003190e014401c8c7d004a016c09b8c77000630dc51180770c3e00c2028cc830c4a023c1558c5d05da1b2a01ccc7d026e0c9c0128c8509f603d400180ff00b6321c3da819d011e320c0bc80390fde01441bc4039826e31f43da8ba318ee321407a8025033a0c9c04d8c7d01fe04dc012819d00b6000c3da8a2315a20c9c6438187190a13ec07a8c37220209a413282630c56274431f8b8f10ba00e424283f3134e09e449e80b1159629ec1fb80fd0a15026e18c83570f8a261462681c703860a7407f805b00062a945118ad1186e440401c83f3130629b44fc8b8f053e09bc4e88b291281023e642863b0c4a29642f483d1138a0c2a028c0b1178d000e63c813700b631f45688ba3119203fc0128c85033a03d427d80030fae1b3415589ab0a4a184c2dd829302b218fc1ab860b190e061c4a481c703ca271406d812b0f4d000e3858f1b0756156463e8025026e016c0ce8f5b051e2b4440e873f0df6112c4c683a71ff203fc797910102662afc04780511fc63fac8008e5f15ea026c114800318fa016c09b80ff004a2b445d1881d033a3d6c4c683a700a23f8c1938c87030e321407a9075186e1ed458f8745026240d431d8a59191a03cc13184568263431c012870b1e360eac2ac828f0e7e1bec2258ff902662afc047818d10aa20347f5900118fa2e8c86d8f2f00b644046438e5f15ea026c81f84b90ef243bc23687ab0b0e34c4162851d0849000e64190370005014664284fb04ee04c41df83e907ca320c028841881ff31e463e813701fe0092001d03f000503fe642819d075d01de62e86cb16aa15d2001d075218e321c86d8ad117460fd487790f10f56161c162800310aa203407f8077100503fe1da846d218e321c86d83f521de34c43d5842481373c6c7238c77090203fc27386bf0dfa2f9404d4137826e31fc64283af18f104de63e87eb18ba1dc202dc05b191104ce78d85591e463b7c63e8ecd08ce14aa047c3e112c210845784077831e31947f1405da18e321c86d846d1a6211f4439835d089a012c37a8a37219e07b42878b5e80473c6c011801909ce151c2f8891480b7440402d813304ce023c01c8025043e31e463e8031990e061c64283a501ea2b445d18c350c460aac29289ab13521d0c12a84450b7626d418589a70c7e271402e80310d8607a42ae813680733cbc723870b1e360eac2ac8f5b051e1cfc37d844b1cbe31e483a8ff9218e321c0128edf18fa3b3403b8af5007209fc55f83fd1fda08a47f18c83206a258481f816d031e008c00c84e70be2151c0a585f6811f31f4133813300b6440404787d72202016c0998267011e31f45d18ad1043e321463c80f5064e188c1558525135626a43a184450b76269c05885ca811f1c2c78d83ab0ab23d6c147873f0df6112c63c90751ff2321c012807715ea061c1938abf07fa3fb40ff8961023209fc6419035011d09fe642842b01e5099e0998c79190a0eba10fcc8518f231fc1d7414b9ce239bc5f2814b0801067662e8c8515a216a41c18c6b171d04ce62e8c7d0fd61dc202dcc89004a31f402d8c8318f2321c642842b01e61fac62e877081e718ec6428a5901ea2e3c64683cb04c60c2a02dcc7d0c3e391c3858f1b0756156439f8363033a31fc63c8f2f1cbe0a6c22e8c8501ea321c09985fd20ea31f45d58025209644048638edf18ee3b34193818703fe234c03b8feb11ba258408c880d00b6067463f8c5d0d5d016e7ad803915ea08a415c89a30ce2048c18b846d206a0f6c81f835d20a605b4226804b0dea43e41dd90cf16be12ac252821f048e016c20e407798fa3c6c72f8f2f1dbe391c7668467059231e42ac8f231e7231fc63b86ff00ee27ec0798266843f140462a86a883ff32147f1827704061c945f683ee833b31e40998c87190a009410f80f5069a0304222865f074a13d460d84770806102434f81ff11be06742b74133826631e2047d0db2096431c0478c8682672b4463e8bab220209fc7ad813304fe32141d7413398fe1ed461a84651cbe2c7c099861f18f904ce099870b1e360eac2ac873f0df60a3c35c8e5f1e5e31fc64280f520ea00948258c871d9a2bd419381871fda23744b082b90a0e048c1bd82cb206a102c111846f191a098c6a542cba1b60094402904b218e321c78d8edf18fa391c63b846303da43bc82985850c8a40fc2f886fd090219b41c942b9990a03d43db83bf04ee080c3a1880707dd09fe64280f518fa2eac01285a905722e3c3a1834d088a100c4d3879e804b0094644407798fa3c6c7668edf08ce09fc2ac8f231e721bfc253807685931eb455a827e82673c6c72385591e463cbc79c8edf18fa04cc63b429b9e36391c2ac8f231e721c2c1d5873f18ee151422480350d7d05fe4f784e882bf009464441218a8a242422440fb88d233c205bc2c90dbd023e091903f20a607b2026c6630da900960478025009a3174357404d98f2009462e8c7d0fd61dc463f8c851941009605b8c7d18ee0134640808f004a302407d8b690fce1fb45928aa512ca14342e9834081f731f407d8c81004a2b1445f40fb811e00940268c8501f6163c63c858d05fa2c6207dc1c9190a31fc12d887518f1014e63e8bad0f6a1652026cc7d190201340128bab00a50136026808f004a2af461a86d5190a163463c40bf83ba)))) (q (q (ReplayFast.packedGroup 6 0x29c09e8153061d055e6408c8518ee13d463c80f502960f441e5893a82a7117c218413d827a320a0a8cc8518fa06ec1898c78828305046428d2918f104de56282d9026d053e0988c82828332140a78151190231dc6448c87158a050463c813118fe219412b8b831346183c581415198ee321c6428c89158a050463c805101ea0f2c0a1414f98fa06ec642831318f1052e2c4862518d61f0a0a3cc89181614b45178c148287088c1854141990e302c64187c30e422a943218a2b0f1e346c09ec699185d04de1bc88be826b1bc42608c8117561ac2098caad081504be63f872b116a2b32095c90d00ce0ba207fce470ab231dc3868ba91ce239bc5f2876d0201032663f8c770e3622d413040bb98fe22d407e870304ad02d677a8739102e0a52050c7f313562dc204ec8031875026e24f8778811f127c42a408d83020b7a03fc7f913ed016e0b98c828007000c644405998fe0d2c12d88ec807301742fe805a800700d402c800300fe3214046809b18ee31e404e8aa51346321c2dc81870ce212bc5718ced144e2b4447c8b5b0be62c944ea8b8716fe1c54374867b02ae030c047891700721b5463f8663185a0d6427c867d057607f4455409d9346321c2dc818718ee320c31d84cf0e462b5c3768ced144e225c4ea89d309f210ac06482cf168608ac4cb80a7011e0f8c6b5409b800600d46428c79007a023403f8ad10136328463f409b813a1e02046cc5d00fd021643f8a310f1501fe63c8003190a1eca02dd0c7047e321a01acc8900fe000c01a8c79029e016c48b407f8006016401a8c7900b601fc64286db190610ac27c8cfd190e31744c881bb064e321c45283b3175e33c203fc07f18f200d40a7800280ff01fc02d8c5d00b221dc227407f990e000c01a8c79190a06fc4c983d707b204aa03bc42b09f2088c4f0405b800631e43d98c84809b0aac2c440359912000c0518c79190a000c63f80350f66245a01acfe31c8e1c2c78d809b00063cbc042862118fe30d40268ad100b2268c5d091011cbe436c8638c8718ee320c81b863b011a0cf462e83b110ee3b345ed8ee1030e285401a807f11a63fac0898611089e412c08c9075093e26542358077101a11b487885850c8a1bac69885830dfa016c22d90cf020633e2046c00318f232143d9404d98f2321402c8003190e31dc53580ff025e19c4098835902ea04d40c38991037e13e405083f3009a09a443b85f311da2e84568889100c60c1445589fd0efe2df4449877505c21a5405a8345034202345eb8b16809b2b440018c8501fe04bc0988135190e01644c880bb026e05d405083f318f2030427c81bf030e0d6436a804d117a0aec19381f30cee07f4438413798f23214001812f122e29aa05dcc7718f2000c6428a6b00b204bc5118c330262321c07f899106b219c455280bb18f2000c6428a6b01fe06c40d5887f16cd02ee0db813710fa17cc56783530d6e12dc05d8ad1080a097c13d889103420d24258806307721c742c98750826f288c36440bb8176321a09ac00318f2016464286db14d504ce2f98654826304bc63c8003190a29ac63f8916825f000c6418c79190a13e4351812118f101fe2338f1b01a23c8c79c807e825703d431c4121837e03d41a8879f07b2189207fcc790006321462e8a6a810b397c63c8e470e163c6c1d58c770e7e158c04281f10a022d8207bc1b903e903ce1e7862480b3321c001805918f232142e78c8115822aca06dc4cf0c190326641842b0c76284c186834481531fcc19840a3865e248200cd0530032062a02cc059191102163858f1b07561cfc2b180a303e101fe3d680da806b3c6c72f812f1e463cbc79c8c7f1c8e1c2c1d5873f18f231dc2a28449006a03da03ac32706390166640800318f2016463f8c8501822aca039ca4d1909016663c8c810a0603cc62e8059122e21dc5688c35196a320c640832f0305016600181bb000631e41a88c8118f203cc02c8c8509f6000c62e832f00ea018409a80c302862b4448088f30ede06f42974059800631e41a88c791902000c0798c5d0a060cbc03a85a50b1618fc48b8877186a2b4465a806107ce10ec02c8c85190201fc2f280c900e60f2c1e8879e80ff0c9c643818718ee0f24304821501521aac44e86c5010a0bd45568bbc80b3000c6408c7900c20cbc21d83e71fc61c2c78d809b0756321c0798c5d00ea169477084970e7e18847919101122e40dc6418ad110ee285486d90c7171a16dc03f87e10fe63b34198846720ea0d94090814311a63cbc30887ad01b6044c235891f00b205440a985e3049901fe64088250ca60aac0648059028e0d1203ac58b0c7e321c640818718f2140c1a88c8118f2018409a843b174e321c2d68c810baa01843008075113a166c0a087a680f729ec09e807f00f60a8a079c00318f21ecc64240db9cbe31e47238c770dfe00d416e409d990e320c1c784cf182e02743ba409b87560d8a047c33b122207ca03bd0c7190e43bc29d846b071e104202dc873146e106a011c18d00461b1a018cc85079e0142001cc85004a000c01883cf18f2014607a84fb0c4900c66448c790006321c012803112e63212018c003190600940188327039230d463e8ba315a2245c0288c4d04d2099413186d5079a2db45c78c85057e11041ab87a480a3096c1a6849a80732ffc45d403198fe000c6508c848007) (q (ReplayFast.packedGroup 6 0x265402680d5220241d472f803920a640fc0be88470f663b7c074403988da00e464340d5990631e406a404d98fe048463c80f501563204641842b09f2013463b8131191200d4004826917062b1430780d5117e35043da8c3505062912090cc790f6631f2064c00904b6048463f803518ee24743608c83191202ac640800904d22e2c2ad87d713460b4463c813113b6136438d80c90eb61da4314412198fa1ecc63c40ab8012096c64480ab006a303c004826918fe30d4568879318d6321463c8b8f07a20f2c4e240ef80aa1cec49587c481d3119c07f405d99122b4402e40ab990a002405583d107962712055cc83190a014463c4077a096127c4ca406b990a0c441318076806b00d464280030012096c188826304ca31fc0358009006a0c441318265190a224c12d8c7f000609a43de858909f231e2035c4e100d6000c4f9803480d727ac6404035990a00d401287b318f100d6642800904c609944e8825b18fe000c13487bd171e31e2018cc89027a1e2a017cc8910d6317463b8c83181e1c8405587bb14462c1c53f83a116aa298c4a64009805e32240048c5d0b4a31f463c84fd06a20c9c0dd831e805f00246448c5d001200bc6408c7700d61fa4018803501d203bc0748c77001200c401a806b025503be10c8c8281d331e463f8ca11909021662e8c8880d731f400488810012322462e8009006200d463e801d00d600bc63b807d012e32246198ad10109025e6408983191230cc63b890d13462b445d0889104fa03a45bd406b8012321463e8031190e1fd428a8c79006a0074113806b01de0d6c6448c7d190e31742e68515037e16b400e886b18ee0d640cf83710e021e34031814b1122320c1d08439064a025c262406b98fe30446418c870a2a31f43fa822701de10e404b85cd037e16b40358194805f32240048c5d0062002401a8c8518f213ec1e78121005e0742090c031006a002463b8135024204ac6414121990a31e427d83cf001200c401a812102ae320a09ac03118fe05c46434121991231f400e8a23186631743ed40318012322463b8031026a04846418aa5181225942868159027e32040af8aa51912054c43b8c5d158a0ddc0d986d5141628243148399186230a435e8927092905666418c0918ee2a944b2850d003a1c840558c7d058608b209fcc850242320c0048135079e322462e820709fa0952090cc89001204d40908c0b0b15048663c813f02be321427c80f50241055e64280f50c490486038812082a7300c5c8851082a32e0c22c413598fe32146508c78811b064c046403198f2002409a803118ed053e2e882ae826b31f40a78c788063322462e861b026a00c464041359912320c5528a23026a2594604850d1706225428b887d14ba346c1ea88ca829f110c1a886ac829732245118c5d0fb5050e6448c33157a302451186268283320c5118c0902e504f66bf8786826b320c60487528013002409a8025064e06ec18d835118f104d609a83270392313463c41358012000c5c18c79190a03d403a8c7d064e313466281c7038634341558103990a13d4180400980122b4464440b583ae3ce202ecc890ee21f9c3f682d2801332140048d2918f1002605a813d1902268c02e89551756322463b855b190a31fc4328c3704ae251c097800913360d245578d69017731fc4328b0309e622c4334405d80ba321463c80f5076d017609e80b519022eac4d1873d1fee04d48639075190a05047ad8c891fc61c2c63b91010c3e3b3406887b106c6115441a8c791cbe34a407a84f918fe227c4a4886504ae1bec1a88d211dbe0f8423380ff108e3fac0be8119024620342368a41186a1ed42f58b030176030c45888b706e601746448c7f10ca290464284f92096268c2ad90750bfa0f6c1ae844d00961bd487c83bb219e33e460784c709ca094c62b8b7f16a231ac64a821b009210c417c891b08c2347a02eccef074e017205acc85016a34a463c40b598fe04f464282571912219405a810318fe322443280b50aaa320c64281410bd231e407a81428207263453b85d6816b02d46428d2918f102d67ad8fe31c8e1c2c0a585590f620d8c22a8edf190a13d409e81350282322463b8c7f1e5e227c43282570df6234c05a813d190a31fc12b8c89029613d463b814f0fde071c0e183f318f203d46118b8f13a22e9405e843108be320c60787b51366087448d40b596061ed461a85eb148222d40618289061e2e8c08587d7016a1bf463c8e5f1d9a0a045958feb11ba2584081805d22022db465a8bf6829f31e41938c4c829732140dd831318f1017608c8feb11ba436c82590c720ea3214091855100ba3354829903f206a10ac24e8490827b31f464281bb062631e209ac13d18ee32140a0814b026a34a463c4135970632242ad8c0b18fe219461b88370a5a1bdc12b812f18d628c42ce8c57128e346c35b8c61026a0b044ec89db06922bac50b8a1b077a08e411d8acd14ae2464178414b98fa06ec642831318f104f663b813d155a2a94641840b18f104f6642813d1a5231e209ec14b027a321463b8c7f04ae32244328b831346183c581414b98fa32140dd831318f104f6642813d1a5231e209ecc7718f204f4552814e827b31e463b8151190a03d44a483511902322427a814b07a20f2c1558c7f106e095c4328c0b02ae1fbc0e189a707e60d6c5d280bd0092) (ReplayFast.packedGroup 6 0x182c3c286490c4e0c84634832b0cc60e5c01a402f99122c9458c401d803a00246328c8318f20134001803919090076017804118f231f4001801d003e29ac64240419912010461a801f001231e402b8877009205a4641405798f200bc63e801f14d63212024cc89003e00246428a49078e0bf2020cc7918fe007c6428ca0805f00bc00f8009190a07ec63c402f9906010463c802f18f20134641402f800600946448abd003e002464283c7009229ac5c2802f05fa0424032887f164d01366448c0f003e002464283c701ea0bf410188c115a2235c3c98663186a31fc12d878501820d3414882d48093007c00483c703aa16ac525824304120814675801501f21e7a020cc8718f2320c64280399912007c00483c71942163417e8b1918fd00d63498c8100ae107a005c0d30015007e0048039190a0efc6408049004a0aac0018c79191200bc5f3801f0092000c55d804d001200e41df8025191200bc64082ab00e6320c5d08b79144e010402e8509006901ce6448c3513fe1b5413480f500e90176215800900720efc6408ba10092009468282ab009a000c55d89ff0dde311c020805c80c3043c4e48060807300e464440618c9a233201ccc8518f2002427c803900e6320a01ccc85001203d43fb8c85009a03d402480030012081c58c802f10921d0c01c8024809b0184026804918fe144c00189f319023194004406198fe013463c8359190a320c63b8aa51912012400189651812143455d80090a2627cc62e8c810a0619cc1df80610152288411082a1073a06641f287e281532e0c1248b76809b31f402685a71911013663f8c85075e31e2024c04919123174026886b01522b446198c8500121e2464184cf02ba321c6598cb5071e1e8c221821708fe130a026c049009902ce4ca80b2809b321400e8c7d191231e427c8ad10fd6002462e821701ea01cc641804d129d036e0048c85099e102a06ac46d01a9034640680da819332246078b2504a502ce406846d019101260048c8501a210ac267804918f1026e04d89b7016503a664390c50d1a03a2064cd3107b60322068c0d1191103ce2af8a9714c103466428c7901ea00243fb8c791906303c12983af18fd02de61a8ad1057a13cc16d80b681930324068825881ab062c8298b5f009711e425180c9089a035402540db932a21a423680c91a62036a074c3db08f2032406dc0d10969035606880d50bfa436c50140978e7a025a04ac44504ca0252007c0170386003a06ad0fb0a35034687c851a819344041ae40bb87c20dea059c0b306f502ae308837a813b0f84421409b8166215204bc481208100e601c8c84811f04cc644402f98ba00ba042cabb02a101460288c8480fb03cc642407381b63212035c28f08e1019e7798ef504961b72032c0650b4501761c483ec809b1fdc63c403d907a21042824039934e071c0e180f9020500d6641832703760d4401e831b099e06444e2402f80e6073c2f781d300e50026017825b001100be0268035007200bc6448c7f007202ac640803518ee017403389a302a9019e01c8c7900d6002202ec0ab1902013401c800904d201740338905089d01760558c81009a00e4644800904d2023c01c808518fe013401c80ab18ee00d463e805d00fa32244188096811f3174227405d8072002463e805d062232144c983d907ae1b3c63c405d806a013401c815d190d013601c80ab190231dc01a80090612096c63f8c89003a31f463c8bab0fd6268c62e87e9121a0ba40aa892d190a019c5aa84f9190610b42df82fd06be1ebc449867f00c627f201cc00904b600e401a804d182231fa01cc00904b601740558c811756268c6448ad1011e01343388035181e31fc1298a2b06f22dd45bf8b8d117e31e463b8c6b0092131c62b800904d2321407a83ff20ea1ed439e8ff71eb63f8c385861f1d9a03443d8836308aa20d44be86fb1a420f8472f91010ab6412c1458283050e09943d98edf08ce03fc4238feb02fa0464091810501de00e4829903f206a11a407d87a7061e0314058408f8012096c63f8c79001200d40268c8501ea3224607826304ca224c1ff825280bb321463e87b318f10136642800904b6032486390370156320439e8ff71eb63f8c7978e470e1600d463f874706d6115441a86111912013461b8c79190600241348c770ab6268c83a80d5025e255431687b31dbe15643d8897d0df6068c047880d00ba31dc01a80ab1902013463f800904d231e406a8bab134632242ad8c3701ea026c4a388b306ae24ac49a8acd01862b444c184f312de248a04dc1c9006a02ac640804d18fe320c004826918f203546448c37025e2eac07a86b110220f5c1ec89ae80bb440430f8ecd08ce397c07f884700ba2b444c184f302fa315c81f809b08da0f6c1ae844d00961bd487c83bb219e02742ef8d2f017626fc59b8b31150a17b205dcad118fe30dc640898309e6268c4aa8bab0d620d2455780bb125619a206acc790f6631f2064cc89006a302c0558c8118fe31e4026852d14620354644804d006a302c63f852d146202ac64089a3186e31e407a800904d207240748147025e1b4c06486e081d331e43d98c7c81ab04dc3d98c7c8193251c14180b0809b002412d812118f2320c24f904b206e02ac640873d1fee3d6c7f1870b01923b3406887b106c6115441a8611108600d44be86fb0346))) (q (q (ReplayFast.packedGroup 6 0x1812097cc8915a2032a06ccc85079e1c3a010cc89142a31f43bb81c9000e02f4193848b093230d463f825b025e18fc60480d9190e00844eb89e5026504be09783cf190904be61a8c7f017a04bc09880eb190904c62d980bd0e1e096c50a8c7d000e0c9c1258ef51de609444df873900820d3c0b88c8712ca04c432789f502020d2459d82db03122b1433c41338eea01ca098c6a709bd04be5538c8501d616ca091cc8712c6256433c40f3810603ca05ec0bd1906285401a8025003e00241e0805118f102f6641848b093202940988c89024609a412d8c7f186a02f4284847509a63212095cc9f02c60cca091cc89000e320c39a8c87026204ac0988c83014a001c19381cb190a03ac269894b00da048c09741318262320a08ac115191102ae0528007064e321c351863b015629640e6413188563212097c4f700cd04ae6418a1518fa103c1558a9e822b09a412d81150061048e64186330552065c23a4121990a16cc4ae889882333224134825b0daa045661a8c7e8113288c6358c83014a18ec57f889b01120842089cc85191203ac17e807107b21662087c877186a1e1a084c21b02fd04160068015162103fe1948b0b062a31f43f780f081f700d401240f19756268c5ba40ef800e27944d3407f85ca01fc63f40ed89b6090206dc0450eae049a067c7570b5d032e6448c35141d00ce1948032810f021c039403983b6098c01c8c67190900e66448c830652321407580391a2231fc62e85708073322401c8c810c3631f201ccc85190632246048a5b18d60b3463f886118fa32246048abd0c4e076c131835f0196225443f803881972f4c0428c67190903260038034817b18ec5c48b96806f105c01b816680771b1c01d40b7990a03ac26b85e68167001c131886e815b271411740ab84c6353a024c22500920f4a045c3d907ae271444983f3013203b2042cc5d1129020e5468a8f14c101de1ab892d063101966a0855718f9000e01a8002809f01dc00c403b922602ca00cca1d20960062019cb8d171626ea003cc89000e066c63e803318d600ec52d85a6807700cc6358c85000e03ac20383d1079600ec0e1893a807700cc64280eb000e31ac20383cb07a2274463c80bd0f2d00ce642800709ea00cc63f8c8901d61ca46418c0f04a500ce6448007190a03ac0cd8c7d007600cc2d482548067322401d8033190631744a7403b990a323c0e181c501d6001c08180e513a100ce00380db1909001e01d8007006627fc6414033990a134c2058c78800f00ec0cd8c7d000e1fb43f380330192320a019c17718f1001e63c8c81134632240cd8c7d1756321400386cd0bfe2e340198441088a269c02740339902268c644819b18fa2eac00385ff1706431c83a803b0106320c608904b0e7a3fdc63c8559078620d481a8f5b190a03ac19680cb1dbe230c44f86fb09f21c9c0d180ab101a3f8c11b84dd0d9a3b340198c87170e2dfc7978c0f150e21943a3808b18ae01544ca846d0f6a30d40258e5f16be414c0c58a1d19f62bec03287391c92045439080b7123625b41ab80851599022e6448c2519010216061882a80ab31f40778d4900a900ce76f8466800f066c6408c890076020c64280eb065a31e46418c11019613e44d1886518fa2eac0e487fb14be273c03880b1015a0d5418780cf088e00cc5a980f10b661df404285ad0a2a0adc0458c85033631f441b8965000e03ec13a403398f200ec0418c831822066c64481c9190a03ac19680cb019e111c4328c7d01620c3c52f8355015a01c43fd80330a46321c07885b3056e022a042cc83190a321c3ca808481f70fe455081ee81e307241ec893a819f321407581c900e213e42c483d91275013607e804c81972be439782c70e8611040788cb080ab31f407780550f521f3c368868a81170a2c4f6408382ee31e2034c24f010500ee63f825b18fe32241968c8501d601a4045886b18f219bc27c803b0386071c64183f3181e0df4065408b990a31fc6948c7880d33214075819b18fa24dc63f8c89065a31e457c866f069a31740e4806918f200ec64240699906303c51184eb00d2022c06780630351033e64089a318fa2eac14286e08117320c6078c5d1902268c0458b8716fe1ccc56e8931175624a4256857d019e277c40d40f981d6186c07c87ef191d03e65628bab0c3610bc37340d19226034206dc4f501d61ca2060c26911ee01ba05ac79318d6262a042c4e3190625946078925046a1c5c4d281c1159d006604281f7209640d4641899506ea006433240a980c6052461c4085a06a044c50e9035190626541ba81d90d1501d6565823112a101ce64385ad030e05944f64065816a2ad457d405d917e320202bc26911fa1fea027c32d053226ec4d7404d98fa136439889510da2013a024d04b093e2c7201ac03501b631e201ac035003a320c6084041864e072441f403598fe321463c801f1941007600e8c81006a31e400f80090a060f040ab40359906322401a80490006302461a8c79003e3214020858c809332246418c35181e2194020cc790012007c00e8c810782322464282fd15a21e4a01ccd1b010900d663f801f006a00740b88c80806b00d46448c85190e00746408c79003e2fdc3de858c806b31e463f80c1190a320c6448c8718122af400e8c810a06002400f83c10d662fdc07a834d05fa132c460814f04b6) (ReplayFast.packedGroup 6 0x1bc58481c703c2011c7798a1518fa3214644802118ba009403781e1065203ac18c8ef5109a314400a863b1906214c62b84131b0a18dc318863f06d2092c12889bf0e72001c24584990112016c53f80a704da09cc109811f024e13341a18c9305ee0d540214047808e0fcc1c883810b8e0cfc5e88be1013202441388213018601fc5664047990a32240108c5d004a002c03781c701d62c241948319002a18dc0c3824b1dea3bcc128800707e6011c1a788d50c09011e6428c890042317450a8c7d004a002c03781c701d62c241f9832906320d5c77981e31b0a1ce400a86370c6212641b48187048e122c1258ef504a231fc5d180f90ed616243e084cd192606942498809018a1ed4020400ba18e01147f18cab004a001c78d800b190a32240108c5d1eb611546c28a1518fa1ce44df80150c76320c345903509320da448f81870c7e091c59a80eb20ea034c134825b04c6099463f8f2f186a158c4da86fb18d6288c05e88d320962e340198a190ed627140d185890702034408e90db008e202200ac369048e3214012848b093202d46438015190e285463e8777004a0ca400381c913ae01cc28f8775138a279200ac015014a134c1c6847a802b00540768ef51de6285463e884d190a32240108c511906214c62b841318ba02d4643818706d2091c01280eb0652001c1c88381025e03bc5e58bc517fe071c0e286f30c161efc1ab8244802b0da405a8015190a32240108c5d190e061c123802501d62e3401980ef08820e043d3811d0ed6162200acc851912008462e8c87004a03ac50a8c7d01e6321464480211b0a317450a8c7d016a321c0c38369004a03ac24c8ef5002a005c22086a11432320407880ff0fde1fb440b80c104b620e2079c0ef001a071c0e2830b0c1631fc1348357186a1ed407e40ef804a3214075893b138a03ba076c025190a32240108c5d1dea3bcc50a8c7d109a3144641885318ae104c6c28369016a321c1238bd117c231ac51180bd171a2d1c07680f318fe03e43b58c7f142a31f43bb80b5190e061c1b4824702d63214644802501d61ce4003849906721f0425d849101862b3417782730ffa045c371826515520e4406287a681f30e9c1cd85f481e7061c0128c8501d6092c77a8ef304a20ca4003825b0aee0d3c3ee860505620acc276814c817b00940108c8918d61d945158a1518fa28a41bc8d8517462dd205acc85191200940758a1518fa3bd4779884d10a60ca40038021017a02d4641896501f202d46418965017a082c642802501d600840e48057007204c40108025190a03ac50a8c7d00ae07246418c890e720ca40038ef311260f641eb8265013204143cf82a5054e23d46298c5903ce01fc07985c717a231ac04880c305621f22098c10f194231e207ccb8318ba314462b8d851a16104c07c82ab025e28a451583791a1903e66428c89004236145c18c8312ca00940758a1518fa0ca47798131190a32240108d85142a31f44b28b831a160094194800704b603e41528c810e1e343a098cc7f186a04544da85c703c22122097cc8313ce171c68786f303c20a94095cc8f04d21d0463f41158e1e28a45158c8106f203c2087cc83190a322401280eb142a31f41948c7f186a02c412285b3154e1b7c13589b8816b02f401280b300ba00840128c8501d6015c0e48c8916c6317405a40d9804a321407584d30b6502d6217801318fe224c61a80b480bb3214644802501d6285463e80211706361406581c70fde12fc02e40cb990a32240108d8518ba00940758a1518fa3bd40288c8f0c1609a463f8357186a03f405a8815103215ca05ec369048e321464480251812356464184d3085604aa043ca930abd011e24c82470af61a7c1834013804a004c0824045808a009401080471912014662e883a808f02dc0124045804a02dc0e38c89004a008462e8c8501d62c242f78c788087056c0b082fa804b322400e8a1518fa1ce477a8ef30466000c63b8141003e002401a8a15004a0f040288c78804302f40218c8915a20082021c01d00061f52010ca1518fa008464280eb191202f408c89370ee10106003809904e22fd41568c7f01860bbc61a87c6804332240e4802118f2037c478884918fd00866428a1518fa1ddc0218c87004201040e48007064e092c77a8ef304a21ce424c80eb18ce0c7c1ab8045190e32240e480070a4233a40d08047190e14840e48007064e1a441ca8072808f31fc61a810f0f9a18fc17787fc808b011463f82e3069e03944498120808b321c0c38c8903920c9c065810f15ae18fc04340438042225405e4021991201040108c81142a31f40e48007064e092c77a8ef304a231ac64280eb063e01b40218c3518fe0d3c09880f9190d010e50a8c7d0eee07241938041017a3214075831f06ae31ac036879d0042320477a8ef304a226fc36a8ad7008602f436a8ac51911010e643816f087a268c02184d906d201cc318834318fe1ed407e4043808a2d3c4a840418042320450a8c7d0eee26fc05e826304ca32240208c8511260bf463c40419912096c63f8c3502322b5c13481c9064e04543c38c870c7e010c0c3816f0b5a01cc023804506d2268c1c88b4f0ccd008605e802102322b44644402181b2008405e824b1dea3bcc12881c9000e0c9c64280eb18ce0f3c2778041025e31fc1a781310a2e321a098c187087a)) (q (ReplayFast.packedGroup 6 0x21dc63f886118fa00f40b88c810ce2016a01ec05d18ba015c6438abd181215c430a8c7f190a03ac43085b318fa109c4b287d3176e003c59386b50eaa23ac616803d117101766428c79065e0aac62e805706520f3c1eb83c707b232044e285990ce231f43e9805b00ba32043388057035a06ac3dc8c7f01ca25c202ec05d18fe1be461a87b505ce08f403b81250bba0fdc29880fd1002287a02ec0e512e1016e47d857e80af00740a1800280ab000c0038c8704ca2792023cc87030e06ec0e38d41134e237c63e8ba3190a000c3b583f309761d9406b85910f4d01163f5806480730ca400f4025807e2efa011cc7d18fe1ea4146402180060cdc03940198be63222007ca23003a32140078265008631e2007c00f008a32044d18a291456008463e8379175617fc5c5800f008a32045148a2b004231f41bc8c6b1446007464280eb1346309462b8c51175617fc7fb80391eb6001c78d8edf01a641d4825800b1d9a011c5b28fe30bc21cf45218b7f0e7e01ac64390c70df60094690880d00ae096c63f8f2f00aa1dac4ab8e5f0e52299c81a80610046287400c80d480af28a4515800f004231f41bc804519022eac6358a23003a00e45218c87190a03ac4d18c2517c22f4456885ff171a0ca4633831908460d5c63c83af07fe08dc1a38355057e031406b82b71011011e64280eb1a7602dc1e28422808b288c00e8c8501d61c3c1e8800f004200e41e589c5061602644178c7880870264417403998fa288c00e8c85007216a4387403998ba28a45158c7d06f214cc64040218042288c00e8d77190a03ac490858b18fd0096640873d1fee3f8c8258d21013a02ec24f85528043288c00e8ac318f1003e6428a23003a003c07583ff18f1004e511801d190a03ac1ff8c78801f288c00e8c8501d60ca41ec83d7138a003c6438013144600740078c8718d6296c010861b19010086511801d190a0f641eb89c501d60ca418a81db011631e2009cc7d0fb2344463f8877186a317456286d4801f167c0108c8507b20f5c511801d05fe31ac52d8c81145628a4474800f0025008663e8a23003a044c63c401387b20f5c4e2832901d60c7c17f8013175a0d5c61a88770f6a31e41a8834d0211004e63f878518f1003e511801d18d60aac52d8c810f3a281c4af820b03f2083464280eb133a1f045538d01135a05ba005c021004a285463e8c851912002c08080130086320c04a804717ba2f2402b8045112600e40078521190d011650a8c7d001604040218013004a00846428c89008e31ac52d8045000e3bcc5308c8317ba2f2402b8c81013e0014075824b1dea094419484990b6612ec55384f70242044409440578312061c34b4047942a31f40058101190a02540218c8300262984644802501d6011c0c4818702f6321c4498c09158a16cc5538122808f285463e800b02023214010802501d6004c02b81c9013e32241948007167631fc05880470c7e0a8c1798b02808f32146448025000e285463e800b02022cec63f8c35004203ac00980571369003e50a8c7d002607240128329190a03ac01080070016040459d8c7f0162322461a8057013e098c00782ad03420bcc3e64043942a31f40098c85052e0094269800b020203ac1258ef51de609442158729012a16cc03684f71126324c31980b28027321401280eb002632144ce8728802701140128007190a32240108d8518ae314450a8c7d0016040404f8a6101d60ca47798c8312be004c0e381c303c2077c59d8c7f186a042c0218c8312be315c6288ef51de62134429863f17922ffc53d855f0de6049c50880cf1059010e0218083010d010e2e38be118d6288c04a80930746005463e8101013e29840028c850932321c088876b0f82020426d84cd0cb6019a009ca1518fa002c53080451906257c0128007190a32240108c5d1b0a315c62887770202027c0758ef51de6213442989bf065201440098c8f04d2098c63f8c35002a321c0c38043191232146c28c7d18d628a4515837914321d945d1876b19022dd419c84d9171a02ba021c9b50e8218fc2af86f314f6284441680db0b5d00566448b8318121e4c5148a2b022a0de44e880f11901002e6428c89004a03ac50a8c7d00423bd400a863f0016321c0218c5d1b0a011c641896500b63bd47798a1518fa21346428c890042010c6288c5710a6011c64184130016321c4b28b831b0a005431f802501d60ca43f781c303c222fc2e38c8117a22f8463581150de20aac4e886e30bfe039434d824480b701443058013191e09a4131835718fe043c61a89d101fa320440a88be808f002c64380431706005431f805d0386032a021cc850086328463c404398fe285463e802103923214012804300de23d40758057191230d43da80fc808732141318265112603641328c8504c6224c12d8021004a03ac02b81c90016321c00a863f19062594087400b802a0da41238c85142a31f43bb80250c76320c00581c913ae16b4021825b04c609944e288930eea0e043b14043804a002c0e4802100a23222005c0150c76320c31f8c85191200940758a1518fa3bd4779884d10a60ca40108c5d18a2315c209800b12ca2e0c05e89f50b8e1bcc0f0812b00a1002e77a8ef3142a31f44268c851912008462880150c76320c4298c570826361462e863f06d2091c105802501d61ce419480070016) (ReplayFast.packedGroup 6 0x60014642825b0002001c0058bcd18f900060008007990a001463c8ca0800b31e40038005001631f2003c0050002000c56140058006003464280050b32005c0034005801a321400281db000f000c06f84f900e20fcc0038607138a069a003ca9b0005001600180df00e23214007800d0006001402a82fe800b000c63e80df0012001c1948c7f013a072404880b1000a000c06f81c900e22714028400580621e1c36a8c870c7e2b5c0c38005101601da006c003002a077464283d90032321400a812d017e10fc0018015190a077409680bf18fe00340088013001e002404e8031190e01544eb401981ba04340134015990a003c27c80151902000c63f800d0022004c0ee80df00120ca404e8a49190e275c02a8a6b0f4a31f41ab806f0e0e014a00ac00307b22ae2009c00304d214a4052400f8006320c06f80ba80130024641800e8013000c0bb8c78800b07240104003803e32140028c7914d603ec0014005803e002464283c7000a31e402b8c83099e261a002cc8500ae10ac641400398f2321407a84fb0006007c00e8091183201f46414001801631f40648f1b013e00d4050801f002606d40d7800102f226a482589ff000a10fc044808118fe3cc445783ad007232047fc808b0ca2006407b8957030e228400a854504ba0fc486d848715ee3f8c22e844b1a4241d481a891f003603240c285350119006e00d90c700ba06ca00dc74b12ce00ea00cc01f190a017c4a14015801631f400f8045002a2092009c00b18fa00640d580a1000a01ac00980968033002c63e80a1073210fc00c882517062e2c64380b517f227fc04a8b6f18fe3204642801f001631f4064833718f203841ac83a909f6088434283e7020e01e200cc43f08a2179468d835f134632046428b5913560aac0058c7d0142007c4ff8019011e31fc36a80e500be198c1f984f5067e23141ce80b9197a016401b4015803e2e345c580248027028400c80848017002c63f801504b6004a00ac329003d004e04c800b18fe007c57c8c788017007c05089ff190a03ac0058329013a005449b83190026019c00789b5163218fc0114013814227fc0058015003e3214075893706520c6404e8013003606ac035802f136a18fc011401b8026002c05089ff003e32140758329002a0c641ab8937016e014404e8bf917461b94643800f136a18fc00d4023990e0d5c05089ff016e007c028801b814e011c15a80928027002c00f8c8501d624dc5fc8ba300ca346c3728c87030e002c00f80a113fe00540288bf91746188c0e181c700b6019405b8c8501d624dc194831906ae26144d980130f6a0fcc3938023038e070c1f9801f065202840008859134e02b46408029003600fc034402980823222011c06d0da6320463c804301650056005801f190a03ac5fc8ba3126e1dba009c76b1909002e0058c8509f231e2005c0a31902007c05089ff17f2046464280eb002600f4131826504d20ca404e87b5002a01cc4d18c87030e002c0dd89c10aca081419a807480172e8c3da80a113fe02745fc80a31902007c0398c8504c609a40758265002a321c011800f136a268c194804d17f202844ff8c85013a098c134801f01d609940558015218e41d40518c810e7a3fdc7ad8fe3000e3c6c0398ecd16ca0eac1b18455106a002c76f85e104b6022472f8a6700c228744be86fb11a20db404d880d1e5e1eb463c8ba30f6a321c0118187001e26d431f8329005a00a401580af0066182c058890300f616d42db868906aa01bc07e850b0106030c3b0804f015211b417580490095013619f80c70882035c1b780870162350403f40499a5e0122011c1871902007c05589a3190a03ac132825b04d20ca405084bb12d211044e289a70402039c01980b100c6008c02640ab990a03ac51688da8147321427a8c85003e099413189d1097611044e28c79157101a603187c50142007c12781eb171a2dd432b820f18f22544214803f028a01a204bc097001e02ac051888b18fd02ae00183370376256c63c4097990602ac0504049a09632042ef809720a6012205dcbcf190902de00f8bcd190902d600f8b8d1706213a050cc79003e05dc641405d80ba2e0c05088f70276006203acbd900ea002200ac015003d01163f08044815b038c05640b394323212025c04b01d102ae0558002815f0ca44dd40a7800e1ff2041c3791a8202c404140a59666319a04fcee10192150201acee101923c6c0694007800e00d2002c005191101560028c88808f322402a81c3008d003e0078c8880a30144644409d986a3222042c085191102662d38c88812b23e46444093861e3222048c58d1911022e2598c88811319c464440878b023222041cbc7191102065928c8880ff2ce4644407796063222039c61f191101be2f58c8880db16ec644406b94563222033c8791911019643d8c8880bb2b14644405b97c2322201ecc511911004e62b8c88800b001462e87e10026268c61240139902015c409800513fe31fc5688c5d065232141bf85a718fa229c47081d30205001602b8c850026001436d8c80802731f443089ff18fd00163e98c5d00ba00f4009805b072a32141978057000e046c2d9817109ea31fc37c8c35125a1ed40618ba3043610540bf8063000a31e409c893f0612033202dc057190a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004002000000000004000000004040000008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004002000000000004000000004040000008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004002000000000004000000004040000008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 114, 122, 158, 205, 218, 231, 235] 0x88004002000000000004000000004040000008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
