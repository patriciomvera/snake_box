import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe619c31823) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe7dc8250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1318b2)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6604c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf75e725a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc32863)) (.fork (leaf 0x16224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x116a2b)) (.fork (leaf 0x1ca19422825) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea1d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21a432849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe37a)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec568ab)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x115623444)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1a432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c5b877)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeb5cf252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee19c1b827)) (.fork (leaf 0x19226444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0xd219c32829) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfb5ef25c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0xde1a433847) (leaf 0x128649276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbcd722e2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x114a27)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021fc3d83f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3546685d)) (.fork (leaf 0xca18c22825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439835) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe95cb252)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106605262)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc2d7e23c)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x79072)) (.fork (leaf 0x1021e43a839) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf95eb25a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c436851) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b434)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce394718c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x126645274))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb9d6c236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c460881)) (.fork (leaf 0xf21dc33857) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf15db256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12266)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21e434865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1021f43a83d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe3dc037e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11762726c)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ca1a432825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5d64234)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110a1f)) (.fork (leaf 0xf21d42a835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xed5d3254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1b435865) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x13623c45883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x109e0c416)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12620c09803)) (.fork (leaf 0xfe1ec3986b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c4e89b)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x114621440)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5602c)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xee1cc2b853)) (.fork (leaf 0x11518f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043c861) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe3fa)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31843) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x129822)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd0d9a244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04262)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11e80c)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6a054)) (.fork (leaf 0x1021e43b859) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021c437869) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc35863)) (.fork (leaf 0x1a22c448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x110e1a432)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c728e3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb8d6a236)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e478881)) (.fork (leaf 0xf21dc39857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1338b6)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a432849) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x104a07) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf37c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1368bc)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 4 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xb4d62234)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12a8a4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xe21b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x11e23445883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10960b414)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea39462865)) (.fork (leaf 0xe21a433849) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722644a889) (leaf 0x63e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4778ed)) (.fork (leaf 0xfe1bc3582f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x10d18f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10e615266)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61b43584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac678cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1a432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea5cd252)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd259d338)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239462865)) (.fork (leaf 0xf21a433865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc357f2fc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1021e434839) (leaf 0x14c868))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12e8ac)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0x1021c434831) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b846))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbbd702de)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0xfe1dc39857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf25dd256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21bc2782f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1ac2684b)) (.fork (leaf 0x10f18d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc29833) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe45c1380)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ca1b432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb6d66234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1942a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1b43584d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x19a2744888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d418)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61dc39833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe25bd24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x114e22442)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbfd782ee)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5b036)) (.fork (leaf 0xee19c2b837) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xde19c2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238440861)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10fe18268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61b43582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xced96242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x20220438841) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe75c7250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1c61cc33863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe7dc838e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x140850))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122894)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc157b2f4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12681c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8569236)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023f478881)) (.fork (leaf 0xf21dc39867) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744680d) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x133836)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21c434865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc8589310)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x10317b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc29833) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf24e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13683c)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12a824)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123896)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1922a444809) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da39452865)) (.fork (leaf 0x1d21a433865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc4d82302)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1ec3986b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef3dc)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1a433827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1161ef)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14426)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d61b435863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1025fd260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe5dc4250)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac668cb)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d439865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61ac2582b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1941a825)) (.fork (leaf 0x13224444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc357f23c)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021e434859) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e82c)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e638c59873)) (.fork (leaf 0x1021c434851) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x111e1c268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba56d236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20238460881)) (.fork (leaf 0xfe1dc39867) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf1ddc256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xa213c2684b)) (.fork (leaf 0x10e18d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d21a432849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021f43685d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xda19422825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeddd4254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44688b) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10a60d264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc6d8623e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14620c11803)) (.fork (leaf 0xfe1ec3985b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf225c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12789e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x114e2226a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbf57723a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5702e)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1348b8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb155b2b4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf21d439865) (leaf 0x14785e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1298a2)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd159b244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1422741081d)) (.fork (leaf 0x18624c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11e88c)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x73066)) (.fork (leaf 0x1021e43b839) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf8dea25a)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c437851) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11161b268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb956b236)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e460881)) (.fork (leaf 0xf21dc39837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xde19c27847)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a432829) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1021f43d83d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x116e2626c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10413f) (leaf 0xb5563234)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0xf21d432835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43584d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1cc1a833)) (.fork (leaf 0x13623445883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31452865)) (.fork (leaf 0xe21a433829) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11f88e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf03de)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61d439853) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2ec4e89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11462126a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x11018f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf61b43582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x102dfe260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61cc29833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe65c5388)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1a432825) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde19c17827)) (.fork (leaf 0x15226444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1328b4)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xd219c32849) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc3d802fe)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1021e42c839) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfadee25c)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021c428831) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13583a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbc5712e0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1101ef)) (.fork (leaf 0xfe1bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xde1ac2784b)) (.fork (leaf 0x19e27c4780f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde13c1780f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ca1b432825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea1d432855) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xba15426845)) (.fork (leaf 0x19a2b44888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758730c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12222408809)) (.fork (leaf 0xf61cc3585b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11562326a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d8aa)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdd5b324a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd219c32863)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcf597242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x131832)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x353a1b6c1930a090dae4a0873b13e21ce21b4cda303b236921b3c88f0e2e18e443e43578d1a1a2c0cf4353861e233a1a6c9410ee6225439e4321920a25520e7c149039e0c8219bc715066d05f60be893a86931dc43b9895486430c8449e433d9292064c19e4345843a221219fc93f0c721b1219ec5110a010ce622189a908890cde3cb88130fdd0cd649e868312121a72199c79f033d0cc638b887c85870b0c4a143218d060c82197c4fd12910cae2f18934864f0a0413d818c864b10942168099089e0682191c93b028a12cc11742f385160bca190c93d12161a7218fc14508790c764a4867d063723ac46843198cbe199417a4317836a184c31a860c862b05dc49d4313801222ac480891c861f20fc420819e86031dd43b781a285ff0f9c28242fd8a6613e217dc80f102a255217ac7d105e90be63fb87f112a90bde187831103190bd63ea81a285e70a140c642f181fe04040d042ef89f20ba6186830b03190b9e16482cf03410b966e28dd4846308c460d42e18462306216fc231182d0b661188c14856708c460941ed83da2cea157c1ed16710a9e0f68b3684f307b459a427783da2cca0f7c1ef165909d60f78b2a84e707bc594427183de2c9a137c1ef164907d60fa8b1084db07d4587426b83ea2c32134c1f51615099e0fa8b0884cb002c5804261844e2aaa128c2271551093e1138aa6849b089c552424982ae2a2210fc21f14f1091e10f8a7684430884535422b844229a20ffca5b045607fc526424584562922120c92f0b4d08fe49b808f079e03c211dc307031908e64a184b1046f097c15d423381ea24da118cc0f00023042117c173127508a649b80f1004a03da111c8a5127601244a1421d908621140cf421b95022a0c106c5cb1289024e2e98093127907d658281b5160d07be5908b23029324ec0a441ed965e072c59841eb8bca24fa075caf115de2b0c4c38ac481cb2b640728ada8017002c5758ad915b605640058219044e2bac0758a9b15562aec005822702ae2bac0758aed15a22b4c5618ac5156e2aa41178a9882b3261455740eb95b62b64548897d1525002e11880eb044e2ab410c8a9f04462a3c10f8a7f02b207b40f781f5041a07ac0058dd31ba2283a005c00b143907ae0f58a2a841b086c51a41f5841a290a0f7c1f514a507b60f68a6282b3087453840eb844e08640ab821f04422afc5608aaf15562a6c54e8a9115262a2c53c8a6b01d607fc0f78a4b149a291c51d8159147103ae52d8a5514ae03ac1144231844e08640ab8ad515ae2b0c562822d15762aac54e822f95122a044ba8a82845b2b145618983155d08ae1158a37035e28e2115c1ef147508a62fe8936844f2a840de8aa28433055c1118a8c82af089c114821903fe07bc52e8a5f14ae292c5268a471476055c51c4229844229b2113c21f14f5088e1118221043a29ba111c21f14f90886532800314cd087e53981b314e908760f6821914c107b60fa81ed14a107d610681f51481083610d820d1465086e10d821d1ba2373c506421d8016286a10dc1eb145108660f681ff149d07b60fa81ed147d07d610681f51461083610682191b9e3734505421980162862106c1eb144d07fe0f681ef147907b60fa81ed145d07d60fa81ff1b9a372c50441ff8016285a0fac1eb144907be0f68a2d03de07d46e48dc7140907d60058a1283df07ac51041ed83da07bc6e58dc9140d07be0058a1483db288c0f5c931143d002e4968a10801300244e6800a83bb00244e5800a83b300244e4800a83a300244e3800a839b00244de800a800f00244ce800a800b00144b28006839700144b18006837b00144b08006800700144af8006800300044ae8002836b00044ad8002836700044ac8002835f00044ab8002834724cc4978950834324c4496894e833f24bc499894c831b24b4498894a8313002c4908008830f22e40054185916e002a0c0c8b5001505c6388800682df18c400341678c56001a0afc5d7000d05762e0800682b716fc00341598b2e000a0abc5950005055600385930009054e003859100090546003858f0009053e003858d00090536003858b0009052e00185890001051e0018587000104de0018585000104a600185830001049600185810001048e001857f00010486004857d0015047e004857b001504762b88008823715ac00441198a9e0022089c54d001104362a580088213151c00440ef89960022076c3df001103a61ee800881c309dc00240d584e60012069c271000903461378004819709b400240c784d60012062c2690009030e13380048183099400240bf84660002053c231000102961178000814708b400040a18456000204fc227000102760ae80048137056c002409982ae001204bc155000902560a88004810f053c002407d829a001203cc121000101de08d800080eb029c0024071814a0012037c0a300090196050800480c3027c002405f813a001202ec09b0009016e04c800480b3025c0024057812a001202ac0610009014e02f800480a30174002404f80b20012015c057000900a602a8004804f014c002402580a20012011c04f000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x6d40b0813f024d12a66698cd508c612a20eec0010e4a1c0c37541b383ba246a033c1b300da019a198c88f066111c6298847088e700042394573836602ac0448066876b06d41da44218366108211ac001047a0fa411a4215842608522b8c05900e20d722b7c36312f60d72280c9dd0fdd13f64a48501137613f2049c09301f102a60de80a88adb14044a444f989f22522281c503129115ae352893c8ad31a8449e45678d4624f22a8c69f1279153e32d89388a9b0004375454b83a222ea0ecc1d9122915263b189428a8f07742b640db81b624d22a2c7bf12890c4e40c83128a87000411a4541839a208a291c7431281147e3a089408a3b1db44a14519836a049a28ac1b300cd037e06f893481af035c49a40d981b224d206ec0dd12690aa61548940805b06bc016417982f224ea0bac1751275018e0018062844b06d430641d783ae24f20eac1d51279001e003822483b7076c49e42bd857a250a289c6591271143e329893889ff1cec4a044fb83ba246a273c73f12810b16162894285770aec4a144e191aa2522004c00912391376467894889b71b1449f44c991ae252222cc8d312911156468894881e703cc49b40f181e224da135c4fb1291093e00485768443115422c8952806b00d44a085a512710566135815915f22bec5788aef01d6093c0ac8af901d62bbc5788afb0c062b6c56f8ac9044207ac557424f926a041c49b8ad915be2b2411085ed155d0566264824f15b62b640ac824f15b2137426484db04422b2c558824d02e6086c123822b093e09145228969148d13761278ad9099224d45628ac909b608820accac31592056411044db81622aba26cc28f052a0632269c94912121a0c23044d18a7a051407d40b7817602dc0c644cf926e082c02180f0899b0fcc0c640f781ee24da24fc49f14b1093e1278ae287a30f446cc44cb87a2365a264c24f15c9086e10d8a8482e705cc54a44c7927a023c1058176898b1cf44a044c3910e223418a41c78386262c0e342d199060b4464244c197721ac45dd44b999a61f5c66a44b597ea084c5f944ad978e2f245dc8bbb175a266c5d244ab99061ddc64244a98fb22552251c69d127912864a4887311a111c612f84468563051422242ad92820ac44b382ac86ff24f40ed8177088a016c203404b809616bc49b42fd911611a2160c30108e2068a0bdc17b127509963e987cf12a9094617e89488493090c2278428845b24d406f896701b5089e31a863d033d084e49f8227042624ea113c6dd126d08661bf894883eb04c40e041ef8582250a0f6c63f0c82067a0abc3ef0936109207dc4bd087503963c68789033d038e49b823312f603ea05ecc8305ba3212005c4a1094607b40f7821f163e07d412882490016055c10c822716022bbc5818aaf045a038c5578af115de2a0454180bd0bea24d2071ca89153a03945578af115de2a4454980e30bf224da072caab15322aa455e8ad101ca2b9a124c249156e09940758acc84a30994075825115a22ba40058b02894711dc5a444a196962d6a136c477168d087e13684a1049e2ba410f825115a5128657f824f15c62b6456d8afd15e22624577424f843e2b3c566822d044307fc559421f83fe092455c41ff849e1284251821f0442127c0ff44a384362a1a250c173152d127e250849f126e29542d78a568943250c49d8a57009a295224fca550096295a24bcc01000e300a244cc3b000a30f2241cc490e66312a240c481126e34241ea8d068903341c1c08d0888ff35a42068d6a87a30f446ca85131b250f461e8894888f736d40ee8db684c336f40048dbe84a3092455e826102e6086454d424984a211ec10d824888f705cc54c421b9502086c49a807b150511de59e893f0c862cfa0e9cc2f04c630b20bbc1d3127905ce5488091152501f649d817300fa05da239c259051e08d2238c6f70e8511be402880312a911ae000828308d511b6446887a88d708f411a4469910227d443d42eb85d61ddc4a042ed87ce114c22042e385da0b8c0d0446399a633543ee894488c3252446789f711a908ee181823a88bf13fc4a4445d9292241c41b88ce818b0d64062835e8877097c21e4439905e20c40cf44378caa24e221ac943079e011415d4433831e06440c6443181b61b3c49c44218322019a025c04b1275101e2278451034110162038405031910763be878103450aae17382aa8837011c16044198f76251220bc1e5034110563ed87df0345104e444871d10f507060e08971038910362518891128102e649b808b017203da204c257089e0fb6223898f08810f8e408881912a90f8612b837706b50db629a836c87bf199c332895487bb24ec4a18385096e0dd415d8173018601f40d043338f420cca1edc6810cfe0f6638d819e87a3364c6ca88ed12890f1635d8954878320ec41c819e857f0afc4a143bf96e62e12190cbb903d22eea07cc0f9126d00be0178320877b1f044a24321865624fa18ac8fd064105f649d817d131e0c521dac6150c190ece6be81d11afd0ec649b820b01f50ebe07d893681eb23f44828348812724dc4bc80f48123024404989368757329c65d43a59a26073468a43839b3e0e0a1c4c3f909f10e1e353893c870b250c25b82be86d30da46d4438386d2369a1c0c81f07a2250a1bfc503132e13e219ec9490a660cf21bac93b096e0c521b7cd4d08a6)) (q (ReplayFast.packedGroup 6 0xb9231bc63712891abe6d982608d5b087c0ac46a980b2015c06d46a784be12c421e403b807600bc01644bf897e12cc43e43b987720e82352c909106e2362351c4bf0966220a083caf1020e2bba18bc19f0782188418b46a1905a236234fc9491216116234ec90b0a7e0d8a01cc02f007200b234dc4b30925046e21384250236189234bc9411122131234ac25b0a851a3e20383388d1310f422282570136068231ac941060218d228fc51f0a450b4e16981a0810314cc2824069810201a2343c49512a519f6376854c8cf32db40c58b6e8cdf04ec228833884372ee435c8bba83ff2d7413440eb83fe03ac10d466d806a168406b466b98c231da331cb6d0cc62dba333ccd306fa335228ec51d1285199622089a70889197e6978d408cbb14fc29884588cb72e3c5cb46598a22141232bc7750c21195607c80c505e1194e08089368ca3089c307464f90861902324cbb90d7a2eea20accd3082a33520b3c56702ce128a323c88f10f5057e1de815f0831190e12e843c8c831bbc2a6463d897e24ea31dc083015105d601e81748c6f30741258c1e8c4b1134312460f8c1e0892316c6a90c5918d60d182c10dee147e4e9851e8c6309741f6462f8976093a316c6af12a918ae6658ce080d301a428a415d8a1e05742894629910e22344aa451d8e16229428e46279ae612fc6ba46258896254a311c6ad034518565cb8bac8c2325042cf860d911e139e26289eb09cd182e4a085a1113213fa253c4a70925182649e853d028a131a303c5310a7e1372004c8a9001118164a48535043116f618086b70b7918060cc81970b8117f61e380af074117e631b8633033d17de1f583e9031917d64238949080517960a08518811b0c1c059808c876b18cc1da45d9905220ac0cf45d78de21532160c2c1128117561c389df0acd173e41485ce8ba706342198126841b083449a45d18c72222c44245cf8dea0772266c3f10999172e12e8542833706740cd818c827f04fc28c43ff88020ffc0c644218c72223c234408d811a01b421042fd8c720bf22e3c94911ce20b422a45c58062058c01645c3901225122e0c297053206322dfc833106a067a2dec3490d660c022c4c7010a99161e3fd89448497092c37e89408b0b338c6638ca91965160e4a287f5083114a62268529088d16066968d42854f348c67f82a68aff3364675457d995e330a2bdcc89193d15e662e8c72892f317463c4483892e120a2bbcbbf17a515965df8bd8896b11dc5d4449f97262ea2244cb93175d0f461e88b8485672d445b3426784ce2d82134cb5116c109160e9858919d9074e0e9858719b5074e0e985851989074e0e985831961074e0e985811941074e0e984b51915074e0e9848918e9074e0e9824504d20acc61241d383a6317a122c49f048a15fc5f5449f88fe15f45ea447f88f615ec5e0447b88ee15e45d5447788ee15dc5ca447787a2127c5c343d184ee11dc5ba427784ce09dc5b1426784de099c5a941cf8122084c0e742af923222ba10bc565042d07fe0ff82ae843707fc56f821b08fe2bda137c1ff04de11ec57043b387660f422c5c58b07a116ee6a48d5a8b73352c6ac45b79a9235622dacd291a7116ce6948d368b6333dc16f45af999e339a2d5ccd119c916a66678ce48b4f329c65e45a598fe32522d1cc81192916766408c968b3309e4634423197be08c22cbcbe1046116565db8bca8b272ed45e54591976e2f322c7cb8d173d002e0058b7c855f2b7c13741ff855e07fc55a42af95622b2a130cdad04c109d66d5826084db36b46d8422b9b5636c20acc15916d1002e0ac800b16d5087e1158b5482b3163c13682af04ea056410f8b1c8b1f08ac5ac458d84562d5a130cdaf04c10da66d0836887a3363c1e844cb9b16132a1d9cd670765162e6b283b285c3358c17044819ac20b8216fcd0505bd0b6668182d8874b34041d284811a190e961d28d188b13335c2c3ccc10b0b32b42c1cc9d0b03321c25acc710913074c62d4279985609e2139cc2904e509c661382708907308c13441d38566120c2448c2103a630c2244c489187d120e2418c4c84632fc4118424d97de0932123cbed048d125e5f48244856715fc159849717ce12d45fb4497892e30122bfcbd10afb2ef42bdcba70af32e442bbcb83093f2dc423bcb5f04ef099c5a7426f95ea086a133c47f08ee09dc1378b1715e6099a23bc477168111fe56e847b95622b1a0b9ca4702e50b96522817284c30b94130847b1b7509861308dc285cb0b9423f847b1b7111fe1308dc087670ecc6bd847f1ae10ece1d98d8485c30b846bc847f1add0b861d98d8285bf0b7c2408d1085bf0e9468e42d985b2120468742d9874a346a153c2a70902342a153c3a51a2d09e613c82a703a630e2153c489188d09e62418c5484e709cc13c81d3186d09e62448c4484e7120c629427184e209cc0e98c3484e71224621427189063142134c26904e2074c619427189123102134c483189d08c61188269096a2ffa134c49718190936170824d096a2ff2126c4971815091e16f8247096a2fea123c4971811091616c8245096a2fe2122c497180d08ae11582a702b22c6c139422b88ee2d1210dc21b04f209c41348b18843711dc5a14173849a05cc10d82470456091424f45758b4600d449a43d599fa33ec3fd894487030e041ea893685df252429882ee824f) (ReplayFast.packedGroup 6 0x1b243688954901300140d1480380be1df2400c15709361ffe04c842c8c7701cc31d47fd828a1cda0e1c08303851fe649e81e3027a075a3f9cc83083a32123f4c943097a012415d43d787ae0b2a3f2c93501fe1df239ec3b70e791a9631082248ceb19d435247e3897a1f223f0c08f078e0d623eecbe5040a2f8a0acc15916ba2d923ebcc9b19321e3c4a247d187420ea41d189528f9724e4365804c8553250424d823d05511f26299831e8f8f179c2f4819e8f87250c02483c905751f0644189e310f108a649b83c7045103ee07d84bd04be26fc21f47bf99963514670879d0e751ef637780e50a991eee66e8cdf097232fc2be47b98f1625123dbcd5105c117863c585e08dc32ee40fc8bba8bc3239c2644595929214443af44038a62100c07d45918b2a16445dc8bbb17622e944cd8ba28b6b003c00a823b04b20f0c1ac44c9929211544f484c88b67179c2f4821c85bf0b7c2da427185be16ca123c24704e105660ac8b7a8b6b17842da43a58bc234d213cc3a519b233c2122c2a70c6e05cc313824484e709cc31b827918d51b561398c6687bb09cc63243a5874a1b8216cccf505b1081649c82050daa24d202ac05507b91a5600986948f6b0f3c2ee89368e4b1e2c392424b8dea092a1bcc379127d190638986408c9f1c7432745e58936103449c863908d1171614585c4856314cc158431782960c5a273c77905c61dec2d843fd87fa1792235c4e712810fa61f4830304ba11aa33bc6770c2618cc11245cf8f12173a159c58d05651ece398872f033d1ec647584588f5f19ec22a47a18df625023ceccf305b10c764a488450639037649a803101b91e6e10e84dc8d2b0ffc34a469f92921e1c47586750d3d1e563c387948c2f185c112479991ea13ea3cac21d11d619d43954793862e067a1fbc3f507ee06323c6c3c907410c5e09b81250ce60c5a0f5c1eb0bc624fa0f5c9dd126e02c449d8381003e007449a82f1010a1e02058c0b103d624d2305c6fb0c151e0649b80f712d603e21eac3d50b65012e025893a838724dc07b896d075d015e02b805b03851df649a807304591db641288a50ba11dae66e87698dc233bc1d2406580ca01d40e1405f80be01bc0e146818d0219fc0cf416f82de068a31dc01f003a005c20b863a8ecf250c255894085d7320c4d98c8485b70bac16d89428aff15fc1534765926e0f3c02480f88ec71e3c4a243d98e420f623afc94904d626e42b6475d8be217bc1e04117927e275c26d41118c4a044408b84068eb703540d04061837e01840e24757927a2e8c2608bad17851d46259844313521cd2358c935158a1ac23a5c7f512811d1e10e872f0a9918ee178863a882f078c20b40c7887a031c2224743929214cc0c984fc8e831e543cc819e8443040c082822105e11a1e24c8686895b2f242568ba3175907be4a181ef134a0afa10dc21b0c92068a155c94109360aaa39fc0ab015a063239ec3ad12a51cee2f08d328e73097c2b74737896610f239ac4b30889160e2f885ef033d01ee03d858281e703c44c080f28bcb05842f2472d8be224fa395c90b11b10d761af89a506b90e161e7894286eb01241c24055928624ec02084b7057e01541ba420d807e024a03dc07b04191c9633d88eb11b11bf637e893a8e331a0c48488d88e23000c1bb81a08557250413f82aa84971bbc125815712811c3e01f80f88e1b050421e470980661aca0edc7070a9901de27584f100ed075e49e81db12f2075a0bcc93b02f225ac0bd46eb825a10922ebc71b0bad01de384807700f21baa384c70902c224ea384c12d0a311c1644788848047008c071404f809e008c0bc46ff806606822f9c5e30be6194c06f46fd807a082c11746f98bd624da379c90b0de5194e2f185eb0ca624d2379c6d312791bae00680110dd60ffc28c46f18be20cca2f6c6e7045203140d040b1816217b449b46ed98da250c6468c8f095631642bc46eb828224ea374c90909b91b9e49b80ff010a03da253c495094d025e0df809703851b96081810512a51b8e07081a0809b24e430d888b0a1d012e026804b12850d4e4a4890906a51ac6075826f020e2b62040c51101010e2e2c3838107161fba2d8c1cb03450f561ea85b0854f1ac41ea82a6874b0f541d2458d8c4e1632241c637090509c631b827088ff189c0b9847f17b109ce31b82728b3318dc2cc421f8c4e087a0acc62702b112d63138173096911ee313817308f5099e0b9862704cd163e0b9862708fe2f4a1e8c62702e60f4213bc62702e609da137c62702e609ba075c62702e603aa23bc62702e611dc5d7458b8016163a172c2e50b150ece17283b285c30b94170448185ca12022dac6b10b6916ce35885b285b30f5416c42df87aa33e416f46e18d6234922f0c6b11a4d177e2ef85e1033d1b7e12589448a7314e425783cb041e157412746dd8bbe178410e46d382861462366c321178d190638186408d8b24dc05780f686e30dc406881a08d872ee40fe8bba86f31a0c19f437186e20de44a9428985060a240c646078c0e14f4360c6831279180e578860315dd1afe49e853d028a075235bc1730c4e2d741e842cb85960b344a9441980f61062359c93501b225c406e46af85a231dc62b8c608d5b0da426583830d5d002e3138b4b0d5a002a358cd1f0bea3482313cb1302622c52172c627127505ce49c81730aea))) (q (q (ReplayFast.packedGroup 6 0x243601f806286f72e3c5cb848906f5240e6668ce0912f00f42034853878e1ef604787808e8702dc267454587ce14443a14483971e11ec2bb888309050026486800883e71fd442989d50a8907c60f981f105951d1e48586a08e1b0044006870c8e371c6c0a587bc8b2f04a40a3874684e7165c1394231846209ca2ccc5970b310da6118859884db0da4136422b86d208aa2c7c8970b1d22de44b8cb89143225c65b415982b22282126cbdd049922765bc889c8af7064c2bd47c78f8e24fa218c2050861219e2f5893e9053229445b46ab90521aaa2c4c7850b1120ce0c988668d2b003c34a45e18bc22522415c5db127d185e41586168f2302ac419464f8f22193a438c67f105618841da447f88fe21c23ddc7bb1289014603a8050916724dc37288b312a51b1649b86e50d89083649b8101041915ce03685728b17084c119426b8a2209aa03fc2f1046501ae03f806a8907162c24148b18e5221e240bcbc30ac911fe4588816848f11fc123451d90261472480c3bf091123ee3fa871f0fdd00de49b86e70bda038c0d0808b006e0632453cc8f114d23e610984da91eb0bc43c048f3929208743d748f18bea0f9c3d748ef8bde1eca458c8b117851fc63f888110fdd08fe11f8936916313045d2477b81e624da339c8b1126d03ce047820b01e5185e33986168997320c642877b09951bb6292832e85d7229c17586ec91db31dc46f437b90e20c845e1437399a633541b9837b12a518de4a485310c6d045608a81108b632f6c126437d86fa16c2472cb771139238643e89fd10f1235618688d491bf3234453423f841608fa46dc07305cd0d760cb81990319016e02d807506b9235e1c083970fdd150e0cb84ed0a852356045835883ab26540ea48d38d06045a468c3bf1731233e1df849e917b334c66a86670b6115ee29a88bc89cf15e4273857a8fbf318c63b45b18fbe16c2466ccc7119332344538cb2800b1a14002821a90e32e645d18757175a21c2371ccc70ed514565eb824680d701ac28a436386c620f437148c3811e133a2a1c19909d2063412cc2590a8523060768952917b0fdc32c46b183261ac23ddccb5198e1eec65446178c42185a45dc0850f0122e602180ad0b8922de41b88b58c721bd2459c209046511ce239818c8ceb23ac33a48b1811e03ca457c8130e521fba286c203076e1432375c5110dd522ae47a88f112a9217e1688c568a8f0ea42a347dd8af215ea3ebc6ef03b51ede07989368f5f252447587ae8a3304b428c4705860a0e9c2fe46f58e2e1c122c4c6f50b111c462db873b0e211de633381a106ef334c1bb8cd48e2335146978d551a821edc356470399a63354333871108291ade06a835a8d571bd4381854c8d0b2ee40fe8bba8c6f0c1410c4627837a068a293c02f0d55141e669837319a9132e3bc81a282e705cc654447385d211ca1c1c4cb07050a9e4a485070a4e15b2122c52111ce10920e9c7d710be1a1412241738fae217c34287dd054e18dc0b9862703a633aa2d3c68510be1ada2bdc7d70af511fe42f868508fd163e3eb85a687571f5c1d544b590be1a1425a447b90be1a1423d426790be099a2c5c85f0d0a163a1e8c85f0d0a0f4213bc85f04ed03ae42f80ea877f1a141df44778d0a217c23b44ad8d0a162a005c68500162e345d04369895a0da21c1c4ad0705229e3eb8ca291431a145c5489d8d0a2e2244bc7d71949224e290851108a922464a485070a4a140a355c0370059188e3558622826b04d428c46ad895a0ecc356488386422e8a43fc9490432065c1744871978a2e3c24f486f911618e443d486d8a7a1ff2435c63d096621e2434c68510be2d2c1e845658aca091a0bec81b10190146070809d03410096012805102f90f361e6824e8d9b25243c587b0896331b41758c6e895b366c29f8d9c883b2ecc2564301860210744a184b10522097c1e182c486eb0dd44a141fd83fa07e60fc81a08d0b2dfc0ca8b8088bf24f45d28bb10d99065649f8685032a24f2216c949060a14d44a4845f09f110a6216898b0851170e2e1894090cf14d442a48658e763512431c9490a220cbc215812d05d115de2bb8482855725040d080330555218642f893715b6041c13b4741833e1d042a646b18a6a131a093c12d024d09be42f826f0d61217e0588aae902f2e645d6881690af0f7463d47238e3a1c8c0cf485587de157c182865888bf270422f460387de16520f9c2e703e60b2a137c26f01d6180c56d4853928a1fd41de47db86ae24fa386c3ff04be1c3217bc16102c60bda124c2430492262c21645b186ee1f6c2d842e399060b8c6424851848e2f0c5eb44e79906139c642406f80de0682426c0850341091e3ee8246848b1f7412244838fba120a126c7dd0499165e3ee859684631f7411845b18b620682425c4cd0936124a05dc0bb008600b2424c25f08e2025421e472185d20cba1edc72107b51cae3cb872a908f18840a48737127520f61b1805d06b10c6e4a4878b063520ee4a4879709b920d6418861690670664186808b00cd209609784510855208e25c8cbe8cb72f1c25684c10cb5208641882fc903f0c14281481d926e012407142c192820c04160859f08d519a65b6866916dd1dee641877b1909205e1908bc282df05740b785128a1b14342a3480d8fea1c543f740bd9906321405e82d28a9f153c4e985129017) (ReplayFast.packedGroup 6 0x25e25b8937079e012404b86df04be178c49a866f05e2026c020808501621d923f1c14104751f3e105893c8a3f051439a4183830606821efc8050a3d0bd63e782f50b3e0f7a3d8c9490cf61ec23bfc769119a33723b6c03b03411c064a085a1111e1c7c27f451f91c613ea0fbc1f703810c8e09d82f0855723e407842a3926e136c0bc821301161eda150c937079e012436584b70bc6136c058893504261edc045817900fd0a7e4438884808306841738041058d026e4a087f501350a6e10583228267076c13187e280cf1a1c215405b8bc602c41f7805b00ce0a7c246859480cf17ac49b89350f220f3c1f78049096e025c28f823d117205e41ae818d0a3204cc03382f102d21d94151829b010a0aac0d082a100c5147e25b89410bd624dc36f8049079e1fd404d825e82f3058c380409b92820aec16387150eee0a9204ac095013605e2152c51f12810a760a4822e85370a6c14e86b285470a8c15286b281d324d449b88b30dca03a435941fb83f607dc0d046618cc20992392c7f50e3e1fba390c93d041607fa0bfcb4b02fd0b6e49b804905b60b5c459471b8a622122339c9370092082c339456b8ad62502003c1f1000e0b2a386c80b0c3f1b5c26d4431926a0bc435985750066143c0d080730861176609d8734886f21c40cf43df87be10da2a8c5510ad2279c49e456b85760b1c38a87770a4514362f885ef0bb11276394876c879b064c29a832e869314b41e6429f832e066426c41ff927a14cc0fcc14502ed070e24e850c82ff0acc0ff889c800f05fc00341098326144409380cb8a6a1c8202dc3ef0c72016a03fc93700fa01fa033c937012e01fa02dc05b0bc6032c4a089350bd609fc03340cb821217ac49b878b0fea032c39987ef0702070c109820b03f1070e08487f50f16032c39987ef070217ac2f18935126e012405882330f1612dc3c884d9036a05842c181cf129a01f40e141fd82c2065c0a0851883f3178c49a8937096e1e4426c8161032e073c0da85830bc624d4058893700921e2c4a687390a320524099833505e202443b241cf8a621c320e1c73905e1032e08487f50bd624dc024878b0dbe12dc1e7823904be203438a82c70e9e0a7c4478522812f030406582c680db24dc07f81c280cf24dc45c84b70f221dfa02dc5eb126e178c49a83490c3e1a0c08485e3126a02c427884d509de17ac49b80490f1612dc3fa81fd0426136c10286cb0da21b2402d891300ce24dc07f80570f021c7c46b406780ee07e4399848b09b2235c03680670e72025c0e780e70342013c06f4349928222e411e8313926e1e440c6807680b7178c49a84f109aa137c27785eb126e1e4402d807709b207e202dc05b00e603fc0428065015107e608485e3126a17ac49b8791079e07f410582130fea187c27884d509be012436f84b700ee07e423888490472097c06981a10e2a0b1c16e888f053e148a0fcc6830bde17c43c584b7061e242438c88dd062603042f189350be202c4131809f0e3606342c181630c421a9401d856b03f207d2189c7f50f161b7c15d82c7101a1c541898349053e0f8c44a852283fb042430f85e3126a17bc2f880b10bd624dc024878b096e07f448987248e73030406582bc8ccb04ec22886648e571a0c2df872a83c7078c0c24725926e0f3c3c887b706aa01dc26c82ba83fb13c426a84df09de154c2ac8937009212dc11f83cf0f2220743db86e70202024403b895109b20f3c34180490f1612dc18789090e4a212c4a685830c421a942b481f50e7203440fe495188e22124110461f8bc624d42f58937009224f410586728c1f187c30748a3810a0b9a425c951057519ce49b83cf0ce51f0e02082cf03dd042608485e3126916d649b80490a6a08fc04785b5016d1dfe11e884b0e0305840c64109860a04244a083a70522157c3c685eb126d061609781c082130c141f78833127a1fd4148855f0f161b7c25b888f0e3e02c408486390e3e223c3fa82910abe1b7c2f5893707921e3402482a30a4608e43a98701108a2212084c3c307420a8c29181850cde11c412f853106c6010416e82c6819f01241e487c30eee0b1a064c9370a0a070408488b3042208cc06780c9037d061638f85eb126e223c31c88370e3220a444288e311ba0dd40c288a30efe255e4aa880b0dae0de24a8c09f031a058c02a494f8cf61b2c4a347018b0604a438088430e35253641f8640929711645018454928f276c26d482b97860932376c0eb04de2b6c4158ac48a131424376491987ba24622eac5d51279218649a8ac510c124ce648858e926332a42be492d92920f9c298832e896b120c25a892c925f12ac62c492d898215da3d0c7a109fd1d1637d874492570a3412c47dd928631b425587dc92530a1c382492787461892492c14d0829248e4a18c6f05a223b2035c06b0319151e2df84c88a37086c001868484db146c2a3426184da0982490c71f10f9247e04280f8923b0c3c38c43b987460ee216cccdd05b11e36057878c92231b5463d48278bde10e22ecc5d90bae067a348c8e7104d149629280c4815724dc05589108c4702c42f587e5126d09d633886230d2108ae11582748e57239c39542ef8a6221fc17747578eae14522c4c82f0b11246e0758268923331ec48bcc91114113e6182853109f124563c88472904f209c38c491390262032488c08b01f1)) (q (ReplayFast.packedGroup 6 0x24da003c0070bc624d202ac7ff084900ee3438428800f17ac49b800707de016c28880d5018602c402a84b7038e0fbc44780d5007617ac49b8049000e016c1a382bb058e1c543bb80a90fea0fbc25b81b50dd6160c24d86ef0ad502a648a85c5015200b2061c9410936200431c82ad05ce178c07f80b1019102a62ba846a80ab035401d85eb126e144402a8049000e0fbc02d84b70f6e084405880a9018608944dc82530d6e0b1a06ac5eb079e24da01dc5eb126e001c1f7805b053a071c2f589370a22015400383ef00b607bc12d855904ea089406a8091010a02c438a87f5096e0fbc44789370a220124135803b0b8a00b42ba84c50eee0b1c12981a1025e11e42124275816209d214ec941093622e4375891484d70fbc12c86730aa615642888937009224542a1831304d61bac28c85090a7e12540a486e50b16128a06ac937009212dc05880a904a60d8406a82c684eb12dc2f58937009207bc061825b0ab2071c288800707de016c0548275085210943758099010a1db448a427588f2096a135c2590626150c19740a9926e1edc3c08209020a0404178812f084a109c054868684b707bc3fa84b7038e0fbc44780550bd624dc024800700b618e425384930e3e126c24c825b016209d412c826b0f161c942f785f10ec20d12135c937009209ac10c8891005a14b41a888b30aea0b1c16b84c484eb17ac49b804903de08e212dc9370a220fbc3db821101621e0408086e50152109c09782f101861494112c7831225030e061837483df17ac1e789368153119c089810d08ca0bc405481a0838f17ac49b83ef00b6058c0b08914837f0c3c35240cd881e044c0e040c9926e1f94102816e80ab17ac49b80490c720f2405780c90d9605bc02a85eb126e18e41e480c90d960fbc024805b0d220a8a02ac2ab01ce0c141f7855f096e124c24d89410932129c49b810301fe02bc1e4804900b61e34066802d06921f4438d8891105201520c2c61904e90326182855f096e06141f784930936250438f87f50932103425385eb126e016c3c680c9017615d426280cf04bd03261f786910746144449b80af0792157c024891506ba04b406441858bd624dc1f7805b02c6058448a4171908208920b7c937009223e411940c381860aea003c639000d01ee2f78170800f016c25b80070d96136c4a385e3126e24d4024816f03de06fc25b80070d9601ec4a389370092136c0b781ef0abe17bc3968439030906fe4a0849b055a20d4164858300020a820c2c5ef076a03940b8c29d0b0505be00385e3126a1b2c4a3893707de016c0b08163122901ee03d80070c3612dc1f7888b0d96143c47b85eb02de016c1f785eb126e05840b1891482df124c24d89410df61fd42cd871f0a4606140ae817102de172413a86731279061642c85ef087101ee2f18934800f001c41788310b05001e445851107de016c2f5893700f615642a9800709e2178c49a8185126e0fbc02d867306a624f445c82cb0e3506164a0849b11720ab40f881c1025a2452003c07b0abe154c2ac85eb126e0124288805b096e096c0e3807b0aa615642f589370a22016c10286cf126a06fc3678935040a01ec2af85530ab217ac49b85110fea0f6438f8885000e1e3c276872511ae1d84311818506e90f662f58352837f250424d88b90a8606fa0e3c0b109b6084c2f185ef0be224d40f783b50b06039414e872f1282126c45c82ad038e0b240f8807f03ea01f41c58430853b1fd41ec85d70fde235c1318759057507be109829c830b0b9c0f88184800f24dc45c85530ab201241f7805b096e150c38d8509093a001c0f743538df61fd449b84b70ad6097a12dc05b07de17ac49b816302c2178c48a8934838f13b41ae8694837f250415681f10382071c09788da80f717ac49b80490a220fbc02d84b704b61e2c1a9878b11ce012428883ef00b612dc10286cf126a01ec47388d90a7e14441f7816302c211cc174850480f7124c24d841f12821bec3fa871f00f61e840df8575032e00b4239435389c6124c24d89410df61fd438f87010f4224d42ba802d09b6084c11781411229096e2f5893700920fbc02d84b706a60fbc02d84b702c6096c2ca43538926126c4a087f50e3e0d4c3d089350aea00b412d859489c7239c46c853f02c6058423982e90a0911ce0cc847284b7064c1ae893d0002160c1da887102921d2c12d84e3087900b6056802c8e3724dc02484b7079e11c438d81cf08e608840554691860624aa166c19317450b2e3c58690800f0b3449b83cf00920b2c37282010412001c45187b68387154c0e141f185920b3c0f847a78422093a3b2c25505920b1a2b5c049079e15aa1efc6d107bd144e45288b483f71b2c30d851283e307ec0f8474b92921a5413547398e6609fc3a587ee8c171e9c3d482a485eb1f4c17a426b86ba09aa1a9c941100e182c4a041338dde04cc2a640978c4219da02dc4b70dbe016c4a480970e660a4413f89410f161fd42f185010fde0a9449a80b10be217bc49b83810e9e012439c8673127a1a0c1a9825f07ca19bc15e82f105ba21343b248cd926e012410581270f6e022426c4097812e0f92425c9490cf60c6a424c1610475025e04b85eb0ce6178c49a4127831e049a054c0730151151e0c68433024d0dae40385a106d5026e4a488e70a8d025e02d8949127a219c04b883709a5) (ReplayFast.packedGroup 6 0x17c41ac809104da023c01b894d0b0617e44238096806f010c2b7873707da04ec070810d04420d8c01b802f041205a403180ef118103b649f89410162001c4a1822502fa178c49a8119070207ac09988110bde17c438a87f50002160c2fc82c104ba0d644238091011e025c39b83ed08120a9c03f813b044200f40768233048a05a412d834c858315bc12e425b806a018a04bc68312821fd448e830f012e24240df860f066a2374471856903ea1b5c1f186bd112a096a15fc38110260d7a156c9c509de0ab4142823d0b950ab603b893f0bc624d445c87910319055e098823d02ad0a9e0d084070bb10466003880d1285019e66f876880a30464080810500a2019a036c20b00d90a8e3c58944854324dc39f818d0086038a14ec1450416077a14ac04b0a9107762f885ef061e067c19981dc84db022c136428f8caa24da13ac93701fe247a136c077031904ce49b893d011e082c09985ec819303244a4407b8f1601ec4a44223928618f411182bb04d726ac15e4267940221ea12dc9410e2a0b0202cc07100b20d7a12acb9708be2ecc32d424b9286204c394870b0a91091e29e8364848b0524341893703d60bc40d08781007a0244071821309b6128c47e8905101624e201dc26f0b1a2d944728b9908ee11fc01d423f84ba0fec436423989021ab20fbc9490f1611520f8c88b10f507be04681c283d724dc07f88ba817706342e080ba838f24dc56d810704cd070e266854683071ad42de416f98ae1f7209ccb6d16de24ec33c8182826724f409c84c6824f252434186e8818b242429f893d011e0312085c68309b903a64a4879708b9039e4a48907107503361c08548813717dc1f6407f926e101c312803d0412042c119407d958a24d449b8adb020e120a01dc26f0b1a2d944728269077e0dec5c7847b048e220c2b24007800e09fc01d829112820cac39987f5019a1404339893d051e1b2c39c80b10ce2026c37782a50c721d3c339893d0ce224dc0248381096e05bc15182ab01fe039c03e807f01aa03a2089c8eb123903a612982bc819b0cac06680070f1200ec36586710135033649e85eb0ce5026e2f5809b0bd624dc02485ef016217e42c182ab036a044a04dc3cf126d016e4a088990f4100ee1f28007052217ac49b80490bc624d42f885ef016209fc4a087f5051e0a54399805b096e026c3c58739070200ec18788cd127a1a0c16584d311260d7448a8313036a04b437585830496109c24c81dd0a9a0a940668263057a0b6c10883488077001c148809b0f161ce41c085eb126e01242f189350be217bc058827f12821fd414a873300b612dc466893d0d0603a412f80930a52049c2f189350bd624dc05880ab0116194c07f8103020a03c420382110075049e26c81b5025a05042c186a70dde14fc29b82a508b2091424c874f0265044e04584d88137001c14885eb126e01242f189350be202c413f89410fea0a3c14a873300b612dc4a4835d01361ce41c081270a22165448a84750ab2154c0da812d0dd6160c286824b085e07043558263054a044c099c2db0579049e003805b052a17ac49b85e3126a2524074c4b7039e2452064c533065d026e07281b51229014e2038255088d01060978451084d001e1f280b10bd624dc024823f01d2126c31c85e3126a17c42f780b10bd624dc00389490f16016c49e8683013610a4227844d08a20bc406480530bc624d42f58937000e17c44a4878b127a17bc34180e90936016c04d842908a2113c17884b70c7202c4093880d0702097c02041278bd624dc024812681930ab417387e50192080410183d6824f0f3c11c40939292239c04940e98bd624dc02989410be217bc024800712921e2c1e78239101a1d84067c21d116902a624c8557040609b2029c3e5016217ac49b8049047e001c4a4893d00a620dc269404181920102029c5eb000e252449e8683126e0f2402480b1096e18e40298639000e252449e8683126e0f2402480b100b612dc05485c7024e04cc0588007129224f406788451086160a067c9370792126c4a087f50932125400389490d0618e402484b708c214fc33284090472097c17887170a52033c163816f04661a5c36782110aea03a2099c4930852155c2ae844b089e11442268221116605bc3c083a3040a1b3c35481a105aa097c1634053926a1b3c36e82ab02de118402c853f0cca102412f81a100a60b1a093c93707920124058816302c2123c23e84290896113c228844d05e208cc104821104761f42054c0070f162522049c5bf08a9001e00385e3126901ee3c7878b0799001e00385eb00f619c4339893c80f717ac03d8673127901ee2f589370a2202a4003819507de016c25b8127000e19fc34180930a2217ac49b8049032a0fbc02d84b70fea0f6c099878f0fde02c42c186ef038615642a981c7093622e4174871b0dd61d7403d41c78702144449b804903d60a943a782bf01aa0b6c09781f683870fbc3af4133800e065434185111259049e4a0849b1172070c15684930ab207c40e0812d1229030e09681c0812714442f58937009202a4003819507de12dc2af80af0792129c249849b09322504049855f07de144400381950d061d7a049c93d024e16d40498783020604142f880c309fa0a9c297895281ab0b7416940c38d161a3446587db0e4604ca054c16102c60fbc02d85eb122a)))) (q (q (q (ReplayFast.packedGroup 6 0x13544a08829127113564a180071275044e2f785f102250ec601e83b0831724ec49e81930c1105d649d818b02e9134e31c82c482eb24ec1058174887714c421d44c7860a0bfa25bc40d0936148a18dc949043a0c6a19ac5db127d0bae19a89348477248c17588de80d72524182855f0a05016611d806a805724dc04280590f01008e01580228193252428883e703260322253c8df114e12c42bc406f8aee0016037866900091296017818c89332524288892c892b0a1c2af849288ff178c49f41138f16044a23ec9491096280c366431f827a11442204123927204a409188990b360c7a23dc8451086160a23cc937078e02c40f541e98d7207a449e447799a61f6466a44758c7a12cc470447392921e1c3d8446b98de250c1e285a510be0f72127c5110581083e107824e846f250c1e1823688cf1934322887a88cb09542d8445d80221c12227c937089e114417883c701c61b9c44b417b8c5a05ec004445b894a12bc4a944478702206c3db41ed83da21e21b1c363088d115e3838740878b16742d184b118f50b365e382cd176109a6137826883071dcc3b88183078a16f222ac2f10442095c1f640fd81fe021407e40e581ca2032226cbcf0b6105ee36d862c804f009c344817a887f21ec0b8840288631e3c1828500885f24dc1108780885b0ea449342078c76068205ac2070d8902ce49d80b3016a08fc0e1441f8492105a0e7c4bd039d10665d88bc683e310e40f8440f928631b425588ec87f71b5c4aa437b8cd20dea1c2c7330e520d42173c2e7058d088e452838504450e261c4894887bf18fc30b4191832225220eac72903a90ed644783b487b7126c34d43198a7e1bcc2b6413586321982095c12b02690f6609686d28443088422b845b0dc90f5e09e8444853724ec0b1804305350446252844b022101862f5893e802b04b400a835d0a2201821e8c4090341096611e825885ff14c417f42479276097412343898a620e221e6c14106710dae1b5894080b7166c02d43bf8a4214444a2878b02290a3641c828c876b1c7c1cc439d8b9a1f543e643998c7205c21cac9490ab6207a1bdc6630c4e04e2128c1950cf609421bac4390ba106464168190861f204c3c188fa81cf0c3c073419191d206421afc3e5096619bc49b8409054e0bc41acc03d01c50d4e20b829c86a3250c1e7825f0fd10d261f2868e868b001c49c4335815e1aca0eac837114a21e20bbc1d502ed0cce31e854886631c9c2c4432b8292051425143258292188449e86b112750c7e49c85f90a1d0c4e10e80ee85eb25241fc855f0c6d0bbe01c818c85bb24d439f87e4808320944d0804085b70c84324893c843f05645a5821e848324d401a824083bf0bd449c410982122522040c193010106fe09b81de824b04940df40bb82f202ea01dc3d100750b5e2ef893e8197032c4a442d385de2522164c7970e8d031648380c4830706240c140d18d16034214dc29b127501b603689368447229411142c5929e24fa161c5e3127d0b061e68948857f178c49f41fd880207f2156c7c312850a8e2f18622852f13e44a4428d8f0a1f5a141c63d115906464a484e113f21152078c89b07bd03864a3893e817f06442b940a58a8a2522038c79f0b2d01be00d8017027100461cd801100e210b2008c0110bd624fa008c93f073a0e5449d822900e20e64399853d05060294008806f128209f44a1822f1271029605285f504ce105a052c93b126e023c1418229028a029431c8938814b21ac20b8257087e03841b2406f8e6624ec0088071014a0e741ca80bf127e24dc114809b0416023c0788049128601bc49c4283926e023c14e406f811e08bc31c80ef066217d431e853d00dd02fe038839b085902962f5893e80e30e541ce8071127609b42f5893e80e30e6c1cc8433017e18140088433014a0a341418941072a0e641ce894300e224fa136c8c3126d091e31e88a50a7a0c7a038c93b048e004c49d85eb126e08a40478071084224e2123c5eb01371ef449b4071906e14f4123809b00e2101a008c011127d08a649b820b0451099e29e840880230a6414b893b04ce00440e1426b84161be2133c5c1011a0caa0f9c1f3128901be204829d0cde01ba014c2c500520aea114c937011e08a212dc6df0831042e0858948848b250c161896f058904564a589488223111c4c88442821f044408a810f080d08d6469893e83bf187432840758bb624fa02ec07500ba077a117c83701d9009e0bd8027045d07d6452875d116105c6133887c8267097411a4131928612f4024826b0fd1045e00385cf1285043649e862d0ce21752077c6390c8d03b645287290f810366109820b127e1b0408b40d18c6605c201bc93f006e17ac49b405380a6068201bc0371275025e068836480ef0684121832480a324d4019810101b100ee01d8514806f0a8c49c84ef09aa137c278893f0abe154c2ac89c5128a001c4a185e3126a0ab44a0811902fa08940588381026607ac076803700ee1a0c1c085ef016217c44a0800712860b2c48e830f129a23ac2c185f90d4a04c40fa80510c4225044a685f90122023c04b4051857e1e04081805080ef12cc12b866f054e0bc401e8781015609b40bc848d007100de4e2855f0ab2154c27884df09aa13bc49c82a3128a0ab4076893f128202c40038943044a05f42f1893502320e0403b81330bde) (ReplayFast.packedGroup 6 0xb420a9c15302aa0b422e1c017003202f22dfc21306f1165e1f383610b2d07562f581d5128a19ec47581f7063a210c2c141d5926a24e44a286390b7a07542c589430ce624f22dec67b0d9618e449b804b070a14c447883610b2e21ac42288430b0516d648b892f071106464a4867b0321169e47c80e28b472d2c13745058a0a25022cec8090271166e0b7857c8a571c7c31c85ef0a55165e49b8639016219bc17880e30426136a166c45f059a113228ec51d128506160a78155030912561f382f70966126c24a40f381e624da2c9c4a71965163e5a582b28b1b237c27743c1914a0f04442452b911210e443d429f8c720a7a1e5c66500a50b2647482c8850714ac1e587a6830f061c14144c79222131a1c4cc610711062e3c2818a86a3234448042918a7a0d42086c2910219162e3c586748a0714c41f385028713134c1c44589913e221c43e41319286097c1e781308af31b6c36b88aa827b11441f3813d0a6611021d8c937010603fc1d7401b8036006449b82f1015e0ec2127c24f129107e649e820b03f115ae203856a89971e2c46c44c7922e1abc27844b78642214224fc1631275124e1c083c71019116625c8cbf198d0d262598348822b116408a853f06bd092e452824a86c30f9c20440df926a08b406f81db006a1e821adc63f10f50bfe25e893a8517318424f414786b626e41b041298a220bfc49d8943051600dc2638945033225043fa8941000205e437783f9096614c438980370252051c32782630e6e05042e08493127212dc3a480cf127d0b8e49b83c711e90a2e24d828707f200dc000893b05161a6c0b0851105c5125e631849685ff015449f428b8516058c1a242e386ba0ba417f42b785e60d1213ac4bd00920f243b240d5856e09d406a42d18fe6132c4a082d1128502f605e82e30ecd15d649d8683032a17ac49b86088ae70dec4674389922e13c414ec4b118ed09fe1c083c30fdd009e013827f127d009e49e8027127d09fe246829d07120a1c13f894310ea17ac49b88731276227c45487f10bc624d42b985750f2207f417945759292132446e880b127115ce13f8943050e21d43f8887310ee227c45485730bc624d42f5893712761e440fe82f28ae72524264868311ba238c4aa86d709b50e263c5876307110a76143827f128621d4439889f11520a14145819506ba25240fb878b11ba238c3f889571271009e142828b086609fc4a188a50a7a24ec243863d0bd624dc24881450416009c04781e5053915be4a48193037d107e0f28407083d0d6649b810106b115ae1f284288ad324f40478609132a1afa086c73304fa0432137c26f113a2d7413445658c7224e22a7c5770272233a2a6c90110a212242a3c321085515165a580ea8a5f2d2c1ec4529927a066c390405b80b625020fdc1fb127114962d8846a841f0f4c1074515929207f4286c2e90931142636881828a0b1bec3fa852288572e8c46744278bd624fa19dc42b1342109a197c32d06760cba27ccbad105513d63c589490a2201ea075c0eb113a2d7448d407589aa094c56d807515891196256846489e3324c45044ef992622da271cc930b1d137e64888b6878b1b541e244d38daa31f21eec3dd0789127e1ee8c7c849b2f141264489978a145210fc21f1735002e10f800a82b305645cd445f82b22e72202c15900150f6e2d3848887b3169c24f42b38b4e2e62137c26f0565094e137858c81d703ac1594059816e0162009c01304a5039e0738948868b0f941ed42cb89be24fa0c5c839031509ee0c783d884b309ec12c41bf8c0625220a5c14b037d02061f38080851b134c49f4015801a0052118c71d051905fe2f18ac50462178c562826f02fe2f3c2f18ac504de16340ac845f0ce224e4365863901c108c65e7826f0b1a05640bf8345046216c4165840488bf0d1422f44e18abe24a226fcbcf043e09bc0bf8345046216c420285eb05972d7449b8adb020e21a2156cbcf043e24f45d182ad0dda08c40bf82ca81e70f1c07944658b22119222fc23108be16c2232c46504610b2e16585b088bf2e7422f44dd863a210c2c144d581d61632211c3030bf910165ce8b9908390ffe41682fc87ef2f3c1b4821f068a219c56d80eb02fd0d460a280fa826f24f45d184c10831049633881370c66184c092434580162e742c842cb973a2ec432d42ad974624f400585930b2213045c78b9a84a70ffc2e541e38a620d7a0b7c16f128107762a7893883b708b42e180da83830e043c0418b8e4e076a0abc19303c5044e3998327021b03bc4a040d185f20bec3f740718dae043202ac0550bd624da02ac5e300aa055c4a180d1126a24ec2c181b50f2201c41da893880e32504193835080ab015431c893880ab034441b8055028e052c39180ef1271015649d81dd0c7a055c4a1814702960f3c0688837031602c44a0822304c6094c2f585e30de21ecc38c8071126a21ec29086df109e07ac20680550226251202ac9430f22070402a812f09ea027421141c183420ab4140832707ee1baa04ec09d038107760a3814b0f66034441b87c11271055e0688837114a0774393815683bb034441b88a50bde1ca40f641578f8224e2068c9450bc624d449d84d503161e443c588b9059617bc2f8891d080a14841a2849b1272250c0ee81b50c4203440ab818c83bb160c0ee80010dbe1bac0c644d59272)) (q (ReplayFast.packedGroup 6 0x9ac11f88eb0f16009c0b0816502f21cfc2d380b906be012c1c0834100d215240ce84a0804f010c06f89390166018403a85eb126e093c0a284b30a7a031c33782f10f160a744a0849b09a2250c15687290ffa098c34d80b1026e009c04d85bd01990ab64a28061008600dc3c58136853b04641c080b1013502ce0598944851b24dc105808f015e0a32059c043016617d41fc884a851b0f1c11080f68167093c06f80430a7a147c49c806100ea02cc1468257926e082c227424f928a018433d805508f9037e06f8944822b315c4a0894318da12ac48c40df9272018414689390086001c4a180610cf601d449b80df0f161ca408a87f104721cb447586cb127a18e419f80b10b7e162c2f781e90db60d7c10e81eb09960e0447e84c30fde221444f82f8822b018403a80430f16138409b40df80c219ec11c8075127a24e403081150086001c4a089430f1620341c080b103d6037c36585bf06bd08e629f85310d99045611c8937078e01d405781eb1272010c03088eb0d9624f433d85bf0f16045211cc043126e0f1c03a80af03d624e403086cb127a14c402a85bf06bd04de26e87ae824b068412b836281bf19ec48488eb099620fc092858280c317ac49b80610086252414d83f9021101862f580df00c2010c4a483f90a6201d449b88b905a621fc3af81bb07f9037e4a480df128224e40218945000e250c49e83050ec6046440d83810ce2252429889390d9601d402186390162136c39681eb04260afc1af40df808601844a4853107f20862030c0431292037c030893709da01d409b88b90a2904de65f894901be32a45e780431272018456d84d50a8a117c09b85b1055a01d449b8107128a001c4a185e3158a163c3ab83c50756038c66585af18da24442af87630e5a33a42a9855907f214c42598d891282315c38a87f5023231841b780b10bde235c207823919661e7466382df049e33743b484131a562264282874d06e9093e0f5893719a6141c1bb8329065a01fc3c083230891037e021807500c224dc06f88b9129212640fe879106ba0bcc09940df927a24e403a824f01be251208bc3e90aed037e4a088990086252403089370aa615641fc85310966001c08b86fb128619bc22a836b0e2a12640d881a90162037a127c9451a560dbc4a4893d12720ab45e7804300c22b6c26a8b5d0a8a117c09b85b118ae0f744a08075126e041c2af872d19d20fe46c48cbf000e250c63684ab10ae178c4998ac50b1e1d5c630829d081e0f5411c879d08261da43dd816f195232cc6638cdd0cce0ddc12744138e220afc69e424f82722d2c12743e9926e041c56d852e878315cc2bb43b198c2103a15fc7150bde0afa08bc871022e160a1bcc3d30f4d0d4e4028798849f12d41278ba280772d7401d42c58f9e15a215fc639111e0f0203ac5e31269010e03a82c5057e010c148893c857f0afc49a4043927201d402189490ce214c425e86cb10ce24dc0248596867b198c334859c858b24e41da82c50bd6250449b8130847332fc11c4333905e104a11cc5850472332a14eccbf0b5e332c65483888473137c14e84ee819325242aa850b0a0501d62f1823900ea010c4a4853506c2032449a85eb126e01d4105804312920ccc0588359011e14d427683528473250c1628938845f25241178238866701d4021894907ce0cf218dc937011e0f1c3a140e58be20392171c639111a05c203ac0751272250c162c63903e9091e288837900ed01d615f824700ea010c4a4893d127224d411cc6cb0ce202c41f3853106c218e44a187290bd6136c23c821306b2068433784bf081a0de203ac24706de010c695893d00ea2f3c49c86390d9634f433889431b12357467487290bd60afc26d81e90b1224dc56d8935158a0ab408385a30b1e117c20e87570b620f1436d86cb197e251465480e30756332c2d783d50b6e08e46aa8d450e761e74670846308ee12a431482f90af213ea123c93903da250a117c94303db1cb441382fc83ab252418283e906ba12620aac63106b9038e6368943122216d2021c0e3008624e40aa82bf1269055633d86390d96038433940439286010c1178938824f17dc32140438bc625143c589390c720b1449a893701c6023c4a18939128a23c4133804301620b8c337863d024e21144218582824f18e44584043926e250c49c894511e224d447580e302aa19ec0fb80b10e52049c02185ef0be207b410e81d483ef1ca43f841ed8e52023c33d85ef0be20c6c10e85290002091c0f64127926e082c1ac8267011e14f44a183b1088e068418f866f04c60cca071c93d024e17ac49c80e3127a07dc4a24127906e1ee402a812683ef1b2c2df846d126e01241e787b7010a12f40588359080e0b440fb446d88fe24d21e6c3eb079907de475867b0e5a07dc2f7821c85a30f9c23840e392860b4441b88a512721ca43e04025807a009407142d188fe17ac1684309860a0c24264423b98c631dc11d42d1928a24d449b82d1015e0f1c0f58943127a24e436585bf06b211b22e2c511008111b631c88eb0cf61ca43c5872d0bde1974478821d081221ac33781a086f3144441242d1928a250c394893d0cf623ac3c587f112721cb42f7821d03ab075426541e98d8e187a0eac6cb0c7211b42c483790dae0c520aac7b90bc60752010cbbb03d22ee200fc021003e02f20a6c14d029e) (ReplayFast.packedGroup 6 0x31c22882f100d10026026801b128a001c4a18027001217bc2f8893d0f2a204c49b87830232250445c851480d30d3c04d404d8036251400380271286204c026878311e2002408c89410bde17c4479849b00d208f428881ac80d3006c49b894111720d72004c945004e1e0c478801b00d224dc013801b128a1e0c31c86cb096623c405c8009127a04fc0a285330f92098c036801b0abe24f424a808080db2504036864f014901b62c1861303ba05d40c9837e80d3065433d8671129224f42af853304a2037c2b6400980362514013878311e21a7c2f7855f0be21e540048945004e006c270869e8013250414b8027128a048c44786390d96006c00389431026002409a869f0abe1e0c05888f10a6207cc37785830c26143c0d4821903620e3c33640098db6002200dc5eb003601a404280b100d9021603489390d9624dc00d80ff127a19c4024808503bd02e63658639007501a64a189390c7207d44a189390c721ca42c48937128a02c400d80ff017201a405f80830416051429980f7017a05da05fc9451286009c00d87290f06204c058893900d222bc3fb86390b1207dc49e817b0ce223c436584db036e1b6c2bc80d104ca23fc0ec845303d608e407e40bd817205140138783115e1fdc39481f70c721b2c409817b0ce214cc3c184db036e1b6c34c8579069e034413282ed03b102e60138783026e2522034c4790037251401387830036212c4a48843063a160a030c2310b0500ee10984da8037006c339803a80bb1cc439785ef0f2500ee01d89370036012449c86390d962514013893d0ce217bc4878317016202fc1718399110e01740308381101e2054155862d012215442b380690af20bec13281d910ba216c3e040618162243c49b80490f061fbc2f8875d0b06067c38387a50f9a0f3c04882aa80bb24e401d8027062e02fc31c86cb0ce202c449b801b00920f2415583b512820d54111875d0f8100ee00d8027128a1e0c47884d1003612f449b804912721b2c49e867104f9006e49c8639128607d4013894512861ca43c18813016223c402e8943128a009c00d8225128205fc3c18c590be217bc6748ca9009a23c41b78d3d15b613545a580eb08be24dc08385e3158a057420e8c6d1aba12e4695893d17460184338879504f2215c1d580b90b560f542db81bb04c206242408d5510ca1e744818cb30472102409c803a80bb24dc105826706b2068409e866f04c60d3c31e82950ef500ee5a58bcf00762d7402e40b9922e171405e401b928624e449b828d0036250411780b908b908be01389450bde17c43ca822e851b009c4a28939127a17bc2f88795045d006e2998145128a009c3c188f10e5224e431c8937111e12fc2228407011e006a074c9490cf603a201dcbcf007506b60d6842483bf18e405881df075d0536663814d11910a0e5a580ea84fb14c42cb41df8426136a09ac93903be186409a81dc84f7095c1b7424f9a5e093a13ccc6d1286169449783dc84eb337413c426b874a351a12bc73b0b71093e39d8d46849733346714241999616ba11fcccb19c5088620285908017002c2c8420f895a16420fdcd8705c907b66c383b283d3361c1c141bb9b120b920dccd89076506266c4838280d30624034419f88ae067a06ac2b501a9044e26c8112836f19c40f441b5801e0c6a0c2c6cb030906762ad8282832309f413a40138616004a0bbc1771279061e29d820e82e305741ed416587d609ea0b0c4c701c5057613782b2827f0f9449b80af004e11cc29f82570a3d048e44786cb06a5037e188853307ce147c17b840b01bd03f61a783ec81bf104434d813f0b81033625e83ca817f17bc3d940b98ab6155449b80af0a660f1c304828d04da13a4318819a80e30eac2d5404d80e224e4026872d0fda17bc21c886e814f250462b83b080e301c40c8802680e3013441980708113092c4a14071809a009c038855f032101c6013893d128a029c0448070814f25244858472811324f44a280a71272186c3658123004e17bc3958088814f0134270894081130fe431b804c80eb00d4262404d92721b2c30d804d024614ac49c8075000e251203ac027009a250c112894480bb12d411d404d80ba1ca44a1804d127a17ac339405d80ba24e4437882f1062160a026c05d127218e4445804d07be23bc0b8404d80ba11fc49c86cb1116186c31c815d03f6013433881ed0e5a136c12085ef0db616b421c82af030e220202ec0270322017449c80071289017649c8941004e250c02e8001050a25143c185ef0bf21f2c45780350b0e0aa202ec05d128201d405c85e30aa615641fc88b901620d74044814107fa06dc0dc822d04421d42044c79103190176013894300ba24f41fc8941017222e44a2867105920cc42c181b505a5017603a84b307f214cc0a280c7056202e402e802700ea0fe425987c90562250405c81610bd602fc2ac8553091602c40538089069e10ba053c179014e027c2e5405d819a064c1058533028a017431d40cd8dfa02540d040bf87f222e411f82e906da06ec05f85d2817317ac49b407580ea24e4003894480eb01d449c40b3864a24da03ac49d128501c62f5893680d301c449e4061927a2e8c26084f880870f3c02480fc804f010c1f2894500ea17ac49b824f01be051402184b30a7a031c33782f109a2250c39480610ffa098c33d89390d96))) (q (q (ReplayFast.packedGroup 6 0x150415287a30f521282012c909024602bc49d80bd127e05ec1e384b30a7e18e42438491012a0f440128101007a036410480ab0b8205040278445085a1aca025c07301fe036a00dc7e5027d005e00b80570e52250a00bc123002e019449d893f016203f44a083a7117e231418480571286066c49b80bd0f220f1c02589390c720bf400d810100660d6406c86b28097048c2758401009503f603280171282048c27089370bd624fa032c0650bd624fa032c93b00ca048c00b89370f22250445c80bf83fa04cc0c6406580ae250c46288c7120a23f44f489390f82227c49f863908d225143f884c300571c3449f401b8bca091a00bc0b1128a24fc02b8943118a005c2108938802f24fc484803700ca048c29f890b10aa18040cb8199015222fc462830907ce17ac49b83c70bfa0e8c0158017127602ec00d80be805721540cb83e71276102401582a6817f01fc318409d997e1dac03380fd0b350196484893f00ae250c46288c7120a23f44f4853f0fe21fd404e8065127102764a184211271019609188b50c7224ec44f81ed101600ea02bc9391212048c02b825f118a24fc0cd89370f220f3c032893b039e012408982c70576027449f893b000e251204ec42112820b3c1264099927e136c10285f280cb12f449d405f8132027202bc93900ae048c4f48205084e0cfc05889371276084c021405782460024039890b04be231c29f80b104b213dc26b81fb00be019402b80bf03b6051c4a0871f04fd096641e83cf033624da0fdc4d700ca015c3da8146817f1df440184d70ae1017602e8ce905e901761298b8f02b2048c083828308ca09542d883c5197e1de40d88d2b128212ac2c6862b04e21e7402e825703f615dc255893f12920fbc2888d2b12722d2c1ec8ba305822514654878f119217bc663876b049e02fc113405d98ae31b43358779197e08c4315879d04ae1de465f816f033e1b8c02e40bf8eba02fa0fdc32116ba01ba0c3c4af030d05860b084b1122d06e60dc81fb04b1089e69e836f044d01c6038890307aa1e742db88650376018412cc18904c105363358cbf02990026004893a84a311441eb414d829a053c09340b39a7a0dbc05942278cbe06e40fd8226849b101c168422f99d216940b081b30c5608ba120c1010481092e695836f047f32fc6548ce902c219ac0d98127045f0f541174127997e32a44a2862b047e049c45e424180660b3c4864133850a04ca11dc59f0e89053665483890cd632a44a2862b047e053420a422b90261c543fa87830fdd07ce4818459049507b628087ef06be0e0437341538fea0cda05dc4a50175007e07e801f0efd029e05388c9003f007c0a98237078107762dd81df03da08ac0f481f31aa20dba02eccbf049e06e4130818900ba35440ee857f1261001642880050471002e10f800a84730d4425b842b091108de00f85c30d0907fe3ce862b047e03f40ff4235925e19aa118cc6d12861f7c0d1422f8b6e1e7443281bb00c2089e0c482608447125c2c941ad87ea0c2c12c4151835a208c0da40b390ca095c05940df9952029c663823f0f3a082c111815101bd082e127827b0376082c13040a798da029a059c1d100c202ca111cca9128a1dac49280df98da037c4a1420b831201841b741ff892e164c66341a38b1a24bc0d4419f833e24bc0d141fb9aa207ca099c30b0265006e1088537003507b66ab81ec83e7355c17041b99aaa06e2030cd5500c1077e6988d4083bb34bc2c041d998c6134a0ddcd5d037507466ae81fa836f24cc12041b589c609020d9c3ab048106c627185a8835b138c2d541a9894e13ba0d1c4a71969067e46f8cb4833b214c49b415b82b624fa0cdc5eb127d062e00681b4830b12ec0ce4013801e004a0b8c5b108ca09e200ecb4b02e1006600e801902760d2204ac93b0276025419c4025926e009449d417f866a2b6a09ac83106b502de361813480df2e3c5a58ba307b224f449c806f090500ae49b83c7005620f412e80b682f712cc2ae853706f105de3a984c482eb25042d0860c82bb34f4432415b8db208d20a2c25f0a621122023c943097a011c1498236827f126c2b5413d91c606ca09bcb8f169609bc5cb893902e209dc42886c3171e1534428813585b60cf2093ccc70b862322091c47f12690466286894881fb2e3c33383770a9e0084370870281ef20ac2a3824c814f029c65940f392821bec44c836a81d334c413540df8ed6019c33384e70af90346093818c8013002449f40c79952045205fc8a50c82089c37a40bd926e0f1c0f540b9926e2b6c0838170814f08ec05340b383d20982044c13b08a21122042c6b30efa1bfa036c37303a212a2034cb4b04dd01866ae848080bb3554170404d92821c5c32b404b874e0a241d04027868e0fb200dc3d30c5d00262f5801b128a018449c801b126e25140258027061e250445c80090eba0134074805d00d202cc33b4069804e24dc10580e90b0600040cd808f03fd01864a180071271012e00d804d004e25140048939000e022402580f2809b006c0048945127a013449c805d804e243c3c1800700ba0c5c4a1851d0112160c409870b115e056c0c588390cfa0e743d587ad030a068a026c939126e0024013893d003603a44a2831700c213844a040099272006c2598945004e1e0c4788937016217bc2f888f30012051415885330f92) (ReplayFast.packedGroup 6 0x6c3f0836500d6241c29c80510aae02d4088831f06e10146012853f00b224dc050809f127e17c40288011084602041d4807680b31b7c49f85eb126e006c00480b100b20e4c49f85eb00f224ea02cc025011a14fc02c8397127e17ac49b808f00e6105c020818d031624ea02cc833011a0094058893f0bd624dc1e3808f00b201fc0c5893a80ff14fc0c68433099a04b4020812b0a320c640e485ec8037006c3f687e712720a944a080250fd6023c1e385210a7e25140af83bd06021f140a781cb07c20df41034079926e023c26781ee80ef24dc04783c70fc20d9407383e5063e04440c380b506e101ce060809680b3252429f849f031a13340208079082e030406980c5088101462f7893e8083063c061401b928a02c41d380db126e00940678949001624f449f85e3018e17c42f7853901b21fac049849b0152006c1008051004a033c4a4800b127a036c49b893f0bde17c43f58093093601cc05883a70bc6031c06c853f048608f40208025019e2524005893d01b624dc49f85ef0be21fac049823d0486006c05883a70bc6031c06c849b083e01cc29f81a70ff2075c17881a10286037402c4041808201dc178808301ba10cc0fc893a80a310a409f862501060eec217893a803702a403980b1074e036c49b8025019e2524005893d127e178c06380d90a7e0a8c11680510036041408183bf0a2e090c22d8251034101ce05883a701b624dc067893f0bc6031c2f885ef01b21fac3f3807312e22514049805100fe04fa06dc5eb127d0366067802507e20fcc4a4800b127a02340c680d9117224ea06cc9370bd624fa067c93f0bd6138449b40c782021c22038c1010e1d009601282f480a317ac49b85e301620e9c1518050804b1fac49f85ef0be201c418280550fd600944a240718f362522028c051008201c205ac121023e02d203fc52104b5009649c893f0abe048c2f5893707f2031c32c86010e0a031c3f6893f0abe048c040893d0d0602a42f785f1043a17ac49b89410fea02c41fc86590c0224ec0c28007128604a40268583029602cc0de8493004a0ee403f8154818f24fc2f785f1043a181a00fcb8f003d01f6473800b00f902ee56d8282816f25044a184ab18da315c65f8857036e031a059c635127102ae0588802814f05a40b58442812b103444782491281022e3fa87150fdd01c624d807680d331b4335885700d2029c038407d8d061a82034c389122e08dc40b40679292002c0854047922e13c42588234805709540b840298bde17c410e8683001611844a240178012048a005c93b0016250c00b893f1272001c4a24017802e00240914017808e242c484800b128624ec1488ba3171e2d7410f8bcf127e34ac0148ce9002e32fc09189451952178c56282cb00d2095430a85b108d6066c49b83e9038e04c42448c570055011e03380170bc22512014c93b127e14fc484890b0016250c12f83c3008e20f434e8067097a03ec09d807d048a00a43ad407d821a24e2023c00b121214fc49d8943008e1f8c07d406d840a0cfc49c4067927e210c4228582804b0f9400c84090049019622a81228043008416d863480af22643ba823a809f019c4984033971e20ac05b80f6804b00940d0402b851605840d983d503fe02ca005c939127624fc005819b126e0e144a2878b0fe200ac44f847b053d00ae49f8639120a23f44f4802a801711fc394893f001618e42c480651212048c0048b8f179e087c027846504aa16c40cd8937020e2b1456d8137078a242c65f8ca90366251401983ff1a56005c48288fd13d2015c1118cc703e609c405982d908ee00ae405802b062a130c17c813c80cb2f3c0918009171e087c02782550b62066c49b8107158a2b6c09b803305160584654403398b2315c38b890902460e9c49f800b016224ec29f836701de18f42fa8845108619bc20482d70f8e24dc05e82f1034200cc1754057927e27a41618ac50336048c0048b5d179e015c19f85f10bde08742338b6f169601f202bc009171e1a643498ba31776045a027c0690a8a05fc562400b8016066c49b40258532058c01c400b90ce2424091893b0966242c005848f090a025429f893f08120bc431c804f0aae26c40bd83c7015e241447e80bd004a0d7c09281cd074616fc06c880b05d60e143f3803500660d32027c93b121212cc2478485012a048c057853f060e0c0c1c6840900ae048c17880af127612cc4f4815b01c20bac102804b034202ec0a0804e80af02f40d08303060e0f1c09180af0966040405d878102820d1c21e40258246102417883c7015e02f43c0807f024a022c31883cd05dd002e09180251276002c1d38345117221242fe400b927624244a28123015e1e2c49f801713d2171c5a5890b00320f9429f840905e200240548d2b0e5218e40038c6d195205ec0838b5d171e087c0058bcf197e34f4482894118ae013425580f10fea0da42d2805715b602f41af819d0a8a246c09c82090b7e03645d1825504721b24562807d0b6219ac07a806d03b2088c0b78231036a049c1528cc70afa09c437b82d904ea086c43281d303b9015e49f85e9127e25040788639002e241447e89e901c2179c2fd85ff0b661b2406784c901ea227c3058541101500964a2893f002e241447e89e90e660a1c4a080f1004a1b642f4833f0d92179c2fd85ff01ea033c44f880b08de)) (q (ReplayFast.packedGroup 6 0x71c1f48069195100f649c893b179e00245c789430bd62b6c26a8159024618e41618ac5050609542d8802b03262e8c63680c907d207d401e401f92820f9c2e289430bd6048c2b2801f03ea02c401b893a803f178c695836f12722f3c0048b8f128a17ac56d84d502b2048c49b8107158a0a0c12a85b1005632a465f8c59128231b46748b4b026e218433580e3029a06cc3ce82710106095c042801f011a2e8c030801102b900de49b83e70a6201cc204834b068623d2013c0730bc60c2c3b185eb126e048c3c885310aca1ca41f380810e7e0a84018821104121acc2c383ad076e00dc31281f5004d00f665f894107ce17146958bcf0a6231641b78d3d081200f40018092807b31641fb8ce90ef21a142bb803c808331b44a18009171e251469e83e706de34ac25585310ef2089465f893f179e17ac00e8adb127602940c98409019215145d1868504aa119430a882b013a32a201ec3dd051619ac0d481b1009500e625e82e904be0a0420d40378a021fbc05881c0806732fc4a1816f033e331c027401d803a24fc4a188a50eba22d200ec943128a01cc3b1808b10360e04058801d12760f9c039830b061a01542988511024601e40bc81eb001e00dc0d0848d0071007669e8009171e250c1f3894500e61d8c045881b15b613540ac8123126e041c49f85e3158a0a0c12a8221045632fc1c080b119520dbc25585111a5631b41b3863d12762d7400e866f03d6003c0e382f1034200cc04d803d04e62e8c02083e9179e122404e4041926e14c41f3812319a60ddc03e832901f2022417840118196250c0918009171e31b419080cf00b20fbc288815709ea178c562825302b200444a1822b00822502008c08f179e0dbc2f58adb00220a0c4a08c5704aa124c2d880b110ae02e4335805d0ca61e0449d4059893a250a020c011093a250a008c0cf0246032c00880090a22079402083ef032601b414d40118196033c058800907de178c24d85110326048c29a805501a615640068041002201640f081e7018e112c39e40d38a220fbc0c9879100da0bcc24f85270021033e4a1875d01d9032e2f58936817324fc2f18ac5169624d45e78009171e214405c85eb127d00165a5893904de09a4002404b87aa012a060c465018212ac2d240c9979e0024091819b058624dc56d8ac5020e04da059c3cf0df102a63ce80b280971efc0544019809600642c140b384e202ca04fc1df013e0dba051c4371279001630a8004808f1634023866b1956001c636408d814602340e8409591160252005c3ef00160422063c0c712690316182800b0191030e296800b0729030612a84650a4902d63aa817681672194054c5b7011a0184051c0a304c1029600b8b8f043d028e0f4800b031100a6014894880d3002c03440a18016089a04fc00b03710176005805c813b002c1174097801608fa049c00b0495023600581ba810b002c06f40838016082a040c00b023101fe00581d480fb002c19740798016145203bc00b0add01ce005849880e3002c160406d8016032a035c00b0149017e005863680b3002c431405580161652028c00b09f9012e421894880371e2c4a44019908a2522007c53106c1002e4a2800f12860bfc00c893f00a20f9c0588575001e250c0258937079e048c080803f041a006c119893d0122084c00584a302920bfc21d404b926e0f3c09182d1080e07ac49d400f80a214c400c8937001e048c49f85ef0be208742f1857501620f9c3c585110e5224ec1628409001601f426588dd11c6016402a8729126e048c05e81eb03ee0e2c025893900da18e42c486db07f501560d08359042601b402a86391271015609182f1043a21ec43c803b030222a449c83131016250402a81f680b319bc412840d0d4501561d38084802b005416e405180aa24fa00cc5eb127d003e007819b126d003e49d800f127224fc0038944801f251449f805f1276016418284e509e61e2c007893d127e1a0c4a1800b00a21ca44a085eb00aa1fd4249801906c202c425982f103da1e041098091068e0cac21e405f8bc624d202cc05112760fbc02c87fb0f16003c49e893f0d06250c00589410926000438a808b0bd602c40a98055103207ac2f7801903c614c4109896b06c20a9c147893900060244078856702ce0cac0c180b30ea20a9435d86b508a61bbc1f1888f0bf20d3401d864b113e152a02cc943127e24ec007893d0002178c3c8878b0d06002c1f785eb00a22504115849300aa02c400c81eb0a6212cc0fe81e3024a084c4b58101051e1acc048802f06560342028c93b0f2222e405f4037802e04ec02f8734804b1dac25c809c801f251449c893f001e001c49d40098012048a007c93b128600dc0128051001e0c2c2bd4051806e2514012893f0bc624d43c581790bd6059415b81c3126e1cfc4a0849304d9009649f85e3126a1e442f58936803701c449b401187f2126c123400180220654000893d127e1a0c4a4855f037d000600085eb127d000649f85f1002224ec0c581ef106600041ab8948802324fc00d893d002202c42f582291275006e012853f001625242af830507de0862008c0b100220e4c181893f0bd601e449d40118036004402885cb016224fc2f58937078e01e449d4051811a133449f85eb031624ea00dc01b0bd624fa00dc059013e028405186df004a14fc49b83c7011e) (ReplayFast.packedGroup 6 0x49f893b0bd600041628936800300040018944800300140008018800b00040334003803600064a28123127224fc00183ef002624dc49d801d002e25043fa800109ea01dc00588d7015a09b2000c001127e000c49d8007128633a45e78b5d0026001400b80f3126e041c56d8009158a04dc5c780a50a8a09542d88c6d18ae250411284ab10ae011c0a6879d0056005416f866b003a1fd402b802117460fa42bb8033001a226437d85230ede32fc02d8011001e0dec5a58172802f24fc0018013126e005a008c93b0006001c4a180050b9e004200ec93b127e000c00387291285005e49d88b90f2202fa008c93b0002000c00380050bde004405140138bd624fa006c00501d2003424e8d3c800b24e40028003127d001649d80050246004c49b8791117202fa009c5eb127d001649f8941128a000c002801d000e24ea002c5eb002632fc6548941003e250c255800518ae31b433588c9198e11fc5628253000200245c7815904422f3c1b485a5174634ac67480bb04aa16c408a80b7029a0f543ce801700022f3c4a28ca9001233a40128b4b10c1005e127827b002e028200ec0010326007200fc003128a001c49d40138002000c4a08945044a250c003893a800b004c00285dd158900160098941128a00042888005127e000c1f7807b02fa250c003893a800b2e8c49e8bcf16ba0012009c123126e041c56d8009179e004c5628136802f1d7428940159282000c0038943044a02da009c5e3127d001600b8b8f0009000649f8001000500362dd809e800300040914003800600a42f58937058a24ea001c9390006144449f812307ce18e423f800d074e004c4a187291276005449b80af018e061429880c500fe02f402881af0062101c175801f0c7206942f781f10675007e06b81ab0676127423a866f00c900562f5893e802724fc2f5800d000611fc49f812307ce24dc009893b032200542e2813b093a100c17e4015874e24dc05780c7017a0682009c01f001b000c49f86391282223c490863d076a25143fa871f00d624f423f851102460f9c298805f01860314028886707360e5c1cf8391032a06640cb8937001a18f41f3847104be043c359803509fe02d436f84350a8500364a188a9127602f4204866f00ca1e040d086b3012200bc011803501a2084c01d84c5029214241c34003927624fc00186391271000e49f8003001a01242f58936801b251400689410fea1c7c001851102460f9c00a8945001a250400180b3097a1fd438f825f00260af401387630fde24e43b08366804f251400689410006097c05984bd00260af411583e70a62219c044883d127224dc4a289410fea1c7c091888f06ce0ed421f80b50812033401a82f10162018c0b4881c802b24f403884310ce5004e4338937002617c429883e7001a250438f89450fea219c091800304be12f40448939111e02c406a807507ce14c44338003057231bc12f84bd0112048c06a8014802725140068941000602cc1f3825f0a6212f404487f50e3e048c15d85eb04561ddc49b88d512720a9444783b50dbe10fc26281cf0812004c01a818d0e7e0bc4016816d103900560048b8f15b613540ac8123000619cc5d18945001a250405981eb07ce097c29884bd01121fd438f8c570a220dbc1528175076a184436f86fb0dde1bdc69e8409019a34ac340851b05060bc41ac82d5083218543598bcf04260844104882b0182214404c811b012e06ac01b400d8a62000c12f800907ce06b401e803f001a06640cb835d064e219c49b83cf002a011449d84bd01120b9a006c939001a18e449f400d80060034040893b039e24fc0fa81310bd624da006c93b0006003402082cf00e600e449f8653004d01060048511007a00fc1f380410006101c021812f038a021c0a284bd1275010e0218511007a00fc1f380410342101c49c8095000614c449d80cd127e0e141cc4043926e17ac49f4041801202aa01fc3e7007e048c49f8565040a14c4001825f07ce065405880e10082136a01fc055024624fc2b28203040200f4001825f07ce02c42f58937079e00fc091893f0bd619cc49d403f8096194c01f80c7048208cc1d6811d0c4a15842b18217042a04c40fa80a6808324ec1098937026212f4044804306b20102025c003024624fc2b285eb126e0f3c058853104be0f9c49d8131097a02240f5804183ea014a01ec5e3127d007e49b81311275000e00f89430e5224fc2b2800311120ccc09a8582800724e401e800907ce1714695893f02462e3c4a189450bd62b6c26a8159126e041c00f822518da33a41b783b5003a010469e8b5d03262f3c0018545058603040648255158a1134488806f0fbe068c0a88127015100f60048b8f1286251449f85eb15b613540ac820f003e08943fa872918da0dbc62b804b169a0ed40268021007a34f4695801d0a8a0b34064825504e60f7404b404b98ae00245c78943128a24fc2f58adb09aa0564107801f044a12ac636836f01d609542cc85a512720ed40268d3d007a34ac22680c9012d00f61b3888f0e52251428288210e9a039200fc93f12861ca400f8939104221bc4178582803f007c5e7803d0012064c5d18d2b171e250c4a285eb15b613540ac81230aca3164674836f0972178c0fa8ac51a7a0a0c12a802b0c2a16c45ae89390192)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400008000000000000a0009000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400008000000000000a0009000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400008000000000000a0009000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 84, 87, 101, 103, 155, 174, 219, 235, 250] 0x4000800080000000000400008000000000000a0009000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
