import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0xee1bc33827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c437831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee2dc59837) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd0d9a244)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678cb)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b45282d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f80e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4d62234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15629451883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x121892)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c434831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd259d338)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1922a444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7)) (.fork (leaf 0x1d22a452889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbbd702de)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2844e895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda17426845) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4346)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da39462865)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xced96242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6b056)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdcdb2362)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0x1021c436851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62b45588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244)) (leaf 0x37c3f8600bf1742d85703e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6388f)) (.fork (leaf 0x104169) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4578ad) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422744a88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234467891)) (.fork (leaf 0xda1942682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb5d64234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd55a3246)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1141f7)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19626c45883) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16625449883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c457831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x103145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5388f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123816)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63b47586b)) (.fork (leaf 0x16228448889) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4578a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1131e9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x124818)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17e2dc59837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x114a27)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122814)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x73066)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e88c)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd159b244)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6584f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd4da2246)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x16629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19623c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc59837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6604c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12e25449883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c457891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1d439853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc5588b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x130830))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x87)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc56831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc53827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea39452865)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc5382f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xcf597242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x72064)) (.fork (leaf 0x15e2b45582b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b448831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb255d2b8)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xca58d240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846e8d9)) (.fork (leaf 0x18622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234467851)) (.fork (leaf 0x1da1b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd5da4246)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16629c51883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1da394628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x117195) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1c43684d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x123896)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc598a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x121812)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc8589310)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1d9)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2344580d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc758e3)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x122894)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x79072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6435443199442289c545431787ce2b7c1f4430594fe0634182430994f222d459b88ae860f05d40d342e785ce29da182c4b3093d031e063865114f50c0e53d83e307d6014c20a81a28603119c23486d482bb22b40ae88b285ff29c4515874885fb06b438c86430c750bee06c840485f329fc38c8a1313e90bde0d686430cfe18ea178c3c505df135424b42eb89b228c453842d7917a0b5a174c33b067a0612173c2b7112a0b5e46081a685ab2b5439542d3943e284c24f42d190ba21840cc42cf94e207ac56381e6856f29dc448816b11290abe13c82dc855b0ccc19781848557196453884d514f90aa6186831303450a9e7988f40842f085c6b142a5842e3582151c2171abd0a8610b8d5c853f085c6ad41c9839231ca14ec1c918e10a6e0e48c6e853307246364295839231aa0ecc1d918c90a2e0ec8c6285130764630427783b2317a138c1d918b907760ee8c4684df0774622426d83ba310a135c1dd188109a60ee8c3e84cf002c61b426584022f9a130c20117c9097e1008be284bb08045f0425b83b62f120f0c1e1176909660f08bb283ef07dc5d3420383ee2e920ebcb970406075c5c4425584062e12129ca65051500de532803684a30a243f28a7a847f284c2c4872a84771b7c58286dc843f1b8c32486b0843718943138a8a842f355c0008d58842724944938198841b04cc359403d94e60b7401e82e4841329b43588aff0d5d07f65de8bbf00c3162c0308a7683bf168453c41dd987606b461e41d998b2316c06ec65b14e2037453e41d598922afc62540ff98ea31dc07f8a6d0cf5072663381b318d107166148c27156e2ffa04dc09b1825002e0058c231826071c00581ff0402308c0e28bd717ce2fdc005820103b6308c0e28c25181630345ff8bf317ca08245ea41c795662faa0e2cc13179a2aa45e7400b841a07241008be903fe2f6c0fe8bcb03c22eec0ef81c703aa07640ee81c500163cfc79e8b4a8017002c5ac41c5838a2d9a0eec1dd16e107660ec8b7e83ab07545c741c7838e2e7a0efc1df1759072610081ff03b607840fb8bfb17fa2fac5f38bd717b22f3c5e38bb5174e084c0eb81c9170e2e245c18b7701962dd2109cb970c0e2e4a106c20103fe076c6078c1117fe08145fb8be717b208265e28bbd15462efa102cbff155a2faa101c20316e606a45ba420383922dda100cbdd03622f7a0ffc1db03fa2f220edc1ff0402076c0eb81c917322e6c5c98b8717122e0c5bb80c916e908060fb8ba883ff07845db41fd83fa07dc0ef8baa83fb07845dc41f79742000c5d141e1975e06ac5d841df838e076c5ce41c783aa071c5c641d583b207545be41d983ba07645b741dd83ba077c79e8f3b1691077e0058b5683bb07145b241db838e075c5c541c783aa071c5bd41d583b207545b641d983b2076c79d8f39168d076e0058b5483b307145b141d7838e07245bc41c783aa071c5b541d583aa075c79c8f371689075e0058b5283ab07145b041c9838e2da40e481d51e6a3ccc5a041d580162d3a0e4c1c516b9071e0e381c91e6e3cd45a141c980162d420e3cb5f038b29a45ad400b94ca2d32004c00915fa002a0e1c00915f6002a0dfc00915f2002a0dcc00915ee002a0dbc00915de002a003c00915b2002a002c0051536001a0d9c0051532001a0d8c005152e001a001c005152a001a000c0011526000a0d6c0011522000a0d5c001151e000a0d4c001151a000a0d3ca6b14ce2a1a0d1ca6914ca2a120ccca6714d62a0a0c2ca6514d22a020c1ca5d0015060652c800a82ff28e4005417b938e002a0bbc9c5001505d6406800682e7202c00341719012001a0b7c807000d05ae402800682c3200c003415f9002001a0aec7ff000d056e3fe800682b31fec00341578fb2000a0aac7d70005054e3e9800282a319bc003414f8cda001a0a6c66b000d04de334800682631994003412f8cc6001a096c661000d04ae32f80068253197400341278c6e000a092c6330005048e3178002824316cc003411f8b62001a08cc5ab000d042e2d4800681eb169400340f18b46001a076c577000503a62ba800281cf15bc00340e58ada001a071c56b000d03862b3800681bf158c00340db8a66000a067c52f0005032e2968002819314ac00140b9800e14a400240b3800e149c00240b1800e149400240af800e148c00240ab800e148400240a9800e147c00240a78006147400040a58006146c00040a38006146400040a18006145c000409f80061454000409d8006144c000408989ce0022043c4e30011020e242800880ff120c004407d88fe002203dc47d001101e61d7800880ef0eb4004407585560012039c2a9000901c6153800480df0a8c002406d853a0012035c271000101a6137800080cf09b4000406584d60002031c2690001016e133800080b30974004405784b6002202ac0e70009014e072800480a3029c000404f80fe0012026c07d0009012e03d8004809301e4002404780ee0012022c0750009010e0398004808301c4002403f80da001201ec053000900be0288004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x29ca16dc2db14e50fae1f58a7a87c30f8453d45af87ce29ea1f2c3e514f50fa61f48a7a880f101c53e440f881e29f2206c40d14f9102e2058a7c81d706cc0754143828629b20a0c14114d9098e0d6863a83cb079453841e783ce29c2003c00704c507a60f48a708b5b0b9453942e385c629ca16fc2df14e516ae4a18a7a8b53251453d45a78d5e29b22d2c6b114d9168e3558a6c8b43251c53d45918386296a2c7c8b314f116364568a788b1727dc53f458393f629fa2bcc9f314fd15be49e8a7a893327f453f426d93f229fa12fc9f514fd07de24c8a7e838f06ac2bc408584da02146188c270c3e30a2042c56f04be304c0e3825f182615bc04281f7180a2fb412e852503fa0964101853504aa2e0454e8b82838f2ffc60181c703ed02160428bea8b0338842268e22827704ec536457b811e02340c2457799561bac65643bf877e06122bac8d511b22a2a29ac5351729097e12f8c1a86e70dcc782457386e63c0a2b7c25f183907f60fe8bc08a4b14945e8432183e207bc53981a305020c84172456d85760afc4dc89908ad7073c56081d28ad3373418a8dce8acf33f43ae8cfe8acb38844618e228ac71bdc0be81a70ac300140d1455f9a7a07fc69d455d9a16343467e8cff19e22b5c674455b8e9229c22accaab07110b861708a728aa703642064545934a145229dc0d714e21ec229bca0b140a2a2a20aca7b1426285c53b828507c510264dc848313210e9e53d8285098a0f8a1b5c8bf11762a2a17fc85f10c60bbe1778a7e84cf29ec140841507cd098653881ed03d1096e07e822d044d0926538859f05fd081623780f30875080633f8685033107fe12487c114e107762cf860883b70e9c53f41d986d6230c53b41d58d261a540cc41c9881229f2063c1a90a6d031634786890331026e06280c714d9002e0ea853b039207640f08c5703ba098412d800b03b607fc1008c37184e30e4102809b17d630a42ed8bbe81372f145ec809b17d630a42ff8bce81372f9c5ea8be517f2302c04d8c1e84b7096c5f98267038a301a130c267038a09846058c21001630e229dc0ff1901075664a8c930a76320c0ea8c848a770784629828b053a09be07f8c7e83c309bc29d825f184207841308c0c8a7730d412f8c1b182630cc6148ab9184d097e0f08c09180e08140fbc1d717dd07860eb825b17e9075e12f853b0a8a07840fb853503ad15160fe8bc28a7714945e945359722156c5c945339a92001c6a545319b0a00146c3452f94e6364c15f8d948a5b396c1d68e5c896b29cc29684b514f63b544d68ed68a5b29b476a845b1dad12d676a84571dad0dce1b98f01094e3bfa1b9ca7b06e63c0425a8efe86e70dcc53f452b9e42070c79142659e520024795426184b62fe4132852503fe2f5a12dc2610a5607f412d452b8a4a2f52294ca791aee1fd46bc452783e2073c02f88f314ed078e0f18a708a4b2f340ef8bce8a47371c6ed8ddd1b9a373c6e08ae71b6d14860d381b10345147e1de827d07d914762a086b28a3729ec0af81591279144e42585128a3329044d389928a2f26bc4d089968a2b266459689928a2721440d345119236143e4d289968a1716e429e85368a1321ac2bf85788a0729ec3f1894702be05cc41f44ef81ba077c3a381e289d7123c274c5b70b72066220dceb308363ad2273c6d90256039c0d344e594f6250c594894482571b5409586d889c70cb419281a289c31eec32c86d489bf29cc22d803c89b329c4068847883031e8c0c0831c827305f409c44d794fe27cc59a89fa83d707ac53844d1809e01240e644cb93262c744cd44b5896a130e2538a7a893b127453f44bd923a247c0cc44b98d5a29b2256c12902621b5a253ca11097229fa247c60d01ea0c8e30c81a6864329cc0f681ef03e6068c19083231511062e0c4818b0309014e53982e5007a29ec1f583e300ea014c0d1406d80da068a245c43d08862a22244caa503a1121e0f780bd03a5121606b81e2864729cc21e832305c9120e40888170331120620a8417034511fe53b88951652225a07ac60d01ea182223ec89114ed11ee49f8a7a821729e445b810b115911e60f781e888ef07c40d144738de62a2a22bc45714e511c605f831688d329ec20b80bf07cd118653d8417017e0fa222fc7050e022a2a1b9ceff1e020dcc50a8a7688a7187418c444d91a623340d343b18f6a0ec2225c4c506b110e64588a78885b32c466343fd99fa07d467f43fb921e29e21f8c8b7161a22c2092c89914ed03a6074812503310c161dd830487df22dc58788b48683288c1a043dd8c8a18ea183cee903723baa085c10b060d0f6e6f88e0687ab39a40db8e6a875f3c2c1d743d195d6127a1d8c7990b76294434183650f250da61b48f14875f0da478943ad922629e21d5c3b506fd0e9e2508acf092d0e8e3078b010c210e8653686ad02621aaa1cdc5b70af10e2e3f888b4870f12dc24e437f94fe1354182437d932e2cfc4ca437b8dca1ba454543799d66106475a43739dfe131c780436f919e2a2a1b4cf0f037e3c421a6c55706990d96394872703310c9e43a832686bb291c531435b94f21ba4371831902ba069a1a9c6091622182a1a6c7b50b7618221a0ca2915150ce6392872303310cde3cc85bb0be90cae33c899c864f21cc0cc431f8daa2c6436b431d8bea2c442f9411f823e069a18dca6d0d56) (ReplayFast.packedGroup 6 0x139a389c3b9076e06121e7c92914fe0f3c53e470f83be1822386c0d50b611c2e34689b913211c2616f8add05c51c1601e84df135a29b2381c5850c2e17e20b7c5a902de11ea380c6830f25062e0c2818b0159129e507825e827b29b40b4803102790efe25b84a704bd0ef61de83be8de729ec0618455050a0e9c57883e08ddf09e42ea46ed94e600b426340d381a616c236fc3cd079606120b2c16502d2068a263ca73050a115416e44a7894e131c53d45458d061512368ca7f141a246c12f42cd8b9a071a165c2cb059a0612367c92112460662366c9210d931fcc2ff425184a229ca334ceb705c9196e7468ea88ca33a3475142a19cfa3944150463b9c4e38ea31ccdfb1c2d18de6fd8e108c6b374c6f446339b4e36f2299cda71b8514be299852e8c63340c68b462f9a063472314c42519d9189e66b8cec8bef335c6794295852a331a07fc0ff194516d66448ca28afb03fc64e4563991232722afc5351d72196c75045358a5a196c752452d8a5a14d43288e7e8a5b14b474745358a6a0a8431d8e528a6b14c431c8e3c8a6314ac31b8e288a5714a431a8e128a5314a43198dfc8a530a7c3188dea853f09dc2af8dd484ef09642988dbe84b314a412c8277053e35b2294c5291b51096629082590c5e34ba290c5050c523462282c4b50c4e341225ac4250bee33ba212c4250b6a33621adc6e50dce0d6a212c2950a6a332214ac271052a32ca138c0ff04e2327a07fc26901fe322a1d2c3ad07490cb6196884f10b20c94290439b8de205e42b141ab90ea15f40d5871b0b360e6a12bc9bd12b900e612b803886e7141421241d783ae19a2101c1d7182e080c2958c2e84d3075c13484b518310c1e18383728cc319841b94665860e1992362c6610cc91b0e7588ec48d833abc76246bf9d623b0a35eceaf1d851ae67428e9a8d673a1474c46b19c8e0a92357ce1f1c691ab670e8e348d57387c71946a99c3a38ca34ecdf11c111a6e6e48dde8d33372c6ef46979b963782340c29b1b65085e69182168cfb349410b467b99f6343a338ccfb1a2119be6678ce28cdb3344672400b801632fa335c00b197919a660b826883af19a40eb8bf08cd32fb460242659e32099214ecf1704c90a2e78c8f1c84df3c5c78e4085810a329a12ac0851949002e042800b1951078612a8c8c810b19a4137829d051602140f08c548cd30954648466784aa323a132cf1b04c90da6786836886e73bf41b946659df60dca2b9cef90ae5198e77b8572860f3b4c18346619da20c1a292cecf0a49197e766852485cb3b2c172465d9d920b9232dce8b0a5b194473d42a59cb20a92151ce5705450f5672a83d50a5a398a1eac3d51ce1194631d86511c9e14b472f465187aa39b231dce390c73389431bce0f0c6b37e4319cde70c6337442afcdbb0a6314a46d2429b9ae60a6a14ccd7105310a266b782888a5f35ac13b4529853e14bc2988d690a5235ea298c5311b1114be2978d96842f34dc10b426b9a6609aa12ecd3104b914ce6968258853f18bc14f85331a56157c69f45338a663532317cd150c533404313cceb0bef33542daccc50a6b32bc14acc9b04e303fc6434269985a080a07fc52b01fe0a541388c4d185609a207fc0ff18f114ae60a84b597da30020fecb8303f90a9e5c081fc84cb0a9c132852b1e4d09961328f2e854f0a9c25a852b1e4912d61328f2c860f0c1c77384b51db90c1e1838ef08a4b149477284b51db514961838eee85cb0b9477184b51db10b961838eec854b0a942968e66854b0f5473a42a3854614b473242a387aa39ca150c2a10a5a3982150c3d51cdd0a6e14d82a10a52360a150c5311b210a6e2978d9e85330a6414d85291b010a6e2988d8e853314bc6ce428985120a642948d7e853314c46c642898a5e366a13bc277051214a46be42898a62362a13bc52f1b31085e10b82770abe351a13bc5331aa909ae152826b0abe3512135c5331aa50976151825d0abe350a12ec5331aa1096615082590abe350212cc5331a9d095612a829b010a3144144425581fe31f2101c203053209dc1358c4e840703fc63d41fd84ba14940fe82590406095429a42739246191c38c826280db000453982e5007a01b4139450b8402120c0cc85510a1511ce45f88bb08e60b5a056c1ad020a034c0564587845a030c0e841c38386290452d451d835a0ee405b80ac8a1329b4373851c882b283c20a4489835616dc284448783de02f4244848688f306a4285413994da00c409c43dd835a0f72238ca7b082e11c2066ca71019a11e2286c00104f60edc139435d835a040c06a80ac801300241ae450783560e6a278ca7d145628b417d8a70843f087c53642f185e229fa276cc290c3e309a235c46b00120e7c278850c87cf17dc58485fc827f0e440e1844309da141a037ca7b00de01d41f3413d94da04f455d813e893f161c0d8877711b216d224dca7f093e2bb424d415d82ba29e218bc31714f502060d880808c4b127c53f4497892e29fa250c4a114fd10162028a7c8c0f1d3c53846058e9629c2301c6b314d90d661ac8a768bff00043ed45ef928229ea2f4c1bf147d179e0e185068bcb06c42da45df916a29e22eec8af14f1176e45b8a788bb3224c53b45d5800209ca2e9c89514ed15c600185708b6706dc48c43e387c629ea2d8c1ad01590d861b08a7686bf0d7c53b42dd85ba))) (q (ReplayFast.packedGroup 6 0x47a48bc27905621f5a48ac02b05b91576686855d19ce33c2489c5550cef19dc29e80c68407080c09081a6883b1074544490b8cee11e2482ccfd0eea33fa16fca7305c22b6c16f48ff913a3a5247dc27f034523b62c281a691d7107c53e470d820a1c32143c28714e5156e3d9855a8bdf17bc53d48e98f3202d453648e782b2239600181a28bdf17bc58a85a0825b04b436d48e394e629ec1428052810729c40f48aa703c901e603c80831511237e5158a7d11bb226453840bf817e105c1f647d19b6e37646d1863282fb1ebc3e84179995632b40bc817d03450c8e30b832291b729cc142843f05b92366539827f0b59235e2ab860c91ab29b432789a50b45233e53d843f074d232e14083e0918b29b406188c3805a03ec09d48b785d222d625987d48f6307fc3d881e885b729cc16d8ae305c522ce0d981a684a329dc509825091630a1c53948af94ee04942ec4661854e198229ac807101607f43a988090a691ac640386b08543202c40382a08cd30a9c334465d854e1972296c8091016201c0fe87530a5a3aa21eac80707a9199e40486668a5f1d4c297425990121d4c0fe82591b850a263a982888a0b20240fe85051a390a663a982988d031d4c3404255901209520f0c80903c103fe0fe880901fd021640480848a5307f43a988090a52384213bc8090ea607f413b4629901207f431444b5901207f425a452b83fa1d4c404852a853f07f44048753053e37a22bec1fd101215f2290c80903fa1482456c1fd1012141468b4295901207f414a4271901207f41384269901207f413441c5901207f40e24425901207f42128cf28cdf002c337466d801619b2362c2a70d890c1e15383068ccb0a9c3324525854e149232fc2a70cbd1ae640586b88d67202c35942a3900e0a8a152c8071c920a92453c80b1d0122764058e828b8b17042e281989133035c2d848978f2e21b244ac13b005e0502083c103020e0612449ca7d112303640f4488f956a089a446c5b90d1e031a441c10f0222061243dc7170e2229c41218ab5044d21e61fe8d0a90e3267c4d18a8a908f02bc2a4848e8ef329b428485410dce211a3bac7790eea069a436c7b50d1a1e4a434c8f90b212196434886b033121365368603108f2c5425c48459b9a0cb46e7484399fa082c67f483b85720af40c2483994fe1c845158578906b165c21c470b94a21c2a30fcc290c3e309a419c5bf17d520c6084882f8486089a415cec11d3e3a9a414ca6d0a7a1e842d148279d66056475a431183fa2024138842d0aed0c3e18783111511209648188ee8f731ee453c481d9b4236aa407c3690cc60ebc4024803884229f2335c7e108f5002e404866b101e325c40688030015203e12a800a901b05b4641480b9cee0f3c73c48099892026c62542a79dc226e20fec80903fa150c153480994da29cc153803503f91d4e3a98a72900f39341cc8e4a900b3c7c132480383c20212400c0fd0a37119421d44058aee32120b5c465080905664ac8957034d042e0ac851b021615ba0acc16b02b2176a250ca2b1462128214bc5d50fae0a5c4dc883c8fff29b40cc82010c86038a065c0cb01921822307c60f01be18223a2c15f0e891ff653f8a2b0eb11fee30d861d1515094653b82510b1211f2092cb0902491fe60b881610bb11fde0d3854b091d1fae4dc8557018a056a3f4c6170b26183a3f3c467087516662cc85068fcb115c53d47dd8c361e742fe47db84fa1f5a3ecc9b90aae20f231fc199018a194c31f47d7852617521ccc7d7073229ca3ebc8fb14ed188e2cf8352894b129425146218c461884545423b8dc6195c11d47d589aa128a164ca2705911f4e37181a68fa31b9436c47cf83be078a3e6ca791456167c2c645e79d7e3b041bc8e9d1d4d12fe3ee85fe88a33a9c75d420399fa1d9c67f41d788a212fc2f341c583ae071410147cb857a0ae43b447c99b56370237fccab0dfe32b23e3c7a1047d1f164c6898704bd1f0675989591d6905b6655816d19591ef62cd81988c7f084c31f43f187e229e2206c75f09aa1d620e4ca7d03922b8420647b9918216542c747ab9d223a9a3c7c26f05391e2665586f719591e1e6698cda8eef12cc251476f840218f2090ccfd0ed633fa08cc1210232174a3b6c607025a156a164c9b50011067e16482c3030906760ce819f03091da60c7819103091d964208b2b10851d8e6fb8dfe8ec332ac3788cac8ebf137453e47518ea229e23adc27d0309104620984108c7b18f4131475984da2cfc2c5475784c6066231fc1990c7e098a3aace191c5d038605780a901c2139a3a9cd65050e359a3a8c75105ae163a03dc07b15111d4653c8b0f0b2e1d0a071c5a301c616923a7c9a1134e2a2a3a6ce951d563afa3a5c1d9034510462088a888e93336c67847478a9a26e4420474582ea177a08fca790b3e163c0ae811f0c1d1d0648787408e8729e416b81a70fe2176a3a0c59f0aae182239fc613161a183239ec6170b2a183a39dc4b703ed1ce62cd81c68e5f16243d085f489931e6439744c38992130a39bc85710a62a2a39aca7b088a29b432789ad0b510a1e128828714ed1cce4d7899f133500ce539844500660b720f3c1e51586079a343c1990d0e031a398c92504260754063472f8cea1e4a345c5930c2e1852343c68b0d0e0662396c0f903091c564d986e90db1056e41e884102b6) (q (ReplayFast.packedGroup 6 0x33d46748ad719cd12b62618a0d1231128653f825f164a12621aec0bb06b9124660988330389113e53d85af028204ec0178480854b0a942274289854a1aca12ec25d0511095612a8cb888b3021465d444f913a1ae214dc89d1d2d0a6614c8753053636d220ec2991b61106e14c8dae87ab0f5445342a39c8a0a8a1f7c09312d508362a1820c86e329e451884dd14e108e611c87a714d90db6052894486cf029c4928483116217fa1a8c5bb112d0d3e161832f0fb500264db8008869728ac538875f11250d0e0558846859310fc22a845714da1a0c28a42c5887e1cd2155c8730d99094e53e84d50aa5010e1628042848f153c4854231909e138c42c88b284333acc75a841b0839083e1e4870c82e32434164412582c229dc0b881250ff1075e3848a7282af0a1c12941558cce16d2003c00714f2243a085c81b1032066206dca2b04d9013e1f78a7880870f1c3eb400782ae29c40c3834b041e001c0ab8a7114f20d3c1a8837106ce0db402780430686024c0258a7d046229fc42f81ab01b6140417c848281b729e453882bf046229fc0d58a1310be0b3c12181ff0116086404a85bf0556113c53c8a7f0356090c11e8247048a07fc26e840d0bb61c640aa87f5033203142ea80db030a183453988990c32075c04d891b093225d44b4897d025620a405b810a889f079406e80d7030a00040628b2d073d0f0e72182a285f329fc49382f8873f155c36a42ab94f229fc0d58a1310be29c41678243048a07fc1e7871314f60aac3898a7b079e29fc0d58a1310be162406e80d7030a000406282730332036c06786d50c1a1f744d8897512c2187424c83190f4621a2155c1e509ba10342ed84990e3205544ba896912fa1f8c0af85a0846313e43ea8211812a1b7a107c157009e010c1078211059e29f20e7c22f04522a220abc34306e20d440e78a79012608c427c815710be263c0fb8af514f908c653c8a7f0b3e01320e7ca79032629fc2cf804c82af29e404a859f0941001e1b88007039e055a03cc07914fd073e53c819314fe167c026415794f2001c1a1837106a2055c2cf804c82af29fc4c784f903ee2bd453e41539236283424c407990be284c38887fc809b29e442f8a2b0b1d001e0d88343009a010c027804906da0d9c1b8835106960d3c1e18a790fd6024c4c181530a7e12b41cf815706a2153c0e7834306960e7c538834f06a2153c050809f0b7219dc22c80070ba2225c2808a51093a29fc26a8a7c800f01e4536822b047a001c089888e839f25ec4858a6c82af055c0e781cd12f608bc1188229013629b45448a73061e0b8c2d68543089e0c6a0abca71055629c400084910ebe29e442e85db02ae29f426a888d14fd12460f28a7d01ae02540c242ab833206b40628977035a29e424882ab14fe29f442f8a130819124644d85ed14f6257c42f875f1426176c2c587f5092217544b5497783ca263c06e827314f629f404a87130fb606124b5c0950309257e53f84f903ee02541e0489b924e29f426a8a7e911b284c2c544f38a860b721cfc39f09e60e223b9ca6d0a7a23522f6c64704c514fe4c18a79095a0acc53944ad937229c43ec85570fe61fc442080c514fa0b3c0ff824309cd054e0a98a7c88b3067c29f82dc833f153c44641538fd629c41a1835108b229e442f81b10686010c027804906e20d441a5836d069e1fac4c182cf03fe29c412182450b9608f41238093012a083c10c804b0b7e284c2c4871902a60b3c0ff8a7109ba288451389e513c2079406b819f030a00043eb80c503321c4c1e389930a9e29ec4d1899f1365054e2ed80790002055c0a987ef030a226c06b88f711f2079426a8499148e155c306848f0c3617b43b989770cf225ac2568a6d0a3a11ea3b9c12b1362257c545821f0ee617a428e895314f5116653f84d5131d01e60cc854f12162234536853f14e60acc16e82e308b201e24d9c7fb0c19172e2e587d8930729c453c88610b36163c53e82cf09ba260c4c7871b041e073a4c1ca7910c2166c4c1498f94fe13e424e49838afe141a3acc75914fd1fae0c38a708b971fcc3f543c38b960f0a224c6e70db5075e53d81d71512104422483ea8c7b194c31e497f83421f521e1c8f314f2216c4778a4f14fe14040c9897e87830f041e18184926324c453d44a194f2163c25086df14f925fe53f81f7093a2bd453e497d833207fc12282430a9e031409584ea92f708b40e746b18d621aca4b9cda31b5525c61388295085a05b464b4947928e29e42b28a7692df00fc02081ce92cb3af474f865092c738ac4aec8a71c7e0f524a7c94f1d69079e0f38a708097012402781ce808b011402581ce92b317e457f85fa8fa71b9c3e9494b8f661e4a445c71f0e3a0662444c889111611ea4a4c14f034d251e71083711c4520167438e911d5a1b0c3628369100a0ebc331882b9056197a2c8ca1b0b21251625e87e10bfd250e6e68ae71b9d18ee31d82a089a301cc26881a29283155c420493f921224f647988ee828729b40a18a9f028124ee53e841701a2072249bc0f701f60612499c0c5132124c632789a508f50afe15f8a72808f072c02381d0925f29c46738567125333c468342cb81260b2a3a6c65f113a1d32004c7c3001111de0f7847692430cc425b84a28dbb29ec325847a8caf1b8c32b86dc923329fc26a818d0935047e538860f0eda) (ReplayFast.packedGroup 6 0x155442787370f52139a02cc195096628dc0e68059011207c453e806f94e6118c24086770079015e2188427086a10dc219851b14f900ce5188a51018610c42138435086e26ec539803313be015c21a842713be00cc5398a3114a2030c21884370866172451b891b141a01d41c9806f073200f416e802d046e27fc53e8a2b14e206341e488b680df283448d8a7314a2109c21a89bb0bea279c16e838f07220e3423e847f0fc224e451c89ff14fa28ac175889f114a118c20883f914e207b40c680830699015e53e846508ce118c346886d032a1c9c3908729090629c402b839911f200f416e80350bfa01bc3468a51123628344ce8499133e289c51087fa80df11a403785af034611dc1fa83f903621ec451d405794e617d44f382dd071e0e441c68a511376065439387210e52120c26985af00f60fd41fc823504c2015c0a24a3d94a221b251dc90f0b95134e48d8a0d133a24e423e4237896606543908a7108ee074411a823709a60ba44c18a7c89a7128c1c484d3099a01dc5444a3994a21c9c394848303aa26724efc5ad073229cc01989df05c10e4e4098392946f030c25983ec946329fc2188427018612cc1f68a7d14fe10c421983f503261892517c37505b928b6558838894530e6416e4687816e16c22e4c0c309660f8a2e2c90f0fb10e4e4798a550b92209214fc5bb121e1cf43fb40c9833217142aa80c90d0d01ee2d7807b010f0f8c04385ae806729cc1c9803284ef27dc19a883304ee18d44fc829e901f1d74332880e944b0f3c3f38a7c94470ff4673405594da02f40a1805503a1287e47581b102b1286e2d3816f0fa528666848cd30c4d285e4d286831325056e2ab80f502b528562ab89b90db12846317825c9417037436a4a058136083a500c7f9132527f636f84a293f7242446b4949818625224fccdb712851d7653e8f0706e23c2219acde3066a378c53c88631bc90cd653b83351bc919b64fb8ccd0cd9157667b855c84171d740fd8a70840f082c10381a28193033c0648a730aa6115417049f799820654661487994e233a467a887893eb29fc258833103ed272604f85551391127653f849d092d24561f58ac10b5d00c6018831305bd1d36717874c8e5b23fc7554397872e2452080c1010e59277624389dc93e719e44e049f18c6627be318852e93cf150c01a8a6c93bf00d42fa4815850a16b22e3c5c7102a244a4eec4770346017c0e949d9850a0f824eaccfd03f233fa494ccd307fa336c49449d3896607420bac17507e1272e42f8a789393120c3b249c79066304c30f827083d711dc0f54269906609a24e2ccdd19e2242a424c557121e21224e1c41b1b891d361e1874c893b2bcc24e42698c3e09a24e0c999165e265a131cab5071104363498262820b041408682e8937f29fc1e289188bf717ec2fc8959006a08e409d4677871a19da271cdcd09c6373a4dec25d1a0e346a118cdcd0462373a4dbc19309f2153a4dac95d1d2125f64be85788b4314cc2d049b3830e223a4d8c38f098d161e536822d14f6030c2c388950282011c02a88cb8902232c0d1498f816e0f8a024c35900920d824c1c0d70a390f5622c83d510121d4c0fe85311c81097622c825c8a5f1164297426b88b209aa33ec4590cf9085e22c821684ef116413b429f88b20a7a4becb23093125ee50087fa927f16f449f47f98ff229ca4bbc68d0f6a1b624bac9b9018a2672370c65304c604c4370496f812216fc3a04933937224ca4b5ca7f1426217c2c54961818608b43b4805d0395257e05380a30aae1e8a1f4ca7b0182105c1f447879a1615742b38786929313140e5492b8986283c0e548eb91d6200c0d1445788ae24ac1e783e288931534224470799561c1c656494594f21fc445e804e9247155c3da812a921b373442c8dce92170ff4683489d90062272476c0e3129216923a0c7bb0e81111e2238a7291cf153442c883e918f29e40ff824506861cf43a147b98f721d0a459c54d0dce1b62449c89314ed22c600281a6914f1f4c3278208913b23ac473489b83de074244bc59b0c11224e47682e68d6729dc45e86b282d705ac53e488d813e028c33986450cb21d5a43bc92307b921a60f981ed1511005e00b801105d103a607485f4908f1c6438d819888eb29f423a82fa905329fc35c85788ff3115c22d8a7b134a29b22f6c5ed15fe1c0a22ccd290472349a042c459010a1fd46504085810a32e23faccab195a2b3464b47578d9e1d5a02cc1cb00b20732246c4c3091a160a1e4c1890792226208fca7114f228ac2cf811e8fd7246c53d428f851e17522e8c6cd052620f217dca7d09aa0bea182c30514fd17362e685d10331071e2bf81c68fbb29e42c68b310bb902061d68903071101160d1847700be0114025896f01011f6e4cd8b1b13211e9e539838f050a00f20b6cc8502aa29b465a8cb702da325c2b145d383fe155c36c43958ba60e545394671856619c23d1c0c50da91c0652887b30b761c0239ac5bb0f251c364dc832a86df231c1b7470994da1b8c32585a48d9b1fd453c45538aa6031a35cc87714f11ace3f188ae88f3028423c467b8906244a33bc391151119c61c783888bdb161430b85fa8bb70f1c1e483ee8b6b243c3114479840211e21afca7706be2a941b045a19bae15a43e84553806a29ca2a7caaf044d14fe50684a089bb19ec3388cfd19fe)))) (q (q (ReplayFast.packedGroup 6 0x2184283408d811a061c538896f14f10236046896f14f102361c8802d14f610cc21b8435086216fc53e808d12362834257875d14e2065c20083ff0aea08f22bec57d0da912be2198437086a10c42df8a7d011a12bc0c38a71145629e2257ca7d086610dc21a84310b7e02342578a2b14f112be53e837114e2065c53e8371005a29ec2198437086a10c42df808d141a118c22e8391084e1a343478689045621943e284a30a5212bc254807c87f702543b44197805a29ec2198437086a10c42df8a7d08ca119c0468a0d072226ec2ab8091032e02442ab87b5043a1b5427783fb0699065e12d81ff02561b5406e857507de175453c86cd10be243c2e2852d091e2484359408d94fe076c04683ff09aa065c2ea8a7114f215ec3a0475d931a1a3c344886513fd1d4e0c3883089570c1c2b984aa8e77051c20283348e6302bc3fb44599b6e36b42918dc100661f4470184588de315fc2cc4391872229f2353c239044d1a763598892872329e42328467072202440ca85bf086626ec20181ff04b5172637886f7034d04b60a6812c880703b4093895e8723118c22e846708ca17240168a7b0862109c21a8433072229e21c9c0b507910e4653987270e52120c3908a710d1a2c9c506891b032a16fc42f83930cde18a41c8837505ba11b41b282ab8fc20aaa1c8ca71080628b40418391071a21a2314c75f09aa1262201c0d7080618a2337c7b501d9198e3da829e88d311a4539463584721e6402a46298baa15ea2fec0b301620c8c3098b030fd1152667e820719fd0d0e19183430a92157e58686128217042c48388ee811b125c2af840107fe023404785d50aea061222cce1900ea38bc6ff845881db243c2ab860901da134e24184d28abf0bbc2af45c9832a16fc2188435086e10cc0728a7c8afb03742bac0b50b61039604880e5016a2264538874114f1039604a8a7f07de0ba424b83ff0ba9037e06f80e50db115ae53f82f111320ba22afca790e8229c229aca7f06621cea298c1b1034d03ae06880ea8a5b26144c5825e8a57030c1ea4529949e1476409893e88d30f9c4f3846889a7155c48780f50b9511a651485f8852f1e74545413f88ca155c2188427086a26ec1f784a514f21ebc4878a210eca1cdc14b83750b5900b609f84690862109c06183d5005a06540c38a710a3a217c53c402d884e10c423480c307aa00b409f843304b607fc53e84d310be29e228ec7fd14f1134e2ab8431086e129428e889901ba29c4180898d130e1282252c4650122119c2ab85bf13760fbc0008a79121e0d4c39e859b0f46172c4c2898b0906049c12f413f827e29f211ec5d507dd04fe0c98431086e08f401685bf14e604fc231845d0862109c21a8437086629e4048855709a6243c3a085d5052e29c41ff8813094a08ac03e423d802e134c53c422b845608f411345219c023852282c3f507d5134e1f7896f016e237225ac84f034d11a653f819308d104fe119813e8957022403d878e88db15542a9413f895604fa234c431084e10cc53f84b3146e18941fa8a7c88b338541e18e2b11fe25747558e911d7e3a9c3328ebb011214943c7844f8cc601ea03eca7300fa19dc2d6407d80fa19dc5448077071100b62dd802c87ab130c50683e2805b00b43cb8a310e2e28f2016ca31005a217c53c433593ee20cc4b842a1866a27dc41983d483fb0cd441989f708b20a843a981fd101214c471d442d8eba2012188c9f710660c42172c9f710660cd422c8534854f0cd44fb883308b20a9c404880b100e1d4c0fe855f05c9109619a89f7106611642964411866a18d212cc9f71066116412c43db906627dc28243af866a1a721b4c33507b503fe41980fe86ab0cd441989f708b214a2190c83313ee18a214ac83313ee12d2138c33513ee20cc22c852a846f20cc2be4235906627dc29041d3906627dc45641c5906627dc14a419b906609c20b3c8330389051e4fb842c828b27dc4198424819327dc337400b93ee002c6678ce481131d741b4407b8eba0eba03ac3351bd900fe4fb8ccc806b27dc6654033866a37ba016c02d08ba29f2016ca310186109c21b803304721e6409d8a51086210d4539802d019228c40618427086e00cc11c8799027629cc01a8729007e261410987310aa900fe53c8a310e4229c40618a510472065439387290efe01d425984c309321d7c2198437086a109c3cc8141098212ec0a284c5086226ec5138a7d08ca118c04484830ad6267401f87950f3601ec4cf89390aea22ba01fc5af089e0fe401f40c98192051c26184b302ce1ff453c40c99462030c2138437112a294421884350192246c53e85c90b5e0f8c043846307ea113c1fc84c30982066c3fe8a78833729c4044803f0ad5059e0c38a70828f0f8c1f686d1092a066c0cb81850baa0fdc53e40c981920fb4023848114f900fe01f81e4828b29c4512846d0296051c24c80890ebe07a203ac431084e10d44dd83e307da07440e5807500c20d541cc848309a500ce0198a788193130c259825e80eb16b401e807508ed02260f68a730cee00f4190405993ce1a9c09d4057846a059c0a04033806616140308a31147a1c845388195018610c421384351376015c02c8a7d08ce01ec2d78087011207c40f6806e811308b40e9407b8d1a1c9c394848314a2246c5068499133a289c51089a312720aac1b280c91392) (q (ReplayFast.packedGroup 6 0x243c01585b70b9500ae2ca860a804b00ac0768927005a29b44c2891310ca084c492806f1612070c5388187086610dc21a806f084e00ac0768a7d032e02444c3802d14da26ec51284650aae05f447c802500721a9a0e1c3390b3103b60168a6d14fa119c03788f911ee00ac4dd80ed0cf2155c0be81950326061c53887bb09c2285438a80370682219426b8759148e070a076c02500de08e40168a6d14fa119c33c89bb08ca155c0be819711f200ac21b84330a9e00e41134025886a109c0168a6d00de0e6427988f30866022c1f3846708ca155c231803d0b5a0b744dd8a79004a243c0768323109e1fc441f41c394060dea0dbc1fd04e238342b2863a832f29f40158a51005a29b423384650f3229e4048886d0e4e19ba094c1ad0a15047e05d85b081d31fb425f40879b9a1cdc6e7408386ca21b2040c5410c320f9a03ec7210e0101de0d4850a80df01bc53c818714e225ba037c02b005a29b42188427086a10dc21989bb00de08e43cc879f0f4a08f4113854f0072146c53e40398cf207fc53c885f0072100c3a08a150aae243c49386e114e21ba43068453118d01be53e89bb005a29b40158679010e01f453c80ed084e10c422e846301d202041fa806f012229e442f8741121e08bc08f8a7080df29e403e845d08c61194016802b010e03b40748a7b084e10c4040841707f2104c1fa8e9f06f210d421989bb145629c403b808303da07c4037407799060784042866d007e29b42bb8c97194232d401a8ce109ba29e451588790cfa29c41fe8ce91442289c744885f00ee38dc6db86790aca382c2488557121e158c0a389c51a4209ac14c811f032e29ec536867915d20d1c27983e3013602ec301831b055a29cc1cb86e9134e04a20cbcdf5032e284c4e889cf139a334c779886d0c4e344c317863114e6368c12e852f108a106c22c869b0d7a0da420041298ff60f9a08fc5570dce112430c85d309de1842074c02b005a29b433c885f084e10d44d287791236283434e833115d20d1c1a484f311aa168c25c809b0c8a1b9437481cb039a00dc0748a0d134a070c515831914e206dc0f981ce81d31d6424c898b0116039407440ed94da19e42138435137629b437185570db60dd40948506813329b433c89a50e11021e2188427086a10dc21987e714f901f603e802d14da03b404c8a79086e10cc11c87990f4a089c2a781ff14fa00b453686790056217c2328039121e05c450a8557035a129430686e914061fea03ec07d14f9020648a8a7a80fb00b453680ed0cf202640158a7910be10c42138435086626ec232845d08c601dc0408a7b023e142425786e70892153404d896712da1b6406e83d507c616bc04384a103fe13041fa826100f9047e04c80ed005629e4232885f00ee10cc21a8427005a020408f8228845f29e448787b8845329ec015885f08ca10c421384351376155c4878229032e130c1ea83eb01760fdc2ea83ee845329ec2188427086a13141f183eb01760fdc2ea83ee832f224c3f88125107d047e53d846508c611740168a6d0cf229e4015885f0862109c21a843708661b8c0cb8a2b06e2047a0cbc22909860f541f5809b01760fdc10485d512ce25b426b857b032d08a653686e308c6117423286790862109c21a843708661d640cb8229013616bc1fc83f70b6217542bd42298412259c4b68498832f29b433c89bb0e82100c491811f14e207fc11384cf045208bc03e411f94e229b437186791376155c49185d30db6089c06e8229045e07a40f9807c810329e442f807714da19e44d287090ef228340e1869d01020e3c539408189e628b4040884d0636191401c808b07ce1c0c30e860106b503b62188427086a10dc21987e714f902660168099005603b453e8433086e08e453687990a9e089c0ff8aff0cf229e442f8431137611942018039121e28540d689270c7a025408f873d0d3e1a8c46388b713a2286c53640ed805a00ac2188427086629f40768a7914da19e442f89a50e121de4506869d124213541758a71121e1d42076ca7b096614143bb4099884e10c421a843708661f9c53e4077949e204c412402b886e29fc0168a6d00561e640c98239136e10cc11381ff08620254213843514f208f403b82e9035a00e428d8a7c80ef00b4536843700561e6411c8a7f136e29e403b8a7f0866064c1788a7c80ef29c43a0403989a603b42bf8196806f027433d4025873228b41c48099004a01dc1d2803700720ea2015ca7f032600aa234c32307cd0ffe53c88c1106900ae53c802b01221d021bfc71f07fd00ae53c8433086229c401582ff14f900ae53e802d14e229b433c8a79086610c429a8427086a10dc1bf89bf14f6130c4d287090ef21acc0d388930b0a0e6427982dd14e60c6c04d856b0056185c234450789e6180a257ca6d0dce150425c449589861892200c6a90d610e4664b839087ff16740e34391846e1cea180c555018d04fe38e871f0906222c25e80e58fc21b22046c525101d00b61ff802d14f60e4404680e5012a1ae4506891b086210dc21989bb14fa155c09f86b914a2088434687b50da215f4174413f827e025424a82e914f202d44b788dc827f1b443e2852d0b16291c520813f031e15d412d80dd03fe0c021ffc431084e10d421b84330fce29f2072ca7f0b7e10c421a84370866064c0728a7c847b1f9c53e41978b36) (ReplayFast.packedGroup 6 0x20da0aeca7b05b217bc27284c30c96126c0d3837102b90b663a281a70c9623b20a8c4f501160b641eb815114e206341788a7c82a329e442d88f30b761e6404087b30b3e29f453d8287078a26940ed819305d613541ab87d702a21a7216cc2d9078a29f219bc53d066d0b6653e83d709ea076c23782c709aa0dc45388a730ade0eb41c482d9021210ea2b7ca790b3e1ecc163846f0fba042421d82d9145a20dc311415194f6192c2b7812f02a218121abc357068a07da412ca7109aa03640f147d594e213544484205888a08120eec7b303b90f5e1eb83c514f90f5e27a82c708de1f54198833f020a0f5c21d47d580fa29c404584f50bae1e641438081104a13d40c684b30faa29f2412ca7b141a269448d86dd10490f5e3fc8a7901161e6414385bb010220cc03e8a7108de0f5c129483394f6283448d882f915e1b7416b482594f20634143885f05ae22bc1ab87d514f913ee27d8a5114fd1d9e683826a840f1d9c4588206901f0f3c4c847d190c221743e882d0901309a440447d18f661f42405cddb00651b0e4f785670d8505065368441028120260aa8504828329b41168140886710cc4c84141818605023a3c12110860e6a309c7fb0c2517963f985c4838716140e142c38586179201cca0d0071182e2f3860a85170a2c13240e78e8e153407344398b1e2cac21c4807831a2482402c1ff04b516be50885af04b902be05580ae854738ac15147ed84861a3a3cac7950bf11fae20e8dc4872738b415140f981f20e4a073c0e70db51f5e2618a0d03ed09be137829c864b368c539849100ea37346e783250c65037e06f81a68fa3167c48780cb039d0ffe59583fe8f8b14d457a838681cb247407247b982ce158a3d8cddb04a91ea670586368f3b0cec1f7478f85d20bba1c3c331070d19767498ea71d82197c183826f0cba0a723bfc0ef105d18ae4f785328a27144c3154777923e1c74320865502191d762488075121a18cc48289ee8ea3155c3dd85b48e9b3a4c7538ec10cbe0c1c14582650cbb01ec32e8ebb1d7a0de43a0ce870ca115ae6698cdb0bee15aa39ece1b1c5d1c8e1da84b312311b0e669829513de288c0e9462b8c5616ca2efc8c10bbd1a060ef834c8b8302c4054889286ff17041bf439b873632aa33ec0f7094919ce759889d1d6910b665585c919590ca614d842d1d560de475f86c30651179619d87d68387069c16b85e4814b029404e81c2801b0054006896080fb1e6403e435d814e1c8c446418f8772063c1ae42998cfa0a6210bc217053118fe33e8680875f085c340428b81120a2a137c08904dd00ce01983ae8c7b00cc70242558066380a01fc255007d0216042803e84d734841354035996e00d2041ca510105164e2c98a7e8c1b183453f452b956a14aa294c8470c7d12960c484a488f3219c29441ed83da29b2072c85d01c9065e0cb8a7e806f027c01b4031806229ca02bc05714d9016622d805886db027423c40a181420db22e9c2430ba50d9e05283668c5f065443d45fd8ce618f2106c09b04190d3e1db834e86eb17f41ba452f8c5e14ba39dce190e991c064ae86391c55156e538859f0ab51b6625981f68d3f1a7c4ae459191f216420e9c1d30a5d0d063588e2f06811b2618a82348d4f09dc700404183c601040f446a39a0e28422fec5fd13891a7e715869b9c1638521a1c7b5039902be057834287b723dc545425d87b60972347c22d136519ee1b588b88cdf38047058e148cdb08b40c982268cb316542f2455f8646157c2474631828e17da317c32107fa18c2306c84712d5182e75d84ab8cbe1974255410b91e616f408546038b360e8a300c4ef0da905b60b6803480eb376403a45fd8b5e341a2e6c0d1034516c648487d88aab1eec2aa43eb94f60fac55e83e48b5f159c674458b8b1614ba2d0cbff190a29b4609861f0669127653f81a109f212720fdc90b14e107e667e8cff120a07ec0fc856089c3204c270459d85363aaa2cccdcd10a6373a2c9c3c113e90c9642783250a5e0e942c5c4270c6115f62be8074896b37346e7890d096915f66d185a114e515ee03a89430fa115ce6e084908ad70dd41fe8d068aab19644af454f879a0f2c1f7453f924a0ce4378821284c329b422a837a848329c412082608a5b347c135452b94fe0e0c04980950dbe076a284ceb311d63ad2283c0c313a5141665a803489c3265459d899089af12f4062899889a71fe422a87eb1331133e07b8982899b0c3446c44b98ed215d2254ca7f123614fa252c0b511310e6e1cd8cac8923375c03a44579a0e115a22cc563028d115e6e08d1b04ba36aa229c71f0de110de4cb8b1f133510d60a38cdc8867115c4ca44318b0a1792213c1470c4d104e2c985fc8823197403dc57300f510064f8841087eb36b46e043d5941607921d4cdd700ea37fa0a1ca6d045a03bc0a143a5995632b40bc81b10b910dd666e8374872f29b411688c486f7230c536437599ce24bc6788a1886b728344ff43499a3609721a3cbff1826187c190434187861af447f8eab1d7e0ca632f880e846b08d4539423d94e60acc33b830f05c508d62d68a9f05c508a611a852e84173acc50f8eb483db1b8c32585a6839f17340cc8551018d07362698557121e225a0cbc4cd09521892076c633082101be1948a88807314ac53d402d99fa082c67f40258b7e0092015c5571622))) (q (q (ReplayFast.packedGroup 6 0xaec1c7809f07ca033c1f3406d864e06b40c28a7d0f4e29dc262804900da1204060851e827b1e6431a813c87cb0f9476344078d72217c53b8a7b098a29dc53d80951d8e024c1de8285087e0aec1c7804911c50f9e0cf848287cb067c4f388da87af21bc76382bb10be29dc1c786b909fa28b21ddca7704fe2364039835e8743042427e85db0fcd0d6613c8358858f29b43d088d482b30ecc27e82c702b10e7632a876e84fb09e4021406584fa019403640db81b629fa1c6ca6d0cea1c221c4ca7b0c9e283c0b741eb83d629c21bfc86f01b7036c59e883886eb193c50785a886ab29cc21f881483073bcc0c1432985261432185ca5110d90c0e26184b70b050bee0c3822d090d040e4d687e481a7061c08180bb01a505b6282857702d90bae64b8a6d190615dc22c4137829e04dc10442db9192234454542d986aa18ec0fe82c38aca37da154c275051d0a4653d81a305020c0a12ec6510cd1094e716895c827b04f40d1424f931e29ea029c04900a5012e02f804b06c5090666d887919ee1e1a075c1a308ee03aa0e7c483039d051613486671942141466e814506ea051a0fbca7f09660ed40fb423d852a16ba0e9cce903a507ce4878595117105e60bc8a6d0aed076e539838f11b506e6198882882af14dc0ab41839d3e0ca453e414784d2199c65085050ac6051c2b58cd3052a09745118a1082c71114400415988822002066c52502ba1d0475e402f858e00ba050c0c1082e0f92017c02f08de29f41d98a73087e0d12047c39d061501c63da84c8809f0d2c53c403b94fe097c24c8195069500be53d80a114fe2834027808f079e060c2508a710486022c53d80a114fe2834027808f079e060c250825f032a1264538875f14f229f406c8241049e289c51085bb0f320414539807108de0d2c06681f103e60aa40ed83e7005e1e642dd808114f60f9c30b87fb02b226a42f784e50fc6192c1dd402f8ff6101c0dc82910cee11dc2d682db007610a4017816283b7150c17082db071a122a0c1c0a114fe217c53c408f8d06028453f8a7908de013c04581db047a094c5138a2114f629f41488a0d0b76060c06d8a7101b21e6408286d10712090c39387290fc21f8c1a5819903e211dc29e803b07ce0eec04787fb13520e82129c15314f508f60508a7b009e29e40ed8a7f08de13c40a941db814229fc42f8a78832f0c8c4ac418b86ca097a0c1c0db030e29c209fc3690d51028627a80a0820b26ac2c840a194f629cc0458a79014229c40c6807108de29f41e28683049e0bfc26a84ad134a081417d89210d660bb40ed854305c20b6c221843d071a21a412187d4819715fc4ac40a194f61a0c53c804f0f660dcc048871f0e3a120c3d985b50fa2154409f408f81e605940b1407f83be032a027c04f14a229fa027ca5514a2013c1e28a7c809f0b1c27d8a7308de013c21f81090875013e04584fb14e601fc4c5898108de0b1c53d89a50f3229e41028683009e06340cb853503060cec082833d0876110c21e80a108de0b1c082843b087a110c0c68535032e29ec4d287990b76020453c82050d06023c11e8a7c81430ba40c581ad0136168c29e80a10332114c11e8a7c830706341788a7c809f0b1c53d89a50f3216ec0408a79040a1a0c0388a71032614d4129808f05d2060c4878a790b3e1ecc53d85bb0f320b6402742538b761e6453881930a6a29e41bf8a7b01021f5c41786b30fc2076c29e819914fa06b416183ee8143094c050423d831a29ec03884ad09aa093c06c86b30482076c2a1823c811f0b1c53c837f0b3e1ecc53d89a50b761e641028683121e06a453d8a79011e192c32282d70332163c3f082eb092a20ba047ca7b09ca0b6404787e883b716ec3cc83a10775060e272809b041e29f20bdc59f14e1057e71589b502b901fe0af833f00fd057e27d833f03b6057c53884d514f9057e4c0809114f20b1c27d8a73040a0cfc0ed82eb10c2217453d89a50d060f5c3cc85bb03261f5c0af87e310fe21f42fc87030646192c211415f8b761e6453c859f14f617bc23d86dd0c8a066429e83e7109a0eec30d861d02f6057c4a887dd03062914545442391da16a21ebca790b3e13ec0ed82eb058e15641d685d70fba077441b43bb8f3211a2038c2c700e10dce3cc873481b729fc39080da80e301c41b983b314f90dce539807115ba11bc1a2c10909fa10ea038c34500e20dcc53e808b050e176c1c4ca7f048616ec3cc808114f229ec53e80d9141a217c36881950e420e243af89e5069607240f185ef03ea077c0ac88c10c2e10c21c4ca7f14f2217c0a98a7a86e701c45288a7e86af269448d847a868336ac2918dc704aa1a5c70c80330d5e0d020a9c15314fd093e26d824f08d50d16538807100fa29fa146c6cd07e1094e366847482bb29f474f837908a1055e2f48a8a82a3253c759407189ea0f5c038807f077611bc163810508762b74539407f89660eec27a819303ed01c60a88345067e016c04585bb0f3202041eb810500e229f40a88a79067e022c22987b309ea29ec4d282c70b761e6404083d7050e0f14341819314e608141ab84bd121e29e42cf804f02b901c65388071078a29f2038c18d09ea11bc53c82c70876065c53d828714fa094c256807100fe22bc0ab88c105ae0a340ac81b306e6108a1abc1a90a7a0ba450285a2809f29e4460868b009e) (ReplayFast.packedGroup 6 0x29dc539838f00970d7c2a28a6d046a01cc53b804b03461c1428a868c86070c34278405594e600e453d809114fa176c34683cd14a20f3c2b68215043a08841c0809501261b7c28f86b910be29dc1c78b3710e6088c291809f035a1c9c1d883ef060629b4031805500960d7c11a80730346137c28a45238d1a294443a84088a3f294434683cf0a3e1c9c39484088a3f294406d8a710d1a1ed42bc82fb121e155c1a689b90c010f3653e8a7f079a0f2c1f7438187021c5c53f8a7d079a0f2c1f744718c9e1ad2190c32107fa28421c0c0390702024c04a8a7b06e21b7c53e4381812602545288a7f0dbe29f21b8c47114fd0b6e16d8e228073024c01c80950e2629f2035c0c1113500a60358029030903564ea8561120900e61b88a730072088c1108093107629f406a8a6d00fa053453840d58d0e037406a853b0aae26e434686d486e300e4112822107020dc21f6c21313210b2621f851a813b1fe421f8998807300e453b8225044202744fa416190ea1ce205bc92704260c9c39c409d807229dc5398285016e29442eb8091071e027416482dd13ce0fb40b087270e42073c538800107de034c1a18a7882c308542eb8221044600e45398160898f130c258825e87db08541108223007229cc2eb872902c329441a883ed10d9027601c8a77042a0884111809514e60e3c4938925098e29f448d8161007229dc04a8a73071e249c49284c7013a0ec20b0ca6d08aa05840d58a78898f29cc0e7850b14da279c26343ed94ee1e645368455018622541f68a7c89030d3c1f7416192921314061805f112a058205bc51f007229dc111822114f202dc1f7834f14f902de05b868711be037424080d714f9120653887210ab50fb622a828512921314061805f09020fb228fc03914ee29b403e8a7114fa088c110834f029a0fba252c43f004a10ea124c617118219620c5c5fb14e500e653c8223044a088401c809512de29c453e839d029a0ba201cca7d14fe00e4536807d14e21e642eb830b0e4e1ca404a8223044205341f780010a1500e6539845514fe030c11182210bae085453c803914fe1a1c06e87b514fa12945388721049100e61f7800104f600e40c5809f013a073c287c53d13ce04ea0c5ca7f10be29441b2818b0426166c0e3414d8176226206fc92301bd04c6098814d0e5513ee4fc849088d73704248846b1b9d136e01684da89e309fc17141dd921e0772273c09b01860c6a272c85f14f1136e2b3890514e2000c4ea81a289a71bfc298817889931c844a54433902619e44dc843288e3246c2384439887229e2250c581000601b2211ca6d14f6193c4d284950402108a24dc2fb14560ca2238ca0f04bd05862388160868b0aec1a24497830a0ef4343449594f6193c245c9a502dd121e3c8878b04bd11ee0ff87bb03d107960ef859f03c908162a380c6805f00bc1028a6c88df29e41a5858c886310c4422417b83fe090c0bd860888d712443ae884f1b990ffe4ae87a91c59013653c8597118228ac42f83ff00990eee515835a81cb2044072435b90be246c1ad416194f6068c2408160823f1c4c08f41db94e60aec0ed433593ce29ca160ca7305821bb20cbc8f30afe065a175c26905d50c46188833514d9028653d83e915ba02821b8c6d914fd0bee1b88a7c847b0e5414382dc82430ff40908a70838702cc05480b1038500c617d8030807f00fc655808503c232146418acb195904f653e8371146501a63cb813c80cb01a40324147847a051a085c85b02150e760c688b4812f0f1404b41cf83aa073a0e2c3bb14e5028e051839c828b07140a243518e2e0d42131c79904c50dd61ba8a7a88d326e44f940a1814229ea038c5bb00e1081615a8204870f0e1c53f44598f8a29fa229c74d14f9114605985c087a31114269432994fe0f4424b425f94fe160c59b825e85630ac419441058f4a0412103c76b040d110e3918a7e80db01b4710443d94e60e3c376401d803a00640bc44318046007c0bc44298cf2143a20ac4c31426105453b8af113b1102e30d8794871b1e641c6435986b229da203c61712b10fae0d9858087cb281c4bd43918c960822175c39105d5062e0c58a7e87af29dc142844a81e3185c078861086a329441a8408d9d763bcc04643ad86a61654273428394fa103c563840a84fb1edc0b84045808a29ca131c2390ea505ce05980ce82c30a0c1f5409789ea1354403406d9c46251c3a54045808a06b4763885f14ee1ae41f7806d04fa29f2036c6b910be29dc4378ec705760f5c203891b00da21cc43a80c5008a025c0d683ef071e098c1d683e51d8e1fe421584450dde29b4366864514fa082413e86e70dc626e42ab883f019e05840b985aa87cb09e427e809f12de29c44dc855707ce10a44dc855707ce025c76389a50c8a13cc21886e30ca60f9453e4431891e033c33181ff0dce169c07e868e885329b421485570c32184445488e70b5910a606786410ca629f43ab83a1030e1c9c402812a87cf1fc441f884f0b59011643988751d8e0664022844514da025c01b43e587421b6a067c323034e1654308404590be29dc4398875008a09e4439887503323b1c4b78a71102e29f42ed83ef012e19f44898a6c808b29dc1c78ec70576066416e89e7102e067a018c22d00620112036c87510be1ae453b82851d8e10fc15d838f012a024c1de806d1d8e)) (q (ReplayFast.packedGroup 6 0x9ae24185e480ef084c493807683df155c0f7424992361452112c7290599088e40985b083a3325c2bb81d0829f0904296412f829e04bc36d42218c3a240430841f594e2061c0fa81e882330adc08c87d283e723040f9421d85d6189a10ac3eb00d9081e16d8e2083f71a5c34c89f91b8907c6134856283df243c30a41e78ba21bba0eec1fb0691075642d893c83a3328428240cb91e6170c06541cf939618a20e5c1e707a9071e1da897e838726e4409899483770ad4164418b9372171c25e842881af14cc06b4175937213820b6ccf51a1505964a689531515037e06f8a7c821b1b8c10440df94fe064c55a845881af13ec3ae409b800a29e203eccab195a1bd437c8a8a80d326e41cf40598e0e134a028ccd307fa08a2025c0a901561cc2014c57714d900164b78a71005208941118221043a014453e800514fe0bbc26a87d50c4a06ec44c833b07dd00160258091000a1e1414f87f10e4e1ca4241890f007229ec48d8a7d12de29c40148225044608842eb80df0fb2026c0b240058122243c01c8a7b123629444b7805114fa088410e805900fa0014048890f007229ec4b7805114fa088c110821d0bae01a40ef834c80b301640ef834c80d321cc43a81d5166e246c5288a7101b20b3c0f1848d03e21ed43c9837314da26e453983d100d101f6048804b0cc5016653880d9104a078c17d857880a329f404887b500960a7c1108225005225bc53885d7007229ec025809101be031c0498059007229ec2eb80910f6a02bc4b78a7104420894014821d0096037c04a80510446026c03e8a7280b30d0c4dc8557121e1fc404f80a7035a20fc53983b107de20ec427838f00b229b204dc0c70d1a29ec44c80d711d215d4086809b061629b44ed89cf134a015429e80830fbe1fbc0ba85aa82cb01f4539410d94f6226406b85750136122c536407d812a01f41f740df8f6a29c453b82ff095a1acc14f405194e2246c53e8a7f018e0bbc03184d514ee0cfc06b84ad03d21acc0fa8050816b1fe422289c080ab026c05a85a28097012c5388029007229ec11282210bae1ddc04881dd0f66167c2a8805514e2126c3b687210a69015653b80e505a2222c0e38198809729f40868029007229ec11282230bae024448785570f6a0d3439f859b14e6012c15f82bb12361c2a025c68d0096294448d84090e4e0152025c68d0f6a02e405889b901be1f9c3fc84450095043653f84d500520894110821d012a0244031896f01ae243c34081e281b715943b140c794fe1354194407d855a245a031c78f14fd016613c823480ab1904329810c80970e345364029812200a40e1804b0bb629f2025ca7f079e1c2a014ca730bae088401c8a7b079e0e0402a81c300b201f40148a77057e012c1cc809514fe294410a80db035a1c9c1f782ad04be018c26183610a8a29b405e807f018d036e1e78a7f01b61ca424140db94fe294412f892b00c2058424140c789a208d202cc5db14f9012e0e18a7f079e294402584c304be1c9c3948483038629fc1e78a510096130c12f8a730e4e1e142438055007229ec11185d7042a059402c85db14f901664c989911346267c369873f0c36187418c849910be0c9c014850f018d012e02581c314fe294402a83cf007229ec110821d0bae29f42ed80590052217c50680db0da2054c2438a710f0a0bec5108a271322264c06c81e31346267c36981df0c2501661c08a73007229ec02583cf038629fc5288a7d0bb6285c536808b044608842eb821503960184205816d0f161e0c3498695090e0c742fc8327140e016430e8579086e0c644d7416d870229cc01c8a7b00960f3c0e18a7f14a229f42ed8a17042a088404585d703960184536822302ca264c0c5899f00b217d43be878104be0f940b84165879e10ac500404b94fa070c01c8a7b009601f653f8a5110be1b4439387290905012e48782bf00fa070c53f8a51007229ec06d822100aa29c41c08cd30192022c5ff82690cce021466f84dd1826187c07f816d048233a4494826b0532085401481d103de0ff40238e9f0096176c7638e37038629fc5288ef3079e00e453d8da3083605944d286830a2905966d18a731bee3a1c2d0807f0c4e01b42848a111c160d0203ec1c314fe2cdc1108381042a00a40e880550bae29cc0b28a710f66167c03e87210c0e183c03f820682cb29dc53981c314fe1ae41108215070200a40e5806103a2011c2ed8a51079e00e453d81ef079a070c53f808b00aa018c13f83ef034606b403f8337064d012e0e18a7f14a2175c437890702ca070c53f8a51007229ec1bf8a71120e21bc02a83cf044208742eb88f311c229dc02584c3077e121c24c878505f629f42ed80d91322078c369870e809723cc0148a7707060ddc1c281c314fe29cc528803914f60dfc538805507020f3c11082150a4e07440f78a7d0bb61514025807f11f505964778812817b008c00f8a6d017a05940a141c3812a024c36f8a7c82d31614124405180a2069a03fc14302d229b2028c3230b2a070a014c095012600a436f8a7c8053024402883ef00c60004049802914ee0254156805507020f3c01c8a7b044208742eb821514fe294453e85db00fe1e043cc825f14da130c05e83cc80ff29ec53f8a510a8a29b405e83cd121e29fc52884c30376121c01d825f099221d43c2872706ca0b3c03f81ce879b) (ReplayFast.packedGroup 6 0x3afc29245d18f5a1efc54545cf94f6247433541678a4a059a2e0c61f078d12ae74387aa82cf00fc0b344759d3e29f4705853b0eaa0f0c1528dff1c2a11d2053c551014d057e0af84aa8b4f25cc23045a192e6121a23ac5a112c63a1c2ce837908e916867058a791d3e385415383c30e5a1b0421085a082072694081805288eb1af42d344219d3e29f475f8ec11d663ad43e08ea7084211d2056ca7b08aa02b22dace0b04c9162e355873d0512162a2c2c6bd0b09160e0c485828b63147c14545af8d561cf42b945ab853a18dc14483930add168603d85a082cf00d413740ff82ce203407f45a780f63afc2d0c5a104dd15ae360856a871b3a4414d838d0bce159e0c485668af71cb42bd45a18cbe00d22cbc73b0111163e6d183cc8b1b1fcc3e64265853a385435882650b171af41e1858583121cb42c1c28b0af73afc28f45758d521d542b9c6b1078615be35e872d0ad7062475f856784de147e32f8088854309c471682a089bb194475e429b85361afa25cc29b1d59113e47f86be871b23fc75642a79c3638c214ece190d59099670c8e3083c30e3426e41899de61b120a2cef30cc90226779844e80f73bd4362403f9dea199201acef5089d002e153803f03c232840f8803519b6157429689c30f62386471783c311fe3aac67889bd1b5637042488dff1c2a38ac4ae8e911d4e3b04292807b0016137431f83cd06d21aa435886c1060e05140448f1e828b0994280829c80ab062402a400f801e12e205cc0b9028906ee1d981ba8027003c0094373941e0dca1dcc32f0a3d05ae0b58a7c834b0694538431184d20c420a6c3b9029909a60aa826889c729dc02480930eb5119e41d828e87c3138c1f043458766119c1a245059372212220fc19303ed03fe07f850487970da4355434194fa0f2c1a04401883e255c40184008ac702ac24842078b021bec1034535815608521a2c43f0689086e0a8848d043614d229cc6ff0e0e14e22b0c5430ae511861f1846107d5156e614862d184d15660a8848d151512c627c84b08a8f36b46e0837e87d329ec25983e88047368c07640218046008424540ab815202ac25a4545816602e425a45438032006c245453b9b46143a29cc8b102f114de46982308493294412445359d663ad40a8882712aa1882079c467078a03cc175453185d20e72258c3b50961149e31884d281af27bc06b8dfe8a4701d46ff44df99d2137c5384435886a1052258c331096225fa28fc2b90ddd10064228400840f081c2c0450f9b5613b227fca711b46270c12a84d31b55057e70a815e89bf10d426f44fb8a6601d2278c33505c5081e37e820689db0f5412a404f94e211dc02744e3879e10ac3fc85148863115453943fb864227bc6d18a7301da10c413b436d992e0db411b83fa892f0db424b44db852a27fa24bcc9718262ffc30f8237092d100626d840089c329c467483fd0b1511d623a8e9089bf33c4269c3fd137913461c18e36899b29e448787cc8993204453c87f30b8900b64f7802d0a5d11f61cc838f08f9129e6d6853286070c0c53944a38c3e0c8224dc4a714fd0a3e0c282ad051d125e60984ed07f5123675989551d690bae22282ea8917138c53944879016118401941d182aa0744642446f94f6061438980bb074d0db664b836c84ab1ec412a846193f23702186c47703d6077c237428194e60c3414082e087f710d4202826885bf29cc1e882de85230fec447415582aa141401a87f503e102b6230829080ab015405644858f3e2a2a20dc631137a0d241fe841a88eb25742508e2a88cb304c30f8236878f109c4068320852703bc3f6416b878e0a4c0b5444b94fa1194141427f94f216542ef41a5834a09fa21bc3bf10f110760f884268837339c213441594e233a41fe8cf10ecd059e0b38505006a1fd43dc436d86da328401a81d1190a1ee2205ca6d190615dc404414f84d210d46428576819303240a74217871a0efc26e8879042d03fe1b680fe84ab377412a43eb9bba18f2019cddd00650f8e6ed863c83f710740fd43d5883a371a1e6c41b03f50d266848348807f00fc66f400b807e002a042c08519bd0efe0428ce0871b02140054311862217da190c3110c4d09a61888cdc82ab09a40aa42d184d2199a0b3c16702a90516058838c80cf0514190406580ce0192127c24f14e506761688a7e823f24dc0ce40138026047a0cbc5cf032d0dce20a8a7a828f05140a3424b83260dca0a6c189029905ee2668a72814f092c0bd40a3814e028a1cec3b507390ec64be8a7e866f21ac19b439f850e12921c6c7d30c921ad20a7c4dd029d085e2968216829f053c10b416d902e05b21b6c1670ccd05b62a8836c81ab29c467483fd02d900b6016801d0e0e035214ac85f14f1074e14a81d287170e2c53c41d38d86074a172c42505ca3af2080c101092d097612e807a818f031c53f4381995632b400e820b0ded0dfe2bd849086e706540c387fd14e10d9627a83c5094501d6248807513f218ca1b0c27b07c50d3653b885f04a10d0653e829308e90cde39286f0865329dc02e844a8617113453c42eb857613d421d42db8e6e0b7a102c539040906760ce898303090b4651583390af10b364598b1708910b2613784ff0515093e53d845514ee0a14127838f087a0ab4029429f94da269410440c7878a031a13fca7109aa121203bc92500ed))))) (q (q (q (ReplayFast.packedGroup 6 0x12e417241fd8786258c0b941c592c605cc2ce8e87070615aa0b9ce910972164c2108566822f1604103864b053d014e0298a7714fe064c27c845914f902d613b876107f501ce6db8dc10649014e08b807314e6014c53c809114ee16f44b78a711372246c527816f02ea02d42b680fd0781045e039805301ea29b208ac547092227bc05585450405044e0da83c881eb26e448d8813149e2694195407394e6014c0b9822d012201cc280891b01ea0afc3e5856d0d221a2444781ff005629e207aca791bee344c669807309fa014c28089b914e605cc0488751192e2ffc609861f046e074466d84071b4629c453b8187123613e4116838f1c6e0b4404280c9048214b42c78369022607fc347869101f603dc1e882ad038a03d413c80930309044e48789b91d8e155c1a985950b36172c40b88110906135c3d181271d3e097c49a892d1d0e3ad4132402b80560732057c29b0b0501ce53c8a7302e6024403982b9024603dc1f740739c1605cc048875114e229dc2df816f012602bc1f28df717fe0b44669808503a20904689852d19b605cc0298a730122304c30f8c97046e101c29d80c90b1e0da414e8a770ea229c40c380930b7e0ff467484251d8e08b41c78e371b6e368c6d58dc1064a37fc70a82a707860a941578c85015e24dc13c835f046a01cc07a8113022e32ac4ee854303fa0a84749811482471d44538868f0b7e0fbc0d6812287cb0cbc49b416f8d221a24347812383fe073208ac4b905c903d616e803d022902be53b805314e605cc0488cd317fe074466d82d1010a0904689852d1bee03242c78369192e304c30f8237080e14ec212875114e216fc049891b055e321467483fd1b6e368c6d58dc1064a37fc70a82a7121e26e4763855707821a3c22d845507a207fc74381cd01ea02bc034812b0246209c3fb83fb1d3e05bc4eb85aa855f0e3c1f2811d02360abc49b43e5934a243c004875114e2246c4dc855707821a3c22a81ff0ba603d446b87150d421f4c1f2816e884b03f415d8445123629dc04883c114f1101e2c284070a4e101418843c19372155c1c78751121e29c434785bf03fe073420181ad0d121b841f7855f04f20f9a08ac11513b90d564d28679133105ce53c8df71b6e334c5ff81d119b6344c64b8c8303e229b42bb841b14e60244609861f03a6151c6ff81731372014c4d28679123626642808da31d8e0b4404282410a5a14ec71b875114e233a41fe860b0c720a9c1e18c970aee182c168808503a20324120852d0b1e0da4705829d0c6e0a9412981ed1d2612e4172c2e514f907b66db863b05b2388471189470a6d05ce53c8e0b14ee014c53685f914e602440c3860f0b7e262c30a81ff121e19e44d280930aae29f42ed8173121e29b433c89a51372155c15d838f04722bfc44781ed110610bc13c83b90b5a0f9c36688e7019d05ce04c84af02e637dc6db8cd317fe074466d8d13192e320c0f88a6d0aee106c5398a77071e0aec2fc80911826187c0e985471bfe0ff43a88ce90c1618e471b863704a60b4404282410a5a14ec15383c31d3e1674064858f06d20a74152890f1b4619e402989a51372155c04c84af096a16040d382d90fe23a4c41f8425109e0f041aa8e868c2b243c0048679123626e42ab88d70e2a100c53e83e5012e097a307ca7700a629cc2fd85f88c17368c13b45fb8122061c53c8a6d0cf226e404985bf048e155c48785c50eca29f436687f10fe6176c1dc83ad07de220c0ff81ad111e066411c860301320c8a2fcca7101221d4453c45939d3e1b021e0cec114fa3a7c04b86c109ba17ea172ce9f05c903c62ab85bd121203c21c2c1451d7617e21c1c37914f900de33a87270e522c9c3c68409006e084a1bbce8914f629f474f83790c1d02ee7448df71d3e1852029cab514ee014c53f819314f6024c04a859280a72ad453d803914e6182c53d8a7714e60a1426283c1017626e433c8813149e0df440787f906ee0e141c180528c1729dc53d84c514da1bcc53e40bb817629ca1e0ca7714f6131404980950c160cc41e08a7912de29c44bf8a7c8c1729e453980bb1d8e37dc5ff8cd303a2344c66d8577192e0244609861f046e106c71b8db712de13842a38dff14fa37dc1688cd3010a0744120852d19b615dc64b8237083614ec53d80c90b1e0da474483791d3e18221d3c29b0cb612e430540bb94ee0e3c04a809314f60a14262843f05760ef41d380bb055a014a203c4d30b0903c6078840686670cc41ce432994ee0ccc1944621853a37dc30485731bfe1d5424885430429187671b85728c2b382c2d546138d560a24151856e8c0f0f0c303460f9bee0992304ce0b053a385415385728b0b339c6788a71137a1d1c20d41d185a2074210cca7d1d3e08642c246078e5a258c75f8e911d4e023228fcea705163b0428f408d889e02322b7ce9f14fa29ec74483790add18163f585a08c03080428a415d9d223afc0ae85fb828a17e62928089059115ee35584910d621af46ff81890e7a15ea2fbc5f714fd170e2e181d48013289c00442659b6e382c1328a788bef293c43783b086af0a1c1428a7b0c9e283c1ab42659b5614ec6e0829d04ca1ac46ff86bd092206242a180ab051608542cb45f583121d542bdc28b078615ea2d8c1890b6117be17d87ce8bcb06ac03b42e58d821972005c2e50015177e763865e8baf) (q (ReplayFast.packedGroup 6 0x15dc27085471bfe0b4404280c9048214b42c783690a7629f401480910c3e304c30586391c6e29e42b28963054e0f0c74f859d0d560a944878557020a061c0af8e871d22382c31b863b019a13544dc8679001213640be8da3010e002a0f6c9b912360d520cfc003019d057e04a84fd14e205042988e0b0c6e18ec1b14141821e053209dc09305b100a60078a6d01e9007e12e82c8801f2ad46898cd317fe074466d8c970052187c007801f0c3e344c6698bff03a2336c64b8577083608dc0488c12803f32140f884070122304a007c15d1bea2ffc1688cd3010a07441208d130a5a03242c7836900a6003c09d802914fa02447638c131c6e325c30f8237003e050419b8114828332145ff82d119a602140e882411a2614b429d8a7b06f2030c1168e370192163c1b480531b6e29c41508a730a8e11541bd8dff071a03ae1da867d0a61007e29d89b91d8e3a2453d8db70aee368c00f8dff0282057c3dd83370aaa120c075415f94f60de41168cd314e213840c380ed0042150c23b8507071904564dc855509061eec53c804d147503ae4dc8679142a1a941be4029827638dc00789b91d8e29ec5ff82d119a602140e88d1301920904296858f02ba37d41b4805319b6325c5368c830aee19e40f8841b0a7629f400f8e9f02be36dc6d18dab1b8229cc7448a7b09660ed453c8e0b0142159414e87550d620f0c0098dff005212443dd86571089007e6db8da31b56370453986790aee26e46698029092204543dd8dcd1b9e00842a18427142a195c1968ce70dd6007c060841701d5057e53d83791c6e3a246ff8a790aca16ba0a0c3790c720a9c1e18a791c16159414e863712c618ec74886b1074d04ee0298478801f014c007847881d33a2430940139d1229ec1bc844f1d3e1cb475f8e0b02bd003e53d80530026003c53e40138c3e2ffc689815d1bea014c5398da314fa320c53680911826004c4b78a78802729c467483fd03da29e2007c44101fa024c04a83bd09fa003c53880f9023e0b2c21d802504f629ca007c0c3088208b407e80910aae024c04a83bd0b7e26e43dd8555066e104c241800f028204ec19a819f10ca084c0cc800107de1da400980dd0dae03a42e4400f8aae02544dc831f0a160374000800f07dd0b661f78883029907b671b85651c1629ec6698c97046e081c4f781d119b633c44de8dad1b6e37041bf85770c16380431c896305a20214120852d0a760a9c1e18e891d2212e42f383790192163c1b486ab0d62113c31b81ed0cb63aec292830705923a7c12e42af9bfe1cb40b2ce1512c6017a0aec05302ba0b640b28a79149e204c48180e502ea170c062416594fa057416c8ec7156a024c04a8091055e29b4642816512de29e20b2ca7919a62ffc0e88cdb1826325c30f82371a26101c1508dad19d229c41fe8073016a38046db82d1010a090429687eb0b4e061c0b280c90b1e168471b80530aca1aac39e83c3054a0d747058e1486bb159474f81c486633a4425c8593031209bc4158088855f2ffc048861f012616fc0ae82d9123626e47638053085229cc33c82bf06ba0cc464182af14f10cc65388db705a2334c04281d10482344c2968cdb192e024460982370aee106c3f580290b4e0ff467480b51c0229e455a8093012a29c40c381651b6e0b44669808503a20904689852d19b6325c0488c13046e15dc20d87eb0192163c2d08e370aca1aac39e83c3054a2ad471b83d082cb12dc26a833113f9021e5068dcd1b9e1664422808710ae0c640b2812d117e17a21e8c5651c160f421aec35d066e120a05acda31b6e325c05a43d19c2a3a7c0e243c186721ff216cca7d05b211e402942d99d3e29ec26283d105b213e471b8a7b06f2057428084c51d1226e47638bff05a2334c04281d11a260324120852d0b1e014c6db8cdb192e15dc33c816d14e6368c37989c3190629e470581f10aca217c20d85a10d521ac435e81890516022432f8ebf0e5a0f0c3aa85a7078200a21e8ca6d0de629ca1e0c53f066e155420442d994fa014c23c8e9f05b10e367448a7b14f2382c2b286a90eaa385435883c312c60e3216cca7b098a0f0453d815d1d8e15dc5398da307a20ff4199809117fe0b44669808503a20904689852d1b6e270c064858f19b6325c53d84c50de6320c0f8841b0b4238dc1bc8e891826187c0e985470b4e29e4304875105b238021e8ca7112de29e21e0ca6d0de629ca16ccce90c15057653e8a7901221d44538809700a611e453c8e0b0122304c3a88a7119d2014c6898bff19a6325c30f8237040e0ff44f785651b6e0b4404281d1048214b466d8cf10d461fac064858f0b421aa46d68dc106fe169c3aa8a730aae243c003815d1b4638dc53685771906182c7008e1512c60f0c152885f1d3e16744dc80090cf205f42fd898b02a60414510808705b20d8e74980cc82bb0aec22280fd12360f0202fca7b1d120de40ae4007871e0aec27e8a7b098a10fc1d98285094a238c088810f000e017c156836280a7014c0028a7883df16ec3da81ee811b3afc04643c98eaa0f0c15286370c7638544b183c883df165430b81ee864b187c13b40cd9d3e1b047538ec1028a0a2c0668088805336dc6d18dab1b8229c41fe8ce919a6151c192802909c10f2674984b91d3e164c22942a194e20ff46748cd317fe128c4f74207884e101419042039d26) (ReplayFast.packedGroup 6 0x15a46d18dab0136344c006857719a6325c07584e10a6612446ff8bff19a6002c76381d119b60b440428241082a368c0f0829903f636ac1ea805314fa38dc53d8379071903de52786791372204c48185c70b860fb2075c09101590336700838c818f382c39e8e1501d1003653e8a6d018e003423c40c794ee01ac539400d97fe32145368cd303a2336c1688085048210540f0829903f629c453c8ec714f6002c04d8d130122304c1508dad07aa014c53e800d1c6e29cc70585650d5229ec1bc8a6d045a030c5388e8900d609846fa80eb04aa1d5474f8572801b29dc262800d069e24dc0a683ee816b0ed41ce867d0f3902b65ff8464812f29ec0c887690e260d82038c27b023d01ae53d84c50de5014e40584870ad22072023c047015900de528803700e1002e0058a7f09f2002c53c80910ea229c40298a7d14fe135429540539b6e2ffc1688cd3010a0744120806b1a2614b466d8a7901221d446748cf114e20ff44de87eb0192163c2d080530aca304c30f821d13de36b46e0837f0b4e1aac04b800b14fe064c64b8e37016a29f417880c708860cf419d8df51c163a1c4418dff0eaa1ac470a83c312c63a4425c85930842059c0918a6d190615dc30586370c76196c4b240b59c6e36dc3f58dad1b820dfc2d386ab14fe064c7638a7d08b237d423a4097812e25bc53c4097801629ec538844314f9021e0108545074901ce609861f043901ae0028a78805329b464185770839003e15285210389002e0058053001e00a45288721077629e2014c00b007229ea007c00b137202442dd87b5001e100c53c400f801e246c029800b14a21a345068a71012226e449185570f6a16ec43684db0f3629f40148249133e29e43da85bb0aae09f439f8a210ff500a65068a51123616ec53c885f04be157c04b86b2801f024400589b90f6a16ec53e800f080629e2007ca7b1372155c4bb85bb14a221b4038823914da10c40078927068629e2007ca7b00e229b40618a71001e130c259825f14f1003e0c3807114f6011c0358a730272232a005c00b00a60cdc08a400b94e6021c538800b0122003c34889890d121a3c0ff802b14f1003e0ae8df519a6021c64b8bff0052156c538800b021a14040298091182608dc68983fd19d2074466d8cf1137a1e242708dad00e637fc05582d1010a0904296853b149e38dc007891b1d8e03242c783691b6e368c0768639054e0f0c0668a71012218642a68003030e26e43738541085211242e98571057e03743478859104203dc08d811d0b7e0e8c1f782e103be02d2066cc8504e206dc53c82531d26159425c86ab054a0b9205ac27503d5021e014810d001e246c4dc8a6d0dce19e4214829f1022205c32281990b7e024453c8619121e180a014ca73005229c40058091010e1a444c486890d1e07fc0158a78810f05746fa8cd30052325c5ff8a710016043428080530122187c60982371a260ff467481d119b633c44de820713de36b40398dff0aae0b4404282410a5a14ec5278e371482291c00789b91d8e2834064858f06d236dc6d18087123637d46ff85010a76293c71b89b91d8e10a40b6881114f21594355873d07860a941e8885f13da278c11785fd033213a40664087990a02d431c82a7078629e42b2885f0d66243c3558963054a049c0d9876102561ebc04381b70405049e2df80ce819b15fc0b0402982ba002c007805314da269433c809114f200a4066410d821a02443a88a78821b002c4c6800b021a03f45388091137216fc34781ff1316056c4878a78821b014c0078a6d0016043433c8a6d0a82155c37386190ae2214442a87790f3e1e9453c831910be29b4523816d01ca0a7c1b586450f7a10e2086ca6d0cf2014c0ae800f001629b40488a79019a192c371829e819b243c506885f0d66155c53682d70d3a033c0d388af0b6e16e42f085e30b2a1f84367884d06a613a411786b713c20f72014c64b0219002e005896f14f1002e029800f141a057453880291372246c00581ff048a155c53c885f0d66039448783530b3603143d183ad081220fc09388ab06b5002e0ae8df519a6002c64b8bff001e00a44dc891b06aa32140f88d1314e20ff467481d119b633c44de8da31b5601cc6ff8a7300a6283453e81cf1d8e0b4404282410a5a14ec0c380c90b1e0da46db868f09b21a4407d80f702ea38dc53c85650d5603346fa8bff05a2334c04281d10482344c29683fd19b633c44de853b192e07c46d18dab00e637fc02985650e7a03242c783690d560f0c152815f09f21a7c0c1415f97fe0b44669808503a20904689852d07fa336c67889bd0a76325c0f88da31b5601cc6ff80530aca1cf4064858f06d21aac1e182a5012214c460981830c3e02d438040cd9d0e033427c8e9f0b161f041c0884509c203b470583c8819b2ffc1688cd3010a07441208d130a5a0ff466d8cf1137a14ec64b81f11b4636ac0398dff00a6159439e80c90b1e0da435583c3054a0244609861f016a18e44b18e9109720b9431d8e0b0c6d00a60058a71030e014c0078a0d02ba13f4048825b0b7e07fc2ab89b914f2217c359855f02de04aa005c00f14da07b40ae8053001e29b450680910aae29e442f86b3121e002c0ff83530b2a1f4c33c8a14801705746fa8db700a6003c5368a7314e20ff46898cd317fe074466d8ce919e226f464b8c8303e2))) (q (q (ReplayFast.packedGroup 6 0x36ac1ea84870d5202940088531016e29ec0068a7314fa02840c78a71002214c413d82b9002a2ffc1688cd30052368c68983af010a035429683cd07fa33a41498c8302aa336c67889bd1b560f5424381870486036453c885f121e0d1423c8e371d8e0de41dc8091069e0a3c3668c13138e36dc09181250a86151c07685a7019902de6fa850f0eaa3a7c08e40a594f6063c1f7404d814229e442f890f167e2904523816d066e01340ae8a2b0b3e25140cc83390872028c45f88bb0e860c8c22f854b0a8215c442a85d101220d4a050c16114f6003453e818f01420edc1f740a19bee368c5ff82d119a600a40428a7d14e629dc0358c8302aa090431f8d130a5a0f341b480b707fa336c00680bb014233a467889bd14f612c41a28ec701d2063c41d8285014a0d3c19785d50d9a0ddc71b8222814b29ec53e800d031e0fba050ca7714f612c41218a79071e03a40358a6d02da0a14262815d14560ce405083cf15e20edc0dc819d020e0f5c43a815f04020f82050c15d14ee01ac536816d067229e42cf8a2b14f603a40c7883b121e0e3c14284c50142056c008832f0baa0d6415484e306be1b3403081a30f9a17740528003064e01dc051844c82b7059c53d40b794f629f400680b7076e059a05bca7d14e629dc03580bb14f600341a2818f14da29c4074883b14ee0e3c14284c507de0cbc08180b6817729ec0068a7314fa0d147638df71b462ffc1688cd30052021453b806b19060554120863f1a2614b41e6836901d2063c41d8e0b14f20e3c14284c506f2187c28080911826271c08d850f02de12c41f78011076e0d3c19784e3051e02840ad8db702f2122c27080ed0a8e02ea0b7ca7b14e2056c1db816682b729ec0c78a7914ee01ac5368285098a02840ad4167831e0fba02cccd309220dfc010854500b1058601c8a7a82bf07040d7888e82bb29e448788730b1903a653b828501d1053653d83b3119d02de53b838f02da29e42df809507de053415680010a2a0d6419c80b682b729dc1c7816d02b61b341dc83ee82b7167c515890f167e13342ee86b913d20c9c1af804901460764472844c829b29dc33f8327099a1b341dc83ee824b334c5388ce907fa049209ccbff0c3e046a092c5c113dd048e1868a70808329c406c824309aa0102090c09507de0ba415840b780c202da08ec501149e187202cc05909c1046e6698c8302aa336c53683110336046a052c8750149046e4de884319a6106c4de81210a71034e24980d3002e0fba08ac5430a6903de06d85630c4103ae04081a6804f159474f8e370ad20f8c35586b10d7a009a014c08503c1003655a800c804f06241458e0b0b2d0036005800d005229f453d8a73050a001c01380e9871e0ca205dce011c2a0a9c05d856501d1036e23080c6804f29ec1a78a7303b606ec21f8026818f0a742b9860901b61d52014c00d14f600a453f8a7d083e002c19e833b110606ec53940298016003453e802914e629ec0dd810f02220ba415883ee8053031c0148a770cf229e4515885f0f7626e4487804d059a08ec3a1402994e637d46698bff03a2336c1688085048210540f0829914e20ff46748cf114f6002c53e800d018e03ac0ac80290d4607ec1b48a770ad229e44c2856510be382c35482470426166c2bf82251a2627bc74f8a7b06f23a2453b85651bea36b4276875505121af46d180f70a6638dc248810d87860aba075c0f71c6e3a7c53d8a7d06f23a24538800b001a382c53b8a790aca37d46698bff03a2336c1688085048210540f0829907fa33a467880c702b200a435181fb06d21aa435886bd192e320c0f8885f0aee29cc6d185690a1e36ac33c875507861cb402f89631c2a37fc24889b902da14cc2708d130f3216ec0f78923010602040d3881101d503de53b847881d71fcc25f40c7801a29ec0058a6d02b229f204dc7f1024a1412006ca79001a02443a8400d94e229ec0068a7d012f0eac53f404794f60ed40c984b3018608b402340738496130c04b400d801a29e40488750804f009c237400d97fe334c6748a7107fa074466d8cf1001a26f4689800514f100a664b802880272ffc039400d94e2026c53d800d14ee0ccc53e400d94f2003400980f6806f17f4191401394e2026c53d80c70016334c5ff81d119b60b440428241082a078414c81fb1b4636ac1ea805314e615a471b8a71013629ec006857714f23b1c7448c970aca29f41998e0b1bea1aa428786b10eaa0f0c00980370019004e68980eb09c214cc2488dff0025031e53b833314f903065ff8c130649026e04d8d13001a15dc6698bff03a2336c1688085048210540f0829903f629e40058c9714e6368c2b48dab07aa014c0868a771bee143c08a8a7d00d6320c0f884e10a6612446ff8a7714e60acc5278a7b050a131433c8ec7038610cc3fc80c10f4e01b40634115801615a46898ec71d12334c64b8e3701d6382c270829d0a661ac42488dff1c2a0a9c1e1856e821b00340868a7901ed04360058cd317fe074466d82d1010a090420a8da31b560f5453985690136344c0068577192e03ac2708533092211840058a730ad2368c6d5809b1a2600342bb8cd3192e29c407584e10a66124471b8a7b14fa0de45ff81d119b60b440428241082a078414c81fb07aa014c1fe8ce91d8e187c0868df500d6320c048838d18261a9a086c00b14e6) (ReplayFast.packedGroup 6 0x388c46988cd0fa60a7c32581010b0100c65368c850526002c15082b31b5a13b404e8ec71b4613ec6ff813314fe08b43a88a71030e246c487886f102616f4477817509961ccc47888f50d221fe4447817b03fe00c44fd84c30c3600f2099ce3702c23a1c22a80e9072e050a080c3230271031e6898bff1826187c07f8cd319b633a46788a7107fa26f46d582d1077e0904296850f09fa003453c8e9f14fa29cc149834504c616fc64187790e123a1c02380cf0b021ac46ff80b30eaa38544138606807b0c6424c402b94ee29cc53e81cf007a29b4015806a80df24cc3f985c5018e1412015ca7114fe29e40d58a73071e283c48d8371032a1c64241802b0aae29c453c890f14fa29fc12180d900be102449986c70fe621cc1a98039114a1262015c10114fe29e40d583710e32120c0ca891b1372243c004855714fa29cc27e82bb088a03f4115809d0b8a1d9401587f303fe1ebc42380c509d225d411385db0aa6268c119843b05b6118c22e82df037e01ba080c9330fe621cc1b385c50a0a031e15986c8813b03f422282bb09fa176c28d406d857603e42ed832f03cd017e53982bb088a0e8201ecd1317fe304c30f80ff05a2073c21b852d042e33a45388a7f14f206ac53b8a73071e37dc74f8a7d0bca1e841ab81d11c6e26e42bb8679036615b46d18a7b1d120f341bc809d06d216b401e82dd03b2325c1b680ad003a36ac28781eb1d3e29f453d83791d12015c35886bd1b4615dc7058a79121e187c6098df71a2629fc5398bff09fa0ecc02f8a7b076613f453b838f058203f4099824f08760c5c26383f907ee024c0ca810080bf320c29784fb1bfe031c0398e15008a0f0c1d8872d05f6017c4b18e2300da0854450893b11cd07ae76384090b6a1c646ff825f09f60dcc2978133190504061dc810083b319e44dc81b314f6027453f834508121c6417b825f0d7608341b941d194fe29e42f2890f14fa29cc43788130b7a17dc4778a27144223c42ab89b90cf203d438687db14f61d3c1a2817c839f29e43a841b3937229fc1b889a50e32120c19540b79a2602dc043cdc1010e11aa0bfceb31d6a1f0420040ff81fe0742043c491010e0d1a06bc755033a15cc4b18eb31d6a0e0470a8957068e035a08cc6e914fe13943278a130b1206cc3e387591482291c08c817f07b5058e15a8162838f209c10d81c38dce04e62a08570803b33a46788a7109be26f409c801d0f1207e207cc0f907dd04e6669861f18262ffc203813883831b9c2a08470837336dc30241919d2206420dbc6850ee506ce53f891b09ca126a0d7c7fb120216ca0d1c205033106761e182a50662023c0af4193928e258a0c8cea703130a6c1c2418397fe304c30f832082f30e0c255417387fa09da09dca7f027615e20b8c3c302be0a941c18e8702e102f614e80bd0ae615943aa41719d2212e42c981891d3e147a0b7ce0b14f20f8c063414b9bee382c53c80f71d663ad43e08509100606c40a5413b967a09b2021c32f008504561a7813a815f29c41fe8cd317fe055466d8ce919e226f41688085048214b46d583d500520ebc1e684870a1e015c006861f008e37fc0398e1507860a940e28e211c46251c0ec88d302f219cc06080ae8187385474380c3020e03b408a896282cf063c24040af80fe02ba0b0ce1500ae01cc35883c30e5a1b0421085b080ab13f413185db00aa0fba083c0731c2a041a0afc3c3054a02be2ce856b0a0202ba0aec7b10a1e00842a283a509bd02866748bff182609a4050415b84d233c205ec9c31bee36ac28780bc829712d425084911bfe1d5470a83c3054a07120a4c7a10c9e0b520a1c34f023d041e1e1817281a71ec42bd40cd8a1e15d2061ce8714f638040398e15078605cc4b182c300fd02f66e080f6817738540fe40b78526325a052c0a90166049a051c2470331028667881dc811f0e0c743407f8c720ffa039c69b054d015e705829c801b005453f8193002a29fc27c8a7d14f6003400a8a7f03ee0cec0c783ee80730c242f783f0802b29ec01c8014809b13e4298401594f629f4006818f002a0edc1f7404794e20ff46748cd317fe304c4e383210c56016200acbff05a2334c0148da31a260ebc0508a7b001a29cc53e834508f238dc76383791d120214023809314f6003453e8a7301420d1400a804d14e2028c74484791c6e382c53c856517fe0b4466980291b46344c1d7808501aa14b41e683fd19d20a4c641815519b633c44de8dab07aa121c35486b1030e090c06c885f121e3b1c0c783791d3e1af40c4828b0112197c75f872d07861d5428785a71bea0a1402b801107720d3c23386cd1b6e1584091405794f6003453e818f07dd011e5368c85017a030c22a829300d608b4077815504ce01fc130814314e2339c6fa805719b609042a48047034633c42968947137a0f3428783690d561ac453c8e0b121e217c03987551d3e1f342c3888f023a0f0c13286cd09761304126814b02920864159830f011d028e25984f901a6071a026ca7910be243c0b6833702ba28ac2cf853f128a0ce410081990872136c28a80a3117e22ec5048881110e268416b83230ba215042f98171090900565ff82d119a600a46d18d13075e028453d800d14e629f41a28ec7031e0de474480850a0229e47058565009a29c467480d507fa0a4c2968c83079a055466d8cf1137a)) (q (ReplayFast.packedGroup 6 0x29f4254891b14e218a41498a6d134a00a4538829314da26941218a7d01b207d4506891b14e613f41a282630aae02642df89b9121e05a428180ea8053145433c4027812200e40068a7f1236009c53689a5005219e428a40299a2600e45ff82d119a60214015800d14f229fc42f84a901aa14b453883fd19d2304c30f80ff19b633c44de80271906060c4f78dad07aa00a414c81fb090e271c5368a0d1236159474f84fd0aee016453f80390056003453c885f095229f4538811514fa29e4015803914fe0034506891b10be12a453884fd14e600f401d8c970aca344c5ff82d119a6021406a852d07fa33a4609861f01fe336c67889bd004e320c0c189ef1b5a0f54014829903f6121c70586a914da15dc74f8e871b4613ec2308755051203047008e150546017202ccdf509da1aac02c8a7f10be29f431480d902d600ea02ccc9704b201646ff873d011238dc1e182a51c1638544b1859d06c618ec31b8da3018102263598a6d0cf223cc22887d3053e192c32281970215017639689a5020a29fc42f8153144e246c2b280f5121e155c3868e37104620b44b1827f1d223a9c0e3808c807729fc42f82430ea600ec084811307dd009e01c802b001a29e453f885f095229cc53e80771d8e028c0448039045a00ac0068a7914fe217c2548a71141a092c53e8a73004e11544a4834f072e017408f4027805629e453f885f0a3a29e40158d1300722ffc1688cd3010a003453f885f095203542968a7107fa33a4609861f01fe336c67889bd0526004c4f78dad07aa00a414c81fb090e29cc53e80771b4613ec2308e87011232147638c971d3e38dc70581611c0203041c08026814737d46d1851d1a2600e453883fd19d2334c5ff8c130c3e03fc66d8cf1137a0a4c00989ef1b5a0b4404280d50a5a13b453c802b0aca13ec6ff873d07aa00a414c81fb090e1aac74f8e3702e2258c7058e14811329cc53e803914fe003403b891b134a19e428a4077856613f422285db100101be01e80f880a717143f980a2807300ac53c806f007229b453f885f05f206ac0b6848303321fcc2e24039812200e2021c67903561794204403994e615a4689802b14f201e45ff82d100de320c0aa84370a5a085c5368ce914e229fc42f82f914fa010c53d83791d12159474f8c13138e187c0d5810b029e38dc6d18cf1079a134c6d583d500a6034c0158a7900de29b453f81ab011201dc53f8a1314f2097c0ca81ab10be0be403c8a7114fa090c06c890f02da120c42387f30bfe221401c40899d3e29f40218a7b06f23a2453f8a79035600ac42f82f9021638dc2b28d1317fe0b4403c806f1906055410b84370a5a29b46d183cd14e2271c674861f1826053c67884d31b560f540298a731c161aa435886bd192e15dc29784fb08c21d541e1872d1d7e051414580890cbe001c76340d39bea143c35586b10d7a04ec64b85770a5e13ec2998dff01a61cf476383c30e5a382c0b2413b94fa29ec1bc8e891d3e0d147638e0b0be9040611e85d881370af421e406f812201bc6db8a73008629ec0158a7900f233a45388a7f10be0be453e83791d1215946898e9f17fe0b44609861f0356042c48780ff090638dc21b82170a5a163c2ab87d90d9a1fcc27480c50332028c180846d035232146d180a1138636ac0dc80b708c2026c1e781011426217c53984fd057603f40ed84a5050e0d3445785eb11461842080cec70b1637fc6fa83b90126047a04dca7f1426162453c885f14fa29cc1d884090ada228427e80fd0766076c1cf85d880df02446898bff05a200ac53c80790c3e304c07f8217086e14b453f806f1b460f3442f82f9124a13a40d580c50426042c71b804314f629f40ac8ec714e60acc2b4845519d229c41bc8e8914261594241807708da321414080a11b560f54405809b052629c204dcc971362187c53c8e9f17fe37d406985330a5e026c1d2406f805629e403c8a7f10be0be40218a7b14fa0564539845514e20ec45138a21020206ac53982b31426162442f84090906031426587f30a0a0d9c18a817700de0b841cc8395066a22ec18e8181052d010e0158a79008629fc42f86d100be0394423405f94da1e840db404394f229fc015885f008629f417c86d102a6017c53c8a7f0056217c53e86d10e360be409d405f81221c6c072819909062884513891b09d215440bd890f10be284c538891b0c52065412180d901de017c31781e30e6608e40ef86110442186c3fd88710b2105ee0e689750b8a1ebc43888ab044105d647b869c8203040453e413b94e60acc48d8483027613f422285db100104ee15589328267255c0cf402b812200aa051c1ab014504061c782b3069e024c064c6ed023d031e4d28600808729fc5158711027500f613c804280630acc1c783030c9e269453e81db08560b1424a88ed143e06c42e681c88057382c53c8bff05a2304c30f80ff077e29dc539838f1bee344c74f8a7d0056334c00680c919b60904296875114e233a41fe8cf1137a07ec1b480311bee344c5ff82d11826187c07f83bf0056334c120852d0192336c53c875119d233c453883fd137a07ec1b489b90aae29fc006891b1c16243c74f8a7d14e6269407a83550aee19e43868e371b46143c6d58057018e325c0058013013a208c4f78c8309f603046ff866f0c6e01fc03983930b3a0a941b1863b1c42) (ReplayFast.packedGroup 6 0x7459f803d14da15dc66984e11b5a0f542b4808d07c61d541e1872d0052325c10b81fb090e1aa43588a7107fa291c5208ce90a0201bc6d1816f1d7e09dc763866f12c60642046cda309f500a6539802714fe293c689805917fe0b44609861f01fe10dc2968013190609a44e3801d14f22cfc001803d14da15dc66984e11b5a0f5410b81fb090e29c4743885f1c6e291c52085690a023a7c53e80e5121e155c037816f1d8e098c04c808100520b5c067859b071500f65368679134a29fc506805f0f42193c1ba8389007a173c47685a5108e05a43b88118802729fc0018027149e004c642808d14f21594689805917fe0b44609861f01fe10dc296821704d2271c00e81fb14fa29fc53880851bea0da46d1850f0d5636ac42f8a0d0d6633a44878557013a01641498a70813b325c04e8a7914fa009c28081591d8e159471b8e9f0e7a0f0c15281c51c163852046cda31d0e009c539850114fa023402c829314e1023664b808d0bb6058a046cec7011902766ff84fb0a5e1e243b080ce811b29cc0138a7f149e344c02c8bff05a2304c30f80ff086e14b40098c8504d2271c00e8dab07aa085c0fd848714f2000c42f8e37148e29046748a710ad2140474f890f0aae01bc0b784fb0a5e32ac65687890ec21bd437c8473045e033c510831911ee212c0d7406f8aae243c7598eb50f8204cc2ab890f1d663ad424681510f82082c4ab848f0f5e0dac2ac88f710a206ba009ca7900061594689805917fe0b44609861f01fe10dc2968217004e29fc5278e3719d229c42808e9f14fa01bc0ac80851d8e37d40098a7914fe000c42f8a0d14fa0164538806f010a1acc3d080810119004e66983fd0526336c0098cf1069227bc70581fb1b5a0da427686a90eaa0f0c15281c51c2a37fc6d184fa811b06ac072816d121e155c294812680b7133c22a82b30efe0fbc09a82b100b628ba037c67914fe000c5068a7910be1594689805917fe0b44609861f01fe10dc2968217004e293c71b8a47148233a453885011d3e29f45398e8700de37d43598da3079a0da4046806f00b229fc53c8027167e000c42f8a0d0d6619e44d28a710f420dd404082931372243c2ab812f024d023666983fd052601dc66d80131d8e33c41a489ef1b56143c27d8dff0b5e1f0410d808c80df3a1c33c8a790006344c02c8bff05a2304c30f80ff086e14b410b802714fe293c71b8b3f148e29046748a7114e6140474f8a7d1c1600f466983fd052601bc66d80131d8e33c41a489ef03f636b41ea84871b4613ec06d8eb31d6a1f0410d8957011b26e448785570a22033c41181c2807b269450681ab0f42193c1c480810b9e22242f6872f034e14f4294403194da26941218a7f141a162402f87a10c9e061c2e780198c1a211c16a834a8007344c02c8bff05a2304c30f80ff086e14b410b802714fe293c71b8a710a0229e474f8a7d14ee37dc0018a6d190a02144e382691d0e00740fd836900323b1c018802714fe293c0018a6d190a29dc00c8ec700b229f453880851d0e382c6d18df71a262ffc1688c130c3e03fc21b852d042e09a44e3801d03f60da428780571b560f5471b8ce914e2009c2808a791d3e0ff41498c9701ae3884711894711a60e6c339852f0a6603da018c2a11b5a0f54276890f0aae00c46d185328063015c70580f702963acc75a87c10265006602c8a7314fa01bc538400394fe009c2808a4f14ee382c6fb8d1300b22ffc1688c130c3e03fc21b852d042e38dc5388a791d3e29f400c8c83138e09a400e81fb06d200c40018df71a2601645ff82d11826187c07f84370a5a085c00c8c8304d2271c00e81fb06d229dc0138a7114e600c428080931c1629f401e888303763a1c0138a7f149e38dc6898bff05a2304c30f80ff086e14b410b8c8304d2271c00e81fb06d215dc66984e11b5a13b402b86b112f219e45238a4114e229e474f890f0aae368c0238dff00e638541e1805d0dce1de42e982390521000e76380031d0e059c64b8da3015d000e7638df71a262ffc1688c130c3e03fc21b852d042e320c13489c7003a07ec1b4857719a613846d684ed00ae0f5433c8e0b004e29fc5278e37148e29042808a791d3e1ac46d180470a6637fc0a58e15020e000c01d896280bb1cb4210803b12c63a447538189008b3acc75a87c112ae033a018c679134a382c53f8a4f14e60e3c1598e37167e291c520850114f23a7c1ab87a10c9e0b1c04c87790b4a368c19a84f30b021b94374850f05c61aa43aa83130416017453f835705660e3c17183130416193c50789a51d3e076c018842b058a3a1c1c482fb11da287c2b9836f08960114146405d9d8e047474383d907a60bd41768282803329cc0138a7f149e29dc7058df71a2601645ff82d11826187c07f84370a5a085c71b8ce914e2140453c8e9f14fa0214743801914fe29f40138a7714f206ac5398501167e293c1ab805c8033334c1fe829300de336c0098ec719e20d244f781fb1b5a0da4487855707aa13b46d180570a6603dc0a58eb31d6a1f0400c80a5113902160498095028501761c782b313720274214823509060bcc0d68671065e0fba02cca7901221d4201dc11714d900e64b1819c805729cc53689a50f42193c1ab820109e2168a014c095012629cc01e809d030a04a453640278072009c005802b14fe00345068a7910be)))) (q (q (ReplayFast.packedGroup 6 0x4c40ef830b0611008e09285471bfe01cc70a83c302be0a940e2807f1c46234c1188022803737dc6898bff05a2304c30f80ff00b2085c00184370a5a163c1b4802b07fa33a453f8293190609a467889bd0a76015c4e38027149e38dc6db85011d3e29cc743801b19a60f1c4f785471bfe01cc03b802714fe293c71b8a771a262ffc609861f01fe0b4402c84370a5a000c6fb802b07fa33a453c8293190609a467889bd0a7629cc6db89c70036334c1e389ef0a8e37fc03983c3042e163c1b480571d0e1ac44d28a471482243c74f8a7d131a25e44c585570bb616fc41e8e0b0d9a38541dc805d0a82015203bcec70c1206747598eb50f8201fc40188451b4603b201dcc9700160db42bb867913720d5c67884d30a76015c016805b01d201dc64182c7007614bc19a854703b637fc763807307860a9434d81c480ef1e842ab890f14e61154267883b09e60f9c05c812680b726940058679005a283c2ab89b9167e243c24a8375025e049a016c7a10381006e6fb8d1317fe0b44609861f01fe016410b8003086e14b42c7836900560ff46748a7914fe0a4c641826919e226f429d8057004e293c71b8e870d6236dc3f589a5167e140474f87a10c9e283c24a83751b4636ac6e0805b1d8e382c0a580bd0036150c3e084a1092200b202dc90f131a155c2df80e3026e033a02cca790ea100ce53c8a7f141a217c0b680e5078100ae538802a805b1d546ff80ba805729e43a8400794ee162410f84af05cd000e0488a790056159402c8a71004e29fc5398a7d000629ec5278e3706f23a242808d131d3e2ffc1688c130c3e03fc21b82170a5a00cc689805917fe0b44609861f01fe10dc296821714f200ac2b2802714fe29f40018a7b149e38dc1bc8e890a023a7c6d183cd000e37d41b4802d1d8e01dc5ff8d1314fe009c280805914e233a40018a7b1d1229cc53e8a4f1c6e29e401585651826187c16880ff086e14b46d180071bea085c1e68369005a3b1c0c383791d3e016c24b8cf11c16077406640779906271c134801d0a1e1aac2b98e0b0ea900ce5368c8500d601dc1498497138e37d4763801d1c1607ec6d18369019900b66898bff05a20164609861f01fe085c21b852d079a0da40138a7f14e629f40018a7b149e38dc1bc80151d1233a45388e9f02b20d147058c83192e1aa42bb834700ce00b43588dab0a1e13ec35e87550219001e6898bff05a20164609861f01fe085c21b852d005629fc00180151b460f34539802714fa29ec5278e3706f23a246748a710ad2140474f8007010a3b1c0b38c83192e15dc1a38067005a36ac27d853307aa00cc0b7402b94e6009c53f8a7d000629ec5278e3706f23a2402c8ce914e215a42808d131d3e2ffc1688a771bee03a4042834f0122102c0b38a6d190600f46098437042e325c2bb8ec70c3e019c297852d03f636b41b483d50afa05ba001c5bf000500a65ff8da304ed004e3b080a50859000e0488a7f00b2344c53c8bff1826187c07f800310be28340098a6d1906271c134801d005200ac6fa86b3011a325c0518a790006344c02c8bff1826187c07f8013190609a44e3801d005200ac6fa808d192e29fc42f8a0d0d6629f41bc8e0b17fe187c6098c8304d2344c07f89c7003a0b4421b852d19d229c453685770a5e36b42768a790aca1d5410b81fb06d21aac0138a7f149e38dc1e182a51316091c74f80e5121e155c6d184fb1bfe38544b1859d1d7e06247538e930c7618dc04e8cd302e5028e7638a790aca344c5ff82d11826187c07f84370a5a085c13489c7003a07ec1b48ce914e215dc2978dad09da1aac0138a7f149e38dc2808e9f01ca05b44878557013a0ff46d18cd3008e09dc6ff86390e7a00e204ec1ab0f4214a404e408d9a2601645ff82d11826187c07f84370a5a085c0098c8304d2271c00e81fb000600a40158df506d229e453f885f141a1acc5368565004e293c71b85011d3e29f453983451c163b1c354853b0eaa06744b18e151bfe2ffc30f8c1304d203fc4e3801d0cf2217c07289b902da243c2888da3105a36ac023827f03561e8429480ea8057344c02c8bff05a2187c07f84370a5a085c0fd8a6d0aee320c53c856514e6009c53f8a4f05662cfc6748a710a023a7c53e838f01260d3c7058167192e14bc6d683d5090e1aa401e8ec7011a29cc1428a6d0cf215dc641861f14f229fc5ff80e502da0ff46d1827719a606ac163860d005613cc17d82ed05ea0f641e9840e811b02346d184fa811b38dc2b483e30cde1d5401c403d910606ea014cd1300b22ffc1688c130c3e03fc21b852d042e004c6418269138e00740fd8a6d0aee29e40018565004e29fc5278e37167e291c5208ce914e229cc2b485011d3e3a1c01e8cd307fa13846d683d5090e02341f180290d5637d43588dff1b461cf41e1872d015e009c53f8e8714f2000c2b28d1300b22ffc1688c130c3e03fc21b852d0026320c13489c7003a2cfc01e8a6d0aee334c2708dad07aa085c0fd848714e615a404683e30d5600a46fa8dff0e7a217c50686b314e2028a057cc9704ee19bc4b181c508423a447638ea7031201ba051ca6d14fe291c520850114f23a7c487855700de047476382630132027604080ce80533a1c74f802714fe293c71b8a731c1629e400185651a2601645ff82d11826187c07f84370a5a004c6418269138e) (q (ReplayFast.packedGroup 6 0x29dc4d28a1d000d005653b84ad05fe1a72000c001000a29e2001c1b5041d0006048800314fe29e4487800114da005442f8019001a002c1168a0d01ca03bc149824b14e2223c1e085bf014d006653c80150aca344c5ff82d11826187c07f83bf00023214134855d0a5a000c0f082990b1e29f453f802700f202840dc80211bea14ec35580191d8e006c1bc8e9f005629fc013850114f2000c00a800114da01e453885651a262ffc1688c130c3e03fc1df8c8504d2157429681e10532163c05081b9004237d429d86ab00323b1c6748a4f1c6e36dc74f8da31b5602dc6ff873d07860a940e28e0b1c2900ae744811d1c161d52010ca7d000229b4539806b14f2000c53f80270a0200540008a6d14e6006c22a838f050a00c40108c9700323b1c6898bff05a2304c30f80ff077e3214134855d0a5a36dc03c80a10fd6078414c858f037226e46748a710356293c71b8a471482159474f80e5018a368c6d5802b010e380470584610e7a38543548038806326e42ab890f0fe20f9c15f87d8804329e400a800114da01e41498a708033006c0018a7d14fe009c2808a79002a217c0008a6d1372155c5098589167e291c520890f14e626344c582bb01fa0d141d985c51082006425287f10fe60eb414387af08fa22bc45f88a10e6e18340eb85b908d9006e6898bff05a2304c30f80ff077e000464282690aba14b40018db714fe009c53c801514da01e405087eb03c20a642c781b9137233a45388a1303562cfc5238a411d3e29ec74380e5018a368c6d580b708c2006c010801b004e29fc53c8015000229b40018079167e29ec0728a71035603144dc85571426243c4b6898b01fa140c42083ad03fe1a3a010cec7004200ac7008a7f149e38dc2b286ab0d62140439e83c3038a382c70a402b990a36dc53f8023992e155c487861f1826344c5ff80130a5e03b46e68dcf0156166442b83ad024e1ebc097812d06d60c640ab40219372155c48785030fe225a43ec401b94f200540008a6d00f20a4c5384015800229b400180270a0229e400a800b045a1d4453881870efd00560008a7714da29f4539806b000229e43a88a6d14e229f4539801514ee026c1428455071e03a4262811f0e2602fc19783b90092019200cca730ea229c41c7898b05760ecc2e280930d9a0ee406440158032325c7438d1317fe0b44609861f01fe0efc0008c8504d2157429680031bee29e43a88a6d014214ec6748a710aae29f453989b9004e29fc5278e3703c20a642c7836914ee243c6db85011d3e368c6d580b71bfe00544c5806c802b3b1c00a860907020d1a00cc00114f21d44536829314e1005603980571d3e008c53e400f8356120c0294001800229fc00780151b46284c2c487a114f206ac7448a7b10be00ac0c38003121e009c53e8b3f149e05b403c8e370032000c6db8d1317fe304c30f80ff05a210dc29689c3077e07841d7858f19d229f41bc8a7914fe217c1fe8187121e009c2808e9f14e6090c06c834505263b1c6418e0b04d233c44de81b91b5602f46e083eb092200842a1804f02461fcc30640198cf2155c00c88110906183442382fd0c860bec00e40198aae26e433c87a1121e171402989410fe21c6417e8643075a0b5420680dd08f5003e0008a7f141a00ac0c38a790006243c0138b3f02da0394018801b004e29fc5278e370006000453c80e502da2cfc6898bff05a2304c30f80ff0066085c21b852d0b1e33a42b2802b07fa061c6db85011d3e29f4539824301b20d141498ec71906271c1348cf1137a06e43f5801919a60f1c4f78dad0a8e118470587550786003c5ff89c71826187c67483c713de217c4878db7137210a46d180ed1b9e00842a1881f0245003e355800e8063002c33c855703561e8432785890c1a211c17d8757003b0b5406e81e508f60d4a00cca7f141a1e8432785890031006e6898bff1826187c07f82d1000200cc21b852d000636dc53f8a791b46270c4d28027167e085c2c78ce9141a217c01583fd030e243c2808a7d00b6090c06c82930062320c669811b138e0f1c0dc8dab13de370402383eb00ae26e42ab850300223b1c214801b1c0203b46e780210a86207c091401b804e29fc5278e371d0e1ac453c80031b6e140470580c2802319e44d282630b7e026425780ce800337dc5ff82d11826187c07f83bf14ee29f4539801b00d6320c134855d03c2344c29682990006163c1b489c714fe00543d08a7b050a0de4744802b1b6e009c2808a791d3e293c71b838f003a29cc00d8a7b14f229fc0748a77071e009c59f8a7d00d600540d58285098a063c1f7883b0002004419783b70a16080408182fd0c86082435d401d992e1d442bb801d19d214ec29785471bfe1824763896d029a10fc15d84f309cd008e304819d02fe01fa00dcdf714ee00ac0c38bff1826187c07f80031b6e29fc01385011a2629e474f8a7d14e60b445208a47149e269471b838f00b233a421b82170a5a163c1b4803b1bee344c5ff82d11826187c07f8059042e000c21b852d0b1e0da46748a7714e629e453f838f004e293c71b816d00560ff40c3890f1b6e140474f8a7d04860a4c64189c704d233c44de853b00ae006c1bc818f01d21314142834507de20ec7058ec700020044197850d06b2138c1af86cd004601844d281ab0f42193c50788470ffe06f4100829f059e) (ReplayFast.packedGroup 6 0x4ac45980dd05ce0b5c0e488f911ee106418c8a8b0ef6055a007c00f0e32190c00e82fc802b29dc5098589149e23cc0ea82e7103620642944013800213e403a8a710342004c00a8a7d005729c404980950dbe19f40314013937202444878557000a29f4000807514e213540d58a0f0342004c015803b009e29dc2c4829501ca1acc025804f14ee03940008295000a16240d580130076246c00483511372155c3268529013e16e440b830108120df452089ed008e267c095812d0f5e08fc1b585f108fd012e0d3805303fe090c1a9804b09d603840ef87190c8e20fc0e588a305aa178c23f404f800229f403a8a7109f2013a029c61914e206844dc84d50b7e0e8c0ef84ef008209cc24180e6808329c40d08243104900ee344826b018900ae05880a4802716fc04880050356004c53b80e5018a283c00082950d6601d453881a1121e155c53e84d5007600140d5801314ee039406282950b1229cc159891b141e00241a880151372155c294809f102e11b4204837d1482011c4cf87f9025600ac080403b819e157c19181ff074613bc1398483034500ae3d7836a802b02444878557000a29f4000807514e213545ff82d10c3e304c07f83bf10f233a40f08e9f14e629b464189a50aee19e43d0864f0336056c6d1802d06361c240d084350c7e16041e6804109f200ac0208a6d000a193c33c87a1134a1694374800100ea29c404881a10e120c6c016805f1372243c2ab8a7d09aa014c53b8a1d05ae015c01d80cf064616540b4849f0b6e17841a98775097a00543e1847b132e0ed41f9882d0b52256c2ee8257146a04f2015cdb700a629dc6fa80570076198c48280cf0b2a05a468985b70bc20d4c3ba84ff0056005423d83cb076a03441f98e0b1d0e2114759806480af29dc50e8a6d0f42017c05986b310c61274430885d00b9014e06f804194da26e4002807514e2000453e891b06aa13e44f5804f006d00ee53689a50cf2229a01cc7a1010100de50786b314ee002453689a50cf21e84327806b005a16943848073000e1b9437483230b2a127c1ed401380ea29c453e800109f2013a002c005000213e45ff82d10122187c60980ff077e01d443c81e119d2334c3a48a7107fa1d9c14c8d13137a07ec0098001031a003453e84d51d3e29cc04b8e87070e29dc6fa85650aae243c01b8293001608742b489ef0a760f2c01c8e370d62382c3aa83c30e5a1b0401d826f006a014c3e080a500b60ea46d184a6806f000403a8a71031a004c53e84d5070e29dc2b28df517fe0b44048861f182603fc1df887903c233a4669874907fa1d9c14c8d13137a07ec0068e9f14da320c2bb819b09c214ec1e580371c6e01045ff82d10122187c60980ff077e01d443c81e119d2334c3a48a7107fa1d9c14c8d13137a07ec000818d002629f426a838714ee15946fa8c83033629b42bb84e10a760f2c04b8e87001a00dc71b86b11d3e29cc2b48e0b0eaa0f0c39686c1007609bc01a80570f56258c70a83a91b46129a020cdb70016090c02084d90916382c030403989aa14aa01bca6d0cf2269453b807514e2024453e88f310b6204c23480f103160f3c2bf80cb095a0adc30c80368027000427c8005002500de53689a500e5004e0068bff05a2024430f8c1301fe0efc03a887903c233a4669874914e20ff43b382990002063453e84d51d3e29cc68989bd03f6155c48780771c6e01e453b8df50aca0a5450686b300f60a4c0098c97001608742b489ef00921ec41e580b51d0e1ac403f89e313da00dc642805907521cf41e1872d0d8200e46d180c080ff29f4000809100ea29c400680771c6e2ffc168861f182603fc1df887903c233a4669874907fa1d9c14c8d13137a07ec48d89b900f229dc2b28df514e6283414a86b300f60a4c0058569043a27bc02487b1079602d474386b1192e243c2ab80131d3e0d546428da300b209dc29186390e7a0a8c39686c1007100de14980e51372243c2ab891b0cf210a441681f30fa6174c36d868f09de03ec2df84890a1600dc1d1407b80020a5400680e5137202444878557123601d4538818d14fa29b44d2867902da0d5421489e313da01ec0058243104a077c1a984890d9621dc0cc407b94da155c411882d03e61f4c0398619027101e653e800100ea013c538407789aa11e453b854f100d00e653e800100ea29c40278a770aca37d471b8e9f0c72258c01c863b1c1618da027c4d5100e024c108404794ee28742c4807514e200040d08a7d01b2135412181e909f227b40a48a6d01de19b201cc04f00ae00e413780471d76023c26e4075812229e43a8407394da1f4c1c881a680db3aec31b85d70c76007e02a801e80d72904082406593861ec43aa82890d7a00ec137803500a61cb41e182a31c6e385452a83a91a26115a030c0490f621d541e182a507ea0ea470a89630b3a1b0401d806104dd00ae072802a80c300d4029817900ad017625e842280b7385415383c30e5a164c01d826f006a014c02b867303261eaa02cc14703a636b412c40579d82177a01fcebf007d015675f830680a73afc2ef404f9d263a9a024cdad07a9011e763841080773b1c03d40399d8e1982019c0751c01008627b802080630f1c10e400992220022017c2990b1d00ae0b684bd018d009e1e2802e80430f140b1401b917623f447b8512803303f4175400794da))) (q (q (ReplayFast.packedGroup 5 0x1ebc3d28558800729dc009800d141a003c14a8003149e022453c400394e6000403a800514ee13d4009800f14fa29e414a800d141a1acc0058003192e29c400c80091c6e29b403586790aae26e4072801502fa382c2dd84e91a26191400b829f0f8215643738174802b29cc53e800100ea29c400284f50026003c53c8a77052a003450686b30016006404880091c6e29b40358557121e05b4072806f002200547058c971a26005a001ca71031a29f41218341004e1f541f78003106100660a08531022206ea00bce9f1bea29cc002800109ea003c009807514ee0a540068a0d0d66002c2b4809118262ffc30f8ce91906056c16880ff077e21e453883fd0ece066c66980310d4629b42bb822900921ec42b28755078601641d48e1512c616740f0829903f60f2c15286bd1d0e00a43d5806c802b1e64041400b80ea29c40068a6d000a02440058557121e0042009c00f14da29dc14a8a790356004c2de890700720052009ce9f14fa0244002800100ea003c53b829514f200dc53d837917fe0b4430f8c1301fe0efc43c81e114da368c31f8c83033615dc21a83cd1bea29c4674815b06a2344c269850f0aca0f2c7448a73068a325c29784a70a461cf414486bd09ea38dc1e18e0b0e5a38544b187ab1d76175c02a82c904ba18ec31b80130376043c088804c802705b4539800514f610fc0d58da314fa00041e28db7099203b429483e91089003e000800509ea29f41e28a7301e6004c53e8005000201d4538800f002e03e2007ca7d000a000453b8a7301e60f1400c802514f2382c4dd807514e2068426a83650b7e024c04a801d17fe0b44048861f182603fc1df81e100ea21e453e800114e600140108a77052a0d44689852d005e325c05682871b4637d46db89c302ba15941e5875508f238dc1e182a504a223dc47c8a13115e22fc004807d09be1f240d5803b117a29c46748e9f12360f7c03789311d0e1af4642872d004614bc01986370c72094c31d800e803b01c453d401382c6002a007c7ab09ba175c00f400594f229f4000807514e2004c53d80050cf229b427c80b4800b000427c800514fa000403a8a71002602d453d400580ea29c40098a7b14fa110c0488a6d02da00143d08a7d000201d453884d50342004c53d84b114ee0ed41698589121e155c0d58213001e0014048800914da29f4000807514e2004c53d84b114ee0ed40d082ff09aa0b4c2c489b9121e155c00e8a7314da00140d5816d042629f4000807514e2004c53d84b114ee00241da81a105fe243c0ff87af012a04840d681a50906142c02181df0a32145c3f989e30cf500761a981df0082072c034871502fa) (ReplayFast.packedGroup 3 0x13dc539800b02c6320c0cd8a6d0aee10d414c8ce905de0cf419d803d14f6243c2ab833f09aa189426186b30022325c03381fb027e3a1c2b482bb1106146c223800700a201243d88755051219e474f80090d7a13441e1872d007e0b2401a85d71d761eac4b18e150752368c2534007800e29b2005c005000213dc03a8a7d14e2000c26a800d000229f400283c500ea29c40d0800309ee0bbc19f8a7909aa189426186b30122243c2ab800b000a000427b807514fa29c40d080030055002e536800b134a001a006c30514f5001e33c87a1005a0b1c10f80070bc2033a004c90f0aae29b43e08045091e02a43bc801b0f86)) (q (ReplayFast.packedGroup 1 0x29f40008005078a01d453884d5100d000e2df8df5000a000c03a8a710002068453e83c51c1629dc53c856517fe0b44048861f182603fc1df887903c2) (ReplayFast.packedGroup 0 0x116001400084f50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000900000008000a000000000000000084000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000900000008000a000000000000000084000000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000900000008000a000000000000000084000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 86, 91, 157, 159, 175, 204, 207, 230, 235] 0x8400000900000008000a000000000000000084000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
