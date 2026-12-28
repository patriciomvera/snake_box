import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c23817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346588b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10e1ed)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c460881)) (.fork (leaf 0x1422744c821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0xee1d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1a432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf617c2d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc59833) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10d197) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b5)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1151c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1ca1a432825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1b434865) (leaf 0x124818))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca31461845)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239464869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xd619431843) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101df)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234466851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18ff1862e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b45588d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf61742d84b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e434859) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61bc3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a631461883)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e859) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232463889)) (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43a83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646a859)) (.fork (leaf 0xf61ac2582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x133836))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xb614c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0xca18c22825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a31461845)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23a472869)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc78881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21742681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfa1b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x114197) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b9)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d633c6584b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf617c2d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde19c27847)) (.fork (leaf 0x16e29c4b837) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10614b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c32863) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc54839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1a432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18c7112ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1101d1)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b633c658c3)) (.fork (leaf 0x10815d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1161ed)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1b61742d853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a839) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61d439853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19231c62889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d81b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21642a849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x111197) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d454839) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b7)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d633c6588b)) (.fork (leaf 0xc217c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x420740c815)) (.fork (leaf 0x17a2c45688d) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1c61cc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e18d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374668c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x19a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b616c2981b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1a432845) (leaf 0x124898))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f478881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xd619431823) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x116a2b)) (.fork (leaf 0x1021c434831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234466891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12681c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b3)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0xc217c2d81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b61742d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021e434839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de37c678c7)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11718f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631461883)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842e851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b616c2984b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca19431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe61ac32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021c436869) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e3346588b)) (.fork (leaf 0xba1542681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bb)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba1540e815)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61dc39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be344678c7)) (.fork (leaf 0xe619c32863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1111c7)) (.fork (leaf 0x1b616c2581b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x79072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61742d853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c63867)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762cc5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269c4c143c596a61ebc57c87d0878324840db436d96b20db45e6836886db0db45ac43bb86220c2c0da43af89ee13fc05f852703790eae5a881790b360a1a1c1c31b07050e9e0bc85148747075c3a687750e8d0e7e20f841b03790e760f28b508733277c4f081b6872723a447181ce87172d644468a8b11ad0e2625785f8870f262c4c28b6a870b0f041e181b487070c540da438196a618b4052825686ff049409381bc86fb241c48581b686c717b41b0c3bf077a06d21afc8dd16b10d765a6835d08ee06d4162834686bb2d3423b808701e10d6e1d983b103690d661b9837903790d5e802901485230a4472f4355852239721a9c2911cb50d461488e58843308646ba4341843235ca19dc2191ae10cc610c8d6e865b08646b6417d82fa359a195c17d1ac90c260be8d62860f05f46b0430582fa357a113c2271a910c0e1138d468603089c6a242ff844e350a17ec2271a810bee0058d3885f309bc67142f784de338217ac26f19bd0bce1378cdc85e308cc660424f849e32c2176c24f195d09461288ca284ef0944650422b992609dc1158c8485af09dc64042d396961aea161cb4b0d710aee5a586b685732d1c35442b790b2286215acb4f01560ace24c8116855f0ee40da42ad96b21664155c2eb06c902c605881b48553046c5a742a79ce239cc14fc85b05da2d62148ce5300023952144c7dd0fbe1f843f181cf11ee23ec5b5428783c22d42015cb4f022e00ac08e427395162d4402a8b5884ab021c03f424d93c627940db4241962e295202fc34700be0d3a117ccb91976025e36e809716b502be37680af16a5089e69e81d71a7d05f66ad8d5d02f72d440bd817d16a61d8c5ae421f9a962eac6a642199ad2076c6b542058e262d52085cd291a4e33ec5d18cfc81ff344407f8d128017002c6918d111a260614005826104de348c0858cd319c633cc005826f0466348c0858d251a12342c67d8cfd19de33841438cd0830b2e84673410b9a2634446648b991995002e144810b04de33941308cd704aa331c1278cb7030a086410f8227045e081400590132022311a005c00b18a908161028c62845f09046364227845e31ea10fc2271915086610c8c9a830b0934654410b84de0984119824f04a233dc67c8ce719c6334c66a8cc91996330c6588ca3021608ac10f8c83190a31fc639818518e1042e6498c8d191e042c139428984de09841198d0d1a1e33ec67e827d19e6338c66a8287998232e45c88cba84fb33f467d8b9f19cd09de13b8c6f03a631c213bc21f18e509ce39a8b4e84df33640ec8cda84c308cc12a8cc48467098413782330456087c64a8c97191e320c6428c7f18e6060c638426f84a23292130c24f1965095612a8251049a329a12ac24f1969094664e8003193d093e65581d51959093610c82331931086611382191911089e117822718f108be120822f18d50906120824d2022403c622424d8016314a120c20518c108ce10c822b190d0866113821918ed089e117822718d108be1178233201e4034621423380163142117c20518bd08ae10c821f18e90866113821918cd089e113822b201a402c620422b8016313a113c20518b9087e10c8c65043e089c80490071879089e0058c4a843f081462c42198432087c8059009187d087e0058c4c8433316c102cb4918ad002e5a28c48801300245f9800a840300245f8800a83f700245f7800a83bf00245f6800a83bb00245f1800a800f00245e1800a800b00145bd800683b700145bc800683b300145bb8006800700145ba8006800300045b9800283af00045b8800283ab00045b7800283a700045b68002839f2d2c5a38b66837b2d245a28b64836f2d1c5a58b62836b2d145a48b6083672a8c00541b1953e002a0d6ca9d001506a64128002834f1bf400341a58dee001a0c8c6cf000d063e3668006831b1b2c003418b8d92001a0c4c6990005061e34b8002830b1a5400141838d26000a0c0c0070d2200120bfc0070d1e00120a6c0070d1a00120a5c0070d1200120a4c0070d0e00120a3c0030d0a00020a2c0030d0600020a1c0030d0200020a0c0030cfe000209fc0030cfa000209ec649001104ee32380088273191400441378b76002209ac5b5001104ce2d9800882631294004412f860e0012091c30500090456181800482270c04002411185fe0012087c2fd0009043617d8004820b0be4002410385ee001207dc2f5000903b615d800081cf0ae400040e58566000206fc2af00110376154800881b70a9c00440d983220012061c18f000903060c68004817f062c00240bd8312001205dc187000902e60c28004816f060c00240b583020012059c17f000902c60a680008137051c000409582820002047c13f00010226061800481070304002407d817e001203dc0bd000901e605d800480ef02e40024075816e0012039c0b5000901c6059800480db02c4002406b80f20002034c0770001019e039800080cb01b4002406380d60012030c0690009017e033800480bb0194002405b80c20012023c05f000900ae02e80048053016c002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb20f3c1e716a114b628b8b5c8a3f147c5ae451d8a3a2d720c9c1db0325078e0f18b5080df000c037436f83ae1d1a12dc25b16a5097612e8b5284b309645a942b1800e0ac212fc25f16a50d9e1b38b5886cb0804596434f86de2d62180c36516b10bd64008b54823304645a74117822e2d3a004c0090ce90946296853116d1061618081851a6234cc6948d2702160bd40c28d310216349c6948d330e7e344c68b8d0104a2081467342f5969a04b45a78d111a2e3404128871f19cd06161a782f51a2634440c282f51a22180c1a785fd04a2340c67482f303ca08bc17682770ad60b5c63e8b8118fd180e17a8d11069e2d3467e8d010bfa09420c2ccfb1a02061412845fd819a339a18fc31f064a06d22edcb5d0c6a2d740bc817c8bb3035406981b48baf2d440d08173050d174e5a8816d03de07aa2e7cb4f053a013c08b44bb897606d208ec11d169d17365a680cb025603ca2e5c0630379171e52e8c2314a915ae2b58c9085eb0bd468d454f8a9e3f622dfc54f1fad0d3e17a8d1c845f08bc65e41e583ca3332135c03b00ca0d22134c26904ce06f4166826b069d16f65a980ab053a095a2ddca6714e20f9a2dcca6314d20f9a125c247175a092a2dbcfb3151a3ed22dac16101b209222d9cec706f63b222d8cdfb0fca37f22d6cf1712b63c622d1c02b0379167e1a3810f0691167671c82611c6d165e7048e0b1bf637f46f78bc11bcd165676388eb1d9116464b08b6a8afb1f445a940ef969a03c45ce80ee8aeb168c5ac8a930b3a2d722b9c2eb0a3d15c60bc851c8adf0d3c5bf834a8a4f0b445ad451996a6097c12b851d00e6138202bc0570d662d3a20eca6d0a2107a60f48b50883305d45a8436b92ae254c5b542fb859a149c27d42f7969a03e45bf80f485e30b4430384f6854b18d412b427d8b4206642b6426f964a1aaa130cb5504c20a945a84261903a2d3a119c36b16b1089e3bf8781036d087e25b857709ed086628c8b5c82fb169c1c740ff922224340db40fd969e0aa45cb812081af107420c8b688017087c2b7821902fa093c6ac822705ee0bc4005823304c209bc69c8d271a76339c13e80fd19ce34a46938cb91976035c3938b4c81fb330466a80ff19ce34a46938cc9199603f43988b4e81ff338c6688ce119ea342407f8d1e85e30bc467782fb0216341217bc2fb02160bdc6848d21001634ea2b7c5451b05087e6ca8d930ade087c6c2456f849e35541958341060715146c0424f860615bc17a8d21049e0bdc685456f9a6e0bd468d8d111a2634d46948ba51a4d0bd61278d071a0a09f4128c22b19d5093e11582f119e108ae17a856f0ae2093c128856b045515c61178cbe8adf0794667456b8ade15ac5a78c8d0d66323a2b7cb5916a2323c02c8c8c8ad7323402b8c8e8ac739140038e468abf39fc0028e808abb3a344498e8e8ab7156c5a78f49093e3d1a2adcf47084a3d222a8cfa90b0e3eaa2a7cfd50c163f4a2a3cff504023fda17ccffd00123ffa17bc2f119ea0be40f2826119a50bc617b8547045e0bc22a3c1e519a108be65c822f169a024c65d45459aee2d543c18d78854f39cc1538b5d05de39c212bc25716a514ee5a881f300920e720f2ccc9015a332a0f0cb5103c202d40f24539839e07640de453585ca0c7c15e451380020c4c289451b961629c452b4513858e0af2288ca5d184a295a287c87514d6296a286cb5b0a1630ac49b450b925e2d6a284c39b072206f2051c0a30379140e78b8f19084225945ad42af876a0aba1b6cb5906b206f4025836c820b102c082841089df2d3c545827305662d621c7c2eb0a290e364e789d1036d09ae132826704d606f41c6838f16d1082e104820b0369017e1a7805f09fe13dc09184ee89e70dfc01c80f289df02fc0de44ed901220345a6803d01e50e3e2b8838f069d13a6105807e89cf221444581b680af015c5a844e58af212e427b44e18a4e14a40de44df899e13340da44db96b620fc4c4890f15aa134a26cc35906911356029836a89a724c45ad44d18c0e12dc2fc44b584d206f2255c09101e112a67c68a2f1f1d129e6038982894b29ac43d8a56894709145c68248894314a40af84fa89372d741718527092f147c5d88518880b0e9420243fb8c5e0fea1e0c9230781123e43c81b6890b3f6c31d8fdc88e71664239448390f6278c52b4481975e079a23ec9db13b206da1b4c36916b111ee6d88dc684db37ec1368dfc88e70bac1b8446196ba1d842304471906224da08fc11f169d11a649c8b5a87cf2bac1f3446596a207ac5d8839c88c32d7457c8399143a307c510445b8ee611663a7874688ab3ef40ef8fbe88a312dc2fb44219e2e108478c444d969e112e14e8120888f04845a7411b874a17c2057cb4f172a046a056c0ad015e2d3a222ceeb1dfd110e7a981dd1ea910a67ef8428888313042f6443f8fb62d4a21dc4b70bdd10de3888b54885b2d642d0836887ef0fdc7f4442987ee3f9a212c9b509362d62211c5f7177a17b2204ca1f16b9101e3ef87da880b181c2f844018c5a0f2a1ffcb510b420e721fecf8d0a563e3a1fdc20d0bf10fde7f181fb1fc90fd62cc8b5c87e729cc43a877914b10fc63dc87b7036d0f9648f83e487cf2bd45b543e5923a06da0f5c1eb16a10f7e14f8b5c879708341e543cd96aa2c643bc8800879718242fa43c98a362f3c28e43c79232)) (q (ReplayFast.packedGroup 6 0x1bf2386c7dd0e191bbe5a987df0ddd1b5636a81b68e1f1694004470d8fc62daa383cf0f1e451b26040860a80a7014c364470582662da2381ca6714e22daa380c8591516186237fcfb30b563ed237ec52316d11bee4278833139e191a37cc7e1039d164e2c98b5c8def37646f745938a46164c28e46f58af209f209bc13716d11bce2de80d102f61902068cb530c6a05e42de40cf819e03440da45758aea168431f46f18afe00f41a3425d84b62ebc12e46ef8ebe1962376c1c317520722375c59f0d6a070a374c62f08451b9e24880cb08c512ce25984b10369132e26589dd16b91b8e0ab86e182ea18421dccb4d019e1b0a054c3b9019e02a236fc157032a184236ec349178e0d3236ccb5b0daa2b9c36946d782f61d8412d44598ee61162369cb5b107e1a72203cb530ebe101a368c9c9139606da367c8330c8d1b3621f8c090c9d12ee4e484ba80c3017403080f6812f025c5a6448196a212041ce46cb8ef229b453044bb906e19b225cc4b9097512ae5a6828f09551b2601880d1032e14c2363c2e90c4d1b1610b821503691b0e5a6828f010a180a35fc1730c211aee26484c703691ae62c281630d6f06fc5da81c08d6b07bc0f981bc8d6702441e844e985a216141a34497892e2d72054c0a9010a13a220ec77908391ac6147815703811ab601981a30a611aae193832903691aa60488b5a8d4f274c4ea81b68d4b274c351c84f0c8d11e64c7847916b51a864c78989131a2d342bf803d06911a7e7918f2508423c2c7768ef68d3b2d6c4c484d28d372d3407c8b8f0bf91a667798f0c8d2f3bcc78346959d9a3b8a17fcea11d6d0b5e16b82fe8d27380470b456b9c0238722aec49f1bd515466ea8dea8a9f37546f8432d865a371a17ec2fd1b45151e17e8d9c8a8b36246ce453989e6157470144f3893e15446f6449f893e151c6eb449f865a15146e4432d865a127c6d9432d85fa0cb46cf425583aa004c1ad825485fb0c1417e8d8a8737007400d8b4d019613ca016c00f001a074c02883bb00590e461cd88ed11de0e4429c4461828604fc230445b83ae27543db845a88ab2c0c3794357964a2a02115c22b0ad508be1158d17045e1154697430584560c141ab8d1886a70d4c2a7455b8ab6153a348cf8b1f351a3e7c48f988d1b3da47bc468b9ed23dda344cf3706751a1e78a8f288d0b3c4c79446839e2a3c9a340cf131e4d19fe7758f008cfb3b0c76c467b9d8a3b6233ccec51db519de1538eac8523388c14846759c4a0a42339cdf91c1919c66fb8e0c8cdf37e470745bf9b9e3782005c00b1b7d16760058dbc8ad7345c182422b8ad608ac676456b99d2340a17ccfed05f10d067f582f886573fb47f843039fd63fc20c2c1851b4d09de0c28da4801706140058da8849f09dc6c641858ad60c0c1a0832b030a093c6ab456b84ee36422b1c2771b1d0be67f782f887ef3f841fb454f9f9e153a2afcfcb0b7d0d4e7d383528ab73e941a943519f420d4219dcf4506750cc67a1833088873d04221855b1e99110e2218f58854f39bc15343099cda0c22183ce6b060d0bfe73382fe852338d414842f39c660bca176ce3105d90b5e71682d68abb37a42a8cdd30a8f37142a2cdaf093f366c196c2fd1b0d0c16696822e85fb115424f832d060a353c69582fc893f15146bd44559a2a0d5e6748cfe83cb31fc0f2435598fa079217cc35505f2151c7fd42f985f2400a1aac35706aa151c7fc435585f240021a9c3531f7615447d8435388aa3f121a8c3511f7215447d7435188aa3f0a19dc33b0ab63d4219dc4431eb90cc6198855b1e9d0cc62218f5a854f0cc419d82a71cf90cee2af8e8a8663157474c430986120cc41538e7a8663157c74443098aba3a5a183c30706120a9c73c43098abe3a1a183c55d1d290bfe17f8307054e39da183c55f1d090bfe2ae8e9285230a4417f859d1c850bfe2b18e5085e70d54179859d1c810bce2b18e4e85db0d4c176859d1c7d0bb62b18e4c85af0d4416b859d1c790b5e2b18e4a84ef09dc19d81851aa60c2213bc5451afd08be1178331060e0bfc6a8422f8a8a35f20f2c2f303ca08bc176827705ae15aa212cf3d1e76109479d84791e7910964c78b5a81e7109424f8b4e81e32d3401e80f301e20d145c5850886c718ac1b1414f83ae06840b9814e8b233c5c78c85030b2119b6000888310a220aa03fc1d5010a01fa2b9cb5d0c5615ca2d4c51114ba16a45ac4535800214d2335c1d7096605640a7466983aa031c052807e8ccf1c745aa44518c0e114222cc1d708b113a60ea84e8857b000416384b10579199657b8b5d15f62bf41d38b5282432d3c03080470241198e0388083081d198620a8b97081d197e60289828cbb070c5d381c48cb717d45f085f0815f02bc08f40c583b2031228ac51516b919663ec8b528cab1f545a9464f8fae2d4a324c7d316a5001e003882087a30f445ad4647800220aa0efc1df154d19165118b5c8c8728745ae41fb83f62c22320ca1916b918fe46b8b588403080433440f581ea2d3231ec93716b518ce4998b5a8c4f000415e4623815a2d2c37741dd83ba270a30cc8e116b1185646f8b588c27236c5ac461183ae053a1e7c3cf16b50f4e1e98b5a87ab0f545ad43d987b22d6a1ebc3d716b5183e0ed87708c17075403f40f981f22d32301c0f1169917f60798b4c81ef03dc5a6453183a6) (q (ReplayFast.packedGroup 6 0x1c8c390871d06aa2d3a032cb550e3a2d3c390872316b6243c03288230f4a2b643828b5d07322b1c57c8b5302d202ac30880bd04b501965aa8711169a208439181d70e4206dc38e8b4f0e4a2d6c48781bd06fe00e417b80f7026211e4032842f0266163409a858b16b22d741cc866d05aa0d2a099c28b16d101965aa8711169a00e439181d70e4206dc38e8b4f16b6243c122813d15b211a416a84ff09ee0d2c09c8133011e01942b28b688c7b18f416a815b09ed11c65ad898908e120f602481bc90772d642d08b50905f016c07e45058c22141427e416b96ba05ac30880bf04311c162cd8b50827b0a2c09e424596b620dc56a8468827b056c12284fd027a1c12410c111022a15ba409c8550c8d0d560eb81b710f22d442d0858f0b362d645ae8851073220bc3e5835509fe0f4427b812f027204c404780bf16d206f40ff856596a2012414d81ea81af15e44098b551646192c32885c50bbe179406b8565104120e638887250e620a5a417c9d3072d081e42a820690572d4c12f8b9504b520a65a881e7170a07a2411c1530c2202dc122482190421c445aa482190422d345aa8823169e049c3928296904320841cf882b0c21208e38e8b54901b055c3fbc28f04851b3e23b86f08837056c27b439790f21b3a14bcb4d007211dc07b420790ae145206bcb551072023c06b87af16a6053c5a840d7811e026c5aa8711169a0a5c3fb8b5d101a035c5aa872303ae1c840db888f13c61c745a78711169a1c9420d877910560f341cf837f04c2208c07e839704e620d206bcb7d051a071406b80b5040e0e7a406cb550e222d3414b871d169e1c9420d880d10560f341cf837f04c220bc4144839907206845a8483982b6184241aca7314c120be01480fc901b026c047882e852f026c0478b55052e201c406882f80ba071c05a839e852f0a5c1214397872e11dc01c8348905b00e40de40618e221c94030482b82ce2d42414c7110e4a1cc407c48278092209614e828690472d54392871d169e035c411804916a1208e07e829b16a1205657d8af7102920860a8839e903f271c40ecaf7158d1cc6388871d0e622d3240acb5d0fa22d4a409c43701222d32400c807101a070a0aac155043d1fee0b5819d0c211fe61548071022d1fde00780130fe21aec30847f58e460f0238fc7ef005604140de40cd819a1c7c5a743e595ee0f9456347f39d622d647688ed30b2a3a7417f47f182ea2d423f7cb4f024a028408e47ed8c0601dc2fe47eb89321fa6055840a8fcf0b442bb83468fcb090c05e82468fc704a40958b68887704bc0de40598c0e10ea02bc05900ae2d623edc10b060a1dd468847d9868a2f541a643cf96b61f641e747bd96b602443de86170fb32f741e8478988f203cc21e89828d1b2d440b781ef03cd076e0ed81ce8d13301c17a46778d4e1b3a1aac2d50f12191a022cb5b008a18ca127c3551b322d446c28743049e36846da4425884a1a22221c4250885158e1aa856285af1bf416b43078dfa0c1a184c6fd061116fe37e867684ef0d5413b42fd86aa093a020c04106aa0bf20c2c355030915761aa80410ab913ce1aa804109e5151e02083550a8d14e602083550a72385a182c35500820c12085c3550082042a24fc3550082127c6f8455b801616fa0f2c1e50ab50d4e0f2835286a307941a845b78b6e1a32345c5b70d150cc621283308677109479c833a8faf16dc7b247d58b6e3d9a3e9cb4d024e00dc07c47d182ee184202ec1c100ba071a3e7cb5d0f9b05e412f43df84da3822177c2ef07bd03d607b8b7d01e91f2e42887268f9300f414786b88db7263436d47c79bf60a146fe47c18f5e0f323dfc313063206d23decb5b0122185c1e747b58f5e2d4a39fcd290e7e349a115cb5b1dde108411547b396a618d40bc8258865b01041aa8d9906591eb614786028f530dd41bb8b688f4f024404984d28f2f2d342fe8b8d01ed1e460b1879089572d3401e847709551e4e0bc81e88f2300f42c281ca8f1b3b442d9476383ca3e1c3b1869106a60d443c2c3f70abe10a43c2478b844e29523c4c87110ee06da3c3c5a10b5e21f437fca6b14bd167640780911699002e1aa859d00161d0c6cb400b84ee002a2dbcf5f09963d821aacd4b02ca35320f2c5b716ba1bfc5a8404186aa01040f247859fe60be23c1cb5d05d6166428a477d82c607020bec17d16b916ae2d5859b14b11dee57c89d7158d1dde2d5859b14bd1dd6694812d1a4d1c6e38b871b036d0e8e0db847d0ec20e8a071c0eb01c60f423b8c0510ed91dbe58b89cd158d1db601885308db71b6c269404597f211a2017c02f008a14c23b5c59b0ad91cb6535872c8ed32164512476785ce189a04ec09d0d91030e06181bc8ecb18b42fc47639f2a3e5c1fe8f7b1f011d564178646840736ac1018dac845f2d740b785290791064e0b7819284573bdc7858f1e821708ac085822e8e9f3b443a3cea51d751d166d587971b591d0e6d581f71b591d0678b84311e311bb60de86b5006e1bb2380c70116b11cf65ae8219179a1472396c5870e591cee056857c8e7337446ec4737853e105239ac6090bf11cce08f810506fd1cc60938b4e8e5f37ec3f88dfc8e5b058c27e472b94e6295a394c2e90a291c9e41886468e2716ac5a84613813e03121afcb590c2630741af463995ee18e45ae46fd9cc20b5473145258a4a) (ReplayFast.packedGroup 6 0x12f425f81b4840b124c2314143828604fc3ce83a2819b03341028b4c8c7b2d3c08e8b85023d1096212868a8c270bac5ae424382c6090a305c0c9032e1db202bc05716a117d65a7811d170e111a123c06d00e6091a2efcb4d01160bda2e1c9c515161b2a221c7d71e5e110a12ec25d16a5165e03d8089048d01de03b807d048d163e010801f00320a7c178458d95c20d922c5c88707a915961c68557906e191a2a5cec717b63b222a1cb4f0932015408f42438b8617842a5807904860a3c2a1454b8946150e5a6871116a914f648983a516b514de4478226891f21fc247452b8bde2f7c2fa451d8e461c8423e450d96462d52282c77f13b629521c5cb5910b20e2a0e4c1c91706071a15bca8b056d03d607a8b4c89bb04540de44db848601e412444b596a637942d88def1c09122e5a68cfd0fb5106601b81f303950f9616686b487ab30044c143b195b21b6a1aac24d111e191a178c37f0c250a7e13384b484d71454086851c84d3245c48d81b684cb0ec4162830b0ecd0946094812b04a20dfa122ce0b0b2e37946f74155874a18bc268413b96b208cc5e5836881ef130c36340df86962f141a4409b87322072032c57700c9025e053860a811f031c06481b480c3056c2f185e50ba2177c2e286510c962d54030808f091603dc5918245053e04ec38e8b4f0e42075c39181b7012e15dc10f84fd05e20b3429585410a6e14f45ad81bd06fe2d7401c839906aa2d6404d83590096019456c806f08ea037c25140978aee2ae43d287af012e0d545a98b5902b60c3c1ac84fd0946055429b853d04ca11d45b4424583ae1fd45aa40f782ae03da103c59f04d606f20ffcf331f0a0cc4098c7d51ee503de2f185c500c2122c0478b55164617942ef8b5103fe053c1b68b5316ba30c406e890f16b611dc04883d481372d6418781d7158e081c5ae8599048a205457d809b01ee20ac098873c848b0bac330420781ba0f945a980ab04d106764058a7906c904ee2f185c500c2067409d848a833b195c5aa872103ae1c8c0db88790e3a2d3c2f185d10bbe1714030829f0fea129c103815b16aa177c2f2819c840f03cc1aa864716b2081c122841916b904ee4c486a9027507fe56a81fe89b32f141ea448b96aa1c445a6447196ba166c28a442f96ba166c28e442d8e461c840db42cf96b60b3c12d419d833a18443918721073210645ae44278122024c34e4119822e2e7408c436d83421b8209dc47913120f5206dc72316a9023e0ad808f03422d42047c08f0bbe179406d89d716b9023e03081d716aa17142ef85d10bca178c3fa871d0e461c845a781b7053e0d545ac808f0bc617440308b5503ae1fd438e8b4f0e461c840db85df0b8a0a7c1aa8b59084e223c323408f8cc209a420782eb01562d745a98af916a2190c0d0808f02f61842098cb590226036409d835906fe06f41b6804b0072122c098806e81bf037c5b44427840e215420c8b5c87eb1ebc0bbcafb158d03de5a981770fa220ac39e85150a960364086835901ee06f2047c1d7036e0d545ac808f040e223c3234207881e081c42a83f4881f0bbc33043559106191c42788530cc10a7e39181d70e4206dc3888b4d05aa096c41b815b026d09a62088bcb081d096e5ad83d9171e0f4a04bc7a50f5e025a122c8550e6d07fe5ad847701220f520b5c49916b105a602a842c826b012c0574097826a2d4a049c093012d035e2bf80d682ab1b7401c8268827b1e9456c8ac68273209c5a840f780720d2a06ec7af15f22b1a06dc4190c21035e01e81c080cb0c3c26c406181ae2d6c48781d716aa2c8c2e285d10bca178c38887250e3a1c8c3908b4d169e06dc03280610732037407b8b59027a05ec04784a3016e036c5a987af15f22b1c56a888f026e191c42a829f09322d442058055015a0d9c1e2811504c204e209ec5e50bbe056c30881a116a104e61bf80fc826f0b5410f413582a6099c251413181be04da07bc4bb0cda0b540ad821e81bb2d3c4878b550f4a2b645638af916a6036c2de8b5081b705cc5a840958096047a030c06501ae192c32885c50bbe17442f285e316ba01842a5809502ea2d4204ac51d09ba1842030cb5d16aa1c8c0eb8721036e0184353813502ea2d42030cb5d16aa1c445a680db012601840ba8b5080c32d5438e8b5d169e147409c84e10a46037404a8b51105201840ff813081bb18440d08b5081b72d745aa871d169e1c445a6872516b6243c0ad84fd09ee04bc09c84e10a460b5409e852906fe026c28a80f715b2128c06e80db0a1904f63f88610826b2d6c41b890f0a2a1e0c1778b591106191a098c13116d104ce0ba851481bb256c21383eb07c62da406e871e81ef2d3426980db88f202f601c879680cb2d543888b4d01ae2c8c32586510b8a177c2e885e50bc6155c2aa854300ca024c05e872303ae1c840db871d0e222d343928b5b121e136c353883715aa2084269863308f225b432382ef085e109c06d866d1075036e5a78b4d16ba05ac2c581bd06fe2da401c85fd0692036c41740bd817a1c445a680930e46075c39081b716b6243c1cc80f716b6243c38e872303ae1c840db842b084e10bc1cc8711169a1c945a88b4f0b42163c5ac87e316d219b414d813305aa20dc0aa4133907a03f207bc4710c7a11e402f82d50cda2d642d08b50817b2d740ad850480cb01945ad890f16aa)))) (q (q (ReplayFast.packedGroup 6 0x161445b48f5841a222a069c0d3014e045a29fc53f0a8206f2287c9c50a1e2a2c60686fe8a1f2a2c28748ef874616da476c4790c0903de1de80f691d70a340e148e98ec21b82473c0a10c790c6e02780c9063520d63bc88348ebb0a6c15447498e921d7443346bf842a1afa2afc55f03691e7e56c879e805b00cc01648e581560462302c9a7110e129a14ac29508fe181220dc6090835238e5728adf16d523864eb8b1915ee04f21d4c2ff0751237e418881291bb061c23e48db88da0d1a46ccb4d0ade0bdc091837e91af04645a748d582b61842425c84b0ea91b9e1db846d0dcd20d643a88348e9f3acc5ac8e9d0b661d3a15bc2b716b91a8e2738837139e1a8a467c8370d45228e3a081bd08573c5c2158f1890ff29ac43a8a60903f242440f478d9d662d647538ebb0f190a066fd82811bf90ade57f82b68ef707640e74763922a1dea34ac8ed039d157e1b085348853157c21445fb8bf618045b44285850a1d8a196c8a310fe0cb21d4c3a90d2919fe1d4867e888b0ea4222404190fe01022aec87f11461572279c87f114613ca2a3c87f0a8d14e643f88a30a71042e43f810a88f7228c23d449f914621fc24f455b9146156a005c8a30016373c6f143f7850a0fda214c2850851231e1d48ee69187228c6e648c19146372a45fc3a91dd122f61138a608a03058c30485008df31f7c37c48bb82b2184206ac03501a922de0b1860909ed1e1614283530f0907261368de4818305740e480c10491108e211821106c122d6536877914ad07062c381c0916718d441147138e26166c12048b1914621fc2a3874308f515ae2b582ec915f26bc42048ab97a20d12454c12f01b206f226ec08300c61372453c58506891216758854b1d650a16242828516ba3f6c5808fdc890b12145a942859fb618dc7ee42459bea09120b4c16916b10a061428281037922960cd8b508d7f056435f48a39b82083c6e143df96a6379c6f983de8f63181c1d685ee841f2d543d8820f16a522861db862f10d721ac2f6489f89fe2eb427d489d80760de406f489b82623e12444c883111206da202c4b70c5e1012349c69305ad22660de803900c90f6e1cf83a507b522565a6808d08ee03d23dec4770f7922065ac849900aa2202446c1b704d2191a445c62f0b7922065ac85a1061e0c02245c15b029d0c1643f8305091521fe0668ce690ef2624438c0ff0cbd21be3b68ebe90db21ec44081b690d72f9c2f947a38f421e8c0db473f896e16da13dc35904f61ea2285cb5b0a1630a43194305860a042c39f8d1290d32d6c4c4846882672d7435d82eb0265219e3bf836e8053016c014834a8f7b2d6c16887bc83b710ac4b181da8d372d34093869a8fd318d43f448659d8e1424764486385da381470d4861818206f23d3cb4d0f2e03e423c87a687630ec45ad47d582b213da03dc3d100f60f62176c7d505d90b5e3ea82d685e71f5417946758faa19d2148c7d50521076e0ed81bc85b70b6c313485f9516297a298c4b90aee15b206ac0d5009e14c242ecb5d05d615cc05c851490b70d842f8469b969a00dc34d4177923205da42bc41500ea102a429c9d10dc1212610983bf014e01fa423c1610a5213f234fcf230d3e16b478147399c1209142d88738908b274420e47999b561e646d648439d8e23bc76446058c0a0802420c98910e6129a40fcad5103d20463db842c900b20144088b6a907711e44c486f0800b00140e741dd86d60772417c0bf09fd163e045858e904f2c7406e482396ba05e423848218b5e2a2c37145f5813e17d21a7cb5304ce05c4415423396b20d3c5c38232903b2d642d38055060120565a681250bbd1fee3b0836e8fe31c84113479f8f3e1dea3edcb5d0b4e1b8a3ebc0ab0922102a3eace290526389a0c2c1851b3236821d4cedf1dba0ea44898b5a8b5f16bc3898b5915162d7216ec2dd0c4d1b8e5ae862d074d067e0cf86e28fa32d3423b803d01dd095604782548e331c5438c81b68f9f2d6402a849306011f2e0fa81f116d11f0652f8c0b14a900ae5a7849100551e465ae817d0b4e0bac5f2852c8f073c3c7c28f23066204c237ecaf90f3e2b5c3b74697906203fc32346739e3e3c842d68f030d2d19be13982868b6f182429545a396ba18ac265817c8a3319cc3378dfb1bfa37cc6f38bc11bc90abe5a782af092204142d1433b8a322d72183c33b0b6d0bb6176830684ef09dc6dc4185830a36ea2dbc7d50b6d0c263ea8f74854f0c2437e82a71d5d1dc61848eaa8edb0c2475445af8b5e2d422c0c0150b0115960a285648e9b051c4f184e705aa191a178c02105e119de0a286768db712643858b4e8d67051436d469d92121a7215bc2b716b9185e5ad86170d6504de41b81368d131a245aa473d82a21fea31ccafb16a62bdc31c87ce8e6f1f045aa46fb851e1e42371c0c90ee11ab643887ca8d4b21ec37d460b923a1a922b8c1950dc50c6e18d86ac8a272d74316857084ab003412a4143828e050a263c04f0c1509962638264896323b428488ef03b50db6262836c876b12c41da82e90a25145e5ae81030246145a392c7a10e9a1dcc1b744bb921a12ea08ecb4f013e0472382c891111e06da198cf33066116262c482008b031aec3b345238b02148c27f46a992121aa2370c75106dd1b6e0a0890710aa1592354c24d0d3b2b64345c79f02ed118e0a181b68747) (ReplayFast.packedGroup 6 0x201c3444335866a0cdc3cb4283867e0d0c3cb427f850609fc0de49b9931226e24ddc16d04c526e643e84a6936f2d3c5a9825d089a049c14f49b596a60a742bd4571842215c24d8c743124921765ae862b10b9191e3918721085a03fc38286468d232d3c02a829d0d2107e613c81f90f5126b640289ab902e0bd24d2c16f085d1926324865518262d4a2e1cb1f110e170a4afc95f11111f361088213063d15ee5a9862d02f2095a158cb530c5a1f3213ec57f04f90a562bd829483f307e4158485b841a1824245862f10b524ee5a781e11275267e5a7810f127514c64cf8711169a1c74187853093430684108817511a904ce5ae862b0265043e07d810f06e117d65a781250be914c65a7831b0b421cf4298499f8e3a2d3c38880cd169a0c6c1638b4f0e7a06d403081250142150a4cec0fb021e0d9a4cdc7af0d4e25524ccc267130d08ce07d810f0465265e05083588d232d3c24c8690932b01341bc813a8a630b1c2988993834206d24c3c161094526163d2880712f1260643a88bd94d6271445e497b93be1ab208ecb4f024a04724bccc0305e91d2670282f28c3f2b9c3a8874910a5171e11385c6897f042c1828d13097e33f22ffc5ff0c3d25d611388ea92e700f423685fc8d9b1b345a9497188f2260a4b6c0c90e0a248a4b5c01b0032007437649679daa19fa2aec4af0c5617c20e4c1c90aba259a4b4c5951d39259e2d8869292cb20fc45645838b060a342fe492f862e1b9a01ac31100691df65ac8eb30b6624ba195c28f0ef90be619582f88faf18bc1b085f88aeb015c2ba46df8732209a0abc1570dbd074617788590fad055e0ab81d1038d0816065820492c71dc475f4677963a19da334c2170cd1257e0ea84de887f2ff421f495d8e420e324adcad50f891d5e5a9862f042a1d5a1c0cb4f018e0e02368c7230e4210b43688957906e204a3e1c0cd0e3a20545a743418f361be43e1430386060d024aacb1d15aa05da4a9c62b08460d8a25ac4b505d9253e5f485ee919f273c4454229851e08a4077481f9daa18ea3adc03d08da180a3a5c9d10f561d2c3ad88668cef207c408887910aa19da45fc73d0abd1f164e3882689e7269c4204381814e047a06bc28f047a035a16bcf111e4509ee055863c83933744279869303920b5a095c217070104a60928129024e04aa13cc27b04f21ea2351c77f0d46089a1c0cb53053a0e023a4c7c50f851a5e57d876e8267004c007813284ab004c00a82548ceb21e40a3869686ab05040a283548b7f276c3d08748854f19d4153429185220a9a1fbc2910b7d0cae1fb832a86070fdc181467f917e19fa461c8bf1df918ee45f8efa84ef09dc4614185830a230a179ce2105e518de31b8b5d160218ec5a947198e322d52069c0d3169d22ce38e8b549117241c467484991162d4a421c8b316b915960a085648b0300442c0474d828a1d32178c01f05e119de0a08676897f1c245aa44a9897e12a2100c64d040103264e58842805b0324016473d818e21221e4c3c916b91316262873c92971eac4e5876108b10b0e02b82c28577015c15d48a9811222a24a3c037128b049c0f9804900dd22de23e88b6838300c40cb81c08ebb2d3c3f1875d16d104d65a781270269250e30485ee85b30b64313493b86fe0aa206ac31901a90ade5ae8761056d24e60ca86b08a73065c0ca81b485af14e416b46b38d66089a06ac19701a924de58f888714a90f0e1e1893684bf095c039825e926f0e141d184a88ad738142b54935934e1c022c5c9a70b1522de43688df036d153e1d188b688f711ec2a747ef931221f44c14043969e1fbc38f80fd037a029c02181b48d371a6c1cf49299252248a460c1c716fa0712127c24f1181231e76988c6925329ac3bf878110da24a2276c4ed05e924ce13082f491fb0dfc31e45838a4a160a095c12b11f924c6390870491fb12bc2fd83ae83bf28d40ef48e589ba0dfc17186608b0717ec27fc4ff175213e2237c985134a260a100c5830c0211bc14c82008e4f1dfc113886d0e4d171e23e85c6909b2c0457c83b710d50ad615a8b4e812f021c04b46bf82322d3a348c8e5169d19165ae8a2b109a1912254c1950d7d0d2e14e8116823302ac14e8118806b00d41a542859f0a0a143488f6f1ed612a447e406780ce180a475cb1f110e248a0f8c1f111d50b4e02b82d2921b0e8c3d848e9824606f2421c79d11d113ee27d8be709e90ea674e8b591d6616cc1d446959d8e3b2442186948c3f187c2f847f39b0a2d446cc87431219152e463854b0fe524be75d891c92530e343ef44319c3e0bca0edc43103b5140625784e10a0124966da88c0924729646198a548237183408d491f8b0a140248eced1118d0ad614e82b49237022c1ac490d8a8a11ea485c211042606d2481c0f308a6129a47fc8ff0f922d422eec2110bc217723efca5b181a297a37fca6b138a1bfc6068a5a8a1f21d4287420996a608243abc1730b79183e3af8a2d0eae1f7c307455188f6376a1d0c47b0aa1028e1d0839f01451d0678b8f190e82076a480cea71d75076e4b381da8f1b3b444638ef6882b1e3446340a3882a104416f80a285db386c176443b882a215c21d48ff969a1c445aa48fd9f2a0d443c245cf8156173a2eec2130bba06d4172c2e50c4d1bfe4e286fe8e9f1d3c46348fb8c12058c2c283a309ed23e626589c511ef)) (q (ReplayFast.packedGroup 6 0x2adc17882e905de00045a880cd0e3a10b405c87611516190216dcb550e222d320aecb550c4e0bc417482db00020334388871d085a2d345a78b5104b60f8c1f5815d017218f456b846106fe150427f42f187da096c3888b4c8593005c00880150abe2d6213ac02905922d6a138c2f104e209d45b443d396aa00a45ad83d301221c445a643d380522d6c2f185c50bca2d541e982c916b50f4e21d83d288b72d440cc85a10f5503be5a6828f006e03ba21dc0cd0e221c745a68b4f051e1f9434d402980520b1a213c711019a1eb45a6415d93c2209c5a880b9969e2d4c055829d105e1c7a014c5e30b8a17442f28b5517d602e400b8015070615fc272800105b61b1c5ae871105162d345a9828f007a033438e842d0f862d3c055815d005226dc5a8415d96a60a7c0de86d71056057405a845b037d02e62e284e515aa195c48780010bc617442f28b5517d614344c48811107e19dc29a8b590e2222bc439842d169a2d3c48189d5019a0a3c2138ac70fa602e414587b516a60a7c055825d16a102e62f185d117d62d7407b82e90aaa145428f80b9087519de00b8015121e092c33b8b5916ba0c7c3b344e582c613922ebcb510b4201542eb47d1852620243e847eb8c5e1faa488cb590b5e09cc18088f197a20d9a152cc3714ad0a2615288f1051114d6266853480e3020c038841090e31c1443844d996b613641e948f38ac62d446cc8da11361239e6ec83df1bea1ce2469c01f003202841cf841091972d644d3888710b218fa45fc08900f20f4a062c41f0142049406248bb8c6a105a45bc1751175220e5a6803d0fda1baa421c43b092d130e5ae82e90986210a1a9c35106a521765a881e904d61ad23c2ca6d14ad1b563a886d48db32d3c09288e686972d3c052834a834302140d044b9969e344c3ba8546891712e4245435386a61e14214850d060511c65ad89110db1080e260847083fb36ac6d68b51040607f2417cb5302da16f205dc0b3017620a23dacaf90c6e2d4c055810488b32d3c02a8459015e1ed2407c39f04b51fde079863e8f5707cc02684808ea72d6442c89b30c7d17fe5ae84b3092d17765a68091051e1f422eac983110610b22c6c98b0b19043e087830e855b2b6436f42a58e1a23cc14442958c5a17c213cc1610a5213e20fcc499055907365a98179054906860b187f6821f043c3888b4c821f073438e810f0f361a445a9410f8e3a043c3488b5282772d3c154816906fd043e38e8b4f0c1206840e6820f096e043c2d08279039a1eac3d785d50c121c745a78055041e12dc58f810f0b4204ec48982950ca2192c2bb831b06c2217420d851d03f10a5625b852a827707343d786090e3a2d3c10784b7021e17bc2bb831b0276106c45f42798aee0c6c14a856f0ada194413c84a302b622fa2eac1a1096e168432b856d0aed123e4c4848f0cbd0df61be88b6834306840d184b7021e1c7445f8b4e839b07343888b4c8a8720bc27b41cd8e3a2d3c0e684b7021e15dc18d841b117d092e48284f282d3092c0b443418ea60d021b7c9e106dd11665a7805512660aa217bc3690497040c18041cd8ef207320fcc7210a85073658f810f0b42073440381f90d1225e43888b4f169a0154125833f05ee168458f81cd100e07e44bc8b4f00aa1a24125833f0cae1c8406d838d08b10bde2bb856f10a60dcc216800105ed1166390845901fe150e2ff842c8497073458f8711169a201c4bc8b4f096e043c0d081a3117d07e625b86f4839b07344e789d108590736536871d0a86194432581cd0e222d345a784b7021e1a445a9831b051621720e6c5430cae1c745a78055163e043c2d085d5039a150c32586510e3a2d3c304810f0526203c5a6824b101e2d3414985430cae192c328871d169e182458f898910fa298409d89130bc226e448188d30f8607e40b4424b8aee0c6c2ee824a839b033434482610e221c843918b4d067e116421680ff0bfe15dc2b78373039917fe4c4848f072e260c48182ef11960c0219fc261067d07e61ac8279130d04ee5a7831b0c96194402a84b7021e16842ee885d0bfe170c0fc813a8bab043c25b871d169e068c0d08711117e2d32125c56f04f2128c12581611235150e30484b7163e043c2d08543121e17542b685768a8712dc2d08993096e043c2d081a30a8616da4c9c56d0aed175656a8ac70c6e068c0d085d506c217e22eac2130abd150e106890b16a600042168459129605ec5ae854305ce175428a485d96ba2d3c02a85a1093215cc42e81330abe09441c0495b80e61f324abcb4d051e1d6a145c90f12b507e61bb8b4f093201543d487e305160a6c0fc899711ad0a563258294840b11b41c2820484f30dcc1bc827892870a8c004489985c20dcc1b847cd8332160635a81ec84ff067c0da427984fe09e22a1c5810a85175e14e85d68e7727244ab45439216250a245c1b50416122a298c2610e750eae14e8b5283fb07f40de433d822603ec29643359266045a17bcb4f0932015428688070b421c4417a80cd169a098446b80a7068624ea141c29d075507365a781990a7607841ce837f037a06ec223806d05ed043e38880cd096e14c408787cd0ace16da087c71d169e2d3439e8499096e01542d0810f058e0c6c1a1890b036a23540b3899f06fe07342a18283066a028444c81bd067a01ba1a1c1a313250cfe0bd8286866f) (q (ReplayFast.packedGroup 6 0x1dfc21643a7969e00ac055839f1175020e5a7802b04f602ac04143298b5e2a2c5ae8635074d09ee13d8b4e8107275c5ae8635117617fc04184e0815302a45aa402b969e0a74015432796ba18d424d40a986520c9c5a880a90026122a0e3ca8b130102a635580a90e222d32058c2ef10a2213c3f48b5c80bb13f402e81c681032d34092808101e9009e0768027016100ae5a780ab005517163f58b4e8abf157c5ad45bd83d2011c43040c38186224c13e40c3910e2d62044c4b70de901e603c806d04b101d6044807504b1017602e80c28b072d6c16886168abf0b141e8439d809a0e722aacb5b08d6021c1e840df8afe037a2a4c70916a90b861708b5c8a832a2c4e287c0878f275c1e3404783d2011c14345359516147449b41bf851e058c1958bb5037d0a961528a588a4f0cfc291cbb503c50af617482bc89ff033438884aa89e72d642d3805511e22072277c10f09762d62272c0870cd111865ae86bb05c30b843ed443b96a61c343cd86cc883f1de439543e3969e02ac27743d388423c8a1e3cb1703c32a2c44387c0824307841ce812103790f16419881286df1dcc1b7423396b208cc1b9856e85bb0e0c46c42bf857e0b721d7c1bd059a0eba1d8cb4d0072049c2fe432f82ca0bc6163821e85b72d740de84e113490b265a980ab04b90a5e5a682c50596023c0de837f052d099e13389ba82d30a742fa4061969e023c0da804f01f900965aa8711004900a65a881bd0d6a02dc4144025969a00a401285c50bca0184045880c80532d340b4802905922d340b4831b16a10b2639e81b482d32d5438e8b4e804b00942f28b5516a200a42f18beb02d21c745a78711169a033404c8199063622dc0da416996aa1c4438e8b4f169a00a4030816916aa1c445a68b510e3a2d3c2b384c682d31cf40da409b96a21ad40de816f105101fe0bc829d04c5009601282d502d201fc5a68b5d01362d645aa80290e3a09d45a781d716a20c6c39e81b482d32d540b4871d169d09fe02b863e84eb1c8c390827482d32d5439185e502d2026c01280290bc60b545aa872116ba2d6413a8b4d16a2075c2b3809684eb0e640db83c10cd905a63888b54817702ec0e2415d969a07bc35a837f01ef023407a409b96a2026c13a80f7121e2d6c0ae8b550e3a2d3a07bc0f704ea026c5aa87a50a1a09fc1648ad9169e2d6c0aec49902b903de1878aab15622acc13a809b0052178c2e88b5505922d3c348819f09322d4c07b882702d10b2638e8b5484eb16840128b550f4a17442f28beb0a1a246413a8b5d05922fac2f28029004a026c13a8b5d03320b6c38e8b5485b722dc5a7825504a50b265ad8ad904fe2bec3328b5301f605e41648afb16a6168402a829d04ae256c31c42c98e3a2d3a13fcac713c62794216427592322d54470852684a70c7c13f41698c26102a0aec0290bc617442f288d304aa018418f809681372d543888b4c80ff2d6c48783b0804b00945ac807f02ba2d540b4802516b201fc23c85e30b8a026c04883d082d31c445a6415d96b6263404d8b4c82530f0437e409b90760c3a03fcb5100fe243c5ad85d11232178c3338b4f004a2d6424c88d300c2026c21b8b4c81372d6c01485e30b8a179412d8097064a026a083c26102d224ea04cc0990d9101fe0128b59005217145aa8beb0e221c745a68b4f0252067c03f81b502ba2d543888b4d0e3a2d3c0128b590252067c014807f036a01840eb842d0e421c8c3d2850d020e094c2f185d116aa195c41b870506aa129c48182ef1292215a129c0290bc617145ad809b04b505762bc87d480ff2d5438e8b4f0e222d3406685e30bca029c03f4129804a2d64187410795ae1a9c56340f78142029c07b409d8e662d3a04dc5e504aa107c07b402596aa05744878711169a00945a8883b0e3a2d3c26380cd0052221c48186d900c21cf40da4025819a094c286865702ba243c5aa88930e3a2d3c2aa8711169a2b645a881990f4a178c2e885e5013605744878b5515b2009441389e113be10b2012c2530cae05744878b550e3a2d3c2aa85490e222d345a881990bc617142e8864b0ca22fac5ae802501e6122442087210e4600f43ec812913360274084810703c2239204ecb4d007a1e5a012cb5d04a614340ae890f16aa1c745a785550a921c445a68ad916a2066401485e30b8a17445f586d900c20094391868b0e421a9c16483ae804b2d745a88b5504ea20a40b782c90049026e5a985bd105e034414e817316ba14ec16d803d07061f640ea809d037a040c08a87230136198216dc98909e6240c05c4129969a148c094858285932d3401b87310f2d09d65ae81ef03e609d435a42538a1a195c0ae890f16aa224c38e85550a921c445a68ad916a2066401485e30b8a17442f28beb08f203343c483c701721b64391872100c2094c0f781f30d6a1b7c164425396a21b645a78ad9121e20a41298b4f16a21cc401b804900de0cba129c025017605bc27b87c516b90096414817b16a206f408280ad014e094c0da8025073a09841e282c996ba09d6171884284ab029c12a415d8ace057421b8b4c82bb2d6c5a88b550052178c2e285e504b6107c03080970e3a2d3a04bc08f098e025c0da405f80f6017a07bc061036900a613a802916ba03dc18a4029862a2fac5aa85c50bc600a41e982750bca174416482db04b6189c1f1815d1566) (ReplayFast.packedGroup 6 0x18fa283c50716990fee3a18b5082ab1df42a5891c815f00940aa4063804a137c30683fa80b7016c03180ae852b1824257820d052917f65a98b590e3a1a445a84589920a181217fc91d118e121417f429988fe0a642c4458396b611dc2c1457596a201542d385fc85cf2d7417387da8557144452b889305551576304855c8adb2d3404289568867005421944358426242c219c2c711f50c5e21a84330f9507ae18b86570ad907a65a881eb0aea07a23b3c05507fd026e0cc8023003e006c2cd809a8ec71c445aa42ad921e0ab23adcb5d02e214a410c4759969e124406686d88e9b3c5c4b08f188e6716bc2cd89228e5f03540da42878a460a1a395ceb316b219f42d94729859a06f2150c88710bd0026150800885572d6424682aa89e3239c21844eb89d613c446d471f81e626bc46b41ed83da2d4238dcad50ec5090611382408cf72154446410d96a22d7428986e3021a011a1eac0f30f120f5407a4571899215c233cc6790cf6121475f4545860a1512384c0550926235a37ec37f05c7094417184968bfb2d440bc8824803b008c00e880f16b5088611282210d6d01165ad8469131e01122e5c5fd0b3e172a1aec883032a065c1ae413396ba169c09946f584ca06d2374c38d0f09070e53581c28daf137c131461f8f32187a26ccb5b074a183426c4645858a1bc2321c16703d516f644988870a290c0602b889305d612342d388c506010cce1ac837082d72a2c0b5833285b321f445e42b18c862d720f6c16d03de19120e1c03d0b0e0b62039c04d03e607b2023cb5302f2011c158857b00e616f201dc03b03e6070a2c5cb1f0b1518660c886188c871d7c5ae8a2d138a190a16cc8ab0da10b0616082d8869b0dcc1a646d18b0e00f41a3455f96b60244306855e8d931d643ca46c790fa29ac15240c98efe0322337c5af0cdd139627384e48d5b2a2c49b40a3891a028a32cca730cb11aae303832889d311dc01e84e88d4f15dc2d0856c873b2d440f9839c8a5f11f43fd433b96a605e419d425184a214bc29987e28d2f15fc187889c8d171ca45ae467796a605cc4244675969a0a4c01e86028bab12fc3f9434d85960d32224c44908f217520d1cb510346013c14146698e3a2d520adc15b002e242c30484da8ccf1ef45ad459996ba166426085728ccb0e941cf841687130e8c0da836105cb0b1c17243298c560e22174ca8b16ba2d441748328888318ac2204661895e149427e41cd93b2073232cc87d0c6503a6372895912a1038607480e1079d19165a881e9171207aa320c71d16a918e65aa877910320cda319c779163e0a92313c9d9111e297a19bc79b066d187e3a2877b03f9172e3f685cb0db9185e0db884f1119184e5a68125112917fe5ae8a8b0c8916f62de816f037917ce4d385e5920a1fba2e8c38d10fd173e5438a8f0e190b6e5ae84ad0b3608bc5a7849b05b60dfc2e2c04901f9155e2bf838307e9072e0f7815f03950a7e2bf803d0b3d01fe14f807e8a2b2d6424c82eb1039011631980450126180a283c0cb0f2d13964eb8a8b14a9132e4eb8a8b0f1512ce2d7863e8943108478f448f910a233a245c94f0be5117e1ea8983019a11e407b445782f61d845a988f516a1113e25988d4887f0a7402a81ec81ef2d341bf80f7037910465a8859b0f25102e0af81ef11810fd60cc876a87c72d340478814878b211c5e38278878309b43978b528153051c0a280a90d5a123c17785c516b10bf612d8711169909de13b8dab030a0bf46c28bb91b590ae62c38a7e807f2d3401f82b887731e7430f40718a6e01c2102c30d04090ece48286d0845308a45a643a792321a5a1b7c7b706dd0a0e1418b5082d305a45a7420384062d721aac9c907890cce545891083f307e45ac4325930a2d5218cc71116a90abe4b98b4c84fb1c445aa426789922682131c30f04f909764ca8b5884171d6c5a641d18e221f0a0e6c90711bd067e48488e0825f0ecc2724099818e0262062c08d0189045e5a9843f0cb1014e1918052820b25e45aa40ed922a25ea058c325033d02a60a08674810724841aa402988ba00a404188a080fb00f435b40718f02089c3bf80ff0aad00a6014871d16a900ae5a68939077206d2014cb5508be113c5a8802b061a2d6418983190106117422b889300e218bc076802908be113c5a8827b08ae11740548083061a2d64449807100562d3c14e862f01da01f4055811700ae0f8c4eb83c7119609042c28411020a229445481bd0d6a057c0e2833309f500a601484cb064e0a7a014cb51169e02ac5ae80ed005605e42c2812f16a22d3c14e80ab039a05e413d80ed00fa00ac58b877f0f020f04452866b036a075411380b10e9a00a41fa861b095e1f5a014cb4f0816041415780290a0e1282097c713025e0a7a038c62f139a2d445a7829d0156045c02b827b005601c45a88b4f053a02ac2d783e316ba05e403f812f053d01c60388b51169e0a74055802b039a01fc3d7829f00460b8c08283a712aa2d6a038cb5d119601c40828267037904be5ae82e30a5a04bc20b40ed969e0a74055825d04c601fc0bd8b5d07c607444eb884d0c81039e07380ed0a29020e5a8844f08be020c2e7871d16a9020e22e8457041603b4374820b0916082c0548b5101ce03b418e8b590652000400a844f08ae117c449824113ca1c6c04145cf8b9e2d3a245cb550002))))) (q (q (q (ReplayFast.packedGroup 6 0xcee19d8b5c8083042c02043f19dae18ea1f6ced711850fae76b867e87cb1dc433c43df8ee23b021e7c76d0cf10f1e3b68ec085e7381c17942ed9c0e0bb213bc2771bb906160c28ddc873306146ef400b830a002a196c32d1bb50c161828562855716a4155410d821a2d4a023c04716a10b6658f82d8871f0c3c3534337866e2d521c4c50d08910dbe444861686bb0eec1c443558026113a06ec9d901b90d2e1c78b5c867b1d9c5a840af815e1012185c709169d0b9653586d085bb202433a42b586160b92156c3a50d550676571819c82a706540a94291899e2d5204dc09b16a10046008843282b7003c0ad41cd90f6073211bc9070e7504163888cfd04621c4467e830511e638443888cfd060a158c0c282b50f360b744038779020908c670883050ac606144798237052210c411882ac865f2d3c6898775093d0cae43c891706a90ad611b82b485fb195c49742fb8d6a1202118cd9916a22d3c68987751161044e7088d9904ee2d4c6f28113097e0a44479823085bb366413b824f046e384414884310baa0ab208cc49102310b3e17d86b48593146416442b585220ad421842c989e20a42118c23108610ad66ef83de8217042c2b142ad9bbe376c12242a19632273420e427589820fd2139ce1107ee09cc11b88b31a26042c47942739b3209da12ec1790f21096e166856e846f002c6ef85188463377c6f98738843f0f9437d41e3969e344c3ba8040822737945a9800b0ce214642d88dd11bb90176089805c83532d740eb8175032a1324273873310b9016e02d81bc8343145c19e834482af0a4c082415382ea19aa09bcb4f0926009a071c0f30c7903764428812815309cc2d78b5103c62ed4337409d96a209840bd852681071c8421687051025018e436841e804f2d3c02a834a801b0054006890b0341007600e871d169d0076388801d04622d645a68b51085a075c39e83bb098e0e2200ec0630f5e2c6400e871b16b613fa00ec585003a1de44528b510e22055a00ecb5104622d640008145028e054c58c89d700c602744368483094a107c2c3808305aa06a441880dd0c362d6c1d280cd0e3a1c445a6801d04b602a4205854301c6102c2a185e904aa009a071c1950bd2025a054cb4d09320dfc34d829308b1020e0a98b1913ae02740a2814710da107c25284830b0e2d4411b85af04622d6402a80010932018c3d780a9019a038c1b3871d0e22020c0768b4d141a1b6410f8137133a048c0b184fa826f06f42058195032e1cf40da40e385de020a070c159118102765a882370b5e08c45ac8055028a051c24c81531632275c03187af019a05ac17782df0e3a1c443fa8705104e020c5a68a570c360b544f886d90b0e097409b8b5b074a11dc17e83cf07d60fa41f680870c7a0cd404e80e301c216742058543004e0d7212ecb590e7a09742a181610bd2036427a425d837a097418883bb0746106a06cc0d9094508de0a281470e0a054c4eb8711169a2c643e087c882af08c45ac80550002126458c89d700c602a45a68237122a04f406e861b0e7a0cac14781630062242c1d1854f036a136c02e8157133908de1188b59169a2d6c1d286070816033438e8b4d09321b641478b5b169a1bb434d82ce8463054c4eb8a8b16a208dc44282310e222d3211bc15313ae2a2c3908887048108c658c87c10f9108b6205837e82a7054c3888b4c843f1c740668731009218f429880fc82a7087c5a8831b16b611dc1d2873d0122157c4858343036a20e426c8153073d087e3888b4d16a20094031873d121e0c6c14587210e461b7c26f861b04c615dc3e48b59043e075c3b0836f065e06d210fc42d04ea082600082d5083606d20e0c6990ce504de39087230559018e5a8813701521c7439087110e460e645a681c10cee018c39e81b50c21018e5a9862f0e462c740128015000200441de84cd07e217e430d8ac7121e018c5ad41c1841a2d4a09bcb51026e2d645458b1913ae2d4c31780a90e42221c2658851041a1bca09bc71d019a2d4c0768b50815302a43888b4c81db2d3c02a82b4817314241a240a98b961c745a78af916a62abc61c8637041a1cf410f842d000202e457c8b53041a18dc01280a9096e1cd205ccb510d220b2410483c716b208b411881b503820a82054c77b074a2d6c2e485e701721c742e5842d15f22d4c05483a516b603b45ac869116a102e638e8b4f0b960334216873d0e22087c05c8b4f05de21444408b508173020c2bb82d5026e227c2a1841b046e08ec16e40a9804a02e42e5842d15f22d4c1068ab3155e30e457b8637015213445ad40b9819a1c7457c8b53041a2bdc31b83b701722d421e3c71d169e1cf457c8b530b9618dc348820916b210b400081b5078e0c6a10fc28f15f22d4c106871d169e2acc555803d0ef618240b189990bfa033410f82d5059a1c441bf87a68bfb2be42fe83c70d722d423bdcaf90b9610b427f8b5b097617f22e5c71d15f22d4c3bf877b0e3a075c01284b70b960d843088b508b972be45a986370b951dee29a8b590d222d42308cb4f0635172e10687348aeb172c0afc15f0d6d01f614981650f1e01f205ccb4f092202e2291c82116a1133e3bc8b190649059e5a885a702f215d414e80550a45054e0a98167099e1842115cf0304550e3e315838e8ee7301c17a44a19dde2d6c34c84a08c33123c216454b8c32) (ReplayFast.packedGroup 6 0x260c23c854881330c6c5ae84c1033218ac0eb86e10936155c1b081e701321ad207dc187071a2d74315803f110e2c7c067805711d622d452b88cd11a2161c07d8913121e21aa07dc0cd163e2d74399879b169a00f42b28983085a11e4370817b013a0a1c17a84ed0526057c07d40ef84aa2d3438e8b4f019e09bc5ae803d15ce11b406a80590dce18ac1db872101de2d34065846d16ba0c0411c848a81df061c4be896f071a0aac1138071106e103c23484d303b6024c07742ab910e2c7c45a8313169a11b452b858700550a7e11c8385091509be5ae83d1169d099629b86b284ab1c745a785dc849f05ec0c3842d0f461d44433409796ba09541d2813304ca025a118c2c505c9025e1dd8096845729b419441eb926a2d620c4c31b0dad060e01e847705a213a45e888a6825306642b08553053e0bea067cb5b0e3a17745a740af8982098a051cb5b075a2d3423b85710122157c5a680cf12ad01662cd84c103d500fe051883f03062d7402c850f16b2271453580571312196458f887d0f0e1b1c27d818901fe02bc15d86bd04de00fc1f7837b091a0d9c177864681471d0c7778b5b03062d7402c850f1d662d644e28a6b1f3a3dec67e8305169a015c32c8b1f10fa361412786c709f636641cc8189033615142a88245014601640c18b5d163e271443e8a6b09f61c841cb40a39e0610841158b5b074a2d745ac89c5163e1e1c5a6805301462d4c09482aa84573cac38e8b4f1a260cbc348877506422d4c6f28e1104621cac09481c9096a11147e4841512c6149c340822b1e1e110c1e9833108090aae5ad87b10c0e243426b8554815f20fc4c484d880b3060c5ae851f055612ec02c80af08e20b6228fc059169a2d6438e869080b3060c5ae851f055612ec02c847105b32a2c16c405983060aac5a98b5d05160e9402c451f896e2d6413144d98322062c53583ef90fa22b2155c4b716b60e940c18b5d07de0aaa1ffcb530f361b943f0833e85572d6c30685ee830713640c18b1f10fa0aac0c382ad08e224a417b838d119a01c2155c2ab030613640c3872110fa2c7c5ac898905ee1dfc43880ff169e12341ff418389b213041558989018629ac28f84411082232445c88d112ca060c58f85650e421fc42e8451f89822d6413144d9855a2d6a003c803102e1f74003417790e613640bb89d508590ca640387790d9105de3cd8ad7163a05da180cb19139a1a72155ca6b00ae18ac1db8301095e0ca443584e3163227343bb8581076e18ac43589cd14d62c643bb82ad16b6243c19484e3095e13cc28f82ef08e21c9c15584af03d516065a981c50a2507ae0cc81ea8683052c0c083408903097c2c0430190ea0c045ac411982322d3a0f3c05702f6079a051c62f014612022d4cda1061116765a98aff0ddd0e5e58f89c50d8e06241cb4407825e094a0a6c14d0c46101a2b1c7430aa100e6186837900710f0e02983c2893f1e843bf868886430c842d88748880b0c1c14243218aa21012044c3210cae022209bcb4f0bb204dc0da4467893e17c203dcb5b08ce01ea2adc91d07d90da6545847d14c10bde535838d14ad06e65a785af01520bdc1b4816d00b506ae0dc81ab08c90e9e56b83a68a0b189424a894282232d6c23b808702210f7e4b18526862f3a941ef40dd920e037203dcb5b05a2181c1ec807b062d0df638a837c84bb2d7431a825c89e72c64487879e87e318ac25785f687bf0f7c1f841ef83de190a26eca8714ce2962223ca8b0a090ffe5ac82eb09e50f665ad82d10c0e0f621e8cb5905d61264279421993961b820b8c19907fd04465ad82d10c0e0f42084c81b102e238a081cb5d0a5212bc0b8862d043104065a7809f024a111a07dc10106fe0424081834501f60444206410389ba040c2064549969a1ac436181b48a872f4c47645318b0e1442297c90f158d016e3fc805a8a4f207c2d9441f9ba2107a28bc5790815145654588ca89fb2d74257849a89f71dfc52b406f8b4e2d42026c1f3009a01ba1e3cea5078d0e5e0db826910aa0e5a209c28f02c615e40cc8418871f12dc1c7440d881a2f7c20944f9836e089c3fd44f18dfa2d72273cb4f092223f2250c6b50cb9071600e8b548383244c48785ec816b070425040b3816a02cc0e244e58b4e0154249889889b320cc30544d18c9e027432a41eb8afe07aa242c6950b662d62225cb510ffe03343d78b530f721edc1078b190e3a2d3c07680d116b213945ae403988da00e21d0c61f07410fc640f83f1090a3aea1b9cb4f014a01541bf80c70895096e1b9825a891b03cc2468982899f2d541878b590e3a2d3c5458b5d16a21c445a6873d04ce0e0a266c2ef0ac91106487853d0881132e448852f0e090cfe327833f0c9113265a781270b8908fe5a980ab01a22eec3d94239847208fc3014287850e2d4218bc3170d6912fe16a834489471de43e48b50893f188431487a8807300e436e441f88f6218c176826d84da107a184c74312490a16184828489071d0c1d040a383e607bc051445996b20c7c28a444f96a61b144da411b8c56046a004c49d00111126133843386c21572159c0550565107e6f283a0883713f45e384f887df00745aa43e187c20fbc2f8440596a6379c1368def0e91097612e8b5c80d7242c39f406780d6019a082cb1f02090fee1fd855087ef042c1828d130a9233f2164c55b0591)) (q (ReplayFast.packedGroup 6 0x3b40848b5902ab1de429a41098e220422098c31301ad04263e48b4c820b182408283ae81db09f40aa810916a603b45a68113900e1e6c0668b5d095e18ac27e877916b22c7c443871d0ee61d6413084c9037a08bc2d58587020904265ae815507fa008c2578f6b16a60fdc70880ed0ef2201c7be879b16b23f247ce8f2b163e221c38e827d0ee6033407784dd169a33f41308d990226078c26484b91362158c1cc8245096a10c41f2810908ee0b44303809104f20f6a084c81b163e201c7818b5b1dda02bc2228f0f0d0a109434783531f2a3e1409883311e46140c3a685910e060e1c084836482ab03b40aa8b5882fb2d640aacb1f01b6257420e40fb876e0ed4485855c81e32d34065803d08da08a42b682390d76196a057ceb116b2258c05740ed84fa1f245a6404d86b201340de40d7807a161416388da804703ec011871d019a03b2011c01d0e3a008a05ac89701e1008e38880230bba2d3a011c71116b6243c05a877916320c945a68b4f01f602ac5ac80b516ba12bc1938023019a139c11785af01ae27944f1842c81af1de449b4023969e2d6405a8b5b16ba12bc5a68ad901f6008c3d28b1902fe03344438155009e1c84391817d049a035a0bfc88708dd05f644380ab0e421c8c126844f00020ba412040b5886e02d20afc4a906c105565a7829d09920c9c0558b5d0c6a2d64080871f037a1d6c11782ef096503ee388801d01f505365ae84af0ae5052e03886f481f72d3407d8b5d0b4e1c745a784af0c56015424c817d093608bc0ba837f070201c41ae40fb803a09f445980fa827b3a9c75d815481f72d345a780fb0196124436c8b5916a602d440380cf099204f20a4c609078904f63bc8b5d110e036c390862b095e093424d8713045e06f2082c609108d03ee5a6866716b2221c5a987a516322b64487846f01f61f245a640fb81b61c8412680d781ae14ba077c8031355035e58c88070ef2146c26e8737102e0f9a014cb4d08da00f4014857480471c7401140d1876a1cba011c01d0e222d34011805716ba2d3c2de87a50ef2201c315803f0e2627944f1842c804710dc05a402180460084432401b82fe060424240198032006c43240cf84c21cda05ac7c9169900fe5ae84af09fa00fa059c7a5100e1de45a7805716ba16f431584af09fa00fc38989e513c610b2057c81f12d20c5a002c00503f900fe5a78779019a08bc1bf80fd04c21dca00ac9910339001e38e803f000e2d3c5a680711216005c5a78b4d00e2242c00a835c81330b2c07b403f807e001c5a68b590b0a170c01e8220807f1c7401f8b5b0bba2d3a01fc71d16ba00fc1e88b4e80e3065c016403f8e3a00fa02ccb1f101629a42c6403f96ba001c01f84c100b100fe5ae8071007e15fc13a403f969e2d3403884c7000e2d74315803d007e108a038cb4f000e2d3402c831b062a242a02cc0710b0a0162038c887163e22d442289cf085901665a6803d044100fe150803f0b0e088201fc9cd110e2c7c52f8a57119a1c84038402b8ebe1da2003c71d169a00fc01e8007169e02640c5818f019e015c115802b0afe06640578b53053a016405789c5097603ea02ccb5903120c3c2d080c7046617d41b980b30f9900ae5a68007019e02d47ce8b4d007e041474e8b4f1c2233f418281e31a260c241cc8099031a34a40c7818b04563614196824508620f3c0038b1f1b5a05240a58485019e0a2c7e4802b019212ec216402b96b23acc437896700560f445a7402b9ef61a446f284b51d4a1d3c75d83ed1b3207241d48ef91e221a1c34f802b00b23caa05acb53016a271425d80fa816b1a445ac40af833215fc0c7818b04562d3c01e80af0192063c145831b031608ac35784bb036e075426f80d70a5502be5ac8189061e16841198b4f018e126436c84a080b30c34373402b86620c1c142818308863bb405a400796ba03445a68099031a063c0038b5d0322033c01580af16b21abc5ae80af16b215fc13a84c1018601645a7831b088218ac26780ef16ba13040ea85710aad03be1c680ef06c6075c0ba81b7099a080a015cb5d095e00aa068c0d1169d03be58f846f027a2bd40778aeb14c201c417788c9092e129c0ef838680572d345a78099031e063458f818b045600f40038b5d0006033c1e885bd0c561abc0e08721071a05342b282ef119a125c3ef858702be000431581c1169e0f445a6803d08de11b406a802a82bf03bc271852a829b0e345ae8b4f0b7a2c7c3cd8b4d00ae089c0db897510a61ccc0eb84fb11a205ec24d868b013a023c2c383c905ea0a4c35b80bf037a1d644b887ec81df16e409e4099819e2d3438e809902be026406780c901de1c8438283b281df2d3406782550e3a02640778b5901921e6c4e28b4f163e2b9c34887210e0a061c21682c301fe20dc42586c10aca1be422a82ef110205ac4b687fd029a1b340e781a7034a142a0afcb5302be271425d80fa82bf1a445ac40fb969e093c42440ef819212ec21640998e3a2d3c5ae80d116ba2d3438e8b4f007a2c7c06780570f3609bc44380ef0e4203ec482848f0d46181421680cd0e6611e44e886e10132027445a8a5705ea161c14982dd04761ada07dc72116ba033c38e8b4f169a2c7c3cd826f01de221c01e80fb169a1de43e440fb8e6603340c3838d01f615fc0cc8441063609d426783150d9602640db85651192) (q (ReplayFast.packedGroup 6 0x15fc1fa83150056023c18d81b5010a06643cd827d00120e9c5ac803d0b36026c05a82930076020c482854300ce0d8a05ac79b04fa00f43b982610a76020c48285430d85021e5a9829d0d8a0432042c01716ba06642bf802b063613041fa83150f3609f40038b590012221c39089a70b36201c06d80cd0ee6026c1c682610a7602140eb817504d206dc1b788290c0a150c42782d5037602d430a4085807a06d40418905010a150c2134083807a2d6c23b861306b6021c07b8297068a04541eb402b8e3a2d3a011c72304d2020a00bc017061e00240cc803d0afe00ac0118b530192030c0468b5b0e421c141d940c38012005c06180df007a0c3c23b87e681bf02ec5ad40c38012005c0118b53019200ac061879b019a00f40cc830f08ee0d34388877302ba098419e40c396b61c8438283b2811b201c14984770fa2023437540bb8e420992011c017005602ec328864b01862d6c38e810f0012241414e80550afe00f40cc830f0b42116c0b881ed019a05a4011820711da08ca063c9310765030e14e8055063600f418785a108ee1b3c1a680df031e0b141bb837502e606943e687cb011a10e413840bb8e3a00240158017031204bc5ad8905014a031c1318b1f004e05a414e80550afe066418785a1025204843c48887046500ae38e8b4e802f00245ac89a7007a02ec5ad8017138a030c443810701fe2bfc04d8a8b0ace1c0406f8391145a00aa07fc31b16b2221c23b803d033221644d38b53025e063c10a84c516a618b40bc829d04be0a0c07f80570fb2142430a41078e3a2d3a061c009098215fc5ac89a707ea06741c5401781762d6c0cc800916b221644d3813715fe02cc0618017110e2d6200bc107063600f40cc8b5910b20a74097818f02e608540f48017029e07dc307856702aa1c02083ca8b138a156428a82b10bfe152c02b83ff039d030e08380b30636030a0aac39101bd04de05d8b5b16a604dc18d8757031d04de38e8b4e818700245ac8859134e06740618a8b0c7d041e05d8b5b00122d640eb89cb020e0c6c0c782b716a5041e38e8b4e81772d6425d842d01762d6400489050332269c08385170ace221c38086050b7e0e44350410796b200240ce85148187257c06140ff8b360b141658343008d031622b8b4e8177170c5ac40b38e3a2d3a035cb591496294c31f884f044d017e5a9821504be06a2021c31d064604da012cb5906be18541778522804706f435a80ba8013008c06284ad00460664011806b0012017c0aa871d169e03fc06281790b3618d4135822f06fe15dc2ed8b59004a221c41182ef0ed60334267827b01661fda012c05f00460092004c71d0012017c01180248013008c0cc81550af200f40f88b4f063603fc03580c50c6a12b424d822d053a05e42c9859b045e130c004815f0d8a1d9425485fb011e122402140ff80be0712062cb5d00be0072035c05f01fe0a44035862b02aa041c07f8b4f16b605ac011806b03160ab402f8b53100e033406782db043603120c5c01d00bd05ae011805f0049041e07f805f0522017c58c80ff0046043c5ac805f0f4a01ac0aa8b4f121e221c083846f0c56036c56c880716a61de41e680cd019e13cc39080ef10360b6c12686d90a5e03cc57585bb094e29845438386820f055401182fc81ff05543e4406b80be2d7400e405f8e3a01ac011805f098218ac0aa8b4f0636254c211852b047a0db2035c02300d6017c3348b4f0bc2055418d844880d7008c0aa805f0cd22d3c18d855d04ce1cf448583830579017e38e8023096e017c035862f079501ae02f802302aa2d3c5ae818b00d603fc0c58b5d16a601ac0e4802281ff2d6c1d28477031a0f641f485c3110101ae0118155169e0c6c02f873f0c1201ac11282f080bf008c0aa8b4f063612dc42d802302aa05ac5ae818b16a6041c02f802303162d740aa8b4f16a6072408380db063615dc25b873d028603fc216820903a9017e5ad83a50b862d6c23b860705a215dc25b856700bd075628e866d08590726277894b085905ae58f816a838312e4241416b8382062c5ae80db02d507060e0802316b206641c741c18e3a070401184b702aa2d3c18d885a838314345ae818b16a6036c0b581078046062c3348b4f02aa2d6424c8106834f0e8434941078ad2041a0b5c87302d5041e5a78b5900aa16843bc8567019a041c19b416b8e4205aa00acb11002906962d08199080e05cc21f419d8e22001a0c7c12f08ee0e0c32281b4831b0e94228418b82aa1f220c3c3ab047d05ae3bc8a7306d105563888b4c82a30acc5a7414f836a137c0a8814e8047008c0b5818702aa09745a9418784fa2d320aac15500461e6c5ae862b0b4e201c4598b4f00aa00fa0b5c02302d6061c3208690800b1d143cc8004830f1c445a6416b82aa2d4c0a1879b0ef2201c0118b1f0ec61c743b98b4d169e033428e8931085a098402a84990f82000415985af02d6029c16f8539127503ae58f86c6809b161412d840b007a01341ac86ed01d61b720c0c9cf094904fe09f81410e3105f60ca81ee82ab09f43e48b4c82130de44a340ed800214e203fc64d0c020fc2011c711021203b40118b5d0c5e13f414a8b4d0e3a2d3c076829d03022d7406684c9015618bc2f0807e82132d640aa8108822705f4089418182122d640aa8b5d01da008c257840082131c443e48b4c81db) (ReplayFast.packedGroup 6 0x2d6442c8a8b000e269c31f40458e221c7400a8059061a2d745a780cb0926042427280450c9a194c5a7805516ba169c175862b0db20dc40de837506ee05bc3ae85330a59011600480450e42241400a830d16ba169c029820503ae1c1402f848f0859017e3e782ef0aca10b202cc71d002a016402f8b5d0c5a05e45a780cb041a255c11a882a80bf01645a7801501aa00245ae862d008a0c04078405980b22c7c5a9879b008a002400b8b59091e1c541138157002a033401e820b047618e409f86b7071a14c202ccb4f002a035401e846d019601140048b5306022d7402c864d17c2194c2b8828f12ae20542b680f10a0e06d41cd85cd047608d435d87bf0c3a094415f87cb032606f202ccb4f002a035401e846d019601140048b5306022d742b88229053d013e2228682808b1c4400a80a316b900ee5ad83ad09d21614088807b06261efc29c80e0804b14545ac40178166005417e40078e22001a00ac0150e3a2d3a00ac015163e005c004803b002a005c00480450332005414e812f004a116c0f680b10bae0c7c12984df06b60b0402381bc804b0024012801706562c7c5ac8721038d01165ad824b0e3a1a445ac403b80761c74348403b96b21c84022877f0f0200ea022c87d0e460bda013c5a1130603340798027063e0112023c71d019a17d2012c199002a0a7458f801700122d740bc81670346166c04d828302722d6402b89a7049621cc31684c10dc609ac42e802508be076404f8393122e14f4023874b0859011e04c825901ca181c45f401580be013c58f801700120154023887d00b22d7400a87110bb900562d38471002a229439182f680bf1c745a740598d8e0cac3f8404796a6002400b8047065603242164047809e16840cc8055163e005c00a8047009e104c5ae809b026612641d2862b08b20bac1cf8058802b21f45358b530f3600540048b5b08e22b9c41f89050bca1b4c43489a3135224f449f89410e46159419f838d044e1b543868a61036227da02cc0a7082d011e0048b1f002e1c84023832b038d011e00b8009163e013c5ae85a7008e092c5ad805500b21a3408481330932025c31582eb0cca01a40a54059802e21cc39088a50e460bda023cb5d013600240cc804f0b4e005c1258b5b0e4201642b3854d00be0e740f9803704c2200424f804680bf01545ae8599093218ac175866508e602844744059802e00240278b5302ee2d7426080b10ae2254a027c0b3002e00245ac871104962d6c2ee40478e4600ea022c0f3134e04ea01dc2690d4a06da015c05516a60a745ae802b16a605e4095402b88c22d4c5ae804502f218b42d38195042a120200bc02b0012005c3bf80470c321c7401d4047808e060c5ad4047802e1e04004877f04d22d642c5871d0c322d3c2ee8b5a808b2d7435d82e70369005e00b888700561c7401dcb590d222d4a00bc04700b200ac5a98009002e18b40bc8b1f124616bc14e803d050e059c054804f00922d64390805f0e460e34288858700762d6c482860508f206840158b53053a18b40bc806b008a06f202cc71d169d011e5ae8047002e2c7c4918a8b16b20a9401e85870b5e00ac5a98009053a01c4054817b02e605b438e80cd0e2217d41ac8945037a08cc1dd8083018e1e8410c40478e3a2d3a022c20d069d00ee23b812f036a039c118402b801200ac022827d007600ac3bf8009008e18641e840478bba2d6a022c71116ba02ec01d85dd16b500ee38e8b4e8057019c38880750b7a00ec2ee8017163e1ccc023805512460024390803d0f3603bc015829307a20164390890515ce2c7c237848f150e2a3c06687230b9e10b41b58b6b071a011457781fb13d613ea03ac8b3169d019e5ae80c912622d7400b8b1f054a27143568b590012032403389c5001211dc0e182d50045019e0638b5a808f005c58f892300b20024390890516b211bc2478a87151e1c8c2e7842d071a13ec573879b01de0dac5b58aef13da07ea01dc03b0bba2d6a01dc8b3169d00ae00487730e46027442981b7091e0f4200bc02b0636005c5ae859b0982066401d805500ea1c4400b8b5d007600ac0048047061e1dfc3c0826900aa01e404d830f0d2e0334033407996b61c8435181f880eb2d4c0bc862d053a0b8417386c5090101ae5a980750b1d011e00b8b5d007600ac02a830f03f2005c5ae81990afe00ec13e802b01360c3c01e859b00120214035403b802e00ac0048b59134e221c01d86510c96011c01d8b5900121c844d380870ace293c113877f0f020dbc48b83890119011e5ae859b09822d4c0bc862d04d61b8c177829d0afe066418d80470506104442e8217042a1b1402b81f500f201d41c180e50c2a024c138409996a60a7431681790332166c22786c5013e0294240814f1079024e1ca856e811b0b5437840878076005c5ae8b59033215fc01e802b0b36002413e8567010a026c035408580120a4c0468b5b120a18140668479100e220a035c79b04fa00f4066877304c214ec0338b5b120a123c21683b90c0a024c23c842680cf11dc04c86ce8077005c5ae81990afe2d6400484c10e42269c015831b0b360fd418a803b0e22001a01dc06b010e005c5ae8009005613042bf83f516b2221c390803d04fa001c04d803b03ae2d644d380cd0e4610b41c682691116213c1b7854316b6185416a8613017100ee00b8b5d0982)))) (q (q (ReplayFast.packedGroup 6 0x1d1a043ceb116b22404043408d8d1e0cc444d806b003e01a41818b2105f1022625e83bd056900a67588028810f156c4b48070810b3bbc3c64083877a0af2004c2a30c620022040cb51021616a200fcf95003d01ae7ce806a80f3111403c407d92ce1a0203dc3eb0d0101c617f83ec80b701c402d40738e3a2d5202cc5a500b101c600b83fa80cf005c6cc854707f6019c5a8406d88620b2403d40678e8611ea032c2cd0a01005e00b8b5080bf3c0c210870680b71d0c20f405793a213ea026c42105ad00163e380048073058c30484db007223da023c2eb0c561482002c3c1000900fe78580190f1900ee5a6871116a900e639481610b6a106a015c74904da0bca014c13d1ded001e0038b54804f2d3c24886d8804b05bc294852080471e5c2ef882c803f3e741a8401587f2125a004c49d0e1d001e38e8b4f002a01cc0048029053a00e40138039169e00a414e801f163e00540048073120a221c42c8a8b0be61814066803b131e161401f8015169e01cc01c80090636007c28e8887019a00a414e8859151600ec00384b7021e00ac0128057004603143924023801214742c28a8b10b22d3c14e842d0046000416a86c50c5e02ac2bd8257089a05ec39884090a7e227a01fc199007a102c03281eb0a12251c39488a6804f2d640cc810f0a2e12a401f8b4f00aa0a7458f8905131221f4013403f861e011c0264039802a00a4004801f0112009402b8118805300a40398015003e2d4c3e4802b80122bfc482810f011a050c5ac81eb004a10b44d388590c0a064406e89d90eaa03a4495892d00b6073a014c01505fa2d3a00fc01516ba166c00484af169e033400f81790a2618b4371826b0a520dfc014401f803e00540398b1f00121c843918b530d522d3c5ae831b089100a6201827a803f00540038b5d095e15dc00f82c70c12020a00fc015169e0c6c48540158e3a033400a86d9169e12645a78015024a0024039890516b21c440668029169e03343888015024a007c04f863d087a022c07a401f969e2d644438009163e033400a8125003e2d4c3cd802b004a111c0f5805701fa026c130859d072100ae0038201169e03343888015024a2d74257802b169e005406680970db100ae098846d0b0a0abc06a808101ea0a340da806d02b205d40a9863d090e125433085fb0b82164a014c605131e00f43cb4015801201cc003802b002a1a4458f890516b200944d3888710b22a2c223805703d6152c01f81190c0a1c8421687230052262c31382d303661af41ab82b8802b00ac58f8b530f361c840428585007a00e429b808d0996059435b8293002a0334049815080732d3c015808500aa00e402f80f3002a235c033877911fd019e0048b530e421c8c23e82611352268c3cd8b1f0126202c52a8a85129a10ea02fc07316a6021c3e44015969e00ac042800700e2029c00a403992fe00ac042805f00721614186825b037a00f446d82d502622d4c0338b4f0926014c02a817d01a606d2033c0090e421e6c58f872308fa019c3bf87fb09f601f4049405f92ee21f458f807300122d4c39081cd044e0a945328a6f15fe1e6c391842d0b8e017c3b085af151202741308099012502760398989169e124c065805516a61e6c004830b055202b409684d10fba0a240ee870c810b00245a98aff163e01cc4828b59134e221c42c844703d603a401f8585007a12c4042809b801201cc01f803d0b0a11b41a282d501ba10b204cc7bb022d0216302842d131e12fc06e403f839a10b2015c7c9100e2d3c042805516ba12bc01585a7007d02165ac80990012269c4438b5d095e03340424099969e00245ac8073120a2c7c06687790e22201c0038b5d095e2d4c3cd80930b0a02645a98112813318144c78099000e16140d783b10209026604c8049020902662c281ab059e119204bc073163e00245ac89a709221792049c26105e90236448888f0e42118a043c7210ef2201c004879b02862c7c0668aff169e015448284a70e461474216806710aa249c4a88499015a0cd2042cb4f053a0c9c26481bd020608bc17784030b5e09fc35f40738e3a0212015cb5d0b4e083c3cd89b516a600ac5ca81790c5a065c039833a810b2d3c5ad87110bb9020e11284f6802f1d0c00b403f96ba18ac01f407b9d622d6433e8969079d01e6787868480eb3c3c792400b80161462035cfc903c901a67e48428807717d401d40678cf606da02fc47d09f1016e403834080b3194c2824045861a1392021c00f06a901061ef80ae8077047408080f304fd00a65ac8a8b0f82237431f4015802223ec29c821e800f1c4400a897f000d005e0208924800f033400b8045138a2c7c45a803b0012001c0cf805f002a010c186803d08da0f0c1008585068e0c3401e846d0692014c06b84eb0052135c362828d08cd010e4e2800914d6143c37f84fb14ae1e041be8b4f053a124c02a80a9037205cc021403b808a00240038237002e2d64545872112e9001e00b804516b601640038183001203ac1958717044d001e02280170012016400a89c516b2143c54587530fbe001c536864d0ca600ea02cc05f0d22017c5a7829d002a032c5ad846b002e01140048b5900b2143c545850d0b0a248c01e819b0a2a114c22e80570b3e0d242e9805a80bf017c0228b530192031c004405f8e3a00545ad8b4f019612aa02cc009008a) (q (ReplayFast.packedGroup 6 0x6c00184e1003a058412480b7008e169c5a8401d895e00dc027801b037a1384166891e8037001c1214019851e00ea00bc71116a900165a783d116a1000e0018b59110e00ec5aa8b1f09460014535818100ae10b2002c019095e05245aa803b0e3a2d3c0018659000a005c5a84019803a2d4200bc8f70672251a001cb5500762d644438b1f00062d443e48845116a273c21640038036384401d8003000e08346f284af02923dac6e88b5900d61c74689810b030a00ec5a78775094618ac74e86091e560ff42d685890e2214d4066847919fa3df402f801711ce01b437b843116a236643e4849b00b612e40e08019037a3bb404582d107b5000e00f8b511b3238440038dd116b21c74689810b030a00ec5a787750ef20c6467e801711ce10c4036820d1bca3ac402d81c10a6a000a00fc7c916a1006e5a88b59095e052438e8b4f0076054c0328015809e1c441de853d0e3a2d3c01d873d0c56128c58f8887095e024c047806100660a8c14d879708f211d423f801b0a4a14d400a40039e0612bc0a48f6b1c2218ac74e803b07fa3df424d801f000600fc0488054803f3a741398f2b11460a04349802e800b3ac45ac80071ba23cac0358f7d095e0ff401d8f6b0b2a18ac45180491e062d547088b1f0e3a00146898b511b32025c106849b00b6020418c8de50502239c03682c90dee33f43a480410382258c0108eed0d261094026801e8093092c5aa402f879e0f1c3a3807100f601ca014c5a706c20bac18884d4803b00ec3e4401b8cbe129c06680e28017104c01d4005800a2d545ac8a8b0a3a20d2002cb59095e01bc5ad804f0a7a006c4d780f3019a00145a884af009e0ef41df80370c56182401d807706861b6400e8083037a159c01740059efa001c6e88b59095e01bc5ad804f0a7a006c4d78d130216061401d8b4f0eea2d543888cfd002e239c00580291e0603cc0668eed07fa16543048f6b1d620fcc2d78b511b32019c11786d9003a12e41bf81bd000a09ec02482a71bca01e40e08e1105da010203ccb4f0c5612bc01d8f17085602141ee811f004a0dfa026ceb1010e24040264073884a01e202dce11000e00ec0398319169e344c67e87750972016a03ec03b0b0e06fa00fc1ff003d01e63c1801e80d72d545ad84fe80d32a2c4e287f1126d0196092806480bf01f45a6405b80b62d42026c04d00bd00261db800900fd007e347806b003e01a403c40979b3201d46e8827680d30024034401980120062020c009008100fe004803e80d700240354093801210ca046c00901f5021600483e080ef0024224406f8012046a027c0090ab9012e00488ee806f00242db40238012196a00ecb5d0c5613f2004c03b0cce00745ae802316b201bc0468b55003a2d7425780cd010a112c0118b59006e2d745a784990076049c025813500ee0aa45a980ad04c200242be817b00de0d2a01bcb4f093200ec0a684e10db22d42011c01d16ba18ac0468b4f010a00ec39e8b550e421c8c126871108960334257890f0c122c5c4438b51030e126c004804f0a5e2b2c04b837f0046221c58b803b0116009c1ea86d8804706f4264828f00461de43f880ed12d5008e01d837f16a2093452b8a550126161c0d68a8f006e2014011817e806f00dc0df409796ba08bc42385870eed008e2368022812b056c1f1401d803a2d52046c71d16a902160428b4f0e3a2d52042cb55010a1c445a6408596aa2d4439e831b008600745ae408396ba01d40b78083085d001e003803a80ef01dc5a7407d824e02f203bc1270129013e56a800900ed006e4c4887313050066758874710de006400d804e80ef1ebc3b74019862e207c00c856a80db239c0364075800e00ea015c4f1007500166e88749000a00aa02ac83916a900260048055110e2d62004caf916a22d740398b4f0ae22be4004803b0e7a03445ae400980121c745aa400996a22be45ae800900762d3c39e831b0087099c03e81b48013002401d805516b22abc5588ab315ea2bac60a80750f822a1c5aa87790a22160c23780430b7501d65a8803b0f91010e4d68b5480130ef41df80090a722d42004cb5100aa2be401d8ab3155e2d645aa871d169e01dc1d28b5b08de179c2e485e3077e17ac1de8b5d001217ac18d836102ea010a004c0090f9201545ac8aaf15622bd457587c100ea033a004c03b09922be45aa803b00aa2d6431b828f169e2d74004803b000e074404282a1018215c414c81bd05c60182042c585020901de1de8af900762d745aa871d169e023c2b88b5080eb2a1c402400d8c12003202acaf9007601dc5ae82eb00e62d3c39e8499010a2d44099805507760dc41bc8074810b2be45ae85a716a1020e05f80d880ef2be45ae8afb05d600ec31b800701160a3c04283bd0bd60efc2e48083101a01dc0da8031019a03e2042c28f05d6215c3318499169e1c2c06685de810717242cb82470db61032027c04f05ae1094198868f113601ac00f806900f30c0c28682f8800f001c5a8407589c20532020cf2b0cfa010403c870700e901962c2812700ca0dfa01fcf6b07fa3c0c7768f2b00821d1c03c803f00eb1094046403f9e063bb45ad870700ea00fc3a0407d862a020a014c9a710e62624482898280433ac44b1807c803700a43c680210036069c00cc02100320a02026c707009a16b4042407d9d622d6403d807d12d2) (ReplayFast.packedGroup 4 0x18ca007c00f00761f245a8400f910e2c7c2a0800316b900260048b59001e000c5ae400f80d612ec034400996a22d4c01d871d0d21001601d828f03a10006004887b13b200045a88075007600145ac8a8b0fbe29cc03e860900622df40b1800d1216136c29c83a30029001600489d9028a051c5a8803b000a004c00782110096143403187c8800b2d440048001007601d40028053001a06d2002c0090282051c58f803b16a200040a28005169e1cf429c81b5005900263908008802b161c535872d00ba153a004cb51044e2c7c43e82a514e600ec3e4400580d61c1443b40038076000c3e48b508007000c3048b55163e00ec25787790ec611b40028b59110e2d4400a8b4f0196017c02c862b00120234013802303a600cc2708507002e1de458f821d0e421ba420d40178c06088c20d85c30e6608bc01540158e3a2d52002cb550e3a000c3b18b55163e00ec2578b4f000a2d440228015029205bc2e185a3083900562368b4f0196017c01381bc800718ac00182eb000e12bc044801700320054109821112160eec4598b4f093202540288b510b4e00941994015807600543e48b50802b00543bc8b54802b000c00a809316a204cc5aa853507a21c745a7401596a2000c007801b06f2013c0148b550e62005200dc0070c1200642578037009e))) (q (ReplayFast.packedGroup 2 0x2d3c18d800280131c745aa4005851e00ea001c4b7001610d401c400180122c7c002803b000e000c0068b5d051e058c304800116a21f2401e80110b0a14e40e58419037a0b342a788f909ea0784091803516b100265a8800f00122d7438e83d1169d002600480150e42004a00ac7c90075004e536894b0e0a) (q (ReplayFast.packedGroup 1 0xec5a887c916aa00040028b4f16a2043c5ac8003000e170c5ae400796a20c6c39e8042800b1c745aa4003800600045aa400396a20014003803b0012) (ReplayFast.packedGroup 0 0xd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008000000000040000800000000080020008020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008000000000040000800000000080020008020000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000000000040000800000000080020008020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 87, 101, 115, 155, 174, 219, 235] 0x80008000000000040000800000000080020008020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
