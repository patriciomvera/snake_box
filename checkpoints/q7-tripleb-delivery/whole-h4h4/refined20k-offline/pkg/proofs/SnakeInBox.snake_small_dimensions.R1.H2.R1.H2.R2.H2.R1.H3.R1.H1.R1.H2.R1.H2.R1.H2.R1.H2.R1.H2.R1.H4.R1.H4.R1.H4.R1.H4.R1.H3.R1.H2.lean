import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x139e6c280)) (leaf 0x1762b45588b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc39837) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1776e75cc)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x152e9e28e)) (leaf 0x16e2d459893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1c23646a859)) (.fork (leaf 0x13a2444688b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a804))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x145683286)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2bd)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ec35863) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14c8e8)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619c31823) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224446889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da374688cd)) (.fork (leaf 0xf61cc31853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 42 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(start h 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13f677282)) (leaf 0x17a2c45688d)) (.fork (leaf 0x1b21642b819) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e434859) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1857032aa)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14a8e4)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x1021842e821) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c437851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e891) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14585a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae34c63857)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744681d) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x16c6d129c)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1d439865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a453889) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13be704de)) (leaf 0x1762bc5582b)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e6f52a6)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe21a432849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d639c718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1576a7290)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44888d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d236464889)) (.fork (leaf 0x10416f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x148689288)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1686c929a)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432863) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16625c49883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 43 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14267d284)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x108159) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b62744d81b) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14b866)) (leaf 0x17e2dc59837)) (.fork (leaf 0xce19431823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15629c51883) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x14685c)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc217c2d857) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4d897) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1508f0)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10f195) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d432835) (leaf 0x122814))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 41 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13ae6e4da)) (leaf 0x1762bc558a3)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21a433865) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x148860)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2344580d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x146685286)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba35462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61ec39853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 42 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14167b284)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1b21642a849) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1b635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1887092ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61b435863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d88b) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x15e6b5294)) (leaf 0x17a2d452895)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e23c4580f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61d439863) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x14ce9228a)) (leaf 0x1622bc56891)) (.fork (leaf 0xba1542681d) (leaf 0x5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15224444809) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x16f6d729e)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1cc32835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13de74282)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xf21642b849) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e234466891)) (.fork (leaf 0x106a0b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x181efc2a8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21a432829) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1021842f85d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d633c668cb)) (.fork (leaf 0x10a16f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4e821) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14968b288)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xfa1742d855) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043c861) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a31461845)) (.fork (leaf 0xda1ac3284d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb594)) (leaf 0x1722dc4c839)) (.fork (leaf 0xda1a432825) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 43 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1438d6)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf61742d81b) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec3985b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2b5)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x161ebc576)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619431843) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224447889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3945686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15069928c)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2b81f) (leaf 0x6604c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1b235c64859)) (.fork (leaf 0x13623c45883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac3384f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1518f2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc33863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1942a835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 50 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13a66d4d8)) (leaf 0x1762b45582b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x153ea028e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x145e84286)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43d85d) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x63e)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16228448889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(finish h)⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1428d4)) (leaf 0x17a2c45682d)) (.fork (leaf 0xc21642a819) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15687c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d893) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x15deb4294)) (leaf 0x1ea2d459835)) (.fork (leaf 0x1021842c821) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c434851) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227448821) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x14c69128a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be35c63857)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21b43282d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14f86e)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6785f)) (.fork (leaf 0x16a2744c895) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de37c678c7)) (.fork (leaf 0xfa1d439835) (leaf 0x121892))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1418d2)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0xee19c2b837) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1548f8)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1d21c434865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d639c71863)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x149862)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19e334658c3)) (.fork (leaf 0x10716f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x148e8a288)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e879) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2f45089d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca592)) (leaf 0x1722dc54839)) (.fork (leaf 0xca18c22825) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16626c49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x120810))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x142e7e284)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b61742d853) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394628a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1616bb296)) (leaf 0x17e2dc53897)) (.fork (leaf 0xd619431843) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11018f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61dc39853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac51883) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14f69728c)) (leaf 0x1822c457891)) (.fork (leaf 0xc217c2d81f) (leaf 0x5b036))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1736df2a0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023846f8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d432835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 41 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 55 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13b66f4dc)) (leaf 0x1762bc5588b)) (.fork (leaf 0xf21642b855) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1538f6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c32829) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1566a5290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d232462889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x144858)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2844e895) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd219431845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625449883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x141e7c284)) (leaf 0x1da2b44682d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x15787e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15eeb6294)) (leaf 0x17e2e45b897)) (.fork (leaf 0xe619c32863) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x14d69328a)) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742a81d) (leaf 0x7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1706d929e)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xced96242))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722c454889) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13e675282)) (leaf 0x1da2b45582d)) (.fork (leaf 0xf21642b819) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1558fa)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15aeae292)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1021842e859) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2444788b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c43786d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x149e8c288)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be3646b857)) (.fork (leaf 0x14622c41803) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43584d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14e8ec)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21d439865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 48 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x144e82286)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e636c69893)) (.fork (leaf 0x102a03) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2b9)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4d81b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1626bd578)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe61ac33863) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224447889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61dc39853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14785e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x6a054))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1962ac45883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x176ee65ca)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39867) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762b4558a3) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(start h 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 50 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 56 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13a66d280)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc2b837) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x152874)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce19c23827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15369f28e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x10813d) (leaf 0x1b235464859)) (.fork (leaf 0x19a2444688b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x145683504)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea35469895)) (.fork (leaf 0x10817b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2bf)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224446889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3446688d)) (.fork (leaf 0xf61cc31833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(start h 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x142854)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e434839) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x185703604)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x102169) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15d6b3294)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1021842c851) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021c437831) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14be9028a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742a84d) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be35c63897)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16ced229c)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x121812))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x141852)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xc21642b849) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x154878)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21a432829) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x157ea8290)) (leaf 0x1762dc59833)) (.fork (leaf 0xfe17c2781f) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be36c6989b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10616f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x148689510)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f879) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca29a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1b432863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a625c49883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 43 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14267d4f8)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18c7112ae)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d893) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x160eba296)) (leaf 0x16e2cc53897)) (.fork (leaf 0xe61ac32863) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61dc39863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629c51883) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1468dc)) (leaf 0x1622bc54831)) (.fork (leaf 0xc217c2d84f) (leaf 0x5602c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x172ede2a0)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1101df)) (.fork (leaf 0x13e2644b893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0x122894))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1f63cc59873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 41 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 50 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 55 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13b66f280)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33857) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x153876)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd219c32849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1488e0)) (leaf 0x1762d459833)) (.fork (leaf 0xbe15c2781f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44688b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b232462889)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb6565234))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x146685508)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc35863) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x12e25449883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec39833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 42 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14167b4f4)) (leaf 0x1da2f45688d)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x188f0a2ac)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf61b43584b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62744d88b) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15e6b5568)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c32863) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61d439853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15629451883) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x14ce92522)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x85))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1942682d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x16fed829e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de744e6)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1b21642b849) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43b875) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15587a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15a6ad292)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842f859) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1b634c6589b)) (.fork (leaf 0x15e2444788b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e3346588b)) (.fork (leaf 0x10c16f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14968b514)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xba16c2a81d) (leaf 0x110a1f))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12622c41803) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e86c)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1a432845) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 43 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x144681286)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e636c698c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2b7)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea39452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1626bd296)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619431823) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224447889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x150e9a28c)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2781f) (leaf 0x6704e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23646b899)) (.fork (leaf 0x19623c45883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3ac658ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x176ee62a2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 42 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 50 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 56 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13ae6e280)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b817) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1546a128e)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744688b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x145e84506)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f43d83d) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d895) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc29833) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 42 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x140e7a284)) (leaf 0x1da2c45688d)) (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1568fc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62744d893) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15deb4566)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x10218428821) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d63346588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14c691520)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13224444809) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14f8ee)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be33c6384f)) (.fork (leaf 0xea1cc32855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13d673282)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1816fb2a8)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1498e2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x10aa13) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744680d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b633c668cb)) (.fork (leaf 0x108a0f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x148e8a512)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c871) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e81d) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb29a)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ca19431845) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x120890))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 43 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x142e7e4fa)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2b3)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf61bc3582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da39462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x161ebc296)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431823) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1c23746d89d)) (.fork (leaf 0x12223c46889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61dc39833) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14fe9828c)) (leaf 0x1e22c457891)) (.fork (leaf 0xc217c2b84f) (leaf 0x5d03a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1c23646b899)) (.fork (leaf 0x19623445883) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x173ee02a0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ce1a433827) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d42a835) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1e638c59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 41 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 55 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13be70280)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb215c2a819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17def42a6)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21a433865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22644b889) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x156ea6290)) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2b81f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d234464889)) (.fork (leaf 0x10116f) (leaf 0x11b806))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1448d8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2844e895) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14d86a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd219431825) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a625449883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 39 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x141e7c4f6)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x104159) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1578fe)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d81b) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15eeb656a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xce19431843) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c629451883) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14d693524)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742681d) (leaf 0x87))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x150870)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc34867) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d432855) (leaf 0xcf597242))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22c454889) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 41 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13ee76282)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b839) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x184f022aa)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15b6af292)) (leaf 0x10f1b3)) (.fork (leaf 0x1021842e851) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c437869) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744c821) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba16c2681d) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b235c4b857)) (.fork (leaf 0x18622c41803) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16bed029c)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ca19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x107147) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 48 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x144e82502)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1b235469895)) (.fork (leaf 0x10317b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2bb)) (leaf 0x19631461883)) (.fork (leaf 0xf61ac3182b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x14c868)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c31843) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224446889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc39833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1478de)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfe17c2d857) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1c23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1776e72a2)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc33847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc39857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e2241cac3097d10ae561852087b7053c0b3878e855712cc2ec423d824e31c20b5c03718e631e45d78c77004e00940268119024200a4029848306b631ec1ab8bd7069e0fb401a8c79158610ac01b8c730076088c10b890d0fee144c49583bf07b6061c0b381fd02ca0aac0b582090bda08bc11e853b871a17520b5cc7d0dc2257c4e6899f03be05ac0c284a68a47243463b445183fa257c52a42ab853e085c00882ab113610fc197845089070fb401b8035007631cc63c8baf090631da090cc71196204821edcc7915861b941ed448398f22b0c639890d0fee061c24143ed806a31e401b8c7307d9140e5e68b9c8a0317a42e944cb99f2175a1f2c16707c90b7e2cb82de897f1c8c4cb8aaf1ad60fa2251c72d189e265c5554119806e31cc251844b084e0462258c63718ee1c843fb83a0894f140c2988b50891b2d6c5ac8c8888972bbc2468c7a823300dc6398c79175e04621f2c7230ed1064e6108c191911046625183f1006e31cc1f287fb0946030408c84b1097e31e401d8217094e13f463d83bf1066112c23e872313462abc5cb814d032511d6256847487cb12c42518119018200dc639803b07e213f41f284378ff6061a1f2c3e518ed0fc64958c7687df179c2ec43e5807600dc01a84a301820464258843709fa085c1118501004a00a40298523097e31cc3fb85131066059c22581fd0a0614c41f883ef07ca12945a884cb0773176466c85ce8327064c1dc45238182046425f8c730a0231ec23e852118ed10de21b84fd0a4514c663c81c7039a272a291cc73107a212441943db8dbe0f6a290c90d0fee24ac23982ab147610fa289c90d0e421da2281cc79036206cc4e54501886631da25fc7470e9e12fc68c878a89fb1d143a6878889eb31e41968999139d061e6398833030e20c20c5c18b18e513565a68d7316a112fe3a3874f0f1112c6251803718e631e401a803b085d129e57786ad086d129663d857906b106362f385d2831706340c5882e885f2b0c2178c76894732cc638449d8bda121e10485d489071cb44cb847f8ed2273c0b3832c88eb18341d444738e5a313c5564471979a2e52236cc73107e212c419446193ee34744fa44558412176a228c99f1476253c4a64437886e31c2225cc71108a210421b4393975e1fec1c9443398e21ab4219443f913622640ef443991ea353c47d44378f0634a43c2443398e224ac3908782885f24343908766885700dc6398c79006a0a4c1f6c03b07d9109e3fd8c77121a24ac3908c5711e90b6e58782da87e71fec5ce43ed98ee0d2a1f4c72315c62aaa1efc9fd13fe32221eec7671a521d921edcc7318f20efc3e087c703be07f41ebc99f129e27321dfcc73106234f441743b9830a077a1dac4e719ca13a21d4c20907510ebe63d89ef1ab227b21a5c90d06950c5e18b8c7c875317a42eb43a7865e0b6a1c9cbcd13320e4a1d0c92b11e90e4e62a8b94870b28ec0ef4377975e1fec5e6837393322e521adcc7b069e33a41ab435198aa268c5ca434f86b631ea1a6c2610c4d0d26639890d10060d221a5cac30e5a1d9a1a4cc730d262ebc418434389c613ac066850b03e90cf6207840b03e90cbe58b8b1903bd0cb650089fb03f90c06537830086530ea41d581dc862f06d4528830194e607f217ac12b025a07d2177c60f0b9d0bb61d283a303b90b9e4f98c7a836b31f452681b514a10abe50e82ae85bb31b416e406b98da01aa171caa905c3357c55642db984625f45a542c198e202f4245811c856328cc157cadb154d0aae39d8c4f11f90a9e1d081dc854b08643718a290db10a8e0908c70853f25fc16d8c7a806331c408e803102450a5658d8b1d03bd0a4e37680a318f90a263978c7684ff0024688800a84e70024687800a84c30024686800a84830024685800a844f001464b8006844b001464a8006844700146498006843b00046488002843700046478002843300046468002842f0004645800283fb31bc6358c8483eb31b46348c8283bf31ac6378c8083bb31a46368c7e83b3319400541d198c6002a0e7cc61001507364c78006838f263400341b59316001a0d9c983000d06c64c080068327252c0014191928e000a0c7c941000506363f7800683171fac00341878fce001a0c2c7af0005060e3d6800282d71ea400141678e22001a0a7c709000d0536367800282971b3400141498d92001a0a2c0030cca0002099c0030cc6000208bc0030cc2000207fc0030cbe000207dc0030cb6000207bc49d001103ce17a800481db0bbc00240eb85da0012074c2e700090356171800481a7064c00240d183220012067c18f000903360c680048197062c00240c9830e0012063c185000903160c180048187053400040bf82960002057c145000102b606a8004814f034c002409b81a20012045c0cf0009022606680048103032c002407f8192001203ec0c7000901ee062800480ef030c002407581160002039c0890001015e040800480a701fc002405180fa0012026c07b0009012e03b8004806301d4002402f80e60012016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1d4e3fb88fc8ea331cc3618cc703850ee630783b88e9f204433f474d8c1e12723a4c6870b6d1d1e2b486ec8e8b203440481de8e73067c0ee473789020374227473590021ff40ef47338d1616da398c80f179a2e42397c2150426077238bc2b70db51c4e0dc8ccf03751c460f581ef03e90c6e18d831d03b91c3e5858b0d03bd1c365628c788e1325a463c470798fa2ae425f470598ee20343a0867e8e0331dc406892b0e6e23c2037c59700dd1bf6225849118e114fe10c80b70a7d054610d81a302e6054237cc21d135225dc4a646f798ee24ac2fe45a5843a16922b2c21901b202dc046442f84a605742b2854c8557179c15543858a1a0e12215cb5916b610bc21541198e4a0462251c4a318f50a9639f888705491bd62028cb307fd1bce3b48d1f0edd06fe5548d31156106f663981bd198a06fa092c5d719fa174a090c121024911862308c7a81af089406b43c7878e31f2378c21d12991bbe4f68c7a8c9309cc32446ed91ee31da372c8f318ed1b7e5298c7c8dbb293c63e46db843a0ab2369ca5118f91b464ea8c788d9f274c63c46cd93ee31ea365c21b02a10f261e48c7c87970f2c63e43cf879e31f2364c21901191b1e10b80328b4f09042d341c3838631ca361c1bd18e506e60dc8c728d7b06fc63941c1838231ca358c21b0f711aa64e68c788d4b09cc62f46a186ba31ea34ec8f918ed047e08f8c70823b0474638469984321b62347c78318e11a0647a8c768cff23c463b465184fe194233ccc7711e6350c47b403598ee243401a41bb837631ca33bcabd0e5a0b8a332c31106320772331c0e701ca0772330caa70cbf356c556465b98e20a2c030811c8247048c638463d97922e646ae8b908c6f02f414582428c4f273c63c462182c2187e06982328c3717342488781023d18465618185155226940ef4605936e0c4c5544603925623c22fec73b11e117d619485da8be729c45368c888bc716040cd854e8b9b24bc63b45bf86b231ea2ddc8171032077a2dbc2170cfd0a8e5148a2503bd049e63882a31966049a206c40d0812321a2d7caab1aca2a9a2d4c03703be26a4553434389560d0a2d2c2d106220ab22cec4550b1f02d40fa42a7873a0a9a2c6cb931a8a2e6a2c3c3fb01d210022bfc83318e515ee4028c768aeb1e4c0fe4569922209e46394565995e08ca2a6c25302ba08d22a1c177048514fe103808c8a6326ac4d881de8a43156c25a84e28a27142c28681f48993132426381dc89eb31f44b38ab9144e301425fca4d18f912c62f384b30bb511561218249018e10de12a81f4885f1e843d18c8888572d7c5ad8b5916ba07f43cd879d19110fc618083fd07cb2a0c54481fc87bb2abc6998ab087b72c545c843d7845e32a41194393976231e21c2c15f076906361c6818c80d301a43588c7a86a3183c22a41198dc21d9a01bca3d070900d663b87fd113223ca014c03718e600d42138035006e014c014802518e2046463981910ff631e45d7839318f60d445e7848b06ad0466638804d004a009c1518119024d0efe2588522832318dc63b872d121a1fdc49788f48317267c0ef41859476267c554403b98ee243401d416b8e4e28f4554414d921a23ca01dcc770fee1c844958438806b00dc6398c79006a0134029803b044600a40128027042e05ac0a6812503162ebc291818518e6064421b418598f60d3c1ad835717ae0a7c0c281870fee31da0c2cc79158631cc291842f07b62ebc1df81fd0a62061410483dd18f22b0c1eb43dd83be1b8463e85ed07ba2d54308853a87bb2c5430785d685232c4c58881de832331e45618190831f0d5c63d418b804a05340148c79006e00ec63980530a460a4463d834f06b60d5c5eb829f031e1f4426a8baf0315063e63c803718e62ebc014814d00a60094148834f06b60a7c63d835717ae00d401d8027009a05ac0928c79158600dc63985230446085c1df83db03fa06141f28037009a009c0128035007605ac0148223029a04941488c7b00a60d6c1ab821718e6148c63c8ac3077e0d3c14f8bd707b607f429881850ae62c3c5aa83dd0ff620cc433818f187a268c1f943e58a6231cc3fd8b0f10662e645aa886710d630f40c7cc19184231e40c78c890ed2284438e89cf1342077a1eec86b14262f8a1edc3e507b90a4601a803b004e0094026816b029a049463c8ac3006e31cc2918baf032210da0c7c7950f2e064a0a7cae3156504960928c70829b05ac01b8c7318f200d4026803b04460094013821707b62ebc291843718f231cc5d78523077e2b0c0a68c730a4631e45618baf18f210ac63b414d98f6063c225842f07e211f42458723029e07f423a814c831f31e46388127052212542428c770fee1cb41a588fb0296060c0c781de829b31e46398baf0e4612fc0c281df029a2ab46b18aae897f063c63c44a794aa31f20c2c7d7030a2f24253418f831e267c55744a392fa2f4c1d7447f895a0fba0c8cc79132e1c8c4e787690f220cb20c7cc79031e06444e6442b932e0d2c396847e87db2b0c25143db98ee0f6c63d8027006e31cc291804d004a05ac63c82170fee0fb4225847d0855053e0a781670f110fb66388127052212fa1edc027006e31cc291816b009a00ec01283ed0a2631dc6398c79175e31e4639844b0d5a24ac39083db0fee061c56184f48a2731cc6388127052231dc3fb84bf8e5a) (ReplayFast.packedGroup 6 0x19da4a3c22d011208ca4a2cab918f110de129843692870e542f685da8f1728c451a81de868717e415e83428aaf155c3c549419572289c3dc818503bd12c61c6860f096124f663d85bf19ce063a49cca270f6d24de34285b6926b1bf457180309267289c498cabd155123d606c80db03b923c64848bb30d491eb60c28aa90c23269421f45a98f5a16a410d863518ee31642d685c50b961cb463c88f111362fe430848f198ee23d463b872d104231e447d890711e21d6c41e8823813e13d23d6c5c50b5a18d42d485c90b9616e463b8c5910461eb45fc872d0436226c45e492f8dce07f23d6cc770e5a1eb4450c8a102b21b94490c80318e51eb63d6891998ee1cb4410867911e31b2c4838915121a08cc63980c70ab613a4412851d03e91eb646c88fb11f2248463b872d10421b2c3ee88f10436241c4818915122608cc1168293125e05dc48c8a33006e2d745af893103a310ac3f681d10f5a31c2498cc790d0e1ca43b6492f98ee1cb441086cb04361c1401b8bfb05c6249661188c518f51eb633087ac924331dc39688210d962fa46008c0711b22aa448dc8fb120624541198919171e19fa48ccc770e5a0b8c47fcc7b08e607642468ad3118923ee63b872d0cf123e663b88f58e5a23ce45086788b5318d463b8c590b5223c663b8bf518f22e2c42548ef8e821cfc0ef48e798fa0af446048e5823a32e408f48d198ee1d0444145a998ee1cb42d44661853e1bd22d4c21b0c6a16a401b882318ee31642d685c50b72172c2e488d1043618d42d48037104631dc62c85ad0b8a16e42e585c902b6198446dc90d106631c446d80bf0af6238e41a868091b731dc486883318e21f4c46386cb0fba31dc5a7829f0dea25ec21f86788cc331cc0cf88db18e6067c3658beb17ca054c47087dd18e6086c6038c790cc2184437e867904f208b41498699018210045318177169d23862ad84e901da07d402888dd84f219e246dc8db116f2fbc45b48db98e6067c3658c7717f6308c33c8279120e08cc4628c7b05c623665618c7891a3233c46c8abd1552234463b88d691b331dc10d8037079e1c3455488d111af228433c88d5936610fa468cc77043600dc46888d398f61b2c45b8c23118e241c48a88c50465234617186770e1a0f3a467cc7718b216e42e580bf033e31cc401803b121a232e34088c9906a31c2463cbef0cf1231611c88c38802339c1ff48c198fa0f3c65583c88b5331dc62c85c50b9616a445fcbeb17ca03fc07d8c770b7605346398157033e22da45ccc77117116a607f80fb104618d463b8c590b72172c2e485c50b5203ec10d863518ee31645fc88bd8c2231e22d4c5a9117731cc45cc7350299220e07f80fb110631da2d4c19f02ae1b2c3ee85a90e0328cc5f68177169e0a7c37a870118e122de36587dd0fa62f245a945a9843631dc5fd8c23101a180c63880bd0b5222d6200848b18f522ce5aa8d39169d16a607d85a9135e22be55382df0dfa31c4456c0bd0801208e4318635104631dc62c8c7918fa289c55e88ab93462aa2410cc77033e2082453c05d0241228e05e8c709143243444bc15718e5225648386eb0ecd224e02e81f49107241439a86e4910322246048bfa90ff0bd409348638e5a31da42cc97b0de116a61588adb135e16a2251cadb094521561258cb1048d214e13a822c90971cb4424cac31551211e0ad84e283f707ec0ff840c908b2f243cdc9a30f3520fe5d78b9c907b09f411648358b9a249c418483398ee1fdc16e4831817a090a411c52f104520be3a2867e904731dc62c85ad0b8a16e42e588270c6a31dc62c8c79104620ae4868c73033e2092411cc770436208c3ea4827903a0cf21a5c69306952096639856902ae0142411c89b17f21cb4308481d98ee1cb4411888902aa094c0b482330d9620443f1881c904731dc0a9882198e6207e4868678903b15a4340415398ee067c0a986cb018e19e44838915046520163f987fd8062161c0fa47f398e204ac05981228fe3122c3f7c0bd07f51fb63c885748fd7265c5618aaa8fd308b406582308fcf04bc0988c868fcb03cc0fa478f8bd21e3a3f1c5cd124e092a3f0cc7d071a1f7e2f683c685bf2b8c39d8aa685bb1cec1d0406f844e07f2035c06f05be01ac00882dc8f3b31f43ce86dc8fab31dc3968c4f0cf11c26392872903bd0b1638482c518f91f4e0bb86ca8f8f0b5c1fd4051837601440e046038c0631da3e2c6dd1aa21b4a3e0cc7101ba048a3dfcc4d0e611eee56d8ab28f7326943dbcab915511e162fc87848f6b26544cd81de8ebb1d7463e47b198e600f42ad87af82c606ea3d6cbf517da2d2a348cc7b14021a42167c2cf08161bd23d4c06100ca31c45718c7a8f4f2f3437747a3807a1b1a3cecd1f094d1dfe5d3877e8d9f31e436786d10d2e0e4c0dd479b975e0fca3cbc97d16ad1e5606881f486df0dbc0fa478f8c1a176a3c5c551190d1e1604f877a8bdf17bc1a646cd8d9a31ea3c0cc71017a04723bfcbaf07261dcc639477b82c608b23bac5e90bb51dce0b184e88a132ebc5c945078a12141a3b2c6ad18e11d8635881de8d9b25f45e386cc8a0f141c643475f975e1fec5e48b948d2331ec3518bcd05cd189e35684a282931a4431381490afd1a0e34185b688a331f418b83010dd211423aec30103fa257c36f47598ab6178a3a9c90d0ea51d561238ccd0491))) (q (q (ReplayFast.packedGroup 6 0x31c4095823c98a3094c6284c5f98e2122c3454bdb98e206940d181dd0cc62f6a62bcc790d262ebc52386a898a305841eb4c4798e20374638828b017a12044024c45920e30f639686e498771d146194c1b8e52306a3a4cacb0e9130de4b38ac4861f0c3c51647498e920a8a50aca15054525464a889ec90ef0c0443b85f2985b249c4078c2c92a3257c3ce47658eca254261ac9a318a62e52383c9550e0d30b64838aba95d70e7c61649438412250a313cc7b15d6189a619c6ab13ad30c614f897d13b530b624088ac829f1cec0a74c2b842a1592612c4c90bc11d863a2876097871b9c5e14c1f82ce07f2260c19f098130762f6838d06a122b630788ac9693183c1098b4890e331dc44489070fa921be43788711911306e56586871129305607982cb07f9303656d89f097fb2ae451b8d210dbd1cce39689b513662c2a035c9b9053e01aa38fcb13110a1cca353c99b0e3e1a9a5d8cbb118f92a3e59c8c7693e7082454744af93e631ea1a1c021003a0d0a1c5c38b095d26f64de8c0f14ad229e55c87ba8d3731c409688a68d071a6c3414be398ee1cb45f14bf1959622543438a3e97c731dc6298be297cb17a42e84be398ee31e4407863d161e2c545ef85e90412183c0924bdf98a622aa5edc0b702392f6604b853e855f314c1574bcf98a626b45c84bc5885e17b44e4477b8bd21dea5e1ca730dbd2ef60e08c9b0d792eee62986f69773249c4a64bb389d6331c272432d98e202f434589b906592ec63748a890f890cb663d83fb100a0a7c113832d05cd2e6e4838709153d2e361cf8a4096e32dc46384b89971231c2345c68b18e12e2605e828b11c92e1e6298b85935a2dca5bfc5cb0b5a08b2455cab911552a6e1c98a9a96f310845a04b7782c6293a3e3c60b03ba0bb43e34b73972a35bc5c84b7185160b025b4c2090c1e2cfa5b3c20d042207725b1c07d015a230a5a4c1730c6d2d1e44889de968b08bc662823096870cf42c74b41951201ba216ca890859163e20284010596163a3f2c40513f21f9259fcb15161e1402516c2d10db520fe28e851f03e91f362e68927106a335c05e82448f7b200c41f47338f7a1f3451645e18bc20772345c0bd11c911b6345846d0e65211e2f48846967730546078c88967324ac3018d4b0d012cbe5878c4d1846220242cc95510b12cb64728c709657056c3654b239896262c499483f933220fa590cc771633313433c4b1798e61a4c5d78186961b0e7c1774b0b98ee2c2651f8a10960f1fb43794b03983a3222580c7d116de286a57dcc7718a62be640186e493870e7c4e14af784161b92579c58708a92bc663b8aef989a2842576cc77189a180a260c15709812ba60ab86ca80ab00a402a4a159346204c50a47498e561a1c3b346a78d4e1d222f0c2ed0b4917762ee85e1190d2b962fd8c1709c52b864c686e48a07203c5d38c4d160a26642814ad98bba17fc2ec405580aa1b1a56ac5d919b61742568c20b0cf12b2655e8c53158f1cb45544ac582c617a42714abb98a61cb447e4ab582ee20d2551c9ad15552a86587863c93eb058c4fa4a9f92a61b92520ca410b9d2a6e2758ccb09cd2a4e09e811e952326e4355893c951f183c5214a85896629fe307818c94f7314c53bc80f0c7929ae0d0873894ab100c65b840487a30cf41c683d0949f17a41194a4d896617a43b94a498e5a28c20a8c15b02a11dce2ad8772948f26844d381de939f058c4e74a458c1e0e342f685d31a0e1272521c4b30c6a0e7c3ba4a419a06175251fc885110e077a51cc4b3133928de63e8ab9094d28c64868680945b205c3584a1b96a2355c5a94a1983460694194406f88362a0c0374a158d56285250bc6150fdd2856395874894270b6430a87f094172c3c5054a1198ee241c33c4a0d98ee222433c4a0b8f7e31da503c38d059d28161c282cf867a0b3c20080b303e901be03781f493f70bb42e949f9880a01fc1fd448395c6120a4fbc38907220b8a4fac5f9045927ce4d786ab0ddd27c655c899707b927be3d6889911dd0e9e3eb83a693db31f4497831693cf1f7442a49e584ae0944643423d816208f22dfcc7b0d4232942df49e39896268c49c42af935a0aba4efcc77189a25324edc0bd09020fea4ebc7290e91275638787608983081426087d293a731dc62689d1901e25324e7c09f04ea08b44e6ccd70455272e4d18afd17922e9c5ce49c983ea10dc04e898192de25dc4c080d6938f2e6c6a08b90938b31c4240803093870e344b489bb926231f21f9cbcd07e526e6357806918e126c61c88a2718f926ae34b86a8933b17a42eb49959572289c55941678ed2059c3b3498f92a61a023fecc71054e12043fe498d84f2247c639488b9116200c48286e48f5b353c3d6494b873e252a38bc88911160bba1f7cb0f162a0fba257c4af05ae1c5a4c1c061130512d625a838b056e16923e2c7c518f9262e4da89b303bd262660a86a49307036c0cc87a2847b31c40918ca50479260603b807d046125fe486896a928b25143024977811602b4118496f8102026c118495b92d20b8c55c895a92d71a046a686e492d328ac4ad49638b5e256a4aecc770d021b942e68d4d0491256e1c68c7c92b3212c0c5c9a50315175e2e88cfb0bad255e3a0873f0521254e62c8c7692a331c4571868e929f205c5898b90929b31dc33f8d2b0d39252e1c68c7d1456) (ReplayFast.packedGroup 6 0x24343d746938e421a4a646c39d18ed210e50e8842988b311463b4c33901a30ca5e1cbc318f930b643e8c2c99172eec63b4859943e2162597ca21165d132e26585ce93cf279c63b4095873602525fec3a3098d1e565fe8c7c888713a43ca81c0877327cc63c8c770892110c64583b9101e314c5504c8b98a6320e58a8a7698c31c4c6394c3d96f21b7a61dcc7710063182578cc7711122bc2290c5f9056e14825f6c097040e08b25d9c2bd17652d1e0b185f9139a27d2115c25504551e56028879493af2d1c63b45078956141c1da462d8c5a1922115c09d0455269e4d385bb13ad2a4639d8ae30b5d27be5e38957179d279e3408d4b0cfd16962d28b94812b025461549e1989e322a284c8030a1127765e389ad138d276600b801105da183c1fd49ab8dfa120455548bd902231da368cc71026211e4091402998ee00a444c889b0da218d44a9872d11791e6e5e48b0f0f3514ae29585250b7d00a663b802918e622b64a987f7073920160b8880487e70a545d783f28fdf0a4c04f834a8fc30134017811e8da300a4367cc7318ee254c51d8a3d17f21cd41ce402992a600a463b86350e5a31e456181850d9e1b943688a3d0b751b464d1884a8d9f2fe44f7402990e200a45268d070ab62b1407681630b5a172c63b898d128e18840fa86870c6a31dc3f788710052156c0b1898d16fe29346838ac501da172c2d689470c4207d42d48c7d144e0a4c162866592a629ac03980750e5a2af425f8aad17d61bf43a785550cc91a1e48680508ccb173401845a9931a243404b8a6b00a100a60148c788aab31dc1b5c80f0ded0b3e1b589e48053268c63b863512a6212c4a98a3b147a2fe401488d918e100a631a8a33144e31f42e48c7712a61cb45618aab0dfa00a420588ac8053254c63b872d17f21aa431a8a2718fa2b0c4a98c770e5a2aac37e88710b960b3c5e285b9144e31f42e48a3318ae16a43f7809703ba085c5358a3d12a631dc3968bf9147622e45fa85cb0c5218bc014855503f622b22aac1c302ca088433242cf8c6a289c51982cf058a28f44a98c770e5a2fe451d85b918fa17245618aab0dfa315c43885ad0b9618a43178b4516fe1fa43f083c902ca07d407b81fb0aaa151c29b87450e9e20d44f287dd13aa1a1c61d85b718f60dd4548455583ea254c63b872d11721fbc314862f0d9e15544f246cf837a00bc014804d1906186c417466598ee2ee44f38760859f1be463885b90c6a289c63e85c9146631dc3328c7b07da28f44a9872d17f228ec45c8ac317da2fd443887ef0b5a172c16786a9931a19e2167c1630ab61bf44fa8b771356025c5948a6b00a2070436780cf13b227741678b548ccb1be46388ba70b7218d45138c7d0b9228cc2458c570b522fe451e8a3b10e21fbc2d685cb18ee254c0b1872d158622e4555866518ee1cb451e8a3b0b762b82332c22d046619944d5809719a214940ee86a90da2018c34b89e10ea2063c0678c3c935708b404b8a6b037626aa37ccbf9147a28ec4a988d88ccb16b42e5822d128e025c332432f865e077c01b86f89917289c33b4c83816602e42d481dc91b3323463b47ef990631f415b8017002200546838c910c6a16e42e589530fde236414f8c770e5a087417182d797ea28f45f68bf905ae1d1464586f711451fbe63b86350e5a17242dc8d0712a61b6c4db82b118f2120c1f68c710dfa1fba648c5e118f5323e3eb818a991b1d1437b4c8b98ee2f4c3a28b4b129a17346404c85924624b42f94c8398ee18d44f1c72d13c631e2290c1630a412e4e4a98c4f15a916966b88b92898f131c2d240a7814e01ec2004c818fba1f6c1214c57803e0064059833d0801307e3758abd0ed5303663d8adb135a25f43774a17854e285a5dcc74517712f6e14980950f892ef65de8c72962f024c1a449818956144c3b9495f812e1b224a2c0d3019209124a0c16d0c6d1ebe639898d0f5d229e19e88c08f6303140678244862331cc13a87b0829312cc0a48311063231e41898c53136e1cb449c8945145615244c04843932e229a3d6cc51047d1a4e49587528693058c4294149829231e20c3ca2b144e318a0a4c7ad02921cb455e890d17ca314c3498119030e28ac45541878bd212cc396894118c505263d6890d17ca12cc2c0863510061d640a484b30c6a1d640c38c71090a200c2f48067121a2f941058c5314321cb42e8868105162f6c10e843f0d0a31e45d788430afd05262a7839318f21a4c5658b17069204640c18c57148e25544af81490e12307a0c3cc790f5a061c55e8721121a2f946298693023225046068c64928322644a041878f5a24345f284b30b0218d44018759030e17d625986350bd22f9410581a5034617d430741878a9e0e4c63c869315960d2408c81870306257c62b47ad8f5a31aa61ec37906dd1eb63d68c79181b0e7c39d8a2b17bd1eb663c873b0bd22f942598ab913e6318c5fc87ac97cb314c57cc90d0e5a2be2583ca1d18190e764868c3c861f0e741874371886e0dc44f24149829231e2249c609092619424c0cb6717c9061e390890d030e2434583423f886e26040fa423b847608fc1194c7f921a1c243724c5798f22b2c62b46658b52199263acb6303e931ae63880670516317a632c5e90966318a4c0c0991301318e104860f0ba531864828a3f0dc9054610485e902a227ee30789fa847b)) (q (ReplayFast.packedGroup 6 0xdcc6388ca3171a082c4f74373978e200c4828c53135a27bc5e783db110e21f438b82911692085c17640fd98a6241c07e8c7b0e5a203c557414f8b5e1d0467c4101901e11c207ecc5318f631e463e89990a0203f4353814e81fb31ec63c8999178e31f456586eb120e304c1cf860f18e20a2c05e8c3109022bac43b83af05ce280407e8a951532307c68d8a93137e30f207ecc71090202f41458c730c1e311c3e0810101fa057c0f5875118c206741b94c1398fa183c63d8c5312962b045c4c885102e304a557caf7155d2b063968907135a314c6518abd158216bc63889ab041621f4693828b017a343c4a081f500b62a4c5c48c1e93df200c4f78afa9583304c5648819054528d6444880f182523c656088f08f8b1cfc51a46e38dc6288c3e24bd998a623bc4214b0386521e3a578cc4f15ab00dc554452998a614a2559c6fd15c61e02557c9ad178e325c505c3db14fd21de4288c530e5a203c4f341cf839e2c0a2c6c72d0b1920be5e3829117391636627858c8fd72b0c4d18ab28a53268c5ec4503978e21da187c4b9061d14065e3894e85df25a41cf8aae85c70824522418581aa03ac20140c398f2030c63b89990c1e252c5e682090a521402061c2ef18f2030c026802f18ee266463880bd023e17344cd880f13be226c3df40c39a960bbc1448c79009a00bc63880c30fd62b0c4cb80bd0c360b8c0c2850285c7030c63c8d4b05122b0c171896918c9030e63982ef18e2352c63b80e5051231e42ad805114d608744cd80c3087e1d3c2e680bd0fc1030e31a8999018516365198c9a8a0731dc4cd8d11087e20ba177c9ad05de140c5058bcd0a5e0e4c2c64a0b80a2152c505450398ee2f344d685290412183c4a5850085df31dc6a582ef15e20bbc6398d51135a35540288bcd0a52015c0258d4b1aae226c2818c7300a2205400c801d1aa21c445e689ad00ae08040258d4b18e22b54355885b19a1140e63e850318f217e42718bed13360adc53587be9aaf0a2440a8c710cfe33462e68b0d817a047a578c28915e12b5644d8289087e1efc10e819f0cc63342281c50318f10bbe4d68bcd0a5208244a582ee818701445e68529005a2b540618b0c95ab0ca42f48ad49aab31cc0d58393151e2f342c6cb950a8b203c63b4529962a15140288529072616322a2cb15102a15145c84d4b9a96353c6a8c1c3037231cc2ad8bcd102a0dca6a7c04b00ae04821b9c39306e631e26a5c02f009a04826a4cc7303ba29ac1884d45896631dc2f482091a8a351e4a98c4f0bad351663b8d3d096634ec619802d005627cc33b8d41976631ea69ecc77034231cc45e8c53149134ee63e8d37841218b22a1c54318ed34ce2f487ac9a6331c4240868a93e31bf424089f08fbf027c3ef4d298b9a249c1244c0d978e3032693c6fd15c62b6c451858688070ff467d840299372b0c3dd4c7f8ab62b12547cc730ab60142538c72112561d3a1c7c0bb071e257a2f7c25f0a3217ba3dfc2950f7d283608b8133113631fa4e3c209147121de29889c690df31dc4078a8e8a871cb4506437594e221bc43b43718426150a167c2cf06ea10da167c2cf06e1311637e8adb140d28d656d8a35154d1e9e4d687a6986717a40c349d7901e275a316c62d1509304e6228c7691e3304c478478f895a1e3a399c73318ed0e5e0728396863b039c18e49a1801e326a42cc9a110b1269e07f89a69337266c6194ab395be1e2c559414f932e2ae4151814e8f77265c3dd4d2393321efa5c2c80f170934861488b9097b32b0c3968cb2872f0e5c5ec49d7924e275a68fc55b14d6153a423c15b108e03b42744d1d8412314258bc015001a2d9c58b48e798fa102c47348b19162110a66bcc7100ce2dc2623c39f188d22c607684e2914f31f41c688a68c5b00a425845d9873e18d42ec4013802e003c00984c919ad17de10585cd1162167222cc5f704ee1164316497f98ee1cb44bf4d1b8e5a225268bcc7710162264576479b98961e6a68ac5e918c5150e306854286db0db41674c8b991631da1d3c5d51a0e174a197c3a7065d3446561816a965b1bf45718b2c9a1b183c6864d0f816a332c1244d0d871a2d0a685c9d90e5d272e4078c53139512be63d897d17a612ba64ac5d1162a12cc64a4a078c16281a4ecc48b017a0b444ec4c4598a63112684c39f13b5322e4078c8a9a0b035407584049963314c6584cf9854627c21ffc0d507fd33c631a8b0c99d728ac1cf81be99d33134673cb0f14ed339631a8b8c99b71734493824499af18d43978b0c970b2f345c24425826e109406b4cd1989e24ca665c07d015a1002551cc531545331e30b88b28997132c2e78c7d145627c265ccadb07d91cc64d6873099672aac6b48aa8979f2f1c5e74c97935a325a658c80f19572f245c84a9398e2016c549423b9656056c11d46a790321a9a187c2b7061d32a64a384429947314c4d68a908ecb030405e8c7112561cec3b24c9b82b6005c5b385e9128d2ece49585cd05812166588885887ff102c1ff431d863a01521c2c38517651cc66298730992f2c3c64acbc717212ece0fa85131765029e638860f017a0a2c2c3811f014e07d261bc2c5186d324e2ad838494ab0a7c4be8a548f0b09d43c244a3894631ea1f9c99907e5254663e8acb12a11e3e104878e98ff31fc63b47339ac61cca4d3c0fb134d24e662789388f5f) (ReplayFast.packedGroup 6 0x132c3968c7d014d009663b802518e208ec495872318fa203c4ef8d171136029e4f98b22804b08ec05384ab004a15e4639855b18fa130463b83b5189e2af439686050a9e06841de8b0306390ef61da84c10ab6058c1de86151592030e4da89b3087e17a4061822a877b121416c8a16876b26c45108a12814f31cc1da823b18ee2c3c5e48a4d160212cc63f82c501da31e46268209101e1cb463e8a21159621645e183bd101e31f4510889b11322fac21f8a470d06029a1decae10ef62ddc149843704461d721dac025091608ec639855b02c631f405e8c4b144e31dc407872d041217a44f98a4d096627643078ac906871dd460a89b513660e9421f8a6b15c232a218ec52918f108ee11d8c79134608244ce8b15063732c463b423b98ee08ea16dc80f17422efc61a423b9896203c5508c788457203c64589df0f9a31c2061c4f709f613a2012cc77004a31ec06182078c1e08242f48a39074e254c4a540c38e62314c4a58b151a2900960128c77189a203c63d8c96804b31dc0128c7b13e62782053c30112a1009663b802518f634ec5e6880f170d009663b80a7004a082c63e8c7b18f20e341718bcd101e266406189531415030e63d8c791332203c1058c7d0bf232541da40a7804a31dc44c889b18f631e44cd87b50f7e1cb456189f315e100962288025004f31f4171402598f631e463b822b005231dc63d8c79045631dc63d8c791336029c6398163004a0a2463e85f90ab614840138c7d004a31dc0538c730186148410340278faa265c561898d15e22fb410d802684572c3c691402794d6077401387ae840f0e242ad8163051217e44078c4d08b2274c5908aed15c217346388b4717da198c65e80bd0b5229ac25b820504762bca061c0a718e631f42908c7718f631e40128cb9018631ec63c8c771972029c6398c7d0635030e5e9862718e2198c25b8205033e2ba43ee82da814f009463b8289121a2c82012cc7d0bf2114401284b3071a318a012c4510052114463e85310a42058c2ad8c7918f631dc4cd802518f231ec63e853108a231dc061831d09de14841038a6b071231dc0b1855b0bf202f424087d5077226344868b0f089e2d1c1158051077a0ec42708a55080220fc663402587da265c561872d189e029c5788ae1040e086c5a38a6b03ba1fbc4a681bb0b9a0094559431d8b1a31ea061cc7d0a42058c2ad8c7b18f212ac1a1842518ee254c1f98615040e29ac1f78c71063a0fb43ea8ac30e5a1bf40614425895631f40b1855b18f231ec63b842518fa31dc63d8c7919720c6a212c61506360fb424187d515861cb462786fd018631c218ec63306390fbe0b185f90e4224ac34983ee87e731f463c89530bf212ac2ad834302c631ec65c8633084a31e463d899b0fee132c1f94425863a31c4390892b14e20fbe3a3822b08850c761f7855b0686130429081630bf20e5c53581dd063a260421b80b1013a08ac13784250a0d030e4c6890d13ee030c502431b863613be4078c710e422bb218dc5f909561dcc2ad8343098214841cb8a6b03ba0c6c18e880f1a3e260421b84ef09e2277c0588cda8a6331cc3cd8c7888a331dc4078c7908a23134550445198f231dc63e838d076a2da453b43b598fa254c3a640cb81960ed20a7c71f08a1052642c8bd880b7053c39d805b18f205246298b890fd5053e635814e86eb29b41ba45018dc631f21b6c7df18f90b3e1b682ce8997283463b44718f4e31ea1d7cb8918ed0e3e1d78c76840f081c1c7445993ae31da1f7c55f08b10bbe4848bab131108f607c812282d71cec144823c829f31ec02d887718190526629872d120e20644d388510d01029e6278aa902d628ec3a2405b946a053c02d8c790a62029c30782ab18fa052463d84b3120a265c39d8ab915c60bbc38b8afa829f0fbc02d8c79014e12cc0a78c530a6231e41f78c6b18f61c1a0a7cc6b18f631c405e828b0c1e029c105887d0e2e33c42658b4905da1ea4596405b98f214c405386a700b618d44a98c7b0e76265c5488c7d111618b202dc05b18fa31e43538c7b014e14c448289530c5a082c468850080b731c405e828b014e18d463c86a718f6265c4a9860f07de1ca4105888510fa25040a78b490dfa2cb43d4805b05da349c238472998f21a9c63d853112a61c1e46889050a011a9e4a98531120a0fbc4198c6a8a03265c57d873f0a01196e62188f08a630ebc05389c707de31cc63880a70a92260c259815085570e3415545038e5e18b2280c803175e20ba238c37303e90fbe6298c7910e21cb4508860f110e22141058907014e062c4e183a70bf60fbc3968a110416029c31643ef98fa1bac5f887490e0d029e0538c7d146a183c629880f1792082439983db0319029e05383af8e76314c4374373816a332c3aa40fd8dfa11f42d740a781fa31ac4838cd7051231c405e828b0916019c6298c1f152630b405387331385029e638860f014e250456840fd81fa200c63d837318fa0ebc4a98bc707de1ca439289ad1a410fbe4a98803120a2aba1d7c37318fa0e3407e88030c1e31ec1f78bce86e703f463d837308e21c841d7447198e202f4145895318f6252c07e8803120a183c4d689ef0e5a2e2455e897f0416257456089ab16922504665844d0cb61ff21d7c953100624144c78a9f10a2221444385310a0624dc148437381fa241451a860f18f6)))) (q (q (ReplayFast.packedGroup 6 0x31cc0cf812e82931bf4686412f804a032e6398275088500a64f98c77096600a460e8c7d13c5004e009802480b70f6c3bf405581d60db2018c5e9162d004e63c8c770026203c629838f18e2016c02a860f017a00c424580cb006201543078c7700260e3c6388c53101e31e4684839f059629ec4ab84ee819729ec4ab8bdf13ce25a42578587098100c663c8c7718a631ec02d81cf002631dc63d8bcd18f2268c62981010e620e3c6388055017a183c02d8ab905de203c06e8d0915d60e7c240829f0d22255c4f385cd124624b41f68031065a0b9c1ef8a9516f21ba44de405580aa31dc63c801318a6320c02d8a1d15720bbc4d1880f05b629ec1de85a512ae31cc1c989e7190a30dc3ca405598ee31e40098c531906016c50e838f18e2203c0658c7b19d229ec4ab8bdf00a9032e63b8c7918a6016c431884280b731dc009838f18e2314c4078c7918fa016c64180cb19d229ec4ab8a7f13ce12bc68540cb802631dc63c8c5318f631f464180cb18ee1cc44448b1d163623bc57740cb841229fa02dcc7718f214a44388c7d18ee004c1c78c7118a631e44078c8300b6218c02ac05513cd016e63b8c790026314c4d18c7b02022f3456d886307de1b344a7878b13821eea02aca7f061e12bc397401380260e3c638401398ee203c63b801318a61cb44f3401398f231dc02d85cd1256350c02a80cb18fa05ac63c80cb18fa2ae402a8c7700b624ac2e68c5f1372004c6298b2f05de0524097855b029d05ae4ec860f017a122c2578c5f0e5e26e402e88351a523204063845112d20e7c176821b017e02bc6298bc909062f7c0a4885d02d623bc2ad81f512aa2ef4165879510e621e41f8414f80260154257860f0966032c63e8a1d18f231dc3ca82c512aa2ff43978835029e02bc10d8ae511de14043dc81de829f2ff439782ed13f6053c612412f943a2ae449689231a86321452f8a5d06ea2f041528ab1191e2172009c055095e122c05e860f0966032c63e8a1d18f22ae42e6806b18ee24ac189863501ba0e7c39b87c1095608f40978c53165e0bbc00985d9184a177412082c5190a1e520a7cc2b0bf62f6a065c055095e032a0a4cc7718e624146a189a3175e21144ab8b1108da30ea065c4b50a0501ae317857d0925015663b8c5318f231ec4cb8c7717a6032c02a81491a6e1734495814f00d631f425980bd124e34544b4895b13e231ec63b8c79132e31f455c83dd051224d412284b30c1e08240c28c7e848b120c639406b98fa12cc05e860f18ee016c49585cd18f218d406e8d0915d612041cf8d31138a2b6425580e900d60cb43f984310859053e63c8c7d1572183c63b8c7b17a6265c627872d144e30240a789ab01ba2bac1cf8bb10659053e396893880ab31dc6298c7918f62f4c02a82171a8a053c18841cf98ee0ed41d78a1480ab01542e68c77124e02f41b884bd048901560658055039e156c63c8c7d157212f405e860f18f6265c2e68c7700521cb4290893913562cb41dc8d09096e00ac27f854e839f12f463d8bd318f231cc0e78217029d073e63b8c73120a150c27d414f98ee1ef44ab8b11187501560a480cb18ee249c4958d43097a0e342f38b930c5a183c438847f012a173405e837118f62f4c63c8997029e156c64983850a92152c1c584f100aa07720a7c20b18f62f4c63b8c73120a2344568873f05221ef20a4cc77024f272c63c40cb98ee31ec5e98c79132e249c49585cd09460fbc56d897d1372118450180cb0966183c05e8d310d162c1c1f383d9091e11e463e85e70c5a23045c988e704260b1415b87c511ea0cbc09382ab025e0bd431489450f6217bc3f385570a72169a065cc7b18f2265c63b8adb12fa11844ff89fd09461a8c42689b917a624b44918d431256249c2e6860d097a073c62981490bce141c27b82ab160e02f41c685490a5e239c1c580cb09e221fa0a4cc7d157228740a48b3b029d1486627872d1329141e63b8c7918f6265c627872d09ee0ac20e7cafd0cb612340e744fb98ee173449380bd06e209161768d1480ab01541228126896f173463b8927017a0dc4306892b05da1f1c10a80d9096d13de31a84bd0c1a250a278c60d11ea084c63b828911ea2ad44f341cf839e1e5a277c9e7095e13066858c77124e31c424580bd18ee1734694883518be343c0638892896f31c405e8c770b9a201441a44af98ee018c06d8bb2847b30ac05b823c895702f4368448398a62114238c95717bd0ef64d1875e85cf31ec23083bd05cd11462c38c748887156c0b188b10ee50e16096812b070906160c28454884b183c1f9c0bd12b90fbe63d8adb095d0fb608e83fb13720a7c23842459372182c6228a07067a122c33086ee819705c44a280cb04890ef64dc8ab2804b0824012823b98a631da012cc77004a08ec4838542847731e41f6802518ee306c1de8c79004a31dc1f68c1b0c1e2e34672880f0476045c099888717350ef63968a111616221c1de43ed98fa18b463b8c7d18f2339c53b8b1514fd0ef60a28a2512b1009663b8c791396009218ecc531295009663c802518ee0c741de895307da345467e8a2b07690fb663b8025063a08241de8c7d14fd0ef64a98b151a0e29da1dac72d11550c760128c7712a6339c014802484770a4431e402584760094053c4b318390096012823b138d0096012823b18ee1fdc3968c4f006a) (q (ReplayFast.packedGroup 6 0x18a431785ad0b8a16e42e585c917de2fe428380a318ee3164283815502b631dc63d82e518b2142455340a38a0631dc62c890d0d0a028c55e8aad0ece0a4c63d815b045a08bc07e825708c21422051cc7d01460afc1e7450398e6055c2814529917614860cf81570d961f743808c7717f6308c406860318e202f428388b4814731f42358ce10ece028c1e4450398f60bf462c854b0a062a9a284cc7b05fa140c29b832f053e0b644594507856222ba281cc7b0d961f4c3ee816916a62d3c1728bd7053e0cba277cc730ac213ba280c18f069e0ef427dc29f169513be02481ba859f218c31a82cf18fa289c63b8c5912610ed617e832c82ab055412983d6859f13bc1678c7718b218a431785ad0b8a16e42e58c7710c60ed427d84af833e01e46398811095e08b448884ff9066232a27dc86316560ed663b84fb07fe24141da44fb817e02bc63b822f045a031c07e8569067a10341da84f198e607fc35e804687ff31dc44484f1121619e21dac0af18ee200c3728bf717920ed41ff44f1817e02bc02881c1018a0cf2277c2cf010b31dc62c86290c5e16b42dc85cb0ab631cc27884ef010a13dc396843089ef1734495892718e220c2042c88911220ebc1288085046113c605784f10ab631cc63b872d095d13c6117822d01fa13be2a8840c898331dc5fc803710021b92257cc771112241433c42cf8a5e31dc62c85ad0b8a16e42e588270c6a31dc62c82cf105631dc25787d4896f0ef42bc8b4a895f2fe442542cf98ee31642d685c50b72172c25582fd18f6151c1d883b718ee31642d685c50b72172c413863518ee316425b8047009a00bc639890d0faa2fe416782df095d12de31a8c7718b20cc402d8025005212dc48a890d0d8512de3ea8bf9059e0b7c0de84af8dfa31c40c88b0c89570ec41db833b00a6053c0fa881c89530ae419d44a38ab20ee224dc33119de0ce2249cc7d078a120e67b83c6870b31cc1c2868d10d211c223fc46107be321a238cd350afd11b619a846186c60d9464343c385860f0c14984be88b71bf456f840488a325b4378429d853a2d4a169c2d30db50a7614e8b4a88870a7c20242d585aa1b6a21cc1df0e8a16da218c67f1a7e1bb2216cb5d16be07f21ffc80317522e72188c27906210d7655f846b18f900ce007800d042e018c1758032855b087419d805306ba0ab21bbc97106ed0e16639886907090c1618282fd056231ea16dc2af05b50fbe21c8c7687db20e4639417b8fba05ea1e2c3c518f90f7e16284a8879b0f3463e43dd957a2b1a1edc04700b60cd21ecc333028e0cd21dec58317aa31ea1dcc2bf0bf2138a1dac2bf0bce138a1d7c25104950e56259855909c50e4e409880b03bd0e3e04e838b957a31f2178ca6505e10e16346883886ef2db45aa4375949631f21b6cc7b05ca07d402e835a86bb04bc0fa43598aa61574643432f98f60d641ae8ca5089631c2196c2e506690c7606281f4862331dc494889111ed0c3e561872d189e2aaa178ca33155905fe2cb817e85df28cc56d8ab085d70bfc17c81dc85cf0c2c18181dc85cb0d841b381f482f731b40bd42db92c22d744c942cf8e5a2a9a029c33300a60cea162c00919fe002a157c0051932001a154c991000d0a764c3800685332614003423d8f66000a103c715000d073e003866f00090616003866d00090606003866b000905ae24d8008829f0bc4002414785d60012097c2e50009049e154800081fb0a74004408585320022041c181000901e60a3800080b70214002402981060012012c0790009006e002801b000d004e63b812700b6004c012802918e600c4259812e805331dc396890d00b612cc00985e9004a053c63887f70412061407e89530c5e18a40c8898f191a317c68e80290c1e09140b5814980c601742fb82cf05da0b2c295884681fb052463e818512a603f20a7c05b04120efc0c2414980b634da07ecc77029227cc02dc05b18e231dc6298c791346053a02dcc7718a6073c63d802501fa03742428c7918ee073c63d802514f6268c0a7869b00b503f663b80fd18f2081c61980fd08e229ea0e7cc770e620c745b4405b804a255c02d414f98ee03f455c8ceb040e08f202dc05b058905260a78c7b096605220a7cc7b13ba2c540a4cc330ced04be6398275025e08f4080c3a31a9103f663c80fd18e60ef411d40fd98fa004c2f68025139d016e07e80230202314c02d8c79096630cc16d410198fa17b408082af0c1e1d94453838d07fd040663e809f0bda0e5422d805480b703f440789ad18a62e14080839318f217a45e683db06ee053c02d40fd81fa268c63c40fd98f203f40a48c7d04120b9c515860f0bd2073a173cc5305b722ac4f940fd829231f45f18c7b0046314c5148a2b144a28742dd860f059603f43f28d0517920b6a0a4cc7b0046314c2f6809f02920b9c07683d085cf31e469b880f1346004c2f6820918a60b9c58a877f0b490b9e284878518e50b6e5ca8b7307b62a6a02dc05b1729052622d870d18f2268c659814915550abe62989ad15b60abc551896318fa1c342f6809f00a90b164078013055710dc6388c53054a263412242a5841234ca122caf70849081e2598c82805300a4103423d805234520e7c029074d06160148a3882d700a4631414f98e603b4562402998f200a45878c77189629da02ac055079504be2f484b31342) (ReplayFast.packedGroup 6 0x22245a244eb82ba13ac0e246e386c21b8a376c2090c02095c124426386c20d9c131426786ca0e02131c26704c51b8e16586a084cf09ac13381f48d2323b44758aa886371a4418d4433871a1034200438193ca0e04371426384ca098c230429590aa091c0608432826703fc09982948503263414046a781b61a9a2b2c0930ac90c6e63986d106351b8e37184368dd310dc5a246dd874a1b72330c3a50cc11b8e1bd89e48dbb02e41fd46d1962a2bf4366c56b15891a9e01f80328a83263448685408d4700943f646918d2231da349c57d08c11a463968677189a24cc345c5330a7217a41cf83508cef14cc29c866b8c1e0ea22a0cc7302ba070c275c0cf0465127663b868111c6127225ac57313c912764958c7088a3011c1b384fe85b7011c1da4025804a0b6c1bbc57f0532082c2f48a450c1e1e744b4854085b7082c5e4829d053215fc16d8375029608f463e8377172200944a985e90c1e17542eb8a2b074a169410b845103bd0dde40983930546114216dc0251792082c2f385451722254c29d4025853215fc5fc8025146e127414c857f17f2009451b866b03661a2c15f85f90ab20b6c0b28377096a2db425984ea896b22cc4b88c7b0afe0a64335802509690dde5ae8bb716790b6e2bf829903662fe43358025146e15642fc82bf05b631ec33b8025053215fc5fc8a37057e17e41ca42db83660a645e9897106ee0b6c270468b98e6058c2f6868905b619dc4b88c7a8d130afc1ca467785b612d614f897312da12d2012c0250ab215b42b58c73179219da012cc4b004919de3fd8b96804b19ac5fc8299041615fc15785e90cee22cc14f897312e225b463d860f004a150e44d8c76804b150c17e879d071a1fc463b8c71113223bc3a282dd131a1a0c00c801b00491a0e1578437139205841194025857e31ec0fa82e50bee014c012835d069e1bf455646778bd2073c0c0842d16da19dc15f82a909c212cc0b18c7317921fec5c8467797f20a642bf879c8cdf00e427f42a9857e0aa2336c695009e31ca335c88918ed0aa62f384ea839b1cac29041b383660734459429985320aa4459457f8362071c459453b8c1e14ea24ec60f071a15fc5f98953093915fe6558544896b31dc105843f17f22fcc44c880d042e31dc30785e9148628dc47784b1071a12d4553857f01461bf40ee866181760fea132c2e504ca11821bacc7d06ea359436e465b8de2077a012c025005e0cda31ec76d0ed6157c027898d037510f6144835d087a2aa2319c3fb19ee0ff2316c04703f707ec0de45418baa15042e94627969635b45a6417184a605c442a4605845a03f411745f788ae0afc02943cd98fa0f3465783ce88db0d6423645ef86b614022eccc4d154d130e51385d885a7130c16945dd957a1c8c55645d9989e22022dbc92711221d4a2d3c2e70db5169625c84bb03b9163663b802100321a0437285cd1a9a160e22a80b08aff2aa41c7807f00f701ec2ab455f8ed6344c3b645578042006421b80b501ad01fe63b80ad00fe155a03dcc77013601ec2abc2310ad225720e1cc73038632840e0454397920e4c5c842ef856234b41774531956234b45534295852a1bc2169c39905660be416945218d561fe449b449b86ba2b0c24d42dd85ba31da27fc33719c20cd21edc0b90d910b3e1ec83db03e9028e63b872d014631640ad85030c6a31dc05182cf18b216b42e48bf909fd140e41085030cf1141e15c81f48a07245448684ee89ff1cb455483dd030b0d7463e809f0795028e0ad85c50b5a18d405185c90b9616e463b8c59059e140c5fc881d0a4217242e585b90b8a18d463b82cf0b5a316405185310a062fbc5f58bf90e5a155c2a181f5044610b40c282930586081c37385490f3906160c287d302ee13fa0c2cc7718b21cb42ab81f5044610b42838185017e13fe0cf881118e6243427f418598ee3164396884918f60bf417286cb0fba15fc05f87dd18f60b940c28c770aae07d411182c318b20ef429a852516960a7c2c18abd14ae0c042af84728b0731f46708583121a20922c1c3b5008e00bc63985011066122c63845218e5a14822bfcaa7179213ec197455f8dfa10122abcc59057231f41ee454999c20f2a2a1c15b0ab20e5425184e905860aec63e879d0a3e07d455e82a9044612fc5b7892e8a0731dc39688a1123231dc3968531043615242a184c186ba2af41e78c7d103a1304281454391f623e463b872d10421b2c3ee821b120e2454489890d045a0a4c2ab81770a860746519803716ba2d7c0e88c730eda1a242b081ba8aaf31dc396821b0e0a2b52260c90d118e13045fd454998ee1cb45f48aa90a8f301463e8c770e5a0d741e7881d0a06207a2a1cc77158d14c663b8530814718d463b8c590b5a028c298cbf70e5a23cc5fa8aff18ee1cb41ca82bf1375028e63b872d014514a6378897512f21bd2051c21b0c6a028c01b82cf18ee31642d685c90a52086c31a80a3006e0b3c63b8c590b5a17142dc85cb0b92056c46d8c73033e22dc6398c7702a60f74295cc7d0a0514a6498821b006e0f3c1ae8aa88a432aa41ee850986ba0f3a281cc73033e31dc2b082b903ea209433c444392f6110a051cc7718b217142e588bf059e18d463b8c590b8a16e42e585c901462224441852118e5028e07f80fb059e18d463b8c590b72172c2e485c50a520b3c31a8c7718b2))) (q (q (ReplayFast.packedGroup 6 0x2fec1eb8253052a0b1c44c82fd08d214dc29286a703ba0acc10e82ad11de1eda163c48b056316fc0c7805d00c607d416381dc83f70bf418f41cd87ba31dc396811318e624341ed85ad03f604cc63b86350e5a254c0898c73006a0c3c44d88490d1222445f7890d0b9216e42e586290c5e1734474858d014602f44ae824304a2094c14a87dd039a31dc44885cd0e5a31cc48688e9017a090c3ee895d052a094c5f7830505620f3663d848b0bde01742838266839b0f3463d8691154e141c37e8ae308661f842a984ff039a0b9a1edc803131d0f3617e88c30fe2284c245833d053e017431385ef13d22a9a18fc57906da00740df430f82260c2e639895318ee2be20fdc2d505be0f740fd8133022631cc2e485ad0b72172c63b86350c5218bc4a987f70e5a243401a8191073a0c2c2db858d093a226c0518083017a25743768221052a09442a48409067a0d6418781cd0dfa2a9a0e6c7e109fe0c1417e8aa90cc231ec24d829f039a0b0c32d430f85ce19bc0ee430b98ee212a16fc11318e60efc63842d582260b4e1df8c7283f7044c63982b7002e087400a85c918ee341c3fb81fb0e5a1f541f78bef087e07343428c7b07da0b9c16982d5108220ec5a541fb822631cc29141338d9e044e08983dd18fa341c2ad8ac5057d044e43885c90b5a172c63b86350c5218bc4a985610e5a152c089893318fa0b7c5a2854902661c34205890d0a8218b40fa413392a618d463b872d022624cc63e830505fa31ec185854b0266158443883cd0b9216b42dc85cb0c5218bc5a285490e1a028c0ee83db0cf22fe421e853109261bf4161831f0dba0a7c2058c770e5a19e45fb86f1087e10dc0e681fa85bf025c04e80a305cd044e63b86350e5a254c49982df0b5a0c3c0898c770c6a1cb42e48953078e0d74554838398ee1cb451d8a3d17f216ec37242df8b9616b4438830f0a9631dc31a85610b9218a43178953121a150416f831d98fa1524316833c861f31dc31a872d12a60c3c63e8932861f044c2a58c770c6a1cb4099830f0ac20f342e485b90b9618a43178953012e027405181dd008213fc199835d07620c7409786f514662aa218ec041013a31dc396856107060c4614a8855062206f448687f707e50c4602d831c8227152c099830f0ac221c41e685c90b5a16e42e586290c5e254c1618311063631f404b8ce1013a0edc05181dd00820cd408983d98ac2010404e8c770e5a22442db8927037a1d1c27582ce82270a5442a83e90082085c63b872d121a00d43fb867912ba00dc5fb843f0a5200ce63d82e500660d940ae80c90226042c25b83d887d306f406282ce862321c42d685cb0c5218bc5a282950b9616b44388b4518ee18d42e489530622011c21b80eb0a920bc21ecc34d08fd0e0e63b88910e5a2aa41c0ca3b147a2ee218dca27180a2af41e1429584a60a52188c30f0ac213fc63e83dc852b09541c0837d070607d20dfcc7b02e207d417282cd0b7d04ce0df8019061e011c00d8c71026614d429b86350ac2254c14a835d059e0efc0de42958ac20a5416fcc7705e10a5663e845107d106fe63881330c6a0f342e485ad0b72254c14a82df008206fc01083bf014607741888a270bba10e418d431198fa025c2058548837f172c2d685c910e204cc1df831118fa06fc1ec81f485bf254c31a862f0c52172c2d68871061e158463881330a6e14d414a8c770e76110c29a863518e215842e485b912a60b7c1b083e998f60fa216fc4ff066e31f421c82de8887169c63d8579077e2bfc22184ff04c62d14149809d013e07d4113815d0e2e18f45f58bef0d45110e1888c7c87b302743868b448623289c602831b07861ba216fca270bb90a561878c71026614d431a835d0ac2110c1ec82df18f62b8c29b8c770e7621c42e485ad0b72172c4a982f10a0e13ac1888437077e0a5406281bc888731dc31a85c90b5a254c02082f108850b7e6388133061e17242d682df00822af4221cc7d037e141a16fc35d0a6a14dc2b088710b5a16e42e586290c5e0f6419a833304c62d141c781f502ba12dc3498abd077e31f40de83b701a20d320dfc871079a16b42e5801f0046028c0ee80970dd104ce63b86350e760c3c2b083cd0b9216b42dc89530aaa2fe40df8aa705be0d7437e8c7b05fa116c16d84370dde0e3c051893318fa025c0ee8217008210fc19982c3076e110c09942db8ac2006400d82da8a0f0d7463e833d0a920f3c1c7850688b70d84165845b15c60cba22dc5af155631f41ae84a8861f31dc31a895310961be463885b90c6a289c63e85c9146631dc18786fd18ae028c51e89530e5a2fe451d88b910e20f342e586a902c6156c4fa809714d607740dd8040887303ac06a845a879b21c41ee8c7d056e005c00880151a0e324463b863507ba31f439685c90b72341c4a98439079a2aa4519840b05921bd42d344398c6a0f7463e821d0b72172c4a98303024e1c7c1ae8ac30ac20ccc029866d18ee1cb438b889b113210fc35584388e3f0a7c63b872d043a2aa416b43038b92341c36d83028b4f0fa463843cd802e00541ae83cd01d2169a38bc6790e2b26345e244b784de08ca1eecc770c6a254c178ca2707b9099e2c686810b9a31ec24e80bd0fba257412982670bde01740fa8af30dc60bc425b454998fa15241e4470d98fa02b42a48707815a02241e446ef8416) (ReplayFast.packedGroup 6 0x43023a8c2e5069d1d365418a81151207f443a8c888e93442c30b910c8e8f1f5c0ef435f8af20d7a3a0ca7d14f207f239bcee91dfd1cc679a82591e6d1cbe3fa86be86bf0b641af47298be208ca38fc51b190d1c76877824121e110468268411209d1c6685f90c116da2dbc0fe470d871a174a385d02120691be684482c521151bc688786f086af31ec2c0835684c3098488c46f184c2445a36bc803189a2e6236ac71d0db11b162f685d48a1f42fc28790c084c3444c13091148d83200c5cc4007800e07f235fc7d710ad1aee5698add19111ae64308d3910b5176e17685da8b9f287c51181de8737173c176439987360e640ee4495890a125435bca1d15591ace89a91448b6f16dc7cb46ab8b6e3e52354c5b71f251a8e2db8f908d2716dc7c745318a623ab2348c5311d5519f62988ea88cf714c475346758a623a922cfc59f1d3d19ce2cf8e9c8ce3167c74d466f8b3e3a62334c59f1d2d16862d08e808ccf168473f46618b4239f232ec5a11cf5196e2d08e788cb3002c73846578c46386a32ac6231c31194e3118e168c9f188c70a464d881237e22f7c5ef1bd1192e2f78de68c0b18146ed462d8c0a37622d1cdcb0c5a168c6de46478c5a36e2322cc6f0d65029663480a480db31b403646258fa2217a30ec2d906a517667d48fab053d16de7c5821d1f19169e6f88df30525168673a821b1ced167e74987dd1d2914d67418cc91d0914c675082271d4504467308e5f198238d2087ce49021e392a005c00b1cb639247258423001616bc3118e5b0222382c70d8e2d0016188c2048e5b022239747208e431c6a38a470c86451c11108e70f8cbf1c4104467258e491c0232d4701400b8c8e04443118e1d0b5e383c30e8dff0bde37bc21185350b3e16842d385310016450c8a08d7e8017002c6c645318a62366a2d3c5b71b4916862d38db28b3f16846e145358a6a374a211c5d91bc1044631185af081217bc3028e311c66387c7108e1b1c1638347008e031bf637a46ed81110b46167c6dd8dbd1b6e36ac2118da88223372c6e28dc702221892323c6230b5e10247228e471c6a18cc7168e1b1c1a19166fc8df1195a37ca319ce351c3e32ec710462d8c5a369c10b8da88c5b167c6d546258ef231c2311ce11044a384a2d7c4090c3a37f2204c6230c4a16bc2d1859f1b9a373c6e38dbb1b7a36dc6d584091b5118963028ddc8c4717bc6f5461d8c3a18142ec8dde8c3b17bc6f646059baa088c6eb45ef9bc608646f245d98a6a16bc6e845358b4214d46e045a18b4e16846d845a78b6e169c6d145b78b6e17648a0913f1af917660058d8a8b6f14c46cc45af8a6a168c6df45358b4214d46d745a18b4e16846d045a78b4e16bc89f913d1af516be0058d888b4f14c46cb45a38a6a167c6d645358b4214d46cf45a18b42168c89e913b1af1168e0058d868b4314c46ca459f8a6a36742cf85a1227244dc6ba45a18016360a2cfc5311b2114d629a859f227644e46bb459f8016361229acd930a6331b46c7400b98d23602004c00919be002a294cc5d0015149661c800a8a432f84005450797ba002a275caf50015000e4a48002898724fc00144b59276002a252c7ab0005001e38c800689431c2c003449f8dae000a24dc6d500051266362800689271b04003446d8d7e001a22dc6bb000d110e35c8006887b1adc00344398cfa000a219c67b0005108e33a8002881319cc0014005800e19c400243f3800e19a400243dd800e199c002400180061974000434b80121964005431f8012195c005430f8012195400543058012194c00542f38c9e0022178c64d00110bbe325800885d3191c00442df8c8a002216ac62500110b1e31180088563187400442ad8b46002214dc5a100110a0e2cf80088503128400441cd893e00220c4c499001105fe179800482d70ba4002411385360022051c1890009009608980a318ee1cb40128d0712a634544e140a3822612cc051813398fa3072051c209022628e44f980a318ed044e63b8c530e5a32c44e18b688147313c178402598ee044c63987f712a60e741ee8c7d17ee044c63985b90b9631dc4a9890d05aa31c41828c770c6a1cb416f8c7b05fa0b5463885cb0b5a044c63981cd02ca1a2448687c9026616e4314862f04c605ac149809f013a025c1a580a30faa2fac5f7889104ae094c12880250e5a1bf42ec402583f60ac4292857309fe27943fb8385004a19b423181fd0ede0cec3cf82ee82d7044c6398c770e5a243457d83dd0c52044c63981cd0b5a059434487cb16fe172c302817f0b5a07340b2811318e61a243e585cb0c0a2dfc317862905be31ec13182fd05aa31c463b890d0266172431a8d0712a611a4082856504ae095412980a30faa2fbc156884b0a9211b419a816b0a4a0ac20bfc281050605fc31782df18f6098c17e82d518e217242a4830f022631cc63b889104aa028c129862f0c520b7c63d826305fa0b5463885cb0b7201741638191017a090c0bd82d909490c3e21b80e9084612d42df430598ee31cc3fb8c770e5a0fca177c3b708fd0b7e63b830f112218d40898c73039a16b40b286890f86226c16a8c710b96243409985c90b7218a431789530e5a14c41778aa90dfa02f4319829f05be1bc416187f70322257457987e1052a126a16fc52103bd0b1e63d858105fa24f20e6c1cd05bd0ab617e8c050986)) (q (ReplayFast.packedGroup 6 0x196e2d1865b0d5639422f5c6a90bd51efe35487be8f771eec3df4839a17a433241bd0bb219920c685e90ca905f42ec8654825a13e42ba40ed09f2159206e836867a9033412c82f4813a092417a408d04b20b9201e824905c900b408481b48019ff2403a3ffcffb201d1ff67fd90108ff319747f245b79eb616da3facf5d0b6d1fce7998f468fdf3cc47a347eb9e663d223f2cf071e351f7e7848f1c8017002c77b47cb80163bd23e2ce4f0cb5168e3e285a31c4d1f167118e3a84e744741394691a23609ca339d11d2241199e88d912081bf037c76f45ef81be3b72005c0df00163b82196c32d1d8d037e3e286670d2219cc06f85ef1d1d1f161968eca8f830cb47644273a23e09ca130d11104c117ae88085ea8f7f43fc2f54743a1fa1d0a3ded0fb0e851aa686c86a88f77435c35446a3a1aa1a8a37cd0d30d4519f6868867c8cf741ec33d4671a0f219c2225d0770df2112c84146f98df2423a3dcd03b0f6f409c3dad0170f6740043d4cfed0f4f12447eb465d9f4e1972327cfa50c9d192e7d1864a8bb33e7c32344918c4612443d38f9d0bb23eb23d3c7a71f7512462488fc88b6f3db42db462d9ed618b230fcf690c3d1a4e7b285a68c471e7c34987a91ec6188c7b947a98f523e023cfcf4d0f1b3ce43c4cf230f073c343aecefd0e3b3b9c33aced30cd30e3c760465b9cca06a21c7c6b3071e19d43348e871cc6196a1c7c38f1d651ace72686ab9c4638da034cdb700d1195e6da806884e71aac32b82732255195e32b91328d571acc355827322511aae32b91308d531aa4876879f21c51aa638e90f68d471a8c875879f21c11a8e38e90f48cfb19f4874879f21bd19f638e90f28cf719ec22590868cf71be484946718ce2112c84246718df24242337c66f08964202337c6f92119197632e866f0bb23ed2337c7a71f8519762488fd08c9f193c32e85d91f6519763d38fc08c9f12447e7464b8c96193c2ec8fb08c9f1e9c7df464b89223f32323c6470c9617647d7464b8f4e3ef2323c4911f9516de2db86470c463dea323c7a91f1118b6355862d0c463de2316c7a91f0d187e354861f0c463dda30fc7a91f09169e35185a70c463dd22d3c7a91f050cb6196867d01be3a2c338432d871e3ada0d4c1a90cf619bc32e8e8883530e3c75a40698c9e187c2d3864b0c5a191c03440cf835206ac067832c8e9b2a1c3a6439b8c1e0e6a29ad04d209e1e0c29a46d990ca1b62046c219012602322fecc77189e17f22b8c2190ae11cf610c80bb01191b560b6875c89fb086436a419589fa31c20b7c2270a1a05bc0f5815f03291c6e157899285ef089438d42a1855e0bda043c223010d002600482a086ab0d5463d46af906e31ca1a9c35318f509fe13f8c668cc31e2463846058f1a31c206fc66101be39a40888e5f1cc239ac3cc8e4b1c9e38e430286539c3e0a2471044239c3e1cf471040df8d5e194c7258e490846194c72486af01be181471d8e230c9e187c2d3864b0c5a01a43238db5193e36da211ce351c72108c30240df9c3e037c7104741a09a1d0482747b1957a1cb417047af920e1bac3b540a5852602923d5cee310da3b92312c8650c491e5e5e4877197323572034c0691b91194e3298e528bd717ac88447438bd6441a357c6531ca9169e2d38df48c3f1e5c702437d84aa094c0fa82bb06fa0cea193d0e51796439a190c32705ca0c840b084e10c3d19667fe83691ffd195679a88cd1e6d19368268a75209d130e26184be8c6721e410081fd055e07d2311cf710b9a3dba2d7cf431e8a3cd479b8f290b433374790459f9ffa280c7ff453595023222298c33b193a0cda285c2bb0a16139a214c7ff100e077a204c7db10ad0de62148a7518f9042e7fe83791ffd002e29a86af0a62167c2f78e910b421954326800b081216bc3118e711cbe39cc70f86330216388473087431be5042e6fc8e0d0cb2388470f8e611cbe3804701810b0ee231c232cce1b1c1238647178e41021e395a326c64d1c5219640888e3c8cab196408886551c8239640058e728d5f0e3c75d45359d9e3b343578ebd0a6a3afa357c5ef1d1a19cc3488667871e3ae22f7c6670d5e194c72c85ef0caa390a357ce6f0ca6394c7248e4b1cda39846618e5e8ca717bc71f8e3d0c6618162d18e248bdf168c3268e2a8b47194c35787ab0bde181403485a28f57169c6fb46af8f2e381a034c06918e2371c3578dc480d337140348dc68f533df40048f7e8f4f3edc1578fb889233f144db444b889631c483f849120f9112e83e844b20fd1e7e86d856d21b917ae88285eb220509ce8928273224d195e896827f225d19563268e2f0cae1e5c2d78e0a8c9b19543cf85a70c991e7e3cb8e08871f3abc63b881b1d6108c612a8231071d1e6e0ef89a88f2f38040608e028f2b397c73087a50f3e07f23c5cff7201640347fe8fff1fe633d47f44787844a07d236cc7d110b91afe85f8515218115c651786e10db10e1e35f81de86ff0e1c1bf81f484bf15c4029425b8496090c05a81f504be096c6434783a09a413c2088a8718f901f603b807d045d1dfe056808b045d1de663d848b00c60d4a2bacc710f0e12842ba437d84a2094c12b81f506f60df46434773990e0a1c128824886fb154c1be833a8edf0abc16a82c705ed1d7e63e8a511aa6294a250cc710f0e12843c1475d84a6092a3a9d0bf16c2) (ReplayFast.packedGroup 6 0x1f7463b847111122fbc21f83af087209e40b481770d020b94162850088e331f45138abd18e6067c3658a11075e09e45c786e4875f31f41168233018e0e2c60284f105261b4a1c5cc730ab6014423884e286fb229c63b42d5908a01141be42c597d631dc46f892b124631c402e81f501d603a41ca87f116b22d6c3cd8b270d4a1aea017c863010a31f45138c7718b218a431785ad0b8a16e42e5815b0d9614b42bd884d005e02141c5402f858a18d40428c7d144e218c63b8c5905c231ec55686fd0b8a172c36581a30af614dc29689b311222fac21f8853134a10cc17288c1031e03a40fa802f00ba0cdc63882c3125620cc57384a70d72243c4328520858b2fec2188c051806173449387e309d223241d782d50a2a0b1464348c998ee2fec2188c0517fe24b449184e916ca3222460caad05c20cba429c5b90b96094c0c8824a909b31dc5f784311057180c464479b98fa30145138c7d0f3a13c6544842d095f088c20d81f48957056c116440d844607f207ec9af0f35021604284ab18ee3164314862f0b5a17142dc85cb01f90ffe0ab885281fb31dc43180fd095e218c59580fd98ee03f41ff8905105503f605f80af18ee08bc11680c701fa15a419e840d09e220ae63b88030dca209e4da88d4810b12ac042452f808a07d2255c52f18ee31642d685c50b72172c4138c77095620ac63b821b109a1f52453c9270e09218657f8c2317f5213644d818a895731dc62c85ad0b8a16e42e584ab136d0f2e63e877f013a0f2a361cfe918f6401c804859f1faa1a4a2a8c551109908067718ee503f208040fa40a38376028c3614483857613821e2cc7d013e0f142fc8482864f0c9c453481b864e218234ac8c1103519be34a88c10cdd19f6193867c8897230422547c18cae1f022ecc87f0bb1192e43f864a8c9f21fc32747f990fe1fe22f7c6570bdd0cb632b832c871f01a432b838e81bf195c06f45a780d221fc32b85a72079188e034887f0cae188a248c0690cae21fc24890188cd301a432b86688c33195c03486188b2f195c03485968cb7195c034865a8223195c03481108fcb002c3f247df80161f7a3c1c65710fe01a43c147bb864e1eea2f5c3270bd51efe19387be8d470c9c35146f9864e1be2412c6951049207634a881c8ce32304338467b918241bc33d493b8d2a426a49cc695213924de0fa85130576139249ac179049524ce3988f428aeb31c40c0869f0ae924c64d68c7a925f24ac40788fc922323dc238c0eb03e90fb663983ed08e1242e639804904ea1c4a37fcabd0dfd242601f884491ef105420e8c8691e30d9c022833891db2f245cc43c598fa027c2fc83c4890f183c24348eb9cc21e6472f41a998fa409420881a891cf01a432b85970f561cda050c09f014212fa471c09904aa08d2468cc7b20161962466d0070cb1232e19390b90b4620e43df86f9116309843de86f111711f2e31c867e8a4314843a6400b8cae1f2c4658ed1118e22c400548cb8bde002a463c1f31d791a5684a8b15212d195e74181651d0901a646380690d2a195a463cc730cae013c03448c1a0e611ac83848b9a24609ca458c32d01bd1f3e3d58ebe83131f3c439885e81ef03dc0c484008d1f018c3d146618cc2110c34746ff8dd612fa27ec6ff09f911ae2358acf18f922be02086c6915721940fe48a7a17220e443085a3a18e432428790b1216906a6816904120a904462d181110351224e803888b9fba3fca0f9cee303e63b92210d04d0842413a443d0a521692216333869091073b8c43c8ee487cb3c2c7894207a09a0f948274143894e081c25f40098286002206bc0b101ad220677188731dc921fe7cc82c31f3521f64b38b3c88131f6c5e4840908b7116c42f4877a08a4162047c08f0d91019603287b690eb2e8c5d68c8890df42a485b90c686f30de40fa48618f761be413087bd0cce1bc434848599e263ca2428cc710f221bec330484d8ae6153a071c63701c6212e3ee8b4a81c718540bc863681c3038407181dc8e7331cc2b081630e7206840dd473998e615840b182b50e7206ea424c25302da1f12423c42b085a1a34379417582ae05d43654845866a338c19c484384aa02d412348418dce1e443b5483b98e607bc02381bc8f8b092c65b824c8f73058c2b582bf0772340427047b7807a038c0cc86c68f6b01043d9417382e61b2a389cc730ad6058c38947b3857e15ac19947a998e6011c0f786bc8f4f31cc13a81570375083e107815704591e7e82c905b08224104811902c8f1b428c859466fa13241d43374789a0a2418a3c1c5a720851dce81490428ebb40a481e471da0064062349cfd91fdd176634985d88d6b3cec7a746b39e763d52355cf0f1e491aa67878f2a8c33186477f438f871e3b6a33acec31db519a61c78ed48c8f3b0c76a46418c461ee482946238b4e1edc81f45a78b4e1ed481545a789221ecc80d449189221ea4802449189221e9c7f844918922169c32386231f4112462488fda8b4f19042d3879f1ecd1906320878d1ea1190632087891e79190632087831e4d1906320875d1e21190630c871d1e0118ce66c85e50bbe1dca30cc5970cea3baa2cbc38f0cd23b5a1c7c65b071e3b1224bc87303f218ca14bcc5b0d6901c614b80708153125c05445958b2e16520bec61902f9164632085908b47168c3e241a98b46393c0d486b31ccd))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4240ed01520260e461c88a2b18f90d5e85f8357218120366b18aac9017068434747f383e207b464347eb960a10fc5fd46998dc21a620f9cebf0cea31cc7768eef03e63b4432347d38e4223f23e4d05520ae193481c875c8f3b31cc43287c90d5d1e6e3ed8bc916951e2e04f822c8f1325943ce473f88ba321a397c6e70f221db22d0c7f30fd63cd479b8f2d0b410b465e9872e854f004400b82a705a211f41fd442398e2392421181108a5b268c29646958d2a1cfa33dc67b0e7d192e33d881c8c3f187c32545ef8bde3bc23a6c0df1de51cfe49c88248e6b24e4855465d88964144833464f8c9e21fc32e8fe68e3f193c7f147058c9e3f82225c44b127519c683586708af7358c2bd42219ac6088213ccd6304f11c0623e86fd0916177463844f7873e13da2bac3f30ae91a3e06d868e8dff0b0c59881630bf6138a0bac19702e90d5e28f8356886310c463b46758f8219d235bc29b190d1a9683486708c33118419d4611957a1ada044c695103901ee044807b0b57058c639422198ee249c4da880f044115ee63b89b3101e14ac30145718b2e186439b81f31da115a61c690228aaf2af45564553a0aa151e49d9065089508a649482218a5619fa03fc021003210dc058875480f701fc04482210452254c2da85ab0b8e31dc401807a827304e43cc8c7080ff0884044822912a616d42d585c718ee200c03f42218b56171c4bb85c70b5625bc04485b50b8e254c2ab822100ee31dc401890d12b914de43488aa8a5f200c486852b11f914b64db89ad0676118463d452b911e22340ef40d78042007c00c843701ad026e7308e5f027223ac63840818102026a044c863011231cc2d585c700fa008400c85b512a610dc119891f18ee200c4ae452198221a9228acc770ad225aa284cffd19ea3ffa281c7890cdd0f9e1f3903881130224431427998ee26cc4da850303be223437240898b8e16ac03e85b512a61424044823304f231dc407895c8a13171c2d5822f04a9140e4d985ba8137026c117450190162f245898b9889ef0e3463e8a2b0f61053e8268421029e07d2278cf291e7d135637c893910dd130686386f888f71e2c46844718dfe31f206bc2f501ad10363068209024900fe01f8332877b31dc62781df087e1cfc33f43af8e7628cc56f865e84fb09f416e438ba17e430435f871e86b315641da42d585aa15621abc51d03ea2db4206416988ca321a07dc939215102be05e88c2806f31cc0cf84ee805f267c308400398ee1cb40018c5902b6140c0ad863518ee000c017821b18b218a431785ad0b8a16e42e585c911362fdc4448bef17d62fe407d818b07ae02bc12b825118f60b940c280370ac205a463982c598e207464868832806f0b9417e833b076a00dc2974185820e040c11641698aa60d643f3846508f60f7a057c72d05c21ec40c240038b8a16b431a80af0b92172c2dc8c7718b200bc00180e882ab0a4c11740378586316406a82b9028e31f43ce87b1157a31ec23989b70dfa0cbc20283bd0a6e15e452c884b0d95000e63b872d1142246463b872d0006086c47c8169098223ec47c816918ee1cb441086cb0fba000c10d890712062454489890d046608b4149803702ee05540e8403798ee1cb441086cb04361c1401b8bfb05c224920b4cc770e5a20843658be91802301c48d854682ab31dc39682e111fd000e63b8002815f31dc62c85ad0b9602bc001cbf70e5a23cc5fb8bf517ce086c57f8c770e5a0e5416182bf18fa1bfc55e83c3097e08b400186e10ad2077c21c86e4815f31dc39680ae82a7309c5fd40ff877a15e46118b54815f18d4057802f18ee31642d685c50b72172c2e480ff043618d40578037005e31dc62c85ad0b8a16e42e585c902b6236c639819f02aa31cc0cf8beb02a62384602852a82ab22dc639819f0d9631dc5fd8153184619e413c89070466231463d87b10a5503fe4678c7711ae31dc10d803711a60b843d8850881f722240aa40af98ee31642e285cb117e03fc07d802f18ee31642dc85cb0b92171405780e998ee209a057c8bb033e055c36587dd0e0231dc5fd8c23101a180c63880bd135e22d2042c06706ad00be63b89b3005e10fc4da402f805e26cc4318635010a31f4513821b18ee31642d685c50b72172c2e480af0f622af463d8aad136e208436582c518f631dc36587dd02d203a440f42c58fba15c40ef843908661b9433f890d120e245448981d918e603a411681530ac20ef42c082930716070442e875f10e621ec3a640e998f631dc63981530ac20b941978b8f01d21b940fa891500a105a606086fd077a15e426a829f14c60fea057c8630b72172c44b8c7718b231dc21880af09ed00be0428863005e2fdc2e585b90b8a16b45f3815b18ee31640b48431058a02fc2bd882a858b31f451386cb1ada156463e84e309d203ac16180c916de2db40fa822303fa2a243ce416998ee31cc0cf86cb11ba31f40b48abd18e6158427781bb009e22520b4cc7d144e08b41198293018e0e2c58f8abd097d00be4d988630c6a021463b8c590b5a17142dc85cb0b920ebc4db808518fa2af42e585c50c6a31dc62c8863005e02bc05f87d30fba26cc0428c7d144e16b42dc85c9155a0b8437e8c7b08e2226c5f7873502d20b9428082c5146111c663b88ac875f225c63e8a27157a0b8463d8aad0dfa26dc639819f0d96) (q (ReplayFast.packedGroup 6 0x413c21084af040d13f637084fc8c0b1f442bac78913d912664f287c4892721cc43c81fc82e73cd40b98f3688871fb42ba869f1a4a181221ec4430eda10f4249885a8887110c24c885a8d6f0b941a089f8837706ec63b4677941207f2337c4112045195e3de86ca8cab150c6b141cd86660cdc0e686b68a87287456f85dc83771cb40dd89070cee222458c41bb8cee289c0dd4375903a150c3a48374853b1d2440e85430539194e2a188ba8c831d2432a43278e920c9a1b7c749103a0dba2b8c5430ca615c2225c81d0a86194c2254069903a194c2a1874d0cde21fc03486570c82418a465c7491195206e2a1865311cd20163a4881a8e3b207438e47e5903a2012385c81d0e150e3e329838e8b4f207432985430e9a169a311c81d0a86194c3a686228923194c40e8543092119a632986688223194c08847378a861cda3c1c5430fc9002e2a1800b1e0e3c72378c81d0a86194c3a6878284c31d2413046cb8e921bc2345c81d203914f62a18f0489db150c78141f7903a407a0ddc67702c614cc293853d0a7223ec4c6890d037601443458abd136626d423980410dfa17a4104843f189a138c27686210466251c60287eb10c21fd40fa816b0c2e0ff42ed82390d95044e2308361022607dc2ce48fb8cee31344d989b5171e10fc372417f8676014c0bf843691ab09bc0f681c08d2f1a5c46a833a8d2f2b2c34b876691f3058c2f484ec91c31bac48388e108da1d9a470c9070f5e238437947478e8e286a46ac46b11a91f463e88b5f1435186639f861891e702c408f48e18cda11ac199479b985e1e6a030c04100c122fe62987b091631d243df88b091731a7c43c86c68d671acc30f48978fba215a432c56b03751fd607980d303e91f7e24486508d07259c51b45e78ad60cc2136cfe90a123faa134c5431e0a1f7a042c08518f505ce136826903e905660ac81728a873be41058efa893f3c84796893289370e7c3078a40879f011c19a4377a0aa1fd21bacb7d219e0a7678587e50e621fbc2db87f910021c2c40387c101be3c1478b8f2d1e863d5c31687051fea402c80f9031208a4164352867b105e1eec13088b90de21ef437c90c7216e03ec39a90a10a8e2ea482a81f320823c0c81688b7112e407211eca9d151a129a0c6c0fb216d00e62a18377053215fc01c8375029608f201cc5450a860a6411e838d0c1e26b463d849b0296127c10c8d63136e23845e4829d0fb61f742bf81b31ffe082c88681cf03022e642b68039071a183c7f58c7b1faa3c841058ef9053e25cc3f8903918e2392421187c101be3c143ef818d0c1e25cc1c68c7b053e1fc463885e7084e14ea0c6cc731d7e07cc7818f190b423cb449986db0ff22004329860f093e40547f5814b04323f5479090cf21f2413c1058ef9039e060438c90b1031a16943da845708d20d748308e3514ae23ac2b8902510ca1c2c7ac88070c5a1c147fa900b203e40c482290590d4a19ec41787bb04c222e437887bd0df2431c85b87350a8e06a480e90071fe63f74154c61f1e963d4a01cc8b3085a2db415482bf0bce169445f88db007e0f3c1ae88f30cda00e4020876718e6263448b868291e713fc421816105c90f3e02983cf02c20cf201fc469007d238663b88dd98a61e5e4078796918b10bc46248db957a295a46bc6b50bb1150e11e854286b307d4022835891ab013c3b348d385fa118464385730d41233e06480d30f89232615f833a847b2f244c5823d0539231621b81f5013a08d245fcbc916da073c0c0842d079615b415f84e09177194c3d58c730402026c2b848b79e161cc478984f0916b058c13a88e2878b11a41e248ad8e22057c35e459798f6122c03385969157183c31b459798f6160417e8352821f194c087813d1cc2165a453c65318e239244758596914310dc126440f881e194a432cf151e52219244bcf53200e187c44548858e0a3fd226ac6a509a921be149822c8cb70584117440f8cb604444758e4a871311f41c443cb9732358a026cc7d071a17b404e83cb081e33841e44029809a00a419b43c598fa0afc1e2473f88a61cfa1bfcffd06fe3ffa435c61f1e7e3d4a02bc0570096047a3fac5472149112e3a6844b0cae21fc034864120cd187e3a6861e8bb31d342ec462d8e9a18b236dc74d0fe916de3a685b689231d3424846c7901e24ac42d42c985921b6a193d0b10e6a42dc1938839214a206c8508753218d018607380610d8d054e519815282f305e4282438988ae0e24227447b9fee11ea046c211074a02e4046486982c214342744655a05a411c40c8089105e1eec13088b90de21ef437c90c7216e03ec35290590f3e16be326903887cb3d0c2d7865507c9219e7fe8a0f1ffd21963988f3e8c931794324436f8e9a42c43548f3f1ea6187c7ee8ff3200e4074816904120aa151c39a90b710721aac35a85d90d261c743ae8503214e42d486486f90bd6098444286f10e8619f486190c50ea642843c64357a17e43045b7835682173ff47ff810b06dd2186602886090bb219c43586ba90a7094c119484d846608bc4c682930ecd035e04c80d68f1331f45378788875f313c1d7484b8fba091a420cc7b0b0a019c1a9416988de05a23ecc7d90d6120ae5e48527173120963e282530b3920863978d1310811d367b0898d1ebd037e3a680df103e3b6206fc0df1de1207e7718ee519aa) (ReplayFast.packedGroup 6 0xd1417689f90c1d072e79090f906e9072663986d100a201245e4895305de072440a8b99136e15b44398333066e11bc14d863b0c8616540ed858a839326dc0288c7b05de31dc15681c9039615b463b8bc912a631cc36881cd901e2e620e5cc7300921e9c0de8333066e0bb4237846506820d841a2871111761fca0e4c20918f60bfc0288c77055a329c63989530f6e1e8c14485ab0282260c638821705de01242d8856d037a0ccc0e581c903da1c4423781cd04d61f144d98b7b045116c663b8c730da22f2440783ca855b0bbc4a98c730da201245e4880f11da15b44db81bd10e60ccc156846f0b16164431f863a8b571bf41a28aad06ba0ce2150c361054113f644784fc8b3320fc860454d8eaa161c21b4535966e2ccc25f44938e6e1aaa238c0c9048d10160b185e909c10e4e826904f08422d021c3c60f11cd0dbe1c98386853b225c12341c39fe64104060d0070d1640b2037c69f0d1501460288c77117e26dc55e872d18a62ab437e806f18f6329c4d1814118e61b44307820917922334060881503ae07541e588250ada08d2060c05118ee22fc63d806f157a1cb46298aad18e62334104860f136e1bf40608ca7028216242bb89b30b56070c4c6829d06de013c2b586bc86df046437985bb0eee1a02190c199008206f214ec60f041231c414e816d11550a766398c71051602f42ce8249023e097e41d825104ae04ec2b78c868183072c060414198f60b2c1b0834e818331ec65381ef039207ac0a0824f016a0b9406081f480df01bc11d41939dc63b941008225092501be10489a318e61b444da8051157a2f2463b872d117e203c5568c7b136e26cc1e586fd0ada08d412f8c7300a21b4463b88bf18f626dc5e4880f079615b411a865913663fac55e872d155a26d47ea90611d7e0cb406f82690a7a38d420781f309da3c642d090b120721d4c5d28b9f119a3c8424f86db0ff22004190838d20461c2c7a58b091eae22dc3168f530e0a187c7fa874920161a2c0fb9033208a20643cf86a50cf601bc7a5880f207226345708681087e248c49690f90a6a0dd2037c163071a408c3078f21101e1cb455e903918e6064c826904f0842106c3b683d5151201bc2a68455052619220c9ce35081e07cc2768f0b1e261cc45cf8ba50ea63afc7688647216231cc867829d21f217242d8819306de08cc72587370ae210dc44086388643183c37e880f0e5a31cc2cc81630dfa1cb419082531612293a190c60f18f62af42c7833d0bd22cdc59984bf08e221ba12fcac502c617a425d88cd0c1e097c1768041066e0d8421b8b090466263416e88a312b9097e30785e918e6058c4db82351366203c396859904be01045848333066e251c190425f8c1e17a40b186d109c60864202898b0fae097a349cc770cc3249c4e846498b9a10f231cc2af0f2906be07d90f9035d16664c6868105ba173438e4193980a1fac3968ad70f26240c0c94445a082154a202c0bb04b6161c21b8075046d0fee7a9861e81230244364425f89c617a427080d30a3e08dc5a880730d25096e05d873d0b0e02440fa41ad835a057435b8336846b011c1b38336835f42dc0cad0c70df222c20a0cc7b04aa10dc17280c185960d3a054c56d0795014602889a2814b0504643405198ee01441778445087611042248639089a31cc31580a5088a10ec22084490c722f2440a89ad18f62a5c104860f0152183c10488150e5a2af42b6825f06760ccc1a083610cda01040d789db07f610144fc81f518e2030405d82dd12561cbc59c8661032a138c217806f0ebd02a659f8b98814b0ce40528931068e02a44578648815331cc19c829b0e5a0bbc1b3836306c207940f089b30442096a052c9ad18f60824307880f0e5a2f2414d834106c6162c4ed83fb13f227942cc8c7101760b9405482dd167205744c680a504691926106864884b7183c12d40a5885e0292324c2110b8628b40ee406d937201b230cc2fb0c310c2613b864880a331dc629872d06120e7c498847d101e26d44d982210412183c63981630ad6290421f867f15c2180c2e680510e3923ee3a4868a8e3b1c7463843398676328419c48e78b4a1dd2271c5e902c615ac2d284e2917717fc4fc4309861231c463b881518a626d44d9860f04120e7c37b843f14810c2663986d118e620545e483cb0ada31dc62989a3136626d4184839f126211f445d88cd93661cb411048bb8412183c05e858713b60d0419b804708aa17344a68893887e126a3e4cb27094d1c7605e8af28d270a7c1fd466f8b4a2672109d02f20821f24337905482b3084c0ac427b84f611bc32441c78d261c720d8c1c703622d42439c45f066503be07880ef066506ee0dd886284ff24b413f406980d2188c81c864d0a051ab6424859c8a6702c40fa41bb837631cc299852285a31ab4168453390e614cc0744793887e24ba346c68d0f261bca39fc25704a21cfc0bf4889844610da43fc60108c121e6644892315751c0e44787028a6706ec63985230a66082c439c1bb18e62bea299c5330a722672430cb6d0e35216e370898a903b262c53186988cd33b4433447ed8fba090a3b5c46d0ed51ef64e28af28e933fac63d8fd50cb2224a381c7030d3119a633487488f132794125476d884207d420dd04d0836413a3a6ca2110c11d2639b87cf0ae11a7e7f58c7b1fbe3fcc46644afa09a))) (q (q (ReplayFast.packedGroup 6 0x124028845f00122afc40689b7066e0d1c1b0823513662f2407c822115be31c410484370c1e02f4425859a81f305f422f8abf1366203456f8c71136a1bf44078a3f0cfe1b942e6898d11ca02ec104843709c6058c2f480db01f105f613a8209086e2dda051cc730da2028a0bdc697066d028e63b872d0145053e79f86b2814724c463b8c53157a2f240048c73029e15ac2f4816309c22c0436684bb0412028c17d8c7703e609a40bd817d053631cc17d81f30ad617a40b184e1160209a4639856b0bd2058c2708209101e0bec11a89b5136610d416f8a41087e274c5708b77086e14741418a1a85bf203c6388bbb11250a6e324833902fe01041a2822f09c60ca403a844e85071f743e6417d850615ac0fc820905f60bc4300873f0c3209bc5bb417b850612ec2b581f904120bec4078bc905de16cc2c5873f0b2605f45bb898d04de1a0430c87e30a3205ea134c6eb14222384452831683e715ac2f4816309c2082422b87b50f6605fc271866d012e2254117414f829e24c20e4ca6716a9060644a87af08da18120aac56b03f2082417d823508ae17b432483390cda0a6c1b1836113ca2f144c68cc502aa1d9a0b3c75f0b561b843a3414f8cb22f2400487d101463f5475f832d01be09a429e8e35081e07cc2768f190b423d2c2db87f918ee203c768864d219e314c55e89ad136a3fac0e489b310023c8424f845b16123d5c87c8f0b116e18b410487311ea61c1430f8ff50e92402c34581f720661f944088167179231dc40789b5157a0bec00487d118e6113421d8649067219b41a3814f06de2eca0b3c1670302220c1b78795125631c47258491205e411c82c838901ce0394223865282cf08245e48c77101e0f2c55e82fb00121f4463981670fa20c0455e84570ebe16ac3708a1b0fae262a0b3c649067219b40a7c3690602053c11286e702ce0b943af898d085d053e180842d0b2a07f2051cfd51d7e0cb406f82690a7a38d420781f309da3c642d08f4b0b6e1fe4768864718ee203c85880090c9a31cc5e490cf20c222fc32a8c53079626d44db89b318f63fac725856b0c22028c5848659046a053c790849f1e1622dc4008f570e621aac7a9862d0d6a187c38285d91fba1d240e3847b0d1640bc0fb9033208e1f9440890590d4a19ec16f8b2914361f5c0ef86e116662cdc52e88da85bf42840b185e901f6138485b8b0110720c9c141820917920bbc2c585910c7e18ec17482df02fe2dda193c32721f2308c21f8b210cee141c20243279c6a3b4419388050a8e431c82a90c108462db444187950de1116e21f874c86df26cc21e86e113160dbc3eb845a8c0b305c302444398e20604221467d957a22544da89b3101e19dc28384050ece046414981df0fae1ac40b285e90459101656e8ad31226240c24686bb16d6101233bca1b16aa1f5c40e46538bd216942e846498ad626dc199438985f6196437890550ce219ec193865d0c460e2481146438c1e1ab231cc7270e56077a2f3c6fb05ed16c6049877a8b572c943e4459b94d22994313459592e6259438d457b83e613b2284ce61027a397a27ec5eb0cfa09843a186730d9609ca273c48b0db904fe0f78086814b397c09f80a489531a640ef4497974e2bf41e5434186821762211d0bf21821c6428f851d0f0d105e02385e682b3065c0ac440985160472038c0710b350f560208336832b151c39a90b7119620e485290a10ea606521bac735216d0d0624986b482bf057c28f833f89ce340c270414f9c6a3afc0a78737055e194a0e3cfd518f63fac32c81c686633ff47ff88670ced0c263b5876685e71a2c28486c2855b3fcc05a426ba09a413c20b841f190d0996639804910c9091e211840f0d1e38d211bc1e51da108a67ab862c83f318ac22e8308839713f42dd852b125225320e4c9b3154a08820d8ceed09d901460288332835b0f5412341898dc21d7a0a7ce351d7e31cc39b857111021e52089c361095103be2f6870c81a3125c7724009801213e463984f3018b15ac47c40b5a00e1a2a028c33f066100264d68008807f191c39b4009934626dc639803f102a07243688051009231ec63b827517920f2c2b6827b066e0d1405a858903ae333c0cb819903720bb40ae81ad05ca17fc132800908c102d663d8c73009215b419b834504ea02d463980490ada09d4062802d102a069c10480d0818b058c0dc40b5839631ec024856d066e0d141b08341066611a41ae827b046a205436882751792069c104860f086e031413a89270fb610240c4885f03f20b941128099016a07f411b83f10362053a062c0c505e6034408980ef0bbe08da0e5c1b902ae0bb40d6860e829f17ec25340d198f601242b6833706c208d413a8c53136626d40518437066611a48118345068e21cc830827b01a233ec07c85df02260bcc06240d19e9631ec2b68337068a0d044da89b318a619647ea8feb216240e45e4860f0fe227e4638842305ca1cec30188b9044e03442bd8b39087e081c85f81ca818b2094062859c81f308dc1eb80f9147e1bdc09040a3924e14ac4a6403f80a231dc858890b136e203c63986d1009231ec13a903917920f2c2b680a3037a08d419b814f05ca0d041128229009215b443990611366314c4078c7b0cb23f547f58bc9042e1a3c63884230e7600fc45c90231e962ce437b857b0e3210fc0e542298f4e) (ReplayFast.packedGroup 6 0x31dc31a8953144e131c3d88c7a82a722441be81528abb0ae41e844018c1e1fc21aacced06a906565e483ca811709dc8229059100e1a9433d902d208241540ca4077811601dc20043e59e26127c79783e48a1b263457b4377895e0dda204cc71016e1022276cc7b06aa33cc1a7400d801a0e644af420184021eac6394353841610c20d2ca6b0ac2153a09ac13505f9068e30685d2830f058428684e482bf17c41a6414790921b8c2764135828e31c4033890d17ca082c2598c530b0217a40af8abd0e5a156440181350b02200c0af872d157a051c6388067121a2f941058c53034a25ac34085cd03460b8455686fd010a167c1b38642826b153c3178629131e25ac2e6884f030e0b845568b8317161bf4042835306c60d94131829f026a15745a582e50c2e1b520d1c4b3144e05420afc4b30b0218d42ec84b30c6a17a45f2820b1432174441341478e4224345f2820b0966314c2c085db157a1564401815f0b0212cc4018c530bb6150c390890d17ca082c0a381a50346164c4b585e118ca086405d8bf91132183c07e870100be15320afc54f135a263c02f896b02be17343218c6506c20b2c51588c08bb712cc2c086350bea17662a785588b8f056c1eb45b7838e1d7219fc0c901060cfa2dac5b503b9167e2cf80848b6b2d9c47a80908b57063c2cfc12f06a5166610487548adf2ed40c0413598e20a2c104807f0162180408f8135190d157e370855e84f718a413d41e983361c440f4428d851a15ba0e5c98d0395115e3ee8a1a814731c4051845682f3185416c81788b2b24343e9453d84a609541ac444f8dfa121423941cb939a20f2070c0e108be113a0a3c51d0966051c18c8150828f24342f484b3039631c4033851d0b02338c15a88030a7a254c39686e5131e082c2e68d4d028e13dc631453d8bae153c0d28b6688f7069423d4519920a20f21efc5190699093e0b6824e82eb08340ba413182620f7a215c84708561b9c2af41cb8a3a16046328a2b0b2a254c31a85b50b8e17743d889b7136614f44db89530e4224342c08803131e26d40e585cd00be1ab22cac51d138d164e0d281a305d916463038c868b0726e449e456f8c0e1f7a0a3c05f127a051c321455d8c1a24d229ec0d5028e0cba278cf1309e20fea13dc55d04f5148633a87ab0361147640185078e5a313c48680350dca13f644d898a82a72244387815289df03540a385be89db017c2ce415f90061cec627890d006a262c44d815e80bf017c248c36712790a9e63880670c1e2dc405e82a70cc511ee0d181dc82bf1b94697869c827b3cfc13440a59cc2397c09e809b02be0292238c94703e9115e09e81f4888f402c0fb4443895a182c2e943d58b3e3f5217fcc7304ea13ba156c2ff07a909ce63d8feb0cb20ab20e1cfdd038509861308272886b183c2ed40a5814a3982211c3f30885103682a8670880b06a433843b38e3e3fd21d6d0570ce106ee23289e4809f06ec02743458bca0d121d5cae104590e262fd8c050bad0e1e1d683b308010a06140869086df0e343624153989e30140a943698222191a1a3d00b04ed0d162ef87e68673305421b847103e90ca6050822c810f01740434327a08e416218bd0c309f90c1e25685e908190bc656f873b10190ba6010858285bf1c9438140d181a23b8a163c6db0c9d0ac62db864e85371b6c3fc42838b6e1fe2130c2610ce50a06130866683ef07dc3f2427f83ee40ca13bc1f7206109be2f7853c81bf037c29e42699eb218b2126ceef09d9092e4698c7a844308241c34213989a1faa0fcc8d518e507ce4d9822083cf082c44e4159897605620edc56f03f1023606c808c83a715b441541c9937219120d4c213035102b605687f4809f31cc02784f309f203120e0c5ab16ad055610481550ca5013e4d18c73009e1b42030c30700c1065e07c90c6812302ac0484181959a14820bfc199032e07720b3cff5201501860cc806082bf146428b81f48273244c481848c81f3166485f40a398e204e4479405194c60722027cc73009e012402881d303b631dc4078bc9037a02a2027c93100a231dc004815f18ee1cb4051804f01f1057e3968c730ad615dc2c481e103a607940ed8bc902be1b340b185e903f206f425d84b911aa138402081dd0c32084415882c70a36092c3ed8a1a82bf31cc2b585770b1226dc0f081d303ca079c0ed880f0caa314c4d98c710c221b340b185e9037a082425d84b90382138402081dd0442263413b86810176093430d817f050227920aac3ab02bd03e65e480090fa201442c481d303b631dc4078c7318a62a344d989b507962a5c2b58b9f174a06f4336817d01f2059c0aa417d985209fa027cc77001231cc5e48aa5151a060444a8457009e19220afc3290b4a0562051cbc900121f4402885770b1226dc0f081d303ca076c63b880f18e6314c4d989b507962af4396856b173e2e94406823515ba028c3d78907147e10ac47e884f1435028e10481bd0cda03e40b380a306720d840af8c5304121cb44da89b3101e30bc29585150cf9057e5e2843704ee09bc43f824a8147119c05140f9860217cc48187a10ed1028e2f683c108c627945a2405198ee314c0518c77001201444ab828918e6203c2b58049179223b44db89ad066e31ec39d89b306c20d141a38c7111de1f5c50d812105ea2ca40af40519262028c6398c770ad6)) (q (ReplayFast.packedGroup 6 0x31ca239c6e708e5054e63e809f0bda054a1e5cbbf173e0f2a085cc7b1fd6042c400416798f63fac085816689db2f243e844cfa17e0d5c267894682c30584429423398f60bec11944c790061652132cc7302c60992261c8750dad12962b68559173111fe2ac85810a9d0a4614887d888e71e4453985e68853158417e8450829b31dc401814c81730afc05c441798e615840f581bc86d731dc627820b06d50f161e28c7c880f0e3419e840687fb16940ee82ed07d30ad451642cd8042008c63d82fd05ca0b342bc85be87b708241eb43d9936626d4214829107950f3658788ec878f39840518e5e87730b0c5e143b7901e03521d8c7fb01a90eae1048642873b03ac07984e0870717fc2c843818c1e163a01fc40f007d050e2fc81428607206c2b88c7284df0b64181418790d2338c0c3421d84de3b8c06f832d1d7e3af46698ee4828f051c63d4083810631ea048c07f0121000600084c68307060c10e40a38f32028a1bec9070a8105e62c2817886f31b8c63d405f80be31ea0becbd102f90d563418c7c86672f242c5408f81b2023a195c96b18ed019618a8064863b24742b743198632202a16fca2305bd05ee0bd904c863714842bd409d813a1522188c01d00320802185c023003e0802181c61507f90ade0b182b685a7011c12d42b78ad60ee2159c90d0219054e0a98c7c84cf0b0c050425b86ce2112113c2270e81093e6058c11191100fe334803e84870174276423385ca08be63d834f194e1a820fdcc77125610fc4e941bf80060656259875882df094c0b7417ba09e10841bc416d833631ca0a9c2b3078d050e04e822e827308244f28232825f2ea46398048824f31ec2c2806706aa210208acc73121a1fdc1c2410d98e61fdc3ce40ff989e05b207bc559119103a663d86fd065e329c1a7403f9da231cc75e87ab007d035657e819481730d9c20b408382e207ea003c43703ea0f5c0418854800731dc0018c730fee254c1ce8bf7000d02de82b8546812331ec17e828b016d001e0038c7100060b4a003cc7701222fbc448800718ee1cb40018c73121a0f6c2d6863512a6000c04885c90b72172c314862f18ee22442e6872d18e600d448688e9017a090c3ee889b12ba0a541298bef061a03f41e640078c6a001c63b8abd0e5a254c2e5862f0c5216e42e4800318e624340b68c7b089e26dc3fb8266816f31ec36a82e501090246001830a8067094c127400d82e20db2003c6cf0007000c63b87d5113631dc3ea82b6800721c40018a4d1a0e156c56280ed02c616b42e58c77131a251c31081f50d0e18d463b812710e2000c2ad8163131a2dfc5268d07158a03b42e585ad128e18840fa85a918fa289c14982c30cc9000e4db8c770c6a1cb44d1856110e216b42e586290c5e254c0198007168a0034001816d18f6098c298817b0dc20242001c00d0b9616b44388007168a00cc63b86350e5a268c2b081270b9218a43178953078e1c1c1ae800307060b8463d8263055a077410c80918cf20ada006c5cb0b5a21c40038b450066152c63b863501d2268c2b081270b9216e4314862f12a62634486854116fe05940ab831d18ee1cb42b0816d18f6098c4da8b8f13660ab421f81dd0cfe02e410c86610b9a1fb44ea40078066152c63b86350e5a268c2b088710b9216b42dc85cb0c5218bc4a98293012231f45138c0502da2af43698aad036a31ec26186fd046a001c31a8c770e5a024463e8abd12a6289c55686fd02da31ec149803301d2268c2b081270b9216e42e5802300420d840018531055a05ec0ee890d043201cc03a804f0b0e054c006400781aa089c0ae8541016e098c1eb80070c7903560fa807714b626d410940078612001a05bc53102f50246019854b18ee18d439680e91346158443881270b9216e42e586290c5e254c04b809d0006077402084ff06660d741d8809106c204bc63d86f514660b82048c041013a31dc3968561016e0c42019c54b01d2268c2b08871024e16b42dc85cb0c5218bc4a98091063631f404b8ce1013a0edc00181dd00820cd41ec829510aa0fa4020821718ee1cb448687f70cf2257421f89a90065024643885ad0b9618a43178b45052a172c2d68871168a31dc31a872d01d2049c2e485b90c5218bc4a98091008e0104195825504a2095c21b800301aa03ac0ee85490dea14fc0b68abd18f613bc24a857309da043423f40b798ee224439680b706ce164a05bcc7b05c20e02048c9a30ac213fc63e8635144e0b0c19a835d180a31dc239895302da050c25385cb0b5a21c45a280e9024e17242dc86290c5e095400180bd04a6095437e8c7b012231ec111805d031e13b42b9829f15fe10b44f280ff01ed02460fa858709de035452c8a5b179215e4276862700c632040ee81150a7d003605b8565001a02443648c7d0526289c602816d157a1b4c1e18c7b08e608d422781bf15fe13ac11a872d05ca096c0bd8a5b14b22b7409c40e998e2254c2aa80e8856f22644c5421d82ca12941d541e984ea1e2a0b6ca270f6102ae0b681e8811f02ac047412790e20df463e82b7002e004400a8d07192217246838127059226da093c63506fa31f42dc85cb12a60c0c093821d06ba2b0c2b0805318ee1cb438b82d79136226407e421d853e31dc396821d05c20b5a09cc1391165164e63b872d0e2d0df61be82b4898f1f5c3b0437d8b92) (ReplayFast.packedGroup 6 0x13921ffcf210e623ca409e4111822206c4126881f06d10bce1798ed9049a15c475f836885631e0c1584225844a31ea1c7c2f3071d09de806827684ff403413f41f7a01a07da1fed00b04fd0fee38f8ff687e31c142c143e98e0a3fda10ec21d1e31002e10e800a81bf037c78b43cf81be002a181c3030d510f2618186aa87230c0c78a436f881e19d2182c40f0f810446088867482bf0c140af434585fa11fa0a2c2eb07f900060a28000867b1fdc491890111f90af615e8c7682cf059c542428d8b120a3217cc2f907d10cb622f856486370e7c2aa42158c1e08541d283a68123004404842b985960ae2158c5a10b160ac218acf210e621fba179c1110f810b6e15d8530859f2234447898a82db04d40b640578fc2015c0dc42bd9012180a154c47d08a6051c2bb81d50f1109ce3b6850284df0a4c3744269857a0e741e4420d813e17b410683fe83d331c40aec0670811010e0f4827502ba07d417a8042848f034c1eb42038046080a0dac2090ee906ae0b28293115220f20c2c27305e602d20b3c0030961054e2f484ad0412068a094c09f0fd1046e1b08367075501960328c7c821717a42214091802a024204ec21116ce024615a84e2811731dc401897e81072b4c16d4077887210cc35c400998ee314c63b890704122634004825316ed00264d68feb010638d42078c77121a34ac4838f21001e22dc3e080df1e32127c1348c7b013a059c7fa800b0b420b1c0c2810b204631f432c900b001224ac40789c718f6122c307820901220bf405e86290c5e14e45e4811b031e0b941b28363052a01ec03b86331689002609d870b025219ac00490b1219e40e463d848b21f20aa404588fb1345022e045904d08421db402e85e918c60f4c0a941678e3e0aa209dcfeb18f6200432c400998f6284c1cf855515160022094cf4b07f61c7c2c1870b18f604a450982d9098a13e417689b70ef104a658a83fb03563fac38f8ff511a2433c81c90f9216204a4210808a825342c458a90cf207231ec87c83fb02521c7c0d5904d209e12bc3b6816704fe2a241f987190c8242844d189b709a606d2085cc7b2072183c05e820921f226341c685ed085e0cf4522836f01de230c509810b12a62c548588f4b082210bc1fd871f02ce07dc0949025077627d2094d0cf07f61c7c0d58167011502764d68c77120e314c04e89b7135a31ec2458c77120e08244c6849b16ee113412b81290275027632a8adf0aaa268c4db8c7d131a082421780bd0c1e31ec245820318fa31ec104898d085e17b430780ef162a291404e80a908a1080e00e82cb080d06d611a84512046190426b90a083571e5c47d4185a0c206140d3c2090935061663b9061135a11342208449017a04ec14586ed025104ee67e8635120e2da430780bd18f6110421d84490c5618c4104898d1256203c5e488dd0152046c0a08b77086e098c1e7411b9372046c64088568253183c05e8c7b04120a2c03387550252051c0a08251086e04ec2bb857282a726dc3a84083935a31dc483890d18f626344db89a302a5002630780bd18f6122c1048a1304de05c416c896900f626dc172836d010600244604153809208240b182650ad62ddc45a85e9030a033c0dc410998fa0e440274099851e1942049c15d07b501962348152801f003c75f8522807b31ec23e861c801f164c49881b5073e06d418d832d081e38d42918c73001e18c4104803d012617a41a4403d868a00f40328315048e3b4476c81b11dc6069c0d58ee31dca080c1858209022239242078e3501ba263422f81090132268c167434581d60fc2084c22d068a04221f8c5e901c31694631404380860422007c3f1036a0c6c0888e49090a103c71a800f00220c5407043f184120c6c2078e3501d6148c639898d0b62194a1c8c2c3097d03ae4da89b303f5002620580eb001231f217bc8f5021106d619681b503623b64768831b18ee24342078e35121506d62c7859106363b9425a8ee318fa103c71a874b0eae1d8c3ad81111c921eac440888310f631cc3078931091610041c8880d15ce1df456b81b50042167c06880bd07e21b4c17b85290a4a32220dac7ab18e63b94771887b096a31f43b1875b0402064c0da85fb0a523224607809904120d22200c1111c921654200859f859624c22cac98d0c1e1eac63982010b2624c42ca820b191516565b18b768b1f163c2c9c90718ed157600e855c8b1f0c6c2078e3518ee2434639858e8b23148c18d840f1c6a31cc32a8c7d18ee241c2c7c2090f0915c676887ab0ae1162e1f282288b0f31ec23e8146867b006401089c8813b0cf404e81f4807f00fc3554429885202a44db8450844f240c4898c8882f7089c0bd43ed98e61a141f64175898a05d22c1c7fd0ffe09b47fa457b881e191a2b9c62b0c62321a054cbc9101e02a22b8ced90361133626690be8abf2af4393855e846731ec010802304650ae6011801d05710a763aa829c851b18c4146431f8526208a0afc31f13ca057a101c20310da31ca2b7c4c91839152663e838d0bda1522119c47d046515962348c7d06ba289c556455587220e342ee8c7c8a9f2ea4360454188a22d0a15cc33d05720a8229fca270a4112862448c86844b089425082e50b050f362b683cc8a432af440642db956e2032089c42f0ac20b6c08981f483033104489818089df0b7c4c542b38566)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c8678239060a037c1f283ff1faa0f3c16383f118e63b4475f857b21623c8479487312142408c38581a720c21954725809b029e09dc3268f4b135a073c037440b8a7631f211cc45904710ee6768840a81373b4471a8c731d7e15ec04d423984720d5e62587fb136a26cc1ab439d8e32133c4c6868c86af31dc21f8c8c847331dc11c8c73073a24c411c817306ad0e7663e849286af1cb4407878f095a17a463981630ad6061c2858357157a312c27b872d041228cc22789b3136e26d41b6843f15c2251a1abcc7119160ba668b84fc847331dc0b98931161e17a462589b5136610fc1048c7302c61cb44078ae1128e2ddc05481fa845731f455e80f906ae0ee41744161841205840b1894705ca0afc5f682ad09c507ee21f8c4b161e183c104872d101e31cc5708c230bd22f240b181fb13be08ac63885cd0fba08e42458a1b1696015c22a829f107e0e720b9c1731e1638d40f88f1309823c843988f2908ff3d2c435417388fe05cc256866a82e711fc2f48173071a121a260cc77119905ce23f89ad207224c47858e3503e20c1406f83e5079e05cc23f81a682e741844d1902321623fac8678fd511f6196414d88010e1605cc7a5822888ff11fc63b851c88ff31dc22c847e892717e43dc447f9262312c4da8b0f136610fc2f4872d101e31cc57080a902c6322c4ef8c710b9a122c05e80570412183c220c94708aa108619c841b85960e761ce82a087bb3c2c210841b0e6211020b9d0a118fa408c1c7902d08ba410404484790d4a13c40c68553106e4134827842107222a242608280800b3c2c1ee8533000a05cc0c9847e8137124c3e7809a8acb17344958c71017a198c0168c81138a286c22a883f0905151e30782090bd228e41d384d592a613da240c5cd125631c424080bd0cc61ef2258c7f7022d102e6398ebd0f56102a084c6e102110616785887707aa4134827842120822a24068902d0682061212acc811695050e12a814287931fdc4bf409b9c6a026c24941cf8e623c847858e350682235c04dc8810792026c0e787948703429c2b2417b8a12151c0bd437f97521fec5cc41f1860a12c20f7c21d093d07b607c837f105e02d41c8826d09a907ae0f781eb03e207b41c0406f80de071c81683270ee61a940c688110aa602248528837216a43242c944dd89be137218bc18d218e1be44088553011242942b890b5062d0ec65d483b08b33433c37c41af9faa09dc0d74591936e21122c7c57f2149137626e853089e342842c843dfa14213c20d7c8fb035d037663880dd07bd13c627885a30df20c3c2c7826089830c3c1ab84c0835f40b40d745938722164a0d7c45d2082022423c81ae8663410419880c08363044446381b08b2b201c1a3808910ee06be41786a5035d164685285908b27164c14040fb81f606ba2c9c6f9061d135613084d5061d164685084f10b461be418782810b1f17ac2c5c83701f6143c8584583a14a13c2225c62320ae112a2bfd0550cb915ce3c690c48ae31cd441845658e6a42e207dc0fb106113c607d90b888f3411c82d445da08a204a1ead04520b50f3e1e785a0872343e43dd4337a1f21efa187d0f90cad0aa622e82fb0551057e187815e822f292463b4001822e0002119c23318f50266309809886070cdc181438f89e20f5219bc24d072106c61c781b0839b2f240e6431598e615ac19b88ad03e9002e0058314826311e409840a58c5e18a405242a798e22d24153426da0721e7c136904484ff40e44098807208a1044811827684db0ff4136827e8aab0e0c46145479cc21e9472f43d59fd231ec1d983d484670b2c119440f833a1dc20c2cfdf1fe606121c0c38111ee103a289cc730ad610043d4851287bb008c010837e86630f741f98330800b073c00283308a67006400d837e87ab0d1c1ea8276835306a42a3448f98e2120424743fb87f631c2247cc7105161e021fdc28b07f50d1617d8367091d0c4e0b68344815702ac0fa4195862618d40ca4529816a09fa292c9b70bed13c61d984f084ef3f7413b43fb98e212045a486630f0109de1fd82768a4702f43078598824f31ec16c848b024d09a61348c7c85d308d44db402d80320ba2015c4b318ee17a41048d4718ee34f42598503186600b401589f30f623502281cc7d09f308240b343419e421cc41a044f1868e1962273c73109e11396398886a89a73f7c7f5806f1fe640b413f90471032192c82c905b0c9a40e482043e99fba0fa21a2c4b30689131663d89a881370f24249809b01a112fe29988a0896b31cc0cd8561107506f633681bc835340e40d443318662196463d403d98f611f42c2803d03c6051a258c24d0ae23afa247c45f089111863d583690925094e129865a85e73b441794277868e09dc136c26d1fe50f7e63884850d350b06638806305810b6e1b082da866f0d8415d833685330a642bf86de85ab082c4ae4291936a0a444c5429585aa0a521c5c5cd131d0dbe63e82a30ebd098e230826307bd04de07c8137071509361b781b1049a207c2bd447f8926053a229c6010c121182224c0451089110646b8201092510e624988c7079110ce638828b161910be5e485811731104e5db887c881f1c4420984190fe50a1e30582d909cd0976143825d01620922205c57b09250266247809888130bb40854407990e279439442a185760a82200c4e919c6) (ReplayFast.packedGroup 6 0x192c0578c77101e268c2b589310bd205844c68172815f408c3b9840d031a0f7c41b90a50722154c1309061061e18c43158cfd143a1be4631860f218e133485f90c10d7e08ac28d80ae818740e413f826d0c96030c3078c77101e433c048820912a617a4052902303fa07ea061cebf0af6073c0e38405031a0f7c41b90a5072206a41309061061e0bec575843b0df21dfc1698196815f097430c40a58ad6058c10485e902c2050c0db89b709fe1ecc17283c104a5026e02980c70982015c1048c71126231dc01c89530bd218d417e8a4d1a0e30cc3968abd155a1bf406189a31e963c2c71a81f11e2613047908f290e6221ac47d80570bd2014c0b18689204640b401c895318ee18d439680c71a0e0e5415d82c320c229342b589310cb20c1406f83e504523f547f5888507fa08247258c7103660a6c1f8844721623b44850864d10220c9c32586a5031a20dc04d84c100ae17a402981631262031c01c8635157a0e546838c3318ee1cb44a98aad0dfa0aec5268c710fee24340c882090c1e02f44678c630b1a115417283eb0485026e75f857b039e071c3b98553214a203c2a58b8b014a03b4100809b131a02ba061c60f017a318c03d853901860ce2057c6170b19014e06389311346196471a83051e16037c0f883e51e9608a47ea8feb110a3c4c2608f211e521cc443588fb07fa015c1048e4b18e206cc14d83f1088e31dc01c89530bd242846398ebd07721fdc46b81c7205e014c4d18f4b1e1638d40f88f1309823c84794873110d623ec1dc88d7038e40bc63987ab1d7a031c4988659060a037c1f282291faa3fac44283fd1c9631c40d9829b07e2111c858803900ae3b44850863520c20b8c81184d30ee611e4352818d106e029485281a90c9a154a029d0cf026e2f2463b890d0fee082401c89530bd2268c49882bf02e6122c30780bd071a2da40578387094a0eec4db805304a60f4209bd02309a61dcc23c821f18ee1fdc3d587311262268c32c8fd51c6a3c2c7a590b10072015c4a98ed121421934206818d07be183c05e8837214a0e442a9857f04c24184311830f0c6218ac0d38e5f0a121be41288136843f27640fd860f03fb418467e8125022e12ec2404173979224c44d18c770072254c0b98cfd0e5a0e2c0fe4137826e431a0fec4850412183c05e8b6904061154252852482e72f2410489530e5a18441c5860f017a0e345348a6516d20952052c63520c2254c85090b50b460cdc130830f0d46430c2b990bf0d7e029403440c78982082463880390bd2268c4988c7d057e031c0b1856b056e05840a185c10b6626dc22881fd168a215404b833f043e138a063c9a31e963c2c71a81f11e2613047908f290e6221ac47d8feb18e60ee446b81c71262268c32c8e35060a3c2c06f81f107ca3d2c1148fd5110a4094816877318ee24343fb8c7d00ae082463881b305360fc42238039018e31f402b82e2818f031c1cb872d0716113453f82c10b49031e86786591faa22141fe9025205a11e463b890d0fee31f41048c712162254c85090610e5a045c352838b0916183c05e838d082220d459f802d04920c5c06380a901f20b944db8172843f0b9415641fd886e087c13441fb9faa428413f808920723fac7ea8885216242847ee88fb035e09b481690bf21821a948208b6f0a3e0ddc1ef405780ae063e63b88271915015e63b880f0072254c11c8931031e1cb422c89b5136610fc4a685cd18e202f4639856b0916172c02b418f935a24c40c7823918e6124c63e856b02c631dc407803912a631c43968abd136e26d44d98495087e116433f85cd0b7217142e5802d0a1600320c7c18f161e31dc5e4880f1262268c01c81fb12a6129463885c503fa08e601c8c77101e254c01ac72d006907f66398ac505761cb42e585b9136e203c21d89b513660b4c21f80bd086e34a43e541fb961e254c5e4880f094a07346118a330e5a26d44d985e9010617142e5843f17f607f45ff8611157a2b740fd833d098507ee6398163158a0adc5708b770dfe13a415d822d17862c0421b8293044607ea0fec43f101e31f415b8c8d18e507ee14c81fc8367037c1e741a78e5a243416a8c8c8327156417e82bb06c20cea0c7c0030071026e441888103260c0404d4005871e00141a3417b80c60d6a053d0a1071e3f7443b8ff30d4a0f7c0c690a5106e154c1c8904104c240b418780b50df214cc0cb406f9c6a154c05b817b0b4d00e60378039014d05ce3f084fe807300e403789c681db31cc0b18ca8818701741b3818e807300e41ab4035806a132c4c5403998ee00e4638892b0e46203c4ef82e8813725cc0d98860807301bc01c8c7318ee156c0b186150185015e639816315c217a43078057088100e622c8c73013601bc63b8b0f1792293458084b318fe03b440785e918fa24c455e803913be17346398c770412156c05e860f136634a401689b503f500e66118c7d14422fac01c83c313da2224377409b9262122c0378c730ab6058c05e8c4b18ee203c39682090bd2293425989d90c1e0d0a037c4c1047208242f4853b00de31c411c820902e631f424d865480df268c11c82090bd2102c04d823908ea01bc3fd8bc9041205cc63b8c53121a1cb434086110c1e02f44ce8a6914ca17346408b151695026e11c81a680df08e410485e9081608e410485e90a7605cc7858e3503e2)) (q (ReplayFast.packedGroup 6 0xa6639800918e200d463d800d19ae31dc10480291006433c48686591fd638d41828f0b01be392c75e81111e960ac440083e50452183c14580bd00660a242458067086642c4850906118a6268c195858d1faa3c844428041088e23ec7ee827f1fe609b404486a503da0f7c188810f214a0d040e381a880e731f481284110b29018671a83051e16037c725811107ca08a405380419e16392c0404029826a2a1463e400d801231c463d800d00ce123c0068035005233f42f48c7101ca039c070402998f631c40068035008200240148c7300c231c424281e902a90106014800d006a31c40048c7301ce03940aa4029808200a40088009001a08ec63d8c7100ce022c1fd40418012003463d8c71008212140ae402998ee243401a880304761cb4014404198e200d40068c770476200c486828901ca039c014caf70cdd00366388c7b091626dc7a5800918f600d463b86590bd2392c7f58e35060a3c2c0d980df00ea268c7ea82831002010463d8c770012268c629808b1006045c2e6872d121a2bdc0148135143a155c63d8c7100ce050442488ab0866046c53480a30fba2f24006855f16ea0f62020cc731d7e058c08883e504522214223807d1e16392c75f81111e2631cc2b589a31e9631ec62986590e5a418463880672162428403b8c7d20462874326834704562044044882f00823c84398828b1e5221ac47d902d064e1a940c690c7066e098418786f9219e160425a85ab015501064da872d136631cc04885e905be13bc29582790b760a4410d898d0cfe1c4c2e68041013a0774039818280ef31cc2b581630bd231ec15f8451056e138403b85b30b86034c0648621168a215428a8097033a138c04dc041062900a62e68803001231f415f8c7b18e2019c0a0838d075610cc5b4805f03a600a203ac00918f617a403a8c7302c6026c03ec07d0411026e03a8c730ad631dc0048c7b006a314c39685e918e2019c04d8a1d0aae0504052871106420272052c5d714ca29a458a8bc916961f743eb84ef1155026e63d8009134601d4639856b02c617a46388c7d057e1144270807701a61304291407d98e2019c029828a80eb31dc629872d121a200c045811715ee173463d80350bd20024638806700fa01d401083aa80fb31ec1b3807d045d020608884e680fb0fd41f585d480ef07d403b8482806b31dc6268c7b001231c422c828b00ce1cb403e8035136d01f663e8a27157a113c4db89b5136610fc0a68c7302c615ac0a0860f0756082431b814703aa1ea201ac2bf08b231ec0048c710516019c2458141006a15ac4d18235075500d663b8c4d18e6200c01a407798f60b940fa816b045d01d60a0884903e901ce03980750239015e17e81be80a701f4040811e80730fe463d83f707c608bc13182e4801b2f2427d822e801300e402b85e9001212b410481a3001a135463b400d80ae002403b83070bd212b410481a312d2061c01c8953126200340b1856b092613a463e8abd00a61c8c03d89b705ca0b6427988c080a7124c63e8163095a15ac28589690c1a08244a98c7118ee1cb403d85570dfa026a006c03918e6109c498807718e6015c00485e9095a08240d18187007231c40528c711262268c32c8f0b1c6a07c4789830501be0f9403b83ff1faa3fac44287311e423ca41dc814f11f60ff463987ab1d7a06cc14d83f1088e015c00483070bd212b410481a312d2418430681870072254c7688c770e5a1fdc03d82e51e96045c46b81c7205e014c17e82cd001a1bf42ab8aad18fa11ac07b4053a19e014c1f383a5156a01bc0a240a5850e122c05e8c770e5a1fdc486838b00f60dc417289b702f61f1a04dc9b7001901be175817a80a7392c63890a108ba410404484790d4a0f7c852873100dd00264d689a31faa38d41828f0b0366037c0f883e505363d2c11483f118ee00e402b89530bd224c432c8f131da242847f58885088e014c4958721084e31cc75f81630ad615ec0048077807231dc4a98693059d0026790873104123ca427288fb07fa00242138c730ad6058c63b87211256254c2f48d07072a0aec407854b0d0226340764009a19e2f244078681131a00245bb877b128e05847248259052631f481181cf205a071c269877308f201dc47590a11c6a1934239840d01a20f7c311858e80ef40e40fd84050eba41841ef82fb08762af485282d3087a0e4c2bf40539262268c32c8fd51c6a0c1478581b301be07c41f2829b1e9608a41f88feb110a111c858803900ae254c2f48f131da242846388e4b09823c8439882091e5221ac7ee88fb018e014c0b1809b219e030c04d90cf1346014c2b580c71262196471a83051e16037c0f883e51e9608a47ea8feb110a3c4c2608f211e521cc443588fb07fa015c1048e4b18e206cc14d83f1088e42c401c89530bd23b44850864d102202bc8508931134619647ea8e35060a3c2c0d980df03e20f9414d8f4b04520fc47f58885088e3c4c2608f211e521cc443588fb07fa031c326881100ae00e44a9805301362f2463b880f014a408c81683270c96243486780910ad6058c1048c71216217a4245860f01f60bec67e812516d212ec0e68565105a20a44a6885f0d7201dc55e81190fba1f5c4dc81e710aa050444f8437052e088c0e440fb8ad631dc85090610e5a2874352858d045603ea057cebf0af6073c0e3902f064e) (ReplayFast.packedGroup 6 0x314c4d9845b157a2874407830701aa039c42d405398fa184455e8a1d17921ccc0048afd00a6026452e8a690fae0702034c42d18fa2f24399800915fa13b450d83010fae0242002c4d7046900063998009015640e43998209204631f43988e35060a3c2c06f849f1e4207c442c813d03660b1c7ea83f118ee203c49886591da200243a9872d18a60ec44d68abd1d7e3fac2bd8885000a02e42f480e100021ccc10485e902c6013400483b716662cdc57e80a90c1e076c1cf8631087608f40408d1509a2135c296841f0145000683080011e9621ac0c2888b0d4a030434a9041016e15c406380bb216203942568153061e30cc03d80c301aa0e0414986e100d2094c4c5821b00dd038639985e90012203c62989b718fa2af457e80a9135a0ec4307820901c203de104808109350386000899d1482135c4b48235009e0354380837904dd02ae1d88c72810331f43998009180a02aa000c73300120edc5d28c7d157a2bf440783cb136626d43968827144e3014109853f1832308404084eb0122129c59a800081571ccc0048afd153a0e7c1db8ba5101e0f2c4d989b50c1e082463e818f087e084c63889d3183230844ec8aeb01560204540821b012101a67f58fd520723b4471a8ebf0af631cc49886590e623c847858c711c9223ac0e78069038e0c4418580e0816f40e42a980b707ba16da023c367008e04fa076c67b018d039e57e8bc90fae14045948a1a81cb0a0462a826081932f2457e837e818f032485080c6816b12e41d182f8816702cc2d780b481c31d7413940c78b06162c05d80c704c1035629a80d4818f0c3c06180c70a1e42c444340d38db2346431240d198ee200c08b40c986ea20dc05d8261061e1d4c06140c7a1921662061d0c70b3102ee86783908173111c22e40b583ee1172059c1f7102102be05a902e8157249c24040a7832614f2052c19306b101060208c76807f10e401f40a38696057a006c00d18ed02761e48c76813726cc4da89270e5a14ba04cc9b318fa024431c8a5d0c2102464da8c7d157a262c370836e811731cc4868385021a15d2037cc7b14260a1c24582e500de0bb2042c70909510206407822710f101f6694829c80ef40e4208887680eb15f404c40738b9a048a02bcc7115be2142029ca6514c2203201dc0190042210c66686ac8053314c27b4009801226b2006cc4d1132205c372400980120034029803b18ee1c8402b8c7b05b231dc62987210bd21614486880300522bdc08b84430b9a0c6c08d89b7065d015e1048c7302ea058c25685e90886175c204807b0332144a01dc00d001200ea029c009001a063c01dc12718e100e616c860b0a0900360068c7b001217a411d803b02c615ac048807300ee31dc390805305f606540ed80570412056403a807700ae00ec10481630bd201340048053134600e203ac47d04660e7c307828d16d207ac03a8acb00fa1ea45e4840e80fb153421b80bb109a05fc0de407580ea0dcc2a680bb02fe026c0ee40398412076c63d82fb0ad6058c23e82330c1e0a3403a860f041217a41d58437199a1d54421803880eb0b4c3d4805f03ae0aa2029cc7b0cb23fac71a83051e16037c03b8ebf049a3d2c158880107ca08a40068c770e423c4c039803b0ad6002411d85e913463f54442844700a6015e006807c80a73c843988f2910d6014c30782090bd20bf402b84b5062612cc0b683a702a201ec04d4053a19e063c029902300e901f663b872103e501de11d800d18ee1c844868803074101ce006823b007631f463b85e90ad631ec039807582c22634020407398fa0afc2f481630d121b4446e403b801a31cc213803a80a741842a181fa80770034391803b18f638d41828f0b01be3af412683e51e2631cc11d85e90cb242c47f590a1036631dc401890d15ee175c51c90cf13463f5414d880100e6014c398849b090e41842a180750ad240e479083ff0e163ca40d7847e80eb24a426382ce80e71c8c401890d15ee17a4205403b801a00ec63940618c1e161a029c723157a20841ce404d84a212da020c80f05b900d682085330181003663d8009001a335a019c44b0b4e408c208857e801b00d4006844d0bd231c407280e70b4a08242eb4029921a200c195400d98f63d2c1448c770052058c638800d091640e401a85e90012019c72590b11fd638d41828f0b01be418462986590ad6010486787310516082430780bd00a600cc0268009001a00d43078c710516082405e803318f6019c2f4802902c6122c029873118ee0a2402090cf0ad6196462990611e96392c7f58e35060a3c2c0d980df1346022c7ea8f21093e0a0c1148801110a111c030807310d63ca478981b10a1210841e340619346183c2b58c7d071a15044db404d9d7e04441f282b1045220044d18fd5110a111c026807310d60c0c1e38c150835013671a83051e16037c7258ebf02220ac440083e50452221422381630012428463e9025009a10441a3807510ee201c790864b00c101ce7f58fd5110a42c463d90a11fba09fc0fd8ff30112408c0f6838701710136850804d01f201ca03ac56b02c6011c3d48713033a1452020c56b02c631ec24582fd0b0212cc0cd8c7f0946178c042805f18fa18a4317836506c60c941918135082e0c540fc891100f602cc2aa4029801a31ec0048c7319ae0a2463b890d100600a41538c530655))) (q (q (ReplayFast.packedGroup 6 0x13c229853080570bf42ac82db18e2029417281f506ba11a4196853100ae31f437e82c309be353c60280a101ea08b200acc770e5a002400a802b18e201e44f98733189e28cc56f836b155a203c2f4827d046101e60158c71002a002463b872d13e60ebc3998c4f15be0cb42f48d1d014a24c203ac009019500ae01589a280e703c4116402b8bd200243998d1d18ee082400a872d061a156449882db101e0bd403a86fd15be00ac03982e503ea14c434d82b501e203d425588f4805731dc498880f0012021c2ac872d189e0c3413d85e90e66347410480a5014e22d406b897701be31cc138804f0b7a114c01585b480eb31dc498880f00121cb462785e90e663474104832d014a035c4bb882715c101ce05880d712ee263407a807307dd00ae15a8530802b183c2598c77000606d4627801509ee31ea00ac4b30006183c0da802b002a01d417e855113461ccc2f4800904f6021c07280df05d900ae00a800918ee31c4627880f04fa0b744868264802b02b445e860f0966002463b872d0006005405b8733189e00ac68585e9011a06d421a8a6b1362086c05f807901be31cc3e6849d086214645f5889b031601f205bc8bd0c1e12cc63b800318f6131410485e9005610d410d80bf0f9a0ef44d740ad98e222f430784b3001231dc00182090bd206d44d883a3074a1ccc627802b08f629ac0ee8c73043601e406f892b04fa1bdc1168beb1136062c070807d814e0e541ae8266802b000c00a80110746088202ec2e51279013e63b890d0b1900e637e82fd041215e430684bd016e0b940278adb13d227ac50982d9017a0d7c201807d00c60174056803905d903960dd829481c331ec63882d101f9037e10285c681ab226415e4093886e09d4049823e80ef006400f8021047d00d603b803480cb31f41cc806481a3321c0b4837b026103362f482bb136e26b463d82cb05ca08bc24484770706321c28b84190ede0d32064c4770941031e08a8c7305661abc18087c30b9e06240ef40b78c1a05c205ac4f50296062a055c27512422b82051cc730ac201240dc409d819a091a004c7330011026e639827500921ce204ccc771256203c2fe407f9da201fa01fc077007d01be624806e810f00ac35340818502254c130403f911640e401f83f3006901fe6398ebd08c101a650e82f080cf15ac16d89b680c323c44db4057825a015a01ad039204631f443b83d5006a0e4a02bc04506ce021a027c2cd06d900fe81182771116408c63e887707aa0cc4103403982ee00e2013d03908221112006c001001a000c0138001001a31dc0018d0712a600fc04e83bf03220824638860f0a8e30cc63d8701136e02f40008539135a01041bc8454807f13040068953000231dc3968d07000634544db85e9042a31cc1d18a6b0a8e31ec61987010c1e08240b18539101e1ccc1bc807b007e0b743408c710b9a02f40208454807f00044c6837d151e07d2006c001096604cc104805718f6000400687fb147231dc283400d800202d417e8c73000228e45138abd096617a40b3835110c621c41d28009034a0e2402783c3136626d43bd803f131a003202bc001096604cc1048001147227cc07f8c76808f314c04d404198f60174248403f957a077c151810880772af450e880c800331dc396800103e500ce61f831c80031ccc00483b1136e183c4d68c7718a6082463980330002148c01d88aa8067268c0198c7118ee01044984033934631dc629873300122bf401f80330002082445585230c1e31dc4d68c53007626da01fcc731792153a01ec6a501d900ee399800100fe31ec145884905ca122c033800915fa24f40a08bc90aee16240ea859d0a9e097c02340338e660024055902318fa31dc4d68c7b0cb23f547f587331e163c8462980b710b21cc471a80a318e223ac724803f029e222c060830501be127c09e8885068e00cc2a19039208211e40d9829b07e202cc83086a50cf60004104860f007600247a58053007a31c40c7403d818e42c40b78175095a05e42b5840905ca136c156403398ee26b463d8c5300021ccc0048afd00c200044d6823318f626dc064843b00661734070403398ee26b439980010412183c01980090e5a26dc02b803d084601a2030cc7310062ea421780610b9a0342019c0c9087626b463d8001046626dc070902318fa31dc4d68c7b0cb23f547f587331e163c8462980b710b21cc471a80a318e223ac724803f029e222c060830501be127c09e8885068e0004104860f007608cc1008f4b0682071c3b9847903660a6c1f880b320721d741d6867b03b60a344db85cd050a034475f803318ee26b40408c7a806702642bf803304d608dc1b280d481c30b4c1d540d583c624f2064cc7d18ee1ccc62982090c1e0e7c00480c9136a26cc22d8a40819331dc4d68c7b01ed018663d82fb04120182051c733001238d405188a6816f1ccc0048e35049a028e0648ebe8133031c18390b08003268c399893118ee203c000872d00120ec46398c53136e2bf405484510132082430780bd0916080c5e28437131a109204ccc77000224c463880418e66314c0048afd015226dc1d88c730082082430780eb01de134415c404188a20824020406f95ba05f2020c0410e29014e7f590391faa1cc4790886b038602da000c73318ee00246298001076e1cb40298c77000231f43998009136a) (ReplayFast.packedGroup 6 0x26b439d801700ce3fac003903907d2222c1118529016600d401e802b2082009c2a99023095e00140698ebe80573c2c06080af204601ec0e3401780c6000439d8069000e26dc224400f800631c40008c7712621cec00383451345001e02e8000800b418403182f31e423c2c42c8ed106d219540294003979200044d68c7700062bf43998007076e0ec405489b7025e31cc002800104ea31ec629808d041217a416d816316ee1eb4015804d04ae010416981ff05de05a2002c9ad18f631dc0018afd0e66001c00089b7076231cc13a80a90412183c2f482db0f5a00140254007800631dc4078bc9092d000e63b8c5318ee203c4d68c7b00021ccc2f4800313460bec0038209162a183c02740078152016413e80568007268c4d68c7b0006218c63b80630e6617a440789ad0982000404b80170c1e001a001c48b2072418426080010e6617a468e8f4b00be3b4463b880f001e07bc1148feb1e16019c1d9821d0102006c85890a100c63f5432c888b0a5202e401f80890d4a00f40c68003217e43045b784af0aa64104060902308d2343415f806080f71e1403f88d680bf31dc629893118ee26b40008c6b0982017c000890b162a109c047405f8f2e07344db856d101e1ccc10480010bd20b6c68e827d00ee1eb41728045066a1194237805f0aee07942c481e10931016600080dd154a008a02bc2db068a0a92014c09d08e1006e01487330bd20004256801b020e041463b8c53101e1cb428680570126347403d89a305ca164200dc0290e6617a40318001095a31dc629880f0e5a082402b809300f625a427b89a3136e006c3808d1d010e0b94022835b108a016421386f7020602ac1078c72803731dc0008c710916006c01140878e66000400b8086805331dc1048c7b0052024a04bc9b71262314c4d18367008a21141ae8069092a1a6c06d80d90bd2025c0ad8144812f1ccc104807381ea01ca038c9ad18f626dc02289a304b5008e011809680ab008400c872d02561ccc02a8655012d00566398275002a0264080406d8bf2273a033cf2109cd018e00083c4808731f4106839900860772015c1b9038a153c0cf81a10a9600aa02ec023012e1ccc629880f04fa0a92011c9ad002f31ec00b89a300cd005e4018c7b059601744d18361136e1ccc1048c530bd20b6c2b1856701762c5400b8057091616fc046834f05de018c0a280df0142095c12880f301a1005e4db805d002e31c401189a31006314c58980ba8047262c10c89a318f60b6c2b385630e6617a440182cb06c200840118209162a2e0402b806d0c1e1ccc10485e9009e015c04c85670ac631ec165836118a60d74232880d11821bf407482ef069e27944dc892b07ae215c26c87dd0fb606b4150406d9212051457e815b01be24dc12b8251016a0324350834f05de0ccc038806c817731ec16d856d11d9005e4018c7b00ba268c4db801718fa314c16d8c330ada2c54476405d934631ec03389b701760de400b89b7017631ec63e813517060abc01080230dfa017424589b918e21b1c49580bc80cf019c63940bd844a14da05dcc7b1346149c16d401788d2027c2f6801681432c5457e815b0801025e40787330555021e10485e90142021c628807b03e9017663d82fd00b900de639827502ae00da047c20900ad01a655f845f00d10156024827518fa004404f8469041a0bda015c4c90055010e108808f01b2025c2f68055008502de63e83ed018d02d60118021019901962158008802f008c2ae40118022005c03240538e66014a00ec7330225006e00d801c816312c463b406b851e01aa056cba503010206158813a800720bc05680c30102000c187403d800600f2056c003017502ae0018408814f000c2a340a1800611d204cc0031a29025600189c68127000c08540878006054a03ec003074d01e60018a3880eb000c631405780062672027c0030249012e00183a88057000c1cd400f85e6392c00782dc800731dc39985e90006312c0008b0f0e5a013c03a89ad100631ec01589b7136a26cc104843f01561eb416d8bc9094900ae0018001189601d44d68c7b009e063c638805700960d9c096804518ee200c39687330bd226d44db89b304122114015843f065a02ac37e812111ea03c42554075809e31dc3968003031e1ccc2f48c4b000231cc13a8163009215ac13281b9135a26dc63d82091a3a238c1ed82db019e1dec0fa80f1065a1bf46a7404f80062c3c63b8c4b0f2d007600c801d06d900be16184df065100ae0018001056a0f3429840158bd212cc4d08c73033e01d2001c9f30056131463d8733041231dc627801515fe1cb4001800d0c1e1d940178a3d144e2fe43a288d918fa19e433f8c710bda027c04a85cd039615bc6408165042e1d82017cc77005631ec16b8c770e5a00ac0068c7b189e19e43b182e0805700ac00640078412024c003804f18e500ae399820918ee313c00a872d000612cc2f4880f1a3a30741a88c7d13620bf4602802b0132035416e827d016a156416d87ad00320d9c052853106ba0b0c26f80a1039500ae00a80030e6612cc60e8c7d180a17a41a889b1041231dc6278aff0e5a00ac18f865f09ea0d54017834909d61b9433f8c73121e24040d581d9091a104a015cc710e6617a468e820918ee313c00a872d0ab20bf413d82db0056006406b88b50f5a1dfc639827109be)) (q (ReplayFast.packedGroup 5 0x3c2768a1b0fae262c2af8119029611b400a400b800e31dc3968209000601bc0048afd1792002c2e689271246003450e80ad01061234008800718ee002c002800d001202b4491800300de1cb450e8083091a00044da89b3157a00ec4078afd179224c400784ed143601443eb80851316237c0a58309002b0c0427c875e8023006400f8021005a12fc3068456801b0004281400b98ee314c396880f0d022634639820900122bf400089a312620bf4399806b0bd212cc0b1877b009a251c005829318ee314c002872d101e1a044c6820900122bf45e48001134624c417e8003143a2af4007843d09da0c043af83c10039002e63e8429118a0afc00e80c508c6119c2888406800b31dc0028209002d0016002873b0006001c50e8adf0a4100160028c770e5a002c234802300e1002e63987f7121a001c3968c7d157a000c50e80090076002c05689b30116005405b4005800226b463d83190022006c4d68c7b18ee0014407800e800b268c00d89ad18f6000c0038733000231dc396804904ea158401d8209001a11a400283b4801b2f240048003001a1f5c01440118e6631f40088026801f000c003872d007607cc007402994ba0242013c4690085006e003800300aa31da00bcc7d013e0e34000800318fa15242f683e100f90056605885c801f000401c400d8b360022005c00116f9000e11d8c77134600040058015001e31c439d892b12620d4c03c86290c5e20cc480800d0fee09f417e85590966001c39985e9001234746198003014a0b941ae846509ba14c45568139005e2b9c56b8241049d003e0058c710e7624ac006873318e600c400789a2802b1ccc0068c7d002a002c162401598e601b2005c01518f6122c005800109661ccc2f4800d0412347404a807500d618a44d1855905fa0b6c00b81f50f5a035c20a841d04e20f4c125401785fa156439985e91a3a082400480190d3601141b383b509ba01ca00ac001014d002e0e8800d011a1cec495800f00020034639808d132e31ec0058a6b13b1003e0008c730ab61ccc0b1800d04ea12cc2f4809b04ca028c01b80c514d606843a782e705da0b24105853100b600a2005cc73001a058c17f400980021ccc004800b18e600c42598014801731dc396890d000212cc39985e90012002c63887f7041201e449889530c5e18a40c8898f191a317c68e80a70c1e091403a81488017000410483bf00f1001e00089f2800b17b40944003841201da000c7331262151411d84c10e62017c76880031c920bcc0f78f211e16216409e800b058e268c7ea83f10cb2003c830801b216200042f48d1d041231c45e4806304fa01dc1728c771e96) (ReplayFast.packedGroup 2 0x600085030006001c002865518e100160008503000e000463b8005000600244d6872d024e165c14f83f500762f2457e820914d21e6c0714005801a002463b8005001624c462980b10b9a011c4078c8d121a1cb4104800300de2bf45e48001143a2af401980650022))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 9, ReplayFast.get4 done.1 18, ReplayFast.get4 done.1 0] = [0x880080000000000800020000000000800200080100004a0000000000000, 0x880080004000000800020000000000800200080200004a0000000000000, 0x880080008000000800020000000000800200080200004a0000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x880080000000000800020000000000800200080100004a0000000000000, 0x880080004000000800020000000000800200080200004a0000000000000, 0x880080008000000800020000000000800200080200004a0000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 9
  · exact hg 18
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x880080000000000800020000000000800200080100004a0000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x880080000000000800020000000000800200080100004a0000000000000 (by simp)
  refine peel_all [53, 55, 58, 76, 87, 101, 115, 157, 175, 219, 231, 235] 0x880080000000000800020000000000800200080100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x880080004000000800020000000000800200080200004a0000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x880080004000000800020000000000800200080200004a0000000000000 (by simp)
  refine peel_all [53, 55, 58, 77, 87, 101, 115, 157, 175, 202, 219, 231, 235] 0x880080004000000800020000000000800200080200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x880080008000000800020000000000800200080200004a0000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x880080008000000800020000000000800200080200004a0000000000000 (by simp)
  refine peel_all [53, 55, 58, 77, 87, 101, 115, 157, 175, 203, 219, 231, 235] 0x880080008000000800020000000000800200080200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 (by simp only [e0, iff_true, iff_false])
