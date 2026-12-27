import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x5b036)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd219c32863)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe35bf37c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10e18d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12681c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x112a23)) (.fork (leaf 0x14227c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x129822)) (leaf 0x1111c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca31452865)) (.fork (leaf 0x15a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbdd742e6)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a432829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11f80e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e434859) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4d62234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12a8a4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c678cb)) (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbbd702de)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b45582d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21c434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be36c4f89b)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdfdb824c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd259d338)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1be36c6785f)) (.fork (leaf 0x18622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x10218428821) (leaf 0xea5cd252)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdcdb224a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043f861) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c7250)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b435863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc758723e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846f8a1)) (.fork (leaf 0x19226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee5d5254)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x6604c)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239462865)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb9d6c236)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea35462895)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe3dc037e)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x15222414809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b724c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43584d) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xba15426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd1d9c244)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe95cb252)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346584d)) (.fork (leaf 0xd219c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227448821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d88a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2b45282d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1941a825)) (.fork (leaf 0x1d22e454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be36c678cb)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e42c839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12781e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd55a3246)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5d64234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbcd722e2)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437851) (leaf 0x1338b6))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12589a)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x107151) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10a177) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x123816)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeb5cf252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x1101a1) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1722dc4c897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122814)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe7dc8250)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x11218f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc7d8830e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124818)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x11e23445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb956b236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2c4568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x120890)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba354668c5)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdedb624c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd159b244)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb155b2b4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1298a2)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11d80a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb035e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22c454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21e434829) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a473869)) (.fork (leaf 0x15e23c4580f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe0dba372)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd4da2246)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619431843) (leaf 0xecdd2254)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1a433847) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbc5712e0)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12581a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3d877) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de39c678c7)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x128820)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d4568a5)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdfdb836e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeadce252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12620c09803)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdcdb2362)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcf597242)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e871) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe75c738c)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61b43584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc758730c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe24e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd65a5348)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xca58d240)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3946a8c5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe45c124e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c4e89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdf5b736c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xda19426845)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x10f195) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe9dcc252)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1a433827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbf57723a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdc5b1360)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x620bc1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f871) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1de3ac678cb)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61b435863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a473869)) (.fork (leaf 0x15e27c4780f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc6d8623e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac568ab)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12789e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd5da4246)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1101df)) (.fork (leaf 0x15226444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeddd4254)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdb5af24a)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1a233c668cb)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a432849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c72869)) (.fork (leaf 0x13e23c4580f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123896)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4561234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e25c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12a824)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b3364)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b435865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122894)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220438861) (leaf 0x1378be))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe7dc838e)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc8589310)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe35bf24e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124898)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x5602c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b826)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27d40285069915a2b54458506793a641963eb8918a0c70f6c089506190f2237c455505f8d8e2a5c362505d8b5a1d5a82dc33d1fe9416631b86c4a0af281c23f9055853a0bea829c11713f9414668b8d19209f1f6414f8a06a09b33e48018cfaa0971c9439387290e563fec4308863142d4126500825b0c821c6a823c9fd02263b3c08c5045833a1a9a821ca0505da3b6417a504192fa248a81fcb5d16be3df62b1809f1411407e2bb8a00a0332f848008be2a0372ffc3218c00a0532fbc5298bf0a04b306c60e9021830619844ff501d981a4024607502b8b420384501503b979a2f2c5258ba09ef72ed407d8bb6a07b40f45e38bb5176e40c481e9035204e2f1c7bd8b77170e2e6481e902720662f1c7bd8bc9175a2ebc5d08b95170a40ec5ba50319716291c5c64f7b976e2ed45b68a4116dd40f681e8f7b204e2e2481a8b7b20622dac8168b5b2056407481090252052406c80c8ea31d422baa80cd01915f1406e80d8b06a05340a45885025a04a2c7a810d021165d407680e8b3ea05740ac5a64f7ba04e40d4819902d205e2e745cf8b8b171a2e1c5bb8b7916da2dbc5b38b55168e3dec811901f164e2ca45918b171efa2c527bdcb3716622ccc0808f7aa07b409c81a903317622ecc5d0903917322e1c5bc903b96ca2d7451d8b5ea0732e845c58a43171940de81b8b131ffa2c5281bd01f162d3dee2f489fca04f2df48038b7ea06b40cc8188b68a06740cc81a90272046407c59c8b3b16662c9c5948b23162e3dec58a5035a05e2d22819d02d16ad40c6818902f20562d2a818d02d16b140be5a09005168540b65a78fff16a140ae80e902716794076810901d165940868129021163940968149025161d40a6814902b1d423a7c574502ba0322bda814d01b1609409e80e902316554076810901d1635408681290211619409681290271d3e3a745735027a0322bd2812d01b1605408e80e901f16314076810901d1615408681090231d3a3a6c5725023a0322bca810d01b1601407e80e8b09203e408474c8e9715c1408680c8aeea03f406c57e501da03a407c74d8e9915c5407e80c8af0a03b2bfc80dc9f915f540664fa8aeca02f0024545800aa02b0024544800aa0270024543800aa0230024542800aa01f002453f800aa01b0024531800aa01700145138006a01300145128006a00f00145118006a00b00145108006a007000450f8002a003000450e80029fff000450d80029ffb000450c80029ff727ec4fb8a129ff327e44fa8a109fef27dc4fd8a0e9feb27d44fc8a0c9fe727c40054ff193d2002a7f7c9e700153fb64f2800a9fd7278c0054fe99336002a7f3c99900153f964cb800a9fc726540054fe191f2002a7efc7f1000d3f763f780069fb71fb40034fd98fd6001a7ebc7e9000d3f563f380069fa71f940034fd18fc6001a7e7c7a900053f363d380029f971e940014fc98f46000a7e3c7a100053f163cf80029f871e6c0054fc18f32002a7dfc655000d3ef632980069f7719440034fb98c9e001a7dbc64d000d3ed632580069f6719240034fb18c8e001a7d7c645000d3eb631080029f57187c0014fa98b12001a7d3c587000d3e962c280069f47160c0034fa18b02001a7cfc57f000d3e762be80069f3715ec0034f998af2001a7cbc55300053e562a880029f2715340034f918a96001a7c7c549000d3e362a380069f1715140034f898a86001a7c3c541000d3e1629f80069f0714140014f818a06000a7bfc50100053df627f80029ef713f40014f79800e13ec0024f77800e13e40024f75800e13dc0024f73800e13d40024f71800e13cc0024f6f800e13c40024f6d800613bc0004f6b800613b40004f69800613ac0004f67800613a40004f658006139c0004f63800613940004f618012138c0054f5f801213840054f5d8012137c0054f5b801213740054f598012136c0054f57801213640054f558012135c0054f53801213540054f5189a200227a7c4cf00113d3626680089e97132c0044f49896a00227a3c4b300113d1625880089e8712bc0044f41891e002279fc48d00113cf61f480089e770f9c0044f3987ca002279bc2b100093cd615780049e670ab40024f3185560012797c2a900093cb615380049e570a940024f2985460012793c2a100093c9613780009e4709b40004f2184d6000278fc26700113c7613280089e37098c0044f1984c2002278bc16d00093c560b580049e2705a40024f1182ce0012787c16500093c360b180049e1705840024f0982be0012783c15d00093c160ad80049e0704fc0004f01827a000277fc0c100093bf605f80049df702f40024ef98176001277bc0b900093bd605b80049de702d40024ef181660012777c0b100093bb605780049dd702240004ee9810e0002773c08500013b9604180009dc702040004ee180fe000276fc07b00093b7603c80049db701dc0024ed980ea001276bc07300093b5603880049da701bc0024ed180da0012767c06b00093b3603480049d9700c40004ec9805e0002763c02d00013b1601580009d8700a40004ec1804e000275fc02500013af60028023000d3aee0028021000d3ae6002801f000d3ade002801d000d3ad6002801b000d3ace0028019000d3ac6000801700053abe000801500053ab6000801300053aae000801100053aa6000800f00053a9e000800d0005) (ReplayFast.packedGroup 6 0x19648b58a0522e617f436291591f42182430586d11ff645ec4b79144a2db44048b69140a28b44fc8a2517ba2f6460c48f5013a02639e28c3d0131ced45768ae8a089f5724a44938a169f7323cc1ee8a06a2f300dc4ff8039140a25948bc51898b26175286bc6590c7a435a89fc9cf1396285a8bcd1611d863b048bc87850f2e45fa8bcc03713fe45e432f9161203e042c8b78039140a00ec8b986a1227e1ffc4a651858ffe207a8bcd16f22c200dc01a80391db200ec7618ec51d7e3b048028ffd141645e48c287852311461680f810b22e646148898fb9224545e680f810b22d645e45038fab06ca0c048b384850b26461c48f91831ff63e848bb51898f2e45fa8bbd1770bf9461e3208a00a30b44bc8b99180a30728147ed8fdd103946064ff86ab0d621a8282ec7610cb61e148af905d10fe44da7d5d01f22d627fc502917b1ff63e847d1855722fa45fc3cb917322263eac7fb8fc51f96207a7d5cfab224545fe501822d14c23fba8bec7610b2217528bdca051fa23f4c40e5179a2d21e2c500516b8b7e17248b59177952617fa89ec9ff0ec244f28bac9d50c7224628b9c5bd0b8e17f28b8ca05217a1fdc410513d8cd2450e4ff86a11f6e1a7a7ddcfbb13fd45ae2df85c90bf93ebe7d789fea2df458401b89ff007228148b78035007600e4502803713fe45848b58a0b1d863b047fe91431416443489e516fa20245048b6c3d1140d44b689d912d140545ae8b0810b203e00dc4ff8039140a00d401d8ec31d8244344638a03222a1ddc116879722d2281c1e89140a2d323cc29a912ea2cf281c23f8300a26b44d450051658b1a15527ddcfbd1f761a728b1ca0709060c028b0ca3f13f9457e2cf88b0a2bb0d3c5348350a2b7261c4a5515993fe1b2c31286a6a2af1b3436251558d9a1b4450b51539c3e109471051519cc61284732514f90922a5c423514d940a207c567881ca02739cc8098e74a2971afc34186bca293190448c51478f1644d2897d12f13f9450e7fe8ebf006a00ec01b8039140a450c50189ff1db240147628ea9098a44ec50388c70b2623b488a88af116217643fd88810c0a3fdc1b2830108fe120c242863d0f2e196436286cb0d163fec86589a1228b24647eb8920a28744344ff4faf9f5e3ec434e5141918e164c4769132a27f27f435786ad225d44f6501901f098a231c2c988ed222a22bc45887770ff622041198a011fee07743c5863b13aa1c62880c9650cbe440289dc4c5118e1fd4890513992ca1fdc4a8512d93fa14d489651378dfe1bf47fb513593aa190438c51338ffe22ba87dc87d21f544c6502885112d62082897c5f7154617e2896c9fd0f0a16442fb4feb9402448c38c8feb2257274450b51298df61be47fb510393fe28144109103105e20c4342868b0d81449e2628a030ec243fe32d90fea24b1fd488250f98cbe254a87dc87b1fed442e01c8a05118e280401b89ff1daa00ec75f8ec10fea448408b878f04aa442c87d882121f21a14345905ea217448c01c8a050fea00d4463803713fe00ec2e88fa512ca2814410910b2225448e500872315821c6a890c593223f239c457511d8d7a2acc35f511b9402281c82b90ef05fe413c4c889d5123144664278851142d445e50089d5131a1c6437d86f91fee1f4c48c51158ba62a8c2e8511393fe1a7c559869ca22310045348402a21f281c4208acf107d44363b090e2a2173ee485e5109845a280a7f7c2291405440e505863513fe2814410884f10a242f4881876b0eea16e450b89cd0e7226b47f7858aa20f220437d85990aa9441643c88df1169440e4ff869f0d521a72880c9870fee252a87dc6870d1e417a87cd0f921f543fe37a8754a1fb280437a89d50e3143e641790f8a1f728047fe8ea9115e22d42cc887f1fee1be432c8622a1f328047fe8ea921f21af441888af116a166443f8ff70df2188a87cc65915661afc41888af116a166487bc87f1fed43d650390ef14da0bfa879c7ff129543c6503899105fd43be1818a06a1db1bd450550eba02612da874ca0304aa08ca873c233140543864ff87610cd24382872c7b3103d438e463859f0ba543864ff851712ca1a7a86fc2bb056a3fd286ec3fd080a3c442108ff8a16f0b1485b50db9382282286cca0113ae1c6286bd0010dde18a431150d593822692869c63f1fed434631e86bca19f400431486650c4543361bc83751ff1432e32c90b4a19326ec4b789eea18f405c4c589cf13e5431650589b5139642fa861c8431596211a860c9c1138a0d2a85fc9ab141542f6429884d1ff542ee4e98a0aa17323644708a16a16f0afc7fa50b58c7a188a859c6c7155e1b02858c11f02423fe2857c845140d42b619c83371fe942ae184830f1ff142a674a8ea4a09b413468250a7a09a340a852d04d1a01428e8268cfea143413467e501da03a306284fd01d182d427680e8c14a13740746095099a03a304280dd01b1815425e80d8c08a12b406c6035093a0363012848d01b1805406680c8beca11f40645f5508da0322fa2845d01917cd422680c8be4a10f40f45ee5085a04e2e1a841d027170942068138b82a0ff409c5c0507da0662d92816d02d16a941ee8168b52a05f40bc5a35023a05e2d1281bcb37206e408c5945079a06e2c9283bc9fb0fb541d64fb87c2a0e727dc2b2507193f614ea837c9f70a3d41b64fc80aaa0d7)) (q (ReplayFast.packedGroup 6 0x3d4630b8619142d43de44090f6a1ff280c33186fd0e9d45868b08a0aa2031fec7fb5161806e27fc01c8a051db23b1475f9161220200dc4ff90ff233a3afc8b08f510072281476c8ec52276281c22282fea203440450382ff12ca197c4c4894e9fd7280432089d51231449e43f91269f9f28147e491278ff622b28ceca030ec246728c5c593116d43fe01b89ff007228144b28ec11d7e3b548b0803713fe3d448b48a01231e43fc82e901f0072281401d8eb31ffa3a9c8c59127118e3f3c3fa88211fd646c4472882f1062452c31a863b217a46b47fb887f20d216f488151b19fd600dc4ff8f5113fa3b0475f8ed522c245a4500918f2316449c01c8a051f9e1fd446390ff203e00ec7fe88b5236222bc7e485bd1fee18ec885511b8b32220445651519cc639948a889c31411456639a872f142d3fae7fe8ebf1d8a3b6401c91611d823b548b4901f1402463c01b918b1f9e3fac01d9159140a27fc4638a070fea208441790f8a2b300d401b89ff1ea23b0475f8ed522c245a4500918f203e00e476c803b200a3b147fe912722b23fac88d5159940a231c50387f5116a46c48ac91b49f9f3afc8b08a011db23b1488d518b9d7e458401b89ff0072281476c8ec522f6281c87790f505fe0a7c4c4918aa237190488d4feba22e46fe23f91bea1ff280c3b090fea2c300dc4ff8039140a25948b0516d8d8a2a4c361514f94061e0c37a8752a2b3280431d89ff0cb2281c5029159235642f47fd88251fa2453a7ccc7610e9d4676501865b0b221e143a85161a2c200e4502919d22c23d4401c8a05072e45aa8ced19d140d460624f834aa27325f489c516193fa45841ed8a06a2c33ff401d8039006e3d444ff8a0522f6458436591811f32281426288c711d21fd445a91b123693e6650187611f31458601c8a05006e27fc7fe8ec11d7e00ec76a80351ea245848b6917b13fa0474500878f224e231c47487f52262208445a91b1109e42f47e48ff72252196431d905f0d9a46ac3ba8feb22562a743904f998cb61a828d5d1ab22463e647cd85d0a2db27fc8b68a009ea33d44505518d8abe28228e4c7fd103d3d4675f8f511d8a3b648e490f5130e3afc7628ed91ea2472487a8ec1006e27fc76a918d22d214d4500878b1f9e1b2c31a865f0d913f3e7608ebf1daa46347a891691d8a3b648e490f50a6a00e4502803713fe2594500878b006a231c01d8fcf22e216f447387f5232e43c28b8c035006e27fc7608ebf1d8a00ec76c80391ea23b548c69169239243d45028965118e45c430285930bb143c685e8820a3933d4476c8ec51d7e47244c690f0a3933ff47608ebf1daa46347a891692366280432089d50f1600dc4ff8ed9200a3b1475489191242413c7eb90ef222e1f4c2b58ff722523fec31290caa38f0bfc50351c598aa31aa8e1c6090c1644fa8e0c8e7116d46fe14e8306a37b178c2f585d8a37715ac38f51a38c7e468a8dcc7b3111d3f3e50288c71f9d45a608d89fc9ea33d4450551b7912228228dacfc91fed3f3e50287f50b2620842ea860521793f265028fc91f9e207a7a8d18d006e27fc01c8a051daa00ec75f8ec11ffa28047a891b51f7225948c091b7140a25943c58fb90a6a45ac1e883d522d2231c2b8914d1fee3f144c3910ea36f281c1e888c70b2644ca8daca010c6a27fc36589fd22da04741ed878f140e197c82f51b394021e2c2b886fb226946c62cc8881116546064ff86cb0cb218943514f51806e27fc01c8a0500763d447dc9181140e0f444638593226546be3e48ffaa23318ec38c518194021e2c502916b07aa45a4463856b12ca45c27a8c03713fe00e45028965006e3b0c76a8ec11d7e00d401d918d140227f408e878f1ea200e450289ff1ffa0f6c1ea83e1140e231c3fa91311042213c85e9179140646047ce85691f363e642e8876b0eee1dd4115912b03ba1c8431d8ff710fe268a8c0ca031ffa3b047618035007600e4502803713fe281c46387f51042213c8988a011d4e46b48c0876b0eee1dd4895822b03ba1c7c39c8a17132644628c0ca07229a281450091ab2246460431d8ff71f8a261c887512b939a44aa8d6c557220d46ae7d28fa30ba145e64639178a35308ac501516d93fa467c08e825f14061d8437a916ca23328143fa89f32231469e50089d50c721c847df91a2a34b182436f879ca34727548d0c91d1596248288cd119104146762c9919ca33f27f412a811ca33b3ee41e888c72265466e331862b0c45466672790111ca145ae463916aa32f3e647d08602a32b36bc1bd8db0a327387c710893912763fea8c8c11d13f9463e3c5878f20a5445e88b8a00a31b3b148b08ed91d7e463401c8a05006e27fc4b28037007228144ff87f5130e43e28c6ca0721de43d417f8991209e282c8c5ca010c82275448c51178c82445a80fc0a9203e27f28a2cd8b1b3545ee32f89870fee252a8b9cde9201e37aa8b3c98712a5461e7379186a0bb27f412a81169f2b1c8c500512d8fa6247a7d7cfbb1f5e247a8b5c7f5224145b6501859f0ea545e62cf87f5115d45be503848305fd458601b80391db200ec7628ebf200a3ff48b0916f1f7245e450589ff140a45b480f810b1f7245ac4ff8a05225a3e543b087850b22196c82e84c50ea13e565038a03098a164c458887f06ca3e547fb91630602459c24291730f1628028b9c63d13fe) (q (ReplayFast.packedGroup 6 0x69c4ff531fa002188a98ed00d04d14c6e17e8a06a6330bd4502531785e6281298ac2ef14094c4e35189fea6231a944ff530f903a2812986c81f14094c2e80a89eea613208c5025307860a281a982c2fb140d4c0e4d38a0aa60326ac50552ffa02e27ca97ec9a314154bee3aa8a02a5f326b450552f79352282a97ac9a514154bce08a89fca5e3044c4fe52ef845e280a976c23114054bae2fe89fca5d33ffc2aa52e78c0227f2972c5f713f94b8e2ff89fca5c317ec4fe52df8ea2280a96ec74d140540c680b84d2a4cf2b4441152bd809a012c502851d13fd423684692bd17aa40ec5e58bcd17ae18344fe8bb717762e949338b8b20562e32816cb8b0b622e3295ed2bd205a2edc5da9031205a2ed495e92dd24ce2e9c5c7907f248e40fc83d902324c641e45908a2d164540c65d08ba52062499a96ecb8b019a2e3296dcccf23de333296cca030e9e2ae43a952d794061d8487f52d5834227fa969c8c10b3e41a2968c2cb05a23fd2967ca0b13aa1bd490452cd81ba03647fa517d8a2e45f2965cc4f0da63142964c32f219a0d52963c3f51fe94b1608c89fc9f631b2c82c50b3a1663ec43678ffaa58725fc960c94f15a6251a931d263166940b68168bbea2a3454473452bfa2a2399a95ed02d178140fe81f8b60a48f491c5b852bb90422812957c0e303b64aba95cc95512b644aa95bc1f514aa07e295ace451302391a959c14f1e2e07da958cd6d062235ba957cfff0672490a956cca10e5a328a955cdaf113236c2954cca10e66328a953c8e313f94a964639127115a20047fb52a38a362092950c53512f21af294fc813059a22b294ec6dd03ae3fec8058ff8a537337c9368cdca53335b442a8d6ea52f1c64500529585e22812949c7850e994a46801833124554a3e2d6874ca51b12144c78a06a517281417a8a2b05e14a26141834aa50f2824866928594120cbc1d68352a50726ec4da8a16a50327044e28a0905060ff293fca07056e0f5c902527d930e479c4a3527b8506127c1fe52799406060411d8230a1b328042ba90d8a4ef120c0bb8456a4eb200c939c50f103d49c6332866d1fed49be4f58520a4db1e24501825b14021e4c4fe526b9406090c8d452698aea17da81bc6410d79421e0c091a89ef725fc86850398602281a813c67d0cfe3fda81acffd0a0d40ce33c86711fed40f620f9110a107280431c87270e39451e8a38a00a10b21c44368ff6a03327f48298a3f0239406e1bb8373142940766b683211add40a64578ad9115549969329029203a406c8478bfd20324214841903d206640d48138bdd17962f7c5c590391ef62e345e685b516bd3dee5b28b791ef62e345c58bcd17962db45b780f90bbe27f27bdcb8716ea2e145cd8bad1ef62f0a841d083172a421c81d8ba8a10b421c81d9085175a2f1481e8bdea05340946135265987630e49328c29205230aa932d08f17f2425c84f902fa04a3092847d08f205e40b45e29265210a2eba817cbdb205a2efc5da8bb717b22f345268bcaa05b49945d58ba92072499e8408b90a4cb42048418b96a10342049329267205a40bc9319036a4cf40fc5b15265a48e2dca931d26313fa2ccc29b8b30a4c72cc48d88b32a4c333ac8068ceca4bf34948058d26a4bb34cc4098d34a4b7496c4fe8ddf07c2377292dcddd1f72377a92cce3b236a38f28a8d151141541f674290151d0d495e74690171d1d42168418b9b210a491c81a8b76a107420c92b903f20f9495e9238b74a04b306c8128a030d02307292ac09b11822822929d0f71fee2014455525187da4372927ca010c821e04390524d9942082c651524b941644a4924d0f71345491e5b6901f16dd49165e58bcd0c2a184c7fd50fd940219043c090fca4870254045524194120cc413b8352a47f33341208ccea47b142c2e9523b9416268c4568801225148e65028801118e143440f5237941626ac4d6887f225148d650285172467231c8a65231a00e3fe2917ca05118e281428b87fb103d48b650589bf0dd626aa915c295059609c2914ca0b10de47ca913c80b2241489676080e6a4471ca439390bca443400c15e827904e1487e4a78ad71291487649c8922a31b0edc1d6918d0bad486e2c7850b0a0d486643b855b0aa9485e2c6858f1fed485650089fd0ad617e47d2871ea42743447fb52118d823ec47c98ffaa41f28249078adb111d483e4448a089f631af47d886c0a41b0ca41918ff8a4171e2c31d86bca413282c4d18adb1355416e19d905aa40f252455d8950a40b281c8558ff900b643d2901ca0b13a6268a900c9ff030211a40d151ff8d4227fa8feca0707b647ee03082faa3f340843358a02a3ef27f42fd91d523eb181c7fd51f1940a0bd4821840507fa3cd48f851f3937a26b28f8cf111ff147be3b2824d13fd47b67948ff8a3d7116c2328a14a3d327fc0bb89ff029606ec0d351e7900e20347fb51e588c60fcc1fe51e387de0ffc8f0c42108463fe28efc0cf01a23fd28eec45d08ce28528edca0706020c145198fb913f9476642f88651ff53d268058f491e8e0aca8ebca09111a2b1c44751d593fa17ec7cd85f6a3a742ac17751d1911628228e7c96512d20a0c17651cd9c3e24bc71051cb913622747fd5197a15643ba8b8c1f3146e07da8dac47512ce2812885c14d2221440e211814d0801452e46d88e5142d46c60338539140d) (ReplayFast.packedGroup 6 0x4b52a11c1bb037e3fe2a10c09d26d1507e06f83d507495076502828308e64cdaa0dc66912ca487aa0cc24d0476453aa0bc9ff008e06fc991541593fe0924a09c14525a9504650589bd25e9503e01f81912669503616982d51fe9502e3e89366a81320444555407a80e230c1e28a08a80f232450254059f9a2462a01c2870f822812a00cdb91b7646546d18d8d1b254ffe50186730b664b72864c85f0622281280ac8c5202a1dbc86453fd9c0238529fdce011c2140fe6fb8dd5207d4fe66d98dc2a7ef36446d253f59b2236829f9cd711b09497692e8d5ca7e3351c6ae525f9a8e358a930d26124bd4fbe6538cbca74b329c66153a3a74632429d6cc7b1921428e63d8c96a11342246355025a04a311a850cc2f188d42768128c40a75730bc620529ba0a24a6c6b95051a4ba41446af525da4ba4eac84e90a11a1d497692e8d48a7574eac85193ad19a94eae9d493ab197d4ea69d393a919514e9e9d193a719254e8e9d193a518f94e8e84493a318d94226848908918ad424681290911885409684c9025186146967548ea71ffa018486f8032a01b1dac80691a4a7db3ee447a529d8db2074494e51ad9ffe15a48d6519ba0021bf48cd53eb93c21f829f4c9ed11ed4f9e4f687dea7cb27b430e53e393d627228a8c9eb0f8941f61f180aca4b3122c1965081898e014a847d08f2101491e8478bbb248e49645e95099a11e426483e8bbca33346648a853b3a3324eca9d7d3af27654f8670d8e2ca7bf387471553dd9c3638aa9edcdfd1c194f666fe8e0aa7af373481153d59b5a36fa9e9cdab1b7d4f466d68dbca79f36ac6de53cd9b1636729e5cd691af94f266b58d7ca78f35ac6bf53c5a116354a826ccc920994f0e665904ca783327465953bf993e32d29decc73190d4eee63a8c88a4cb499463153b9a4ca3182840cbbb2131423e84790811725423e5c78ba6a15339f4854508d9cf642a284bce7d1d01427e73d8e80a76f4edc625502fa76e3122932d3b724ca313284dd09b18654ede9db902f213e425c846908f17f54ede84d8c36a76b426c61a50a99cfe42a2809ce71202545467309150a767397c8a852bf9cba4afa9d8ce5b257d466671c9198a75f38dc8cc52639c6a498a92dce3324c541e67189078a047376c811507b9bb241ea8b9cdd722e6496c6f15173a2e637ba94dcd5b20a349746a2508b9a2a422a849cd13212542566889094a4bf343484e525da142497492f8d0b20a2346a92fd25f1a51497692e8d36a09b336c82650a799b2429a852ccd72149498666990a2a1434eb4850926119a24a6c6705261a4c233ba9d6ccbb275732949d4cc8f274f31e49d2cc692747314c844cc3f21234094616509997a2491a812d259204a42648488bf3179e4222812d025183d49665dc907d971e2e8a83fcb2320fd495e590907ea15342a492b907d1d15495e92b8e92a15342a492c907d1d11496692b8e90a333466472692591c8546668cc8e56a4c7498c72592591c81498e8cc8e54a0f341e472492591c7d41e68cc8e52a047408c92d8de6a04745cc6f9507ba0f6496c6f2507ba2e637c281fd03f24b6378281fd1731bd9422e845903f20a2348a81fd25f1a61422e92e8d3ea127424c84590511a41422e92f8d2ea127497469e5095a12a424c8288d1ea127497c6965095a4ba34ea84ed09d212a414468e5095a4be34aa84ed25d1a714136826909d253633a284ed26119ed429e853909d2536339a84ed26119e94296852909d2536339284ed26119e5428e851909d2536338a84ed26119e1426e84d909d211a2fdc84a509ba04a308a923d2472136424c8458bf4a48f4094610507fa0fe491c81f907b204641e493153a18c5a1bbc98f4fb99f720f844fe51eda006281417a904323da09c290dd27123ce3fdc296921aa47b08f411d8241247a27fa9cfc23b02a207da90ec7cd24394e7680188050fa61eaa9cdca03030249aa9cccfff0122022a9cbca030f0a4a3a915d00324554e5680083f1028e0502940c9bf250148667ff9218a7273ff490d510b8846442a8f9d1f314154e46801827907de09c29c7d001030e05640a05017a02e27ca8b2cfff22c9441e7ff9106a0830a6414a829b2082281a9c6c2c105720b1c8308a06a307282c4df89a4a16b400485a50cba002432a933cfdb140a3f749339182a7170db4537836ea487035c7ff80a70666076c921538986e228fc1b553878baa2a6c2ed5385915a2aa445a5383940646a452d822ea7030ecc80a8465097213229bfd0090846055c0dd814d02dd4df64ff81a3149e06929bdc795202e264c47889f2a6f31d445015377a00e030a9bac72114014dce38e8a00a6e31c7c500536f8e3628029b6d00d0f394dae35389fea6d30d2c5045367a0061eaa808d01113394d9641f8a06a6c7405426453618ea6280a9afc74f14054d76803858aa6b7223c50450c791ca431a836d01f20d94d668018270a6af40142a75355a01e23ea9a9c82714094d464128a04a187430c503534f9092281a9a6c841140d4d2e4218a06a69340040a05347869228229a2c34d14114d0e1a78a08a6830d4c504533fa01e0faa99ec35114114cee8048656a6733ffc045533785da281299acffd00654cce1758a04a663402c159532fa01205ba996d01109214cae0d489fea653068c4ff5327a00a01f2992c19f13fd4c8e0d289fea643)))) (q (q (ReplayFast.packedGroup 6 0x281c6bc8d7b2b5f4ac46b095ad9a82352aad5cd751aee4ac46a093f0ab4b404c9d891872b4956a64be89190fa656a281dc7830de640eaad4cfe924cb409c4a34fe98fe61fe47fb54c792ca531a7f1cfe31fd22482ad1cfb911ce4c12817c95d12a14ee683f93b9205e30f492b95a324c940be8179264a4af5444614507f97de054c5f854eba9d641fc28c9256a9d727fca75907f0a36495aa75ca0524ae013c83f54e9a9d253ac50455a79ba6550c6e855a59d0642a2ad1d09b276d56862d3857125d1567e50180c904aa53baaceca0b13aa42faacdc1812b3311fc22b55978b5614aca325595a59630aaac9c9ff007a118cac8c15125a9563e31a86d90d89563602c91612669562e1de83c7142950c60dd9430ab130f2c1d250d393fa28042b59215252e14b48695587aa2652047fc5585a03e15d41b5558393aa26baac0cff7206655f2abfcfb911c60dc2abec5ab0a5640d2abdc7ad0f924d9a7ebcfd7124155e602f806313fa239c503557787620e92abac5a70b563fda867cff70c7e433aab9c0612ae300f499a556fa5d63e14972556d9416275c97b556b93ae12a41b8556995321752ab3c6090c16285aab2c9fd0c0a15ac97355638ac24742ab0ca0712fa27543e689231fba4d3aaafc9fd1ff6149c8fb555d940e261c29a90332421556e4fe86050ad64baaaacd16100ae4cd2aabc48108ad54be50089d512fa18e4a978920a62725749895555940a4d449a9851b236a4b528b2c57122c9405e4e89016aaa7259487c555194060634aa7c25522fd553623991b513fe49c44a5554584f65512aa5ca07130e14d49b24fd9a5763f6498655498a36145c99a954782fe27faa6bcff7206618bca6b5545852e4d62aa1d54311ae0f14502554391a628227c6c04126693e467c88f8d0ba155064fe8575225d533e05194ce9faf3f5c48c553f9406090c0c09108aa7b09544fe553b8d9618d436355399e2a3fe282fc6cb0c6a417aa9bca05217a3fec3de9352aa6754cc500553593aa39b2a99c9d529b5537ea6f9352aa630c5c7fc552f9f7e4dd2a96c6cb1ff554ae36686c0aa53389c71491531c1e384aa93c7af26cd540e04e9502aa4b328439b8ca2aa4752fc252841aaa434b2c62c551f88de547a875d4bf092643aaa8fc49926c5491e2b59122a377364c6d18db4a447280485e9223237540ee2b89296a11f423c81d9246aa3b0264a11551b85860af4a7855199aea352c6b05517989e1b84628551593fe05cca865513941202641bc915caa23313c0e18c50aa1f36bc1c38db0aa1b27fc7fc94230086520aa59ca0710a652ca7dec63712423ef4362531392ca46d4a7d89fea98b5314989550ba13e4232a71d0370c82538aa84cc4f0dba3142a83cc7718fd54167ce8ffaaa0705440f85501a4e2539aa7fcca10e76328a8e5cdaf239636c2a7ec1351ff153ee0a884029f674dc47d99296a02f260c80b54f992ca2522a7bc7b326cd53d61298259297d53ce16782c91fe953c60ec81db1fe953be501824302e644228bdc96522f553b662786d918a153ae68382891a1153a668394031a1152fe20f94bea9cf189498f54e58c8225fc81b94e39f0e1b12a70ca071f720f54861852713f9534e39294d2a9bf2a449a854dd8a6a27f2a6dca010e4e5232a6cd31f1fed5356a6a89fca9af3fdc313931ea9ab095497854d38e56285aa68cda71b71533e0469338a99b280c12a818d1fdd532e50390bd1ff61f2c9a754c992b2258c50b54c7a4e22522a59d4b3140d531655591fea98725fc81b54c1930a4bfaa5fc41d142952f63948ffaa977095c50a54b992ca197c4bf894aa96f196432e8ff6a96752cc5648a070a52261c85754b592ca4aec5619308a967281c2948987269552c62878ff6a937281428992bb29363e4454c85d8a95f156497454ad94063fbc52c92ee9f27145495d8f9323fd52ae7df8fb526e952a63df94a7a61a3e349a954a58a26181c2ec54a393fa18142b692eaa943118c93b549f940a145c4b6930ca93b2804320857513ba4a5aa42c7612909526e7c88f8d0ba95146a288a00a31b0ed4302918ca9331d74a348756a92f500c1428a08a92b1ee49ce5493940a11a40249336a9233fdca389034a91f12a497e548d8c724dd2a45d01f2245522680f80a725c9521e4ab8950a90b196c3ab548393fe4ca4528932aa90328241408375268151fe37f946928ca44daa3ec193032a416aa3dd2dd156a4d82a3cc56b0c0a180aa3bc50d206951d68f7823b26c151ce82190cca8e319cc3378ff6a8df05f47fa546d87aa032c1d2546b92f21b443605211a6ca4d2c7e99210a8d3199c3318ff6a8cf15ac398936ea8cb143c81a546387e20fbc7fa546182b24d22a2fc1712691517633a8987128d516e80490cca8b3157c30285d6a8af3fec85e87cd269d51563da9366a8a719a43ab54518ad61ca4a27cf9515624dc2a26c1c503924332a25c92b125a3fea7ccc18d02ee27fc8fc8f98a89327fc0df804726f9511e51e933ca88b128497a54438cd2257c4a954418f6e4e72963c3f3258d50fe4ea8a00a87b2824a14942301324572a1dc15108e60a0c93d943995020feaa1bc27726b150d601e80d302ea4cd2a19c29926b150c60a69320a85f1e0c500542d940a0104a0e542b84f64d62a14c1bb037e4332a13c17302f24b72a12c9ff08e60544992d32514ae) (ReplayFast.packedGroup 6 0x5c8e7768ef103e9510e4be9442ae4336d4b8fd6091b8a45ca94fc7612e1d5b3e15c96cf253d5c76094860d13f95c6e4fe806520b93bee77a8efb03e95c662eb8a8d0bb154b6367952cae2f1e0c3ab5715a80e23044638a09268e0a0c502523f9d7e45a296dd2db247e280ab89cbcd179604a4ae589fcae23202447388aaa3df280c8f7970fa5be2afc9af570d90125b2ab85c7b126cd5c267c48ffaae0f35bc6b6831b064e5c16503929914095c0e6b68a791add40fe18d831f14294fe69fc903eae03280c32d878125f544064009100adff0194979534b8a6a4d2ab7ed27b14095bee4fe88e725c95be633e8946adef239c46088b6adeb1fdc8da8950ade727fc9958a2f26415bc6a2a89bd140a0eb450456ef94064b7455292faaddb4dc45569372add719c44bf894eadd3203c455506592fa4192b73c17b02fe3fd2b72c97f2dc740cc4a356e19b5e543cb6fcf331ff15b768f096db83e23bdc0fb56d99402322c9568c9519555b5e071940cadab452c45756d391ce27f2b2fc5a32cbd5b468308aa722095b3e45f8a04ad9b06fc0d556cb916a2a9c45556c991be281aab1c9c12ac55b1e4079366ad8b280c06a95cead871b2c31a86c4a553328465192a90e7a285ab60c1951d4e0b1401f96aead7f00fc99b56bd893e0a0492856bb9962322c64a56b9940e0ae482b55b7917e21bcadb91271fed5adea258920ad6b281c81c8a6b238d45de8bb89fcad670a54198942aa3e7274c8f956b181b64cd2adac86f2b695abe7fa91df26695ab6298865d0a1640d2b55d52529fe3feab54c8c70a2e1752b53c86f2d4b230445656a38cba4e4ab50c0d72d315a7e4ff824326515a76502929514ca4c528e9ca0508c2474a944d407118e2304502928914115a6e0e981d514295a660539338acdb10bc7fc89392cd95a5e1df8a14ad2b581c703569393fe05f4b39569184fa3fe2b47c9bd2cf95a3698c92950a32501c2e9568b94ca4d0ab44c55f1ff55a1e50482812d0151860c49460ad0b501c45f9342ad070db4535836aad0328249a08a39268959fe1408ff8acfb28241e1809d268559ee4918aaf123959ce4ff84692ce559e68e390ef251a413c48c5677916241a48ed5675a00a0e047fc567380924b528e9ca050572474a8dcca09117e46e2b38d01f21f959be0a481f0acdb40147fd51b794121edc4de91b6acd7281414191f0acd31f549b3566782864d2478481f2accb0514b31c24903e159862cf965f918e22b2a2ac7fb28a9597618e8a14acb322aca049658acb725fcb2b5659901e44dab2bc7ff2aa559564b28952aca7280c93695d128f5419e4c69066aca3501c45f9368ac9f49b49ba510d8a2e4432b26cedb1daa4c8ab25c153264559260a68423080d591e50493432682025413b8ff4ac8b414c77792f0ac87355c5038d751aee4a646a193f0ac83275497e563f93fa047c05292c4aa7f280c26280d52a7d58f619780d507a255dab1dcc4f18a207440eb8ff8ac730cc413b9447248147d630291f4a1830a0c8605637940a0a0c2309336ac6b4b547869328ac67282c4ea9236a5c727f49708a9f25c558c63fa962f918e22bab16c1f11e1e07d2b15ca0504fa4c62b14c53525c1589e1988299286d589640493a8ac4716542eb562188c249eab0fc27f07f5587677d8ef503dd586e4ff81512c330104b0bc17f25a9585650589d51345584e0f581e907f958462d486670a5a5192b06ca092c1a4d1ab07ca09013a575424f960d94f64da29d4c8e70b5a22aa9dad0091ff5525ea4b8a04a0f3500c7f49366a7af280c2cf92d8ab4f569c9eb503f9bea569c81f52b5a56a41e28b9d5a722e541fe83f93b4a4c353a49305095a9d24252a75d07f29d64ea46615093a9d2424a9e2d4e92789426e83f909aa04b53ac83f9024a76f41fc9db5051a0fe53a4a759050a4bb53ac83f94e924b94e8e83f94eb27454e9e83f94eb274d4a6ea75907f29d24a6c6c2509da9d641fc84e560ba9d641fc9d48cbca11341fca759088a12341fca759090a13341fca759098a11f41fca75908ea77b4ee49de53bba7724eea9d7d2b5275d466695a9198a7674ad49d95263a56a498a92dd2b524b54f6e6fa93daa7b337d49ec507bab4e41ea811d5a71b9e408ab04cdf51bf1581e6fa8dfaac0b165c2cd8ff6ac0723549855403a8060a2450456018b4e220445555ff8ebe579a76bd2d51dae4c82afec18703163fd2afdca0905060eb41979368a5274a4c50155f994064bb452490e6abef163c33c9476abeb064c0ca8ff4abe719ec93e55f192aa256c50b55ef93fa3dcc29291f6abdb3ee447388e3140e0a741b355eb93fa0f6c9629053014e01847fa55e993fe090c0c092d4abcf1e1433a8756abcb1f4ca7b55e390ea21dc7fb55e193aa26f498155df94120cbc8aed0cd22b9558e4609562abbb281c29a898d26c9576e6508209194557661be83831429575e15e82c31fe95756504809d093e4d1aae9ca0b0dea275c97e55d18dea2802ae7ca03047a4e0aae6ca0113aa19049ba55cb979a18345e555c99412363c8ca91baab8f280c37a8a03229e1e0c55a874cab8b53ac83f909125964712ae1c8c10b3a22b2ae0d3152b7f0c2c1868a14ab7b237c45b55bba1560a4498355b9a8060d1c7be91d0ab6f2004adac8bf115956ce0a895b2aa07127ca8155b3809211cc0d555b19ab2)) (q (ReplayFast.packedGroup 6 0x3fec8c98cab20123304b7090a51b72352c9ec8d6127ba35d46c38d931b4636d483d96951c2e389c9d990132a16461c9d892631c46384c701917327ea4fcc9f8926127de322c9d64fbb8baa47d4ab386391f7625d47f14faf940a1ed4a4f557b829e0fea808cfb907a2556c50395610fa625f48ba955e9fc73f8c808522f8b2627fc502922f0a2e55ecb548fc523ea3ebc4a19142ad470fb471756c5af361bd450181dd158238bc225844d089e037cbca941f2aa245fcbc4823d0476501c93689ff2f3a51cab78d6f114123f141d6922ea8e7197c717864112fe538c7d886c512a61a448d583ed2e695ece2ce88112f665e6c37a94731c5e112c37a979b140607747fe844f2d8a1434336903512ca1aec4a956c593fe08ec8d480e3258d51cea398e2f08961bd4bd289fd14060774b628ffd089e21bc46088b72d463ff45018e2f0896113c336850b206a17949c397892352038c96356a393fe08ec8d480e3258d51ce717844b2f4a27f4501843928e65a8cbcf5473940a28241d68e2f089a10e41419472af6719e4bcd86f514060774717844b089e5ecc501923d01be5a8c4fe57b393fe49e411d926d2f2a27f429594c2af631e2c81b573bac0e5ceabd7c0df2bee27f291ecffd140638bc225844d089e46a4b5189fd283e4b1ca0396991efa48f2bd6c55f0c0a1762bd5c3f707f25cfaaa0c9fd11de5502bd4c1f7147a07e2bd3c86f2f215e9650180df2aa15e8e0e381cb21995e8643c88e311554e4e9389392af3f27fc11d91e89dcb32841028ca2ac8f282499e8a3d2681480624e9362ad733ee4b5c5793809e2812bcdd79d2f3627f437a8a0303ba38bc225878b2f2614ac33c957d2d4657dc4ff8a0524f208ec0279201036a530abc9d79d2f265e2c37c90f7115a501cbcd89fd2e2222ac89490030dea280c0ee86eb15821bec717844d08865a9c9528a09140a591c320897f1232413cad183f5093e3b1c7728ff4abdb3ee447190cd27153b967719288ac8f28245038fb907f25ae414e92371d8e476c2518ff52c8e3b4c185830d1dca3b8c1bb90cd2bda58b42539742af3b203c4089128af271bd45018e2f089e077422591a9047627fcbcd89fd0b262b0437d86f92d465a9c87b8a09115a4a94b888a072f26257c4bf90f8af272814a038e2f089a10e41f6849f05064a2498c864112fe026c0f690ab124210c41fd579b8dea280c0ee8ac10df238bc225844d0886113cbca823b13fe5e6c4088ffd0dea280c0ee8ac11c5e112c22783ed07e60fd4963972b22fe46a4aa8926d2f1208f411d89ff0cbe19044bf859d0a1653947eb8fbd2d4e3fec5049607093e5e4abcdd12921ee203cb658fb90cbe5e648bf955124da0fb4320897f298624648d88835209e4c12bccce2f01ae036c963579792fe43e2bcaca03235229149765793812a4a22bc8c9bd288d4efe9df8c8b1931422e45f886f116d42564088948ac0f17547d085d2a88f282c97a8ac125f1519e0a4938eab8327f45da902d211d47ae50291eb2b813eae48a8a011f56512c48b9466a8e7281450494731412511c9425023a046581a9ecd02327b142968529094a7b74edc62f5607ac0e4f6aa74d6071c1145ce8b98db31b8d424e84994e921163552bc7d0931aa158268498d4ea2e745ccb04507b9b9641eab9fc0e32e7d411628c9044af1b40ac2ca89fcaf1740ac2d889fcaf1309343bb89feaf0f40ac2d789fcacf343d4b3c5457a8ae281abc2d1a1140e248448e8991209e0beab85c7c92e15525e7b38f6310225b9283ccf6d23ce41e4a4b9366af0725fcaa9578194160774b20577fa5a23fd496396b2abff1644aff554d88c25532896c7d3225a2ac4491577d87a23ee41ed976913f9551616483372a895dee072965ea843282424f9420acfb128cb3e568f89465a3ab29c2552ca5565e32e9596a86350c44ff55ef9ee257baad9c2492b6555ce0639572abcb1fccaf255478ebe280c3b9876d2a8e4422a7bc7fd29ed53861e894e0aef3118423991b513fe19a490f5777a806241c0a884a307f9502e43d940aaeeb282c4de89a4a81f0b14a07577387de0a64a155275a4ea2812951d2a314095dc625189c6abef200cafb50cf9eda433aab8c05f2ae15dbe15f83f72c4d5a8e29596a2a8ab21fca2a566d886259b2bb6c3f3066209ec915546187f2518281dd03b1401547e1e0951eaed70fbc19d8299244151eea3d8a02a88321b4a20502183ba40843a48feea0e73df48395075a80641d2a90d521214341fc85051078ab615cc88357699182164c45857679d723acc86657659022203c7fb576393a64be2bb0c9fd22d2291497956ff93fa0954b7f575f92ca3f62baec9c125ed3cfe79f8a14aeb70fdc1fc8ff4aeb31bb497a5757a8e21d5aaf0d1292bc15d560319304aea7144c9a85751937a282aba7c1ef02a227faba6c59f2e971e0437a9484ae93372483d574783165d160319334ae8708fc11b8a14ae8328144b2851726195cfe0728ff4ae7b145c28c9336ae773f647fd573990d6282ab9bc62d263d57de29595f6ae6b3f5c7fd57338d9e1b0ab98c06122d15cbe8678ff6a33f27f402f919eae5b038c99c50cf9ed23d9437390ceae57035c06d8ff4a58b27f49628a3122d1569ead393d8ae531ffc5025571818e05d4ab85511a12242248e2951118795c9e4608a08ae4b27f49628a332321) (q (ReplayFast.packedGroup 6 0x1b02bfcc6cd0da242e2bfbd00b1ff55fd67be85d2afe73c4420257f18a565ec2bf7cf651ed21964315863b29b1458e50390ab22c55f5e40897d6afdb1ffc45f9384afd7281c9838a3320715fa64ab897712a55f9e37786f11fed5f963ac87790ead5f8e6b691d91add5f86503848700ca4c12b4bc3c92d2d5f7eb6d92b31ff15f7631f931eafb71ffcada5729a36a11ccb948948afb31bacac1510590124412bebc5ab2f415f564bf8435129d5f4e505922f25f95f462519300a8b35eb45469458af9f5e9c50553b7999e5e2466653dba7b64edcbe68c44a76f4edc62e57cd989e314452f8c3caf97360c6c0833510e62822be4ce1f2cda3882be3c59b28ed5ed63c0878b2f6a280abe2c28107f55f0e2519300af8319d4b7757bf9da23b3499557bd940a4c245479352a51b4a3423f8920a85f49b4a17917eaf771ffc4bf895d12a555ce0c29572af7316942d48ff6af6f07040de8a14af6b037c4fe4fe392a22adc4a3550b898a063411a56e193fa0f5482356f1940a0eb41419042ad4b4214b52522993b24bfa7ddc9d50dd626fc4d75535940608eca90d4f1235146be3d9908526cd570650089d50dd6536ca5e9374ae4f5e2c87b88aaa02340cc35e4f258a6a5ec2a29c7830b22514abcdd0270f065a362c88756a8135024407968caf3336d46db92ab1b3e4fd28c6c98721f151ce501823d23be46a2b46d68d0dea280c0ee8ac11c5e112c227978b22fe46a49369789047a08ec4ff8593154e51cc4fe568da8121bd450181dd1c5e112c2268443089e5a348c6904f0fa6281cbcc9409231a1f4c3e4904f2d1a5e6c7928e2f08961134221844f07ea4042bccc9fd2f2a0f6c11d930513fe01943208ec724da5e648bf5011940e1bd450181dd202245fc8d4926d047627fc84093052e4e043c03197b31d8d5c9e9178ff520b60cccb939384a10348bc7dc8a7d2d953b1e4bf911ca02348bc37a8a031dd64044b9f8ff51d8e5c44982568980c6568a8dbcfc5141246dc4de8fd52d1247428c6cac1231a38babd9c7152f6541ae251815107f55a3671783ed2d1a2b0490b54f783ee5b6c78990aaad1b413c8d8968d2f3638bc226844307264c14b46979b245e20d445b832f29ed46c629b91b113f95a36b4689ff28123d9cbcd922f0dea280c0ee8ac11c5e112c22684390886113c91b88ab115a128c7dc88c120d646a4bc4823d210227f48d895c128065b1c41a91aeab832b0437a9409140638bc22781dd08961becbcd968d1ece48dc251922f115a230483591a9047a110c21c844d13fe5e2484089fd23621be495294071156410c5048fb91c5e2b04a048f672f3648dc251922f089a110cb06809b2b82128c717844d08723f1490b905724a2261c48390f8ab835b1c41a904f260946be8279304a31b0fb490b5081915a501c45585370bca568c827936728065cf4b0692259efa176a835d22f115638bc226843908863bac8359799140541ae4fe906b0a6e500cad1904f2d8d41ae50488ad280e27fcb06809d2cbe5cf499b90431d8241ac912908101d15a36bcd922f0dea280c0ee8ac11c5e112c2268443089e08ec8d49795202227f429b968d1c5e113c22586f51406077411d979b23523c941fa973ead1b5c4482b9305209e485e320897f12315026bcd86f514060774717844b089e44a47fe940913fe08ec8d48eeb258d5e4e81a94772f255ece4fe86390e265ecaa04ce2f2f3644a47fe94091dd64b1a917c33510de2822a04d40922521bd4717850b0df649c49178ac1089a110c90b90350c8225fcb56853320ae4c148278918a9ef23045045409902244a290bce2f0896113c8bf926d1f06163ca61955113f951ceaa89472a45f5e6c37a8a0303ba38bc225844f202246a411d89ff0df649c4894979b0dea1be4717844b089e45fc936922f1f7238bcaa889fd242e29f4a04886f066a2822917d4c30a5614c44fe83db140d40467dc83912f3a5e2c4559029066a28229c9cf6727255a8e8f396aca47b14bc2969304af3738bc37a8a032f3648f407180e5258d5b161d98a14af6747d4973523d9c5e113c22586f514060774bcd91a9047627fc91e86f5140638bc22781dd089646a411d89ff2f1245fc936979b25b65ecc37c844d0872110c7b396c513fa203c87b85932d4640441d29633280e22dc47391db209e5b1ca01922f075a2824a7b88852d1948f6894979d0b3a48f2917c9ff1c5e28144b2922ea5b7280c11e80d523515ece37a8a032f365ecc0728e2f01c64b1abd9c6f5140638bc22781dd089646a411d89ff2f1245fc93697b32d8a27f4894979b15821be4226979d21ee164cb51923720220e94a0392db116e25644b1896511ba23ac50283ad231a28244d994c92ace4e1cb8c85110d2222149b693670e5e46ba96dce2f089e112cbd991292d8a27f437a8a0303ba46a4bc486eb04765e7437c90f72d4648bc560979b246e39642c992db197231dc63293bd2b8241fc8168bb51742572c81293db18e2320c9df904d13fe30a4a908c6f18fe326cb5d8cc5214e424cae290a31b0254d4a0388b711c623ac4738d9f140e35647dd92292de13eee6ff82e5075a4634188830f2562350c5048d8d279658244dc89b3228a35946bc8d891b2e369c9ea8fbb0f921ebcb634fbb9c1e27fc8168c652b962e8461495c51c5e113c22591a92f1232e47dd85112d56) (ReplayFast.packedGroup 6 0x6024c60c9bd013a2822c5fca0b10de5042c5ec53523aa4842c5dc8e7101222bac5cc201142962de25284a72f6d62d629a89870d814e969d293b6b16746d44a45759941626fcbac58b193fe051cc57c47325a962b60a4980aac5327f44739628b1573cdc78b8ff8b1533bf476e96deb14f0f6481858a58ae2622ac51ca050ffe481a999ca0508e64ccabaeca0b10de5d72c50c1513015465e4a7894715a620248cb8a04b13f355cb818d58af47280473589df1cd94eeec4b8c7127755aee64d96baa89b5134bd1901ab13b51c43c28756b137175c54785dab13308241028ff8b12f3194633989583ba280c37b8a00a19335b48648d6eb127101452a8400b12304ac30d588f812e4adab4ec047061e5a72c46d6951c2d622e402880b1fed6226c409336ad7f0f0cb5f5887a19a4d12c42c675258561e61e19878a8df0614a375883a7de49828e9ca051ff201148e958818a32013c4ff587f8b3a231c40088aeb0fb0ae4adf8a1508f64c1ac3dc283263161e602282f6b0ef167440596ac9fbf40b496589ff2c765c4ca884fd59faa3f7cb3d4fddacf63f749a6585987866162c3ac14d264561ce50383db00ca61c296fc59f25bd61c6503848305724c127edd765128d40ae81689fd176a572c8485099a13240b65c58b8d205a40ac4fe4fd19fa23f6cb3d586fac123592a7dc46329f561b63fe88031fed61ae500864112fe3f5ac34d0ab03fe56fa84cd099211e572c5db5867940a143440088c726a14b7e3b092deab2f2004acb5865893e118c0a89815258e100ac31c57511296186b9f83d1303d617e936874522fd6176bc487412f29616e48f8acd1241475e500856f112e41247d191d6a93b28043c5949c9dab3b5476e92949d9b3b4c7669294b0b32824141960eb0af17642eb9719009e5e2496a56c587525b12b0bc9ff007a585a9dac38111364ed2c2ad2bd00924d42c26c531230560de7fc828121b9460e2ce94769da359fc8668ed11ff1613e1bc80a527153b468f09330a41b35b49068d6eb0735e2c463965f116e037cb6955f3a76e32ac66050dbaf16501c1c79068adc70cc47fa5843930e251c33c984314025b8c4ea924ab0a361441b35843b08621fcb658a01240e517450189871fc627fc86d8f6b1eda57ccc1c895d236a21fc8018ed112ba46d4a0187b328722822768d6c710563b4445f984f308a08ec0a892d5288e128caaa804129e2414a768c87f2d8e20ac4ae91b5118e2824c278a02b0a329ec1b4584f93fe08ec0a8943905065552c1cd0a5140160eec1d92fcaeef43347fc829306d1614eae4971ea14b1f4cc23506b8c82249286dca0110fe511c50289871fc651745018f6b1eda57cc90390db13fe08ec50291b52006586ca7850dba1b621fc9ce50db894646d44ff8fc5120e611ca1d90db20a5610ec219207236a261c7f189ff28ba280c7b58f6d2be621fc801906b140a42947e2823b1402511cc239853236a511cc2389d7120e5ddac29c4a3120e614c829961b29e1614ec2990d50dd62802c29c9fd07aa3f14a018a05236a27fc501887f14120eb4c2998391402511c2518907250a0d7cc279287008e61449995839b08e2802c29d853140a0eb419789fd07aa037c4ff887f200660e4768982106e20d9c8c18373014e60dcc268ff4b0a7611c50058519da63b74bb0584f829a108c1fd584dabae50b2852c87f27393b463758a00a0a727fc11d8151273e3b5c99096db1e264784b0f8ff8aac7558c5045849828e0ff2835d207130e3f8c4ff906b30913be69b48ef92681612e31a86d90d7d61165048561308960de4fe89ff1d52051c1f898373096444476b824529ea414c7688ecd26454ede9db90a4a4c34edc93050a7a76e429a9e1d3b7278541369db904ca0a34edc828525da76e497294dd3b7253550e624f815107f62a041fe5777a8064be4251977702a250e2835c95d236a21fc4c3939d0fa6500c50089d50c822494212906b288d612e4ff98371fea051cb2658498fa62804c23c9d5242d60e6a478abd3071611650489c123a160ee55e92f8b08326c4ab3584391ce21fcc2194073081610e473920710fe610c3e9983ab087239c43f96caadef164cb7b58418b2622dac1dc535236a3dac4c3884b20f24d9c40b983ab07f28247fc90cd04fa4cf2c1ec593118e22dac1dca050a6a261caa5884b056e0c4498c583989524be2c1bcff5028e60d29dad3b51ff160d6a3191e122215b8e7b496e2b0670a349ac5831930e40cc4a95121a80e2024890582f87862822c16c97d12a160ae963846108ad3c1e7838f05264160a606e805f26693ede317931f1f6e1b22a8ed341268609f4a8e58278086075cb4f56e3930e5b8ac12c33510e62822c11ca030cde4e5ac10c3711de60d9aa19d05b1fea5034a19581f875a0cbc1d2581d80c65522c0dc9d50c7e3f5ac0cd0f720025dfab25c6292c95605e197833520d14356505886f21a953564fe806529a960560a8823b29e202540f85813941621e497e50119eda3da429a9010b023053c2118402aa0f32bcb5d92ad2a0d603e4fe806520316036a8791cb200a4782c05c49f03e1602625189bf03e1601e4378a08b00b14a4b995803989e1b8c62858019ada21646b757ff881e383a8e6ce231c4a47346ff93faaf93387c710893b2f915ff66b68d6f203a54c2988d36b15224c42bfdc5290d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x281c97a9511029263fa8bad6c313fe64fc2418a07088a1d84bd2990313f95eceb6189ff327e1d8450197891416110c224844512fe6254c2e92ed23524b6c4fe926d01c60394a2c97b310ee21d44d0927122ea61ac23f94332e12281abd9d6c313fe64fc3b08a03312a1114224985d13fa5eccb6189ff141664fc3b08a03312a1114224985d2f1246a407289fd25b65164a93865f088610d4223897f2b3264cc50057b3b206281ab84d001243561aec3590b2a2eb120c5038a010df2486ac7fd8ff2e7d42be0a49348aa4f27f42218435088e1124222897f2aae120c5038a0115821be437d91e724363d9c3e9952713fa281c89487d3123242bc8ba97092f65451ebb296a6b27f5b0c4ff993f1416451cc9691cb312a4b64224844501be2804ba5917f10125ab493697a50cbe25fcc9e8a0b228e64fcc9691cb312a4b64224844501be5b0c4ff8a012e9645fc32f82531e9e21bc530941188f262542218435088e25fcb2a941125ea2814c4984a32a22107c9c081e303be2854c6e80a5024e0df49bb51cbad8627fcc9f9147141664b48e588092d5a111496c80df0cbe11244bf8a012e9653348bf926d327a64fcb6189ff088a11245059147325a472c4048a012e965e5496d8449088a282c96c80df2d8627fcba5917f1e9e08fc11b844710de197c221843512fe595487c96c512be258c4e689d13126638ca7a841f07fa403c8228f3ab27b445cc2386412b9a1f343628f9d2a5941160a991552089472e22284492396451c505993f325a5b0c4ff993d2d5a280456086f5214a5e5496d96c5847e08dc23e84791416111c43796c313fe197c221843512fe595487c895f3126107c97c96c531ba54449c380a52e3a57640f381ed26ed472eb6189ff327e282cc9e96ad0cbe25fc50192d726f2578c3bc90f912b2258c8e589cb13664be2c9ec807101a44a4500593f941664fcc4a8a0113aa4822c9fd93f140e282cc9e8a0b2f3a2802c9ed93d2d4d64fe5058a0113aa4822c9ec449088a111c21a914714165b0c4ff993d01be64fc2af8a0115821bd48bf99011f4a4122c9fc483089211142218447086a5664b6189ff12fe197cc9e80df30be3ec45058a0115821904a719734a0933e6c824593d94165b0c4ff8a032e9628028a3ca0b10de451ac9dc9b325ed64e68aa86c2b2631f1ca9350a5a14a44a28a3d147320627f28a3ca0b10de25fcb6189ff1416197c4fe919d140e120c22484450886111c21a9599228e64c4bed93851022203cc9b988928b264cc5005889847a46a40789888b26f44dcaf35147b12a451c500856b326564c64fe8a07326225fcb6189ff1416197c2418449088a110c22384352b324b6ca2c9933140164d62888607270d64ce4ea878b0c823f5c859593194165b0c4ff974b140164be3e49526b25b21bc83456558fee5952a29c6f528a5622607793369ee33dc4c44592b8a16581ac94c6f9263f18ec98f592793fe145c4b29142a1673ec47fd852521654d363e6885726995a8e7b196a2a99b280c06f94ccb24b1e043ab590194061774c80973d047a03c48d451ef847647bac8bcc3d322d6226c44955eb247625437a91a90476280aa8ccd59140e28146a192b12a315cde338863b2e6d645e84e9916b243498cad2591f81ca53c2c8ed50f1ff2646e6d783811b6164664ae87f712a5645e8e29595205956ae6ac8a071a9a3584ad558899ee63ddcc44555faab6557a8e5d14b116d59d66d78db12a1e59d48e54f719ee23dd4c4451658ab64592c8ac6d90dba3feac80d90131362812c89d7890ec2631ac88cf771eea47d49738a952ab5643e6509899194564363e99032b2175d9447188b6b113512c49191a10f9a18e47fd56c5940a5b14c445909828a4d22832c9dd20c95b0e505886f086a110cc8294471401563eac796c32641641e8038ffab20b0544a88590390125bdac80d38731026336c4d98cd0bad63fe82d922ab1a75c642ec851b25a9635ec6b8ffaa2c34584c6958fd9d824b52c7dc1472bd161363ff8679309963e64998937142d4d3ec6a8ff6a15f281c8578a95269d63de2969476b1eb24e47fd58f390ae3feac78c251221163be50296c5142a4c6479c83a4b1db46546c64ed597965c4c76a8ff8a083413c48f8ab12081404e388870d12314fce2989792a39b383c70991cc9e7f190c8d053b1a762461a79dd337252a3cec79f5511894626f41fe4fdfaf1208ec9af5897b12e3f7a816d897205a5442ae2d897205a5712be5d7cb27e553ae816989729d54f36be593cca28b5f2c8a25025a05a409292ed02d312e49729d1d02d312e4e8a9d3d02d312e4e9a84ed02d2139582e81698972c1542268169897211142468169090a11f40b484751c5b12e47129ded89727794ee6c4b93b918e63222bd1d7a32025461ebd19186b1d75f2c6c358e9b12e31c2c73d89718dd6396be58d88ae5b028c047972cb1c7128c97a58e1b1021a6c96a58df848e06f499058dd940a11f48f096c52085636e33a895d0fee459ac6cd02712a5635e50387cd28ae2a5485758d58c7e2462c69c0552669634631b892d30b552f639394bcb19f01048d258cdaa864cdac65c147269163264ee9216b0530104c14529b8b3e1d5a828d8972f9640b482893f3313e4a6aad2d7a327665692c63c9ff02965bcc78981f6b18b128cc60960cb18732b463b93acb013) (ReplayFast.packedGroup 6 0x512cc2d89230c721f3c8fa59858b3216747fb5983940e42ac7fc828b21dd5c3646f970cb303238cbe5597f9de207ba9d0c63d274165f68e290a2b2f722fc3ff88b4b2f326e497c518b8ffe238c8c5590b9182164cc855977a4b64afacbac9dd0faa485a991d32114524c8ac75cd7731d565ce2c8878326c144be3c096eeb24b19d4c925941b2820dc2b01c9610ee2580a808c78b202156169c483712b0a3ee48975187979a04ac5e5502f8ffe40ba95fd199256a5e8c95f9097230e42a2cb8c3cb14295a967b496a4b2df101452883feb19f036cc67596d9172236c45a569bad363fe2cb5c7bb109a4d4279dc12d1e75420e54f90829f0b3e3c7c286beb2d34024bfe5967a55a3232918ce1f1c42464c218842f24616596922925cb2c75b9c8d45961808e4ccacafd5ef1ff565762178404b2b720244a3528f8f064a3ac4bd8810ba53e965d08c2b1f4a47148059896b1e7350c5028a071ab24ac484d58019ada35bcc0098f2abbb1f4caee56439262559ab36c93b2cd94db636d936ca4d7280c8ef926aae0763acb819642b2b33584b625957a9e208d2caac1271429654e45f87ff1159404631d9010b2a336bc6d8994f86fe0e1450a58af93fe0124c57594d8c6a1afaca5c32f20360dc2ca4c9ff08e65862ca3ccc5214d651604d92c8a6c31b943af9360b2872024c215941b0425b7e76f96dea0933164c734fa5974230ac4ff91c5205a53b49225901861258aaaecd4f132114e1e20c840931255e46bc88a0aa08b4a7462856c59aea63aaa66c0492d3d4e06bc597dab27b282c4ea912924114b164fe950d21624b1296cd3ab2389472e7788eff2d05549e95e804926195a962cc96a4ae13364c6d1586b8dd256827eecdaf1b6264741c2837f2d354cc61849330a37b603471052198dea5bbab4cd2cd2d31486e0f98a4f03e950ce8e28c80a8d7413c48c58b5a38a4eb29dacdaf1b62543c9da58ff8c7224ec8d059118ad66442c99d2bf230d6226ab385d8a76b22749da5213a066484a8dbc9ff08e60ba496a56679ada0c5c6b755abab5663aa948c5250d7d475ea718fbca7d727fc11d81732de5445e503828f061243ba852cefd06dd5aaec87900b2d5541c66278c512c76401cc8a58c39902630abe0ca030f025f02b0dc9ff0476586ab9ed00b24895866b0c89feab4b010496a58c399165b6464a98c2a7df33049db52a9811e4ce291fca05008e0c3c94a58dd94162754bce9208b1df46d44a74f3b825e2852882c08f01464ce298bd31714095c1e4049842a01f27fc0df8ed926f95cd614a9358aa335464c755317a63228bc98b4fbd9f7a5cd2a60c9d92981603621784311ff1553e50180df2a9d63b628992baaf3336546d1979931da36d2962c0a52589503e02f80c7281d5ffebdc8ff70a5a40d2a7ec13129f93d3e3349654afb32704bec505f807e4692b5dd1b120314cd601f9334a823426c9fa57cb917e1ffc45b525da4ba4144be59511a56235029ddc3b926c5426e9f897caaa0b1eccb3456c38ffe254ac9fca0b327e167cb6189ff2a0a120432f847f140e11f4c9f978d088610d4224844512fe280c8bf926d213662545308a01277621bc129880925ea26cc4dc95112412254ca08815313a22564b6588db229645543b586c526d61c3c2db936ca77764fc2c989fca1371124222993f2f1a45fc93696c31852426c9ed93bb31d254142408c3d188a27fc9658c5931ce32149df8cb9209a280c32f847f1aae281c2218435088e25fc8d48237047e08f45d090992756471464096bb198a429c8498a0120be3d3c4378c8b192a2304bff96c313fe197c23f8a0712fe257cae057ff9bfe624c8a9842308425ffc206980d29ea42bc80797072796640c4048bb72caa254c6a18ed512b2258cb0493a31aca32b46bc8cc131ca4edc9e68d4b1ac235d4c758d9927a2441423e841f1e760f3c23c98ef31ba416c0528127247d44166e091052d96569c6cf88e527ba369c9548db927de5d24930969527e2385cbe58e271b2a368c6da971f1c06384c71192631cb25692ae0c80912a53d3ec9f859313f95416c9f95050b3e280ab80ca030dea5c02a82d505327e5e342228f4f0b2664fa7a7c9fd0b3e5542a82c86f2a0a5e045005505b27e167c2238445089210d422196c3327e164c4fe897f2f1a21bc46089ff0cbe54147f791a924da3d3c129823f047a3ec4500984729861904a7189d523623e0c4908fd71ff657048d585172e7a146450292951e764cd483890a5222d41c67fd9007236227f45039071215614f421993eb3126475c948924306860d14b338ff4a3af3fec8278a0113aa475c8db9076a22f445c7ce95ccaa0b5e34bc48aa5221246a4500926d312a1904a7189d51f6244d4ae68fd72a0964fe460993eb25b402c8fa517593964be2c9fca0b2d8627fcc9f8761140621bcbd98a0b22ea64b4b6189ff327e1d84bed8a07090611242228443088e10d4acc96a7128a280cbc4897f2f2a62244fe945932662802bd9d781140145d6505886f22e94d3e4ea934ea2eb64fc8ba96c313fe1d845019781140145d6b6189ff22ea197cbd9993f0ec2280c3ba8a8d2f12282c2218449088a25fc976979523524b6c93689fd01c60394a2c98ff0a6a62d4a35911d2a5a190c85794332e7e416c801922b1ef61f3490d855b24325c648de91c31fb963fe0728443086a)) (q (ReplayFast.packedGroup 6 0x6254ae75a3f9ffa4b1aac8d59113fd5f9633a97e92fca285aac9c9ff0492564ac3ac9ff219a50a4c3a54eb88e653ac5025a3d897a130c50a54eb8fee46d4231982ca38b426483f8c4520924eac8e298c318ee322ca755a3b88d2566ad1cc4632b3568de7598eb51d6e49faa69d4d310ba412ad1ad53105224c6ad19c8d10a2e1742d18d2cf140168be0a7842307fd68b61ed9056b4574404c1e54858f0a52129ddc45f0972093c9dd5a27829e689c1fd566382a2598a926c51723fd62e6c5c8313249954c61909530b45322fc8809384afe75fcc1fe5a279e2a3c2c0dc4f29a38e3ca498259f78ec267dad12d04f106e4c1280ec7830dea5a32b33c33b33a961a6184830f30d140c612e9030acbb55cc7fa524d9942328c926990f04020c64b2e5a158ec66852a5dc251297561a6d059868a54f01949534f939f262812c75d6c531d6599c80e990f3105688e3069718a95352a45025a2194161bb486a5a1f9ffa44dad0ec8d10a2e4532d0dca0b137a511ab02c7612c095a363b0968ca6bf06342628456ac0b58149af5a1980ba471ad0ac8cf3429685e09981371ff147ce505886b23e568564dc930aa4e728144009272b4273c440f75a1192b2254ad07d1531c4568365029305060e1fd442a94dfa9be2812d05c20704063fe2996c4272659681ed038a04b413055c0dc59f1907620dccf85a07a60a0c1c3fa885526a53efebb288b69e5b3c9c79690389f6b3ed47df936ea8872024a2152e5a36201949725a05829e3fe293bc46924ed680e7d191b8a9cf18cca735a019e4e3cb4bf559ff80ba0c3cb5a59fd940a145c4b2986d261967ee1e883a4b3f307140e48ff8a9c3214ca7058d98fee2574c6c59f78b3e4d7acfaccab214d626639b97f7313167ce81392c0b3e3248c558891eb3335824ccc59ef83fa4cbacf6d6db1ff167ae30680f6a89f513c50059e98aea4dc2cf3ca0b0dea2754980550d9d6a3acc75b950cb3cb35e4c7252eba5d627f2cf0d883255a66329d1d98d27466782cf1d2991a8567869569882a043037c12a9020b3bf27fc23199d193fe08ecce854cda99a27fa83bcfd720ed67764378a0a9eff3dfc98659db91524b72cecd04f123d675e500864129c6670e94b99c326e967561649734b3a728044ea8641226a5734a7199c39f3a670ace8c1512641673ea7f99cdabb64112af4c9ff08c60544af457b5a4da5ed4a5659cb93aa4822ce4ca071ab24ac4cac59c78dea4c0ace2c7810cea66d297fc8e113b61e3497f52a9a5523fd2ac8c2492b21670e4908fd729563feace0c9ff1406090c0c095932a6951cea789472b37f280c11d94f12f295376a6e96fab37b27f45db8fa4a153118c0a8849f080d4eee24d93baaf475e8c85459bb8ffe252acdac75f253554cea9999b4ab130eacac459b98dda282acb3c6dd0d7d4bae47792eaa74b4e94cb394eaa3ab14d48ea59b78a625f1ab4dc3812d3566d6a2899b2a38316b48e059b3940e42f4a2b8527218541ee6da907ab3635e6483d5525aa4a4912cd7d78f1ac966b66db907ab2d365a4bf154d9a8e25362cd5caa11f2966a60be9908b33b66747fd4fa59916280463b8c3d18562e8484c93ab1f49669e5e68f5117954f36b0e93769f4b3e949d693ccb1d735645038d4d31d635846a092b12d89669680f9134ada75e2cb9596d31165668ea388ff70a621e0481b599193fa0314cc859a18f0a280487e864129c627542b58fbca11b19047eb509fa13e42329ebca030dda1d7c9eb599f8c6e246ac52c9fd314a5beab6cd6d927dd667636a86d7142d4f36c4195252bb64f345e68bcb248a04ac805990eb337423c9d559999aca665e6bc98e8aa8327f429a878b2a815a6e1c3837f2d3566567028e131c52496c8cc97a3215264cc95a91531c45664e6a098eab323029c8b4598f80b64c9a9f8cda91b7163ae92f96c531d64a646ac93f0a57f388c95f598d98ee322cb055869b0d207f4adf58b99942328c92698b8a79b30ac4ff98832c1653fc822d045189d424e627991518a1547650483c32a396446c8889fcb02b3abc7539814a35f1fec7b691aea8a71d84a2956a59ec65a92c7bc7f90b1e63dabf7cf6d0df25fbaa33c3f103b2519ab60ceab1d525b029e1d3c3212541368269092a78b4f0c9e25097a09a4f12bd1d7a3212d427ebd1909eb1cb63949e6598bb1ca3662c74d8e51b2d4f6e9ed98e8a14f331c85358e798b6639acc4c9df140161f6c3e8a06b0c30adcc30504185324102c1cc7f530715dee7fe90f72ef55606bb29580a9af5f9ca6b5979b2f2282a9b0d361140553063c694c0a51f4a3c501590390de640acc3c97d1e9d5a8e7b296a2ad3b5a7450256bfad7e2812c6fd8df13fd638623b98e0b04f609c4ff53939ec64e4ab5cc8e72d715e9ebd38a0aa0f33dac83c56bd9d763adcb5e5639ac722822ae4c3ed02ee118caab5973b2e6280ab9bc6e72e6d417e063905eb0bb6254c2e51839002460abead1b52fa955161f79544ac231fe4b08577386625dca83bd04f20ed5e66bcc95c8b1573bfcc5558cf82fe633a909c97f236228d490958f9b1f23882930c28b26b160a61619828a0cb18fc83252a981424aa2b05d60b24c160a60ba9828a37b46f470f556f8f021b943ab53b799564e92a75d4eb276d4c3e9a88ad3261d4dce500863f0dce4dca975c9fd0aea2774aad92eb2ade) (q (ReplayFast.packedGroup 6 0x644e3af9912a25f44bc5015a5fb4be280a7c9cf9313fd63aec758a06ac0b5814501598190ce66028e6c6ed2bfd5f1e7b197c6b5576aac5045a538ec2694aba9d753140968b6d168a06a90b1644a4259b78ce666da93bc2b924ed67fecff8a06b38b1b94ce2534da69a281accad995239954164349504b5c7282c9808adf25e95bb6b768a00b5c326b45055391856a4e42d46c66f351969ae04c9a6aab432204ad05a69b4d227facd5ca0133564dd2d2ad26d34a968564b79a14b44b3ee4d1258998e766262af2c8752bc955ce1689572ac0726ecb0151af9ece46bab63c87f2d8d50b650283ad285965c6cb8994aa6974d2c5035adf81365a2abb1d7631415488675b8eb32c7567de504827d06ea591aa57c881295d521e4ba9486b1a7175cbc498d2a6c325f4c8c58c1894626fcc609664b1b325f4c6c5539880654e499058458d1a1b0acead0f730793b4e9838ed3260961aec35970f13fe11cccea8283308a127c453838f10261ffc40496f1140e4c5c184847302a2101cbef8a032c822802befc15104765eccbef4fc794162754925586b8ffe2812b3dd44b1ff61f3cb3d5add82a26b72ceaca0931ba2802c22ca0b1142229cc2299d530d62802ceaca0b2e1e27fc1cf88a7071e204c3ff88091022203cbb28a05140e5f9c80092f521823b8ca1699d51fe96116504984513823f1c40897e725e961ae453978b14161bc42ac92e91ed63d8c7b4986b13fa037c9b0871724956b76239927aa64b4c944ff5ad7b5ae282acc9d99314096b5e8949614a6d34da45045a4db49a282ab87d78b14025c3c50088a735ae20444079add33ee27f44048a070ffe28141cf92212e7e400450595a12ec95c3e50186692e1d675613c99d4a5b3053c0fb59f781be280c33499f7226e282a910c29524416b76407881114166b744bf88a135ae282c45392d901aa037c4fe978b2e32182430580e301ca273c4e594c9258e197c4a752d9a5fa5e745005add940644dcd6e5841936e6102c8bd91725b16b76501865b33ed6b6e8559ad8ae1f280c3b0970eb5b3281c8778a35260d4c2e3ba930ab5af6b5cc6e8a00b5af1ffc5028f7d073e0e3cd6aca0905064602d69d40322996b464c39654b59f3b649955acd893e09eccbb54d98c7a53644808920b243388c72c9920b5974b1ca50520188ce480289ec9ff12ca145c89e5ac9875e0e9cbdb5ac7875e0e9ca5f596f850265babe2d80d2f8a3fe2d62c3ed1ff2478414090a8aa733b5ca9c5ac3b1024c52b15ca0904fa58ac7999646b58328241419420a6d309dc9b45219a432280ad5fc209256d6af64fe83d700ca5912d5dc3ed297e44429b1c4b926c56ae61f684c5059a68e2a80c6312a016ade04d81eeb56b2a3c98457c79006409cbe35ab3a60248b42519836b56353c493c5aaf9ff64764c765aada3624c12814c5ad11ce40a2d55c09b06f24d0ad54c0932d416a9e503848700ca412cbf05aa593fe11a4a6657ff9df25b7c9a055d3941621e4ae95253a45e21bcb2359c794162754ce35a878b226a1c2859252b50f6a1cc45887f2ffd6a8e4fe83db25e56a867fa95fd00c606e2c3dca0508c261ea9c8c2972721486e85598690136486aa7cc66929f16a7e4be88091fc56a762519300b537281c7dc91db146a43bad4ccfb907aa22baae8d26d04aa280cae896eeb52f25749035a95830219dc50152d9987a27fc61492cb25b16586502830f32c154969d195253105568637d95a0b527501c4639318b523282c37589d5217d595e4bf9656b51f263448c5a8d8dfa42d286ecff904fe4372d45c9652319683ec9991cd27fa683c95a5a899efa02748865a87b1164ea2d42d7eb238e016c0308ff905163fd2d41d0ab2cf16a064378a090502691ad3fc0952d155da64379768ad23501c50490cd2d164d0492a9690b4fb2814184828f34fa239c8ed5a7da05222bc50494072c5540ee321903aacbb0274b32965caaff0dd4147957eb4f75894d3cc67d0cfe43dad3bcff721ee4e72d3ac86f25a55a6e1c2969aaa3b50a4a8e565da5a25972d34c17734d1558e504886f2ac53eee87b8fbab12f118cc245337940a4da499b8f7d312d69ce77c91f0a9b318f4a6c597782a247928e6ce0f1c0a384c8e68e2932ed422e3fa908aa09729c498d5185940a25748c258fb93fe118cc7d54d3a9a6216c8255a718dce4c7aba2d5fd2e895a2e504968b2689541e63f8a011936541ab17c7ff2c5d42964fe80a5214a5d82779ceed2ec23bf477a93449ddb3bb477993449def3bfc77b9344b4df3fdcaba9464b4db06340b994c713fd69ae1bc80a5023e4dda82bd1b10a6a415ad34c4632861699e4fe878b0b2614d4b7d5a65a36a25949905a63940e0a741e897e1014e53ca8f3d1e72ffd69861e8829d3041630e84c907f188a4124c61512fa8e244bad2fd0272e1d69764fe83d701be5352ba9c8532ea54e969d393a4ac173234b0558f9b1f2387a991d32313fd696e1f691e129f568ce2af9a32b4b3281c98d8a7721dd695e50590f725e958eeb1d92cb13fd695680f85f125e15d3e3af849f01365e243b0974eac83282c37a9640b4a727fcbc4815125a9694650283ad2c6d693e4ea8a00b49b1bd497e5a4bb04a0cbc9c250e182a64382d24ca0b10f2480a8c5c8c710f2462ac09ca0b13a6604ad23d22f06ea5a02d22d0cd2d01690e33c90f6b483) (ReplayFast.packedGroup 6 0x5cacb129443353e1014207982aac4b27fcc58804714026714c9b58d9b0d627f4505983910fe22048139b5514122024cc398d9362227fcd66972b20023fa28f6d1ed2566053c203586b941661ac37a8a00b0d719d4c358a072c4a6d648b59b5514121fdc112822126c21fdc81d89ff12ca46329b0d73f330e6c449b09acd13fd63de33f98f6b6b361ac503962522d6038c07287f736aa2824112822136b261ac503962522d608941109a390e8e19a433e902713fe400cb9f8147319650fc500938f0c8656a494b93751286404ad1cd86b140e5894daa8a09044a0884bc38211287e2804be89a392e2d6d663c28675290a517429a9b5913fe6c94d8e50138fa6404adacca070fee400ccc398d936226b344ff5a398fee1d843af89ff21c24e7c0a8961312fa254ab12d86b140e2024b1286f5140158961088221044a6d54502986b2c4a5e1cd1c95e6a077632ca1f903aac4b5e1c5039625140a282414191212ef2410c91798bb34f625f44a991cd093e6aacb4891f112be631aa0eca0507860124a0e586bb0d66d5450491cd093e6d6411282212f0e0844a8198a102a23df404d9b2b239a08441109b55141262847be81512a06127c9cf9b59044a231c3ff96132c456cae502828308e66cacc89989ab0d727fca298a00b6573df4141847321566a4cc2b50e1893e628487081f0b4732824141849f0ec2644c4ff847302a23b5c94358cd88c2120c22b51c3a632550c8e1589bb13663328e1ca05252a620494585d4b6b36d644ff945314016d66dac9b5514120894110821123864734c50849f02a24e7cb099a390dea2802d1cca0535ba242c98056138136127c8da896512ba54e41409612adfb628424f815101363b5c88551c3b6b26d545048151238625548da89572df9470e8da860b0c12273c4e591c32be22584b7e5b59a87e08941109b5934726d545049b2b2e7e632c321814707a219d43028607042261ac3c291cd362a127c9cf99a11402514c37a97bf31324dd2c35c227294261ac4a459a192fe3ef293bc28325096cae13d96669ef728241979480b47319d4108822736aa5e1cdac8221044a68e47bd9b2b140a49dc4bf99a0b65725fc4a74f7bac5e231c3ff85e70bca449c88d97c71fee409c7bd94a1129168e6d1c9b2b247e231c3ff91272236409c4a4523fb65611cc5048283247e19d4c9b875f212968e650288c70ffe449c88d902734722522c9bc4730506628424f8151013647842035095929242544079936b6b327fcdac86ff0dfa5d94d675b5993fe1d84bc395e6b59f19a44bf8952a23f1fd488f50f588c264fc22b548d94021cdca46592db25a3fe2c2bd85731a62812c19c27530655b3602396ccb62b14d4d8a5623844a5e1cb1198d30e86118c4a457bfaf7e43d476f9aceb6af5b6ca9c5b55a59e280281ac81120696d4e4fe87850b5a53727f4cff71fd266dada8ca0508d20ae4b4e5b4f829a3fe2da6d04f053a611acaec28132b95a7e7fc942300865a7a994cac525755476a8e9328b697282425182832c196d264ff846903764df2cbbc27932ed56964ff8469258e0544ad25b47aaea6d1688088aea4030f1c9005859b0b22822da1c2792e696d0675d8ebd140e0ae4855829108fe5faad9fc185058a3e32d9ed3751f3a4a5a889c15302a2444ac6bc9ff04764c92d0eda1d1409488e77e8ef502525c542ea54db8946127c504886f25e9667e49d999ea9cb49b412a94e4a8a3281ca2894db2446635ad9dc0d1007e5d12d9cc66912916cde4078950ae2f1bd4b8b5b3590fe220487b927121296cce32f9b3192fe253ad97c65f12fe253aa66c9ff02e65332a62c9ff0cbe54b4a625b2d91ce1fd4c1e5109a4da1e048845b2b88d20ae4acc5b2994022774ceb5b27afde3fdad92c6433629621eb169886b64759c4c2856e193fa029cb70510ba21665baab8c2d52ae14d7e160935eb2af08eccab5b2190a6430ad8fc9d514016c767fa92c731956c6e500863f2fba1c0c9ba5b1993aa4c02d8bc1bb029a06aa8f2c27b23c96c564c386bcb627281c1ed829d2fc1443e827910eab7756ec7fc51679012459ad61c5090a4640d2d80c87911be202c2ce88b70b3a6c04502880b0cf26c449c694070fae237c4be8953236a14c4d615b1192fa251ad87ca09065e6aaad61ca0526ca212c81a831135856c367b38f6324cb25f49325b0bb12a4bf2d84c9d32ec62af497e5b07940608f4a7890e6b60b26c485f5b03865e55dad80c87911be231c405859d116d6bfec4a86ed35e56bf6bc5874b21cd65be7fc91e132dd4d4628d82e726a16bee29a898d21a13cde7978f3707f56be6473908ab5ef118c8855823b04643da9a9ca0505825bc2d5aca05356a4d4ad28ca0505826942c4dc5db31366bd6c408a04b5e70924a815af193fe05340dd9322b5df55647fa5aed941643ec901502da09e46bac8bd099322d5716ae2902d13fd6baec088a67345d649637a9924b5d325fc23f8fe29f533ea47cf936eac6b27fc0209634b5cf53fc50054919fee14aca485ae587aa607aa6ccf6529b1630e50089df095547168da8970a0df2814c40906eb50b6a145035aafb55e2812d37d10134dd6a2e3fb9a8aa74b4e948e2590b90ce642abcdc6f52f355556a6f9554a3cf409c8f3562bac562812a80cf692a016ac6d588a02a1134224c6157459d565d12d23c86f348d)))) (q (q (ReplayFast.packedGroup 6 0x4b3c50058af93fe0544c575a8793fe11ccd435a7b901269ead43da8713fd6886daa8a83044a088410889ff2b4a67440a88eeb1dc63b5c0fd81f11e266884814ca09219a5a2adaad78736aa204c81489fd01be4734504986b140a6d5440990af36aa204c81489fd2f0e282cb12986b140a035c112821133b26d5481489fd1416035cc358a05353e42dcdaa986b140a6a7c53988132f0e5894376900105065ab487b94452eb205241fe59d9b3b227fc23986ed10264004c58814725024bd4440887f27e643dacecd0b7308542be50382b9367319d4c55c97f128d4fcea3893f2ac4b40a44fe80df01ae61ac5029b55102608941109787239a2824141849f14165894c559b39140e6a7c53990b7200242bc0a4864324f6101c4979787131a5ab4b938fb933b24182c55d62504225e1c110822536aa61ac502902913fa037c40991cd1412282c24f828313fe631c2399add314205449cf84071dae026c96a892f31563fe416c92531e56591c4558f231f725cac857864320c2281c15c867512fe251ad9cc8130572437c0a49b38a0c341848d0998936455896108978704420894daa986b140a40a44fe80df102647345048a0b01ae5894c9b8a07216e610ac9bc2112f0e08841129b5530d6281481489fd01be204c8e68a091416035cb128a0702922804c21974b14e627fc76b9936ac4b437cb12974b14016ce6d9c895f236a49ea8e6d6a7141540a6c358a0536aa204c81482b9239a25fc7f151cd941661ac5029b552052204cbc382b7044a088410889ff08e64734c5898cb008e0b6416b8f072d4e282486692532c8228028e6d86b140a27fc5059b552052204cbc382b70442084486f8ee32d4e28248e698a0a053281c505986b140a6d5440997870746239c81493a9115e48bca03988134f642dc7719ad4b4f769ecd885a87a86250a486680472905620650388e736aa204c1d18a0b275221fcc3582250422281cb008a0531024004b009469350d620680098b13102479ac35db55074661aa872c8d121c961aedaa88132cbe282cc358a07110221fcb5986fd1fd15ace11096b31412282c43f8881304a61ac5039b5510260894bc38211223e231ccf9511f893e447c8a1963122d625f446d8fc102a262849cf96db1efa6a24ce88ed725aa3c4c7fc851b349e438c3a194810682101c8f0980d124620d45009477234643da7e0c9fd1412127c1109787042227fc88687612d5251a428b9a891f4241cc3ab980b315a159c7e081532e564f949b58f211f1e6244c43511fb0d6281cbc380c913fa239c88f9407019227f406782212d662824505986b140e6d547658813044a084404e849f2c1e09ec7fa9001215e0524b9381fb361a584478489ff2bd2010cac359f3b0d6281cdaa8813336e5accc358a072f0e6d54505911f13fa03244be80d7102622bc46d88e510fe220487b99f320025cac85b8a09218a488c3af887f11025aa4a4c90150a2e44c47e08a16a44727fcd6689bf349e4c02b09c27b2e55450ea759142ad676d5440997872b6a282ac35c67530d5510e7c98ffab0d761acdaa8ecb1026089411097870422510cdaa88132f0e4b0cb598a091416584cb598a0936aa4b0c16582210422477c91196b31412282c3769b55258661ac46e88eb10265e1c91c98fb0eba579ac7dc2cb23be63ec076915cac27231cb30911b224e584c376875f3139584e1108a0b36aa0b2cc358ecb044a5e1c1089613118e4004c56814921ee10fc7be91830bca634ab09cff51dc64382a21c9fd0192035ca2188132cc2584c50592c30dda66d47f996030ebe231cc0c90c50a1a17547f097e4ac27438424f9a8913fe05449cf961312fe254aa21ca092b6a282a911c09d315948e63769a4b218a2314bf256b3b6aa204cbc395b5141561aedaa88132f0e231c457515d93fe033c5048ecb044a088410882cb2efe118cd8e98fb1e0e03ac021915ca287231c4ff87610a2e581c40982dd236a4aec85e8a0b2286198c33398d9a1ee5982daadb551412127cc6c559988c25662c6cca0b31b25e1c3b0992514016366c6c8a07141661ac4fe80df01926d54504822504420864bc3821113fe5acca01828304f60a04502972b118e5de48008147224e43dc28697c7247246148d891b52a725b6c052875f24466a8ab59c9ff141661ac4fe80df2f0e5accb959443118e1ffc893911b204e410c8da84631291410e3ff984912ba25fc4a95443b0d627f41088221044a6d5450496b32e5627fcc658643028e282c50284732c4a6124203892f349e25fc49056b3b1b2281cdaa96b314115de63ff965eb1b3282cc3589fd01ae036cdaa8a09044a088410898d9140a0a0cbbc944313fe410ca2189ff36b26364502986b13fa037c5059779044a25f41089b5514120a0c40480d701b60884bc3954321b622bc88d981710fe409cd8889532482282c504942b209e611c5005241ae566c7480098493162190c87b88ff2f2620d448f5043a62e410c92089ff14120a0cc24814731965bcc2038f072ffe3cd419a97592fbd49067fa833124823be486691ed33726c7c0a692812601510ec6c8a0530d627f4505977936aa282414180d701b65e1ca2183fd02a65a8c5048a0505065de4a21814907f95a8e7fa833134e6436cb519a8d21ed6d66c6c8a0530d627f4bbc9b5514120a0c06b80db044e089411082112ee6) (ReplayFast.packedGroup 6 0x54e2cd1c98d33456c76a379b1c9e633cc41fe5b2594120cbccfb5af98b5a6be2b34cf6d21f659a28ffd1ff02a646d41fe5013918e145c41455a994061644ae356078a2e581ab81d9c92e065b12ab6d8952ada28029c7c09d301550fe5038315260d4aa682d92a8b47348bc505503baf16167c7f75a8f8c826a3ad60ca0907866b029b0c97f33a56a3613c83fcad47121c82a50d994021e2c31d90d8b63f27f42d3857129b966e64fe88e324d147b65018669253d459637d9164b1fb2364c7e586393ba618a8c0ca09012a4602a2bc25532ad430e50390bd218626342949456a6c7127412583af26c55a667578ead2d314a7e501859f253d48ce502851b246549061699772a5b7131496d5b5993ae601689492fcac7b1314b1e5569aad21762bfdd7fb155a6012821c97512ae254abf2c73714013fce50288d12ebd634eaa183ad317554466ac8a07278e4f2ca889608a2bb543cc8d9204b1f7118c0a881f11efa615a91cc27f1ff15266404982cae8b076c0ec91df1fea4b4401e9744a44743dcb0a5055940e0f4482a5611940605ccaa7531fa63e3fdad86c121008603da765d00734b54e66a789398b3d3275ccf44f2182e643a2bd2d7a5140564ee4e6993aaf4b1314bd2536b940e0f5cbf0557d8cf22044abe59f38f1667cac12d82510de0dbc1bc8a08a287281c14a91429f831e2ca3c538986de4e2480f9989252d450e1659304b3e714d44739478a72f4e5c5015b23987a4b2cd91511f8eda1d8463b8cb91fd3541cca352d3898a677496951c992ba1ed48e459638476658a8ddd71f2a3246ea881c3ed220558064739600ad67231c88d51e793aa1bac8679248a6a3500c9a8588193fe052c78781f6af0f44dca425adfa19a6b7c7fc5917b22e4eb2c77db51140a19d4c7797872d393c1e8138946b1971d6c3b38a16b6335d64d8c593792fe254a797c87f31394a8e40991b5087e481ab61c6712d854f2633a97baa78f4f1c9e4989f1ac95d5e463859f224e446cbab553780ca120c9825a45941209ccd225365940e239c3e9988b26c93c964c68f24a75742649d5596bb2d62812c76d8ed1409532e50387f7299563b685e98ed2a6d63be4bf867531dd4e5e33a9396b48b3af475b9a4514114ca699492a29e4f3c9c7978370abbb57745035b23988a4122791ca0920365a02b5fca05058a5afa830c09326714fcecc497d2a2bf281c75d8ebd22bd644e75e8eb73225561650093892b0a27f2940c2cd056e621450258b18302037cc918a00a31347d48c455c192fa5702bacd8950dea4bb2c62c3c33189511626292dca3831fd48e056ad8da627fabafca050a2e5d7a7c9ca050ffe27fc50289651f25566615c9598ab03172cac059d991963baab12cc99195d49364b2924ca15f461cb55586baf1a5de456e962eae77407cd335959940e355c94c9958a4d327f43c592689f2728144638517324e3e4cb9d50e1940e43bc4bf9786b3db25fc490505992124c7ac62c9bd31894076a34901ca2bf0f44d6d5493940a033c8ef90b704ee524a94ec5592b413d268ca8a08b5271bd498055638cce43da835c97f20d5644e866827d2661579e4ae96c2b1fb22f4458578790260ae44a352b5852a50dac99c92b125a557ad90c52736413c3e7878f1326416c26d848a0aab633564bc78d65278e56c48a298e91b4e4f54ad393dd1b725d24b4a8e171c4e496c8cc909f32664ad47118e131c065c7c6da97871b4568868da8469129d5f8650382972fc1484e3b0866925353bee02d931aab77237c8bc526184e64982c59c4393165686650390ab090e6864add5723ae463becb7f5a859d7a3ae44ff814b28464faacdaca071ab25ff49e558c794161bf4c094ee394161bfcd2457879a965e1a775c8af15ba22b2da2c8c736896d568d892e0af0f67246c951cda39a1d043a4978736aa3ffc0678eeb01c63b8c06b89fd14161bb437e98c7118e4a9488090f7115e460c28699b4b18f28147ff91472eca2824d6a849f302a550c4ff9385115e43dc9c9850b336b17942ea5b55b6aa66d407292c7239a282c37f86fd2eca6ce2b1bc1511dad66d68e68a0b0dfe1bf4daa97872eca66d422692c71ffa3b04bbd90f7228e22b4b1b8a08b36b473450586ff0dfa5d94d9c5637a80e58dacf3d0f730716b6e50382b735b55f0ecc497c2a39b47340729b5501c64b1cd9c88a72c8228028e6d787239a282cba58a00a39b473450089fd0f026d5406b80db258e282cb20888110fe409caff8a0707b6679c25192cf141227fc1128221042266d4c50815101366ce440987ff10225d94502900108e6631c855972b350a3b5c9099982abff2024d8851cda39a282ab46c6692d194736daa822504224734aff8a053442204c40498fd2bce644c21c8473236a6ccc4ff5913a90a3b5aaf3db55140a579c21c8473236a6ccc4ff55e7af0e088411294db31fa281c5028227042252144ff93212bce1d0c39f875f322607dc0f896db29ee558c7be9a931ff2615c805828f1e9218148fa929d140e6b64d4d83d9079a457cbdb886f2a3e282294ec97f253a4162d10d4852bfe2814a6d9a213671558ea01828304fe558ccf658fd82a252144ff55ff84425e1c10897db141257fcbc397db14126d5411282111dc66a244ff8151310a2a0cc7e55ffabfe4382c7ed8fd258d4736daa80d1019e4b1cc428a0530b2)) (q (ReplayFast.packedGroup 6 0x18549da563b9aae281ccd7963aa2bf0a3c8af5bc5901265b2de1c6152ad16bbea799aeeb78367145005bbfaee63fd2b81cd4d1ac25c0ad8bc24300926c5aa8eca0913fe0124a8e5bbd93fe50f4a415b5f91ba6d7adddcca32fca3282bf1cebd1d765ff27bccf771ef25f8ab8fceb31d6a5ff2b1dd99733c66ecabfbd7f72c755e66bcc971eb7735c4ccb4504b940e3ee482595a2b76f281402483c3050650745389332ad475a8c5034fd1a1ee22b2842d0851fa16ed602092c6b5db282c3058609250541968329aecb56b500c1419ab4a5e7233442792baab7b167cade50c9940e5b14ad590c925e56c563ff9b14b42319a4d085289857a50da912d225251156becd795aeb767352cdcb5bb1a0125ff2979d24527456c460bc817736216b2e1669acaae3b27f4052971d25e56e5edb39b96abbf5934aef5baf9f720f54b655bad85820eb4a0f56f992fa5be2c6ac9d531aa43dadd5c9fd014a049c1e792f2b0e7468448e904f30e56a9e503829d07b66a9a8e0c8c721ee4702adec8792b7951be4ff8ff528de564add4d1b508c6481add3c0f301ea4adadc4d1e131cd425661e9095213a6e22c74c86f135d56beccb95af31d15c0614182f6a55706540c289ff14164aacb808a00a557065450181850ec227fa9eacd4d1ab256ac6b08d93331636a49ea93d91b7236ec9558d9f1b4560dec089836b6e7281c23f9b72b74b204ca03838b11596e8ecd08c772a0d510e8e6971a9fe727fc7f99442b6f746c4dbd580f93fa0954c075ba18ba23e6cb765b81b7022822aabc18d2aad43c6502960721e156f646395bcae0b52ec8bf514993aa4522d47c9d5351d6d2e1e19b4aadc70cccb715a139e2e684a914c97b24516a569d698b52e264112996c1cf26594bbe50190e714ba4bba8fcd1f9352a27fa906c9ff08c63b5ac00c9ff02ee11a4a2457999b3e5e62bf1d7e3300228149588a06affb5ff49069704b1cb6794c4f98e4b73f2824bdb9ac907124d0ad91d099364630aadcec10f26096e6e7fa9463029249eadccc2812871425661e9094b72f665cc74989fb13e3582dcad03914ea4c6adc9cd8d1106363ad9ddb3b1fe958de4ff823b2c6d5e4e4089792b3c3281418499e0b723060411d8234a52b2814184827f25296e3e1479a589fa34404c978ff69fab3f547e8935aab1b0654ac65b8d8b26231c4575b8ba90227fab98c9fd01ba5cc2dc4d4332b2a4282be6ca0706160f3498356059ed23dac37f9604a6d7281c7588eaf29e64daac8fca032bf2647c8bf58e787da624ac7ad42303320a0479a83fab5eb146cd7a599f9236667cc7a5099a1324124c7397cd27553fbe50180df04aa3fbadc3c96536656e16c41963b316960164ea9804b70765f4db593eeb7030ec4a105b7f93fa2ed4ae5909ca27f237445d88b6a5074a0c89f9300a87f281c147943eb6fb6a947869672b627281c9689b12b6f7019435e5b79a3624472dbbd10136296dbedb78a02a5cb500c93952a7a54e4b92dbad1cd04696dce14e83db23f7281c96891fb1fe96dc69d598b4b6df51a494f506380ca418adb6d7e526756dae64598b4a903281428b88c72575577e504832f2bbe520477a8ff8a66309fc9985b698806299c1ff597b90de65ea7f4c67525b9453648689112299423e847904931ce5f34ccd5095a12a3114c739b231856666a9ded3bd1fd15bf6b7e89fea9b33db4a6c5b19b632282a812d095204963a66bd98e8b31735eccc558e59af663929e3cd7933155e3ebc793c6b6cf5e3c6b35609ac124f1a853ccad214d4fbe65693eea7b74f6c64150a3a7b632129dcd3db27715716ae290a2a75b57149d650a1ab8a320284cd099214141fe84c907ea11f423c8505887b10e28229d2c17328ad4aa696692a8a9231314a3e99fab5bf6b7c504569f82e65a7a7c3c2df1f0d6d66dac8a0ab2c7658c50153659eda4d92c66c2b931995ee6bdc9490a11342249d256d3ae7e5b4aa28d4511405588e4669622a43319d490c572988c65ca2cf9c59333e5609643c9824ac7b0b34b1e57d990de5f6296dd2db140564eec9d8a0a9e433c8450158b1898a62c2994d329140943968728a04b6972704da55901b2022812da1c2b536856d962cf962ea403093c9005afdb12a6bf2d9dc2bb367554067b69500b5530cccd545b638df25f72c75d8eb2a314e560b89394acd33d9cb34583bb076282a8e4d1c914096d8606d82c5032a4582b4cc33d2d31459643b9164a5cf49b480f810925cd644e1479912a617258c465930aaa0b1ff4a8257c79ece5f1acdbc7f9336d56f63fa95bcb6bf22ec8995b2da1ee6cb2826c7ff118e43dc9c24fe9a77e3fa48265b5d8cbe6d6e4b29acf8ffe25229c9c80d27254256847907ea47f0ceca3653938a5a4e4acd0ca0119164ab4b1259e184fe4a2ad8bc473362d4ad619892b4b2a35d944a94fdd9fba07340e79950a2331e0488c5afb8cde6beaa28c66f25256bee3c29afaa107420ca28539582b24e529d3d3a733c16c56463859f1dd5588e427861126a94c4698889fea4331e0490c4f87a1560b84bf950d1a1a218f43628f871f79582e231946f08ad466e31e919aaa6f54dc50359e1b3c2582a987d30f1409599604e9664b6573c5c8b85503b01a100ad07cdff1c0654a492d9199341e5e8ab43ca0906ea5a1ab28c42508094c2650293092576500cb284f319e62) (q (ReplayFast.packedGroup 6 0x4b0ac3cc12313f954765008a0b13aa54743759bc1140661e41219bed260260ecbe98a0909466edc43f87ff3696545404c83792a265a14b40940304f649ccdf380ed23be40040a38fc7264a46d47bf9728b7cf2804a8e987914166fb45049bb737ce6d2ca8a80990dd62754be9930109460de4b429681280649cc13d9bc114065a1c75c9beb307621fc4409bbd35e2120ca4199c108a2611c3c581b720666894d8d9b46b3836f04ce05483b0f2118ca8e8a0114166fb45049bb737ce6d2ca8a80990dd62754be9930109460de4b429681280649ccde08a032d0e3ae4df592290ffe60ec43f88811376090c0b9948326464af4c2a952702a6534c49f9b631f8e55d4da390350d6e3e52d78ca012a3a61e45059bed14126edc4ea87ff307621fc44096e4b77b2804a8e987914166fb45049bb73696545404c86eb13aa5f4c98084a306f25a14b40940324e6544c1e383bd3782280cb438eb937d66c244dd8173090e0a74dde83ed35e206f40e0952329de1304bdb84a523963d4ad78ca0124526edc3ff8a030486520cc2a86410f166bc2dded51d140261e45059bed14126edc4ea87ff307621fc44096e4b5e3534c9ba552384ae52ec0d69522a4e7259493991e6aa2b5474c3c8a0b14026fb45049bb70ffe1bac4ea97d32602128cb439bc11406090c0b995152a3a61e45058a0137da2824ddb87ff2f055456a8a9ba935e16d2ea8e987914162804df68a09376e1ffc4ea983b10fe220437597d32602128cb439bc11406090c0b9804907866d2cdde80933676531c9638ffd23cd6f9e5058a0113aa6fb4a8e8a0930766f04501963d114e220443f96e4ac9f1cb4b27567db4123af4cb7551d94162804bec8a0930f254745058a0712fa2804b3e8a050fee6f04501817304862754df3950d0dd65f4c98084a329d66bc4ac383b130766a0443f8881258a281c50086eb11ce1e2ca9952c593fa03245058a073782280cc3c817329d66bc4121950d1ff2401c3fb92c51f7261fca6b90c2b2435a54c905be792ca6f9ab3eca0b2fb261e40248a0b13aa1bacde08a0314120f0c98097d3094659f4860833f29d66c5cb8097ff299a473cdf3572fb09a6cb2acfc4c52b9154765038a0b14021bacde08a0330f2090c0b9881313aa25f4df6930130765f4c25194eb110221fcd40951d14162754c1d887f110225f4409987937823f8cdf3927108a21a6cacf972f13f95476a8e9af12d3e281480396e508a2567c4fe88e736416fbe24a9a3cb7b3367c8ca9bd8b7db270437589d531d1583e140960eaeab0fc4243946329e65d52c3cca0b30f25f645005bcda4e25952c3cc9ff30b2596c5025b3b941648bc50483c305066cec15c846130f26f345005b3b94162824d9d9001292e43dac3cc30f30f16f3650586eb13aa48b4be89bccb7d727f406490b1301d49364ff876d24994cf62628fe2b7cf479c867897d1ec619b4ca85b358cca6cd2c78c23931e166ce6a59bc928026f52d9dca0b3782280cd4f8a073676024c5009b4b0dd65672d84ca0b10f26c22decd3cf37b14f7e9d793dea9bb1e2ca6e508391ce164caaf5b21b642420ccd952bfb11a389c92d93d12e42569c70194e91c264afa841d08314015cbe867972f2aea6f9ac53c489314d48a63c888eb245169be2f29a6eb14f095cc53558b9412406cac5933cb7d303248745be78a5a40d27cac5ed0be63e52df2c5932c5d6f8e3be8791142d6f86c418c8b27596f7e3bd94c8b41f257c4b291b534e553164b294c4b7b3569cdec5a09a84668247fc5bd7a75e6f5a9efd3df2f4566b69e993f527b266b48245bdbad2a4fe4ded5025a16e69ca92bd08f24ae4092deddbdb341d6f66a689bd8a33346649f0969522a6383adeed72124b6380ca945bdb9c0643aacf1cd57140e4f2ccf19608b7b34f74ba493af311a6f5ebd18e2727bd6f56ad3974920934f74c4693af1c4e427c9efd25b276145ce6da9172a7f74fec71254e9a9d24f7aaecd4e91c315a56b4a93dea1d75a5470c53d39b4e4f4a9e0cda71b754ee69dc93c0a77f4ee49df53af9cb24eba9d9ce5927654ec672c93b0a5d33df49745283a506282ad9dd0df36753d4e7a990eab1eb066cc7a54d99ed25362754cea92bb157161979bacaf271674bc95805b00a282a8f3d1e714155a7eb4f89feb62f05ccd8b5277a4ee2822d90db21140d4bce9798a04a097239c82554af8b3252bad68c65f35a14b7e96f8a02ac0b581450153659ed64d92accc3ed2b31457e8af8a06a5130cdc944558d85a25632996c46d2659486690c8a02a1434284ae2536388ce4d8a95ac2b5256956bead7963aa1434264850524da49a27faa67d4cf1fe940968129048ae0311ccb805959940a3504cac5bd38b5a1e0ca3d58ed918e63b27dfd0b91f7d6f0e2899bc2b07f0f0cc1f56bf940a0a0cb5f5b3ba56a6ceade8d3ad276d6f3e02f9b3eadef21bcb7b534da69a3feade6d7f32b0d5fde2cf86691f25600e456911b10fe51c2831c0a720c55d5e3c09756a6bf11849af5389a09e4e22ccccd41140a281c6ab9299333165666a59958a0630f7c8185517aa2e600cbfb54019b3e5002de5c3d1056e607aa00d401313e369ade4cd9f27a64f3c6d391951b1a6ecacc5c97f2119627e9e3989f33156ee65e68615179543266458a012b565b1486493a31eea6ee28adc67522b56f1e5e68bcb230e) (ReplayFast.packedGroup 6 0x6cfea23980511fa19e48b35413a8263fd282cd27b2aa66b8c5048a072696280cca1976f08d24164b0d94f0a0b36b8c503927b26965504aa999430896280c2348a09093e0a0cb249ac5830208ec0a896372db66b12aa0ca0935c6554c93d8a072a82280cca1818104765e54500989510124d2c82c8a0304760604bca81d9312a11a4bb799bf2e566cfcdb096352c3245fc07e8107021a43340ef81e327164ddc9f99776a0b36a3cace89d50c825ecc3e991a1110223f4c185541940221e44eb95412e1a416450198b125f96b8e93d8a07269627faa05c90f27396536b95917e9fa721e4dac534b930e20244af90f8b7af5764a74d4e937ad552e50389fd0a6a1e2cab289872a964d2c7e9955f322a653282cc9d720b219c433c90fb25f26d64403940b120e481a82cc987128e487c406880736b244a487d905935c567564af865f129d62f650398bd13f96c9ec3b9b26a023239c3fa8987309a4044cea5553940a49ec5039553130e40baaa9d27b140a231c50387f51406554c11d846302a206048a692d535ea4ca426296b3130e64648e49032a65328045028a070fea280caa9823b08c605440c0914d25aa6bd4463927b26522134cef89873096554c5038a03130e4534502927b118e08ec231815103024b54d7a9795312a46144c39918b09727f429a878b3096420aa59d24527594616502895d2d8619e48c2890f34ad45365038a032aa6282424f927b1402281446387f5293e243c4828517229a25b47ec8faf30ee08ec0a891292fde52cc87b8ff731da54b42cc863526765f940f790bf0e224ba2aa9ca05140e27fc3fa89872aa552cebf794b2a4f7282c93d91910dea2802cdbd9b731b149f632d86fd0dfe49f28c8ca072e0e28248c88a0324f6127c503985135ba50ec92498772da22802cf1d3f927f561464ff8a0730ee46442308a09050649ec5008ac122525b44c7384250fa641aab68d9e7225146468c89707140d46465028ba120fe31dc9ed9b232a0e32e4ca393bd140649ecc4a8a09093e37fc5038c7f187a46442628a5d1b821fd4b68985102a208ec9cf84632db62804cf18a053516281acf1cc2b241a3c3c9d59a5b237a3fe4ce78e0f0502678ca0483fcb0a3281c5029a8b13fd679e3e9963aa3232824501919133ce3b028c8d27b312a4644843ca030476421ab1dc98d229146666a58dff1b3e6f24a0091951b46569cba49721233149ee505927b2c764734c28527bac7628245038a0324f6281cc2189870cbe20244a3527b9d825c1ac21d63b1406610c93d8a0730ee261c32f880912a65c9c32f8809130e254c5048283093e035c06d92c72c42054c0a490cb216e5b8c87b90db341d5c9e4fe853511ce5c9c865863d308949ee50380df13fa14d450483ad01ca038c141849f08c20b04963927b130e0524b9f90ad2512239c8879a72b087281c5029843140658ec50499e71d81610e3fb98429d83127c4ff846302a26b340c0823b302a58dc96a8ec1258e6194a7883fd25665b6cb3f59e7940a281ccf38a02a33337fc8cc59e7b0ee261c4b296c333cd466670195d92a52496c9d891992f4558ee505963b2e0e281ab1dd63b1412127c50399ab13fe6b74a1d92491ffe280a924c9ff08c2127cb0d9815258d66aecd5963b1402281cc3b84611412112c93d815313aa432c92459ab940e66acb835bb594120ce48c059abac76282424f8a0733566b74a1d9acd131a3ffc24f8a03030208ecc0a8a012a6a5694884864136f26cfa7ffc98d08c228044ea87810c824524ceb99c30fa647e432d947132ce3ffcdda937cb35727fc500974d13fe2804b1d8a07140666acae29387140e58ec50099ab2b8a5c329c3d387267227f4500864113aa281c4c68a0313fe2824921925107e657d48bf926d2e7549465048a0713fe61dc2308283093e49ec202865f02a6432c87b8a010c8227549b088090ef61e34b6591a122ce236c49b94c8a67319044c685350f164472b9dd9c30a5244729c3c4611412281c1f6976f24f605249c382c5216e5b8ca78809524865cec99c5387940e261c32f938713fa14d43c5859333e6239c90598a524214e1e504976f05061184c7396bd07da127cd7592432bea6e6c404845736c24e1c205925135be4334052908106d15c3643c970cab8b280c2308a090506127c50382c12de20eb498c89872b8a607c94389fd1f72402429a878b0b2667ccaf7934cb35727fcd458a06a96746b47fb563bac76282a8c8c9ff2cae28127a7c9871e9d58ee500963b2431614690c8a00b20f461cc8759678a52659accad3e133295bf663b9883215e4e9ab1dca092c765bf44ff8a05140e1fdcbc156fd940e28143fb89871402127c0c0846302a208ecb7e864113aa5e0c8a48fd712423b5c3e99235089653ec1fe88c7301a63fca019753320d48d650089d522124bf489a99d71f2e40cab7ec463140e2814a1c94032dfa259491a56fd893e0fb4a7d84632d7a605411d9acd02a2060450392d52dfa54e4a789007013658747628ebf03de08247788eff30a244ec10a9190b0a30fb450387f714024424b0584090816614450387f7130e2804a5988df335618d4a655851b0a242041b5563b9402281450589d5258619c433c90f725f9673e6458c95140257ccce79b82b64741fcd9159e39b1e2824cf1963ab697384cc90563bac764514dec5bb7a066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5004b1999611b82408c6d18d931b2a363cdc998f310de63749c299bca5935b6cc4097c4b2c3127c0a88a0508e60a0c1fd8431075a6584964809b2f8966b64bf8a010c8227544908fd713fe3f9c501823b02a22824460886f2f6666b43ff92c3375219c433d92ed2f2a46a496a99d124da27f4bc69af522ca68acbd699150d7e17b429293e6b35b563c5d0907f18ee4f6cd918fe719724ef4a769507328e54446ac99af2b5a3634ad78a09140230f461593ab140a350ca8c92b11a9650044ff8a030476054443797b312fe19044ea8921292e32e47178c8b1b3e364c6d18dff27a64f646a18e0f1ab258ccd7199ad094663cc70f92212db64014c0653e79f6a3fea8e2cee106cd3f9ea769b31140150ee24f943ab37719d44ab897733756cc62cf99250ece1bd43c0867513fe25fc32089d525866cc4a6d9b390d8a28144078fe7238a25cc9f3907728764b3c5045077a0ee611acd6d049335a41ecc8d909ab2873cdc998522198ee48c48c992213285646e63b950f32365214dc2509398ee6c8c63f8c3d13fe30ac9d599ceaa1328043c592212a12424cc4c9246ab5b6794c7292b12b59408e6ff8e0f2e92623481193e1275e427c9d8925b2a52380cdea8f492e41549663b8ba1275662d4a92525da1365f8cb8f8f7920e2643c92e8bcd17965c4c3099968a9db5c1c50556a593fe11ccb52559598ee2edc4ff8c8b187a2e8461593ab2b2a27f4d918c7f192a28049db94ed29fe6ee4ce65485b7763b94b3a527da4fa5212c86c535130e4594bd8990d2c75563eac78a0aa9db31dc61589ff187a2e849d594ed364631fc64a93b72bb66a52acad8b52b2a53b284ecc7717426c8c63f8c8b192a30f484e597798ee2e84d918c7f192a41fc9ed950733ea429c8579916b6d76dac8535b7193fe30a49659b70b5c7367c6c98da31c1e37fccd893f5311a4f849d797a32762496c71395291c3e38847018431127659d48b9558f9402563c9679ae2b20b383c6ff988d276a48c4b908e271c066d2e6ff8e0f24626d2ac9cc9870cbe5feab52c1d903b65dacb0d8ff4af232634320911cab1f6b8cac78a0110de5e428c6c95f23196f7650184c5032a03948bf558f940e563cb835bd79c066f5a84ed09d339d6f56ad39749311a4f84dea93af1c3e388484f843112764ec4b3a9bdcab1f280cd718a0710de2304ac796a5098a41a42ce96fd14015a9650396a532066b8ab52d6a5140608ec0c09ae310de27f4bd99794ad4b5a945005583b0ee5b4432089d5131a21bc4049bc52b06197cb659217136626e4472883532715a96503958f13fe6b8c93dd8772da22754904558fb5c6281cc818a012b1e27f4d718a0724f643d60a88463140608ec0c083ed118221bc4c3880921ea1314de296cb2d4a570ca2384a3136626e4c829977280658644728809130e197c8c691550d2e5324c94877b1fee1b0441a96c6a1eb05442318a0304760604bca81db03b242dc87a82792da654d488480411f1a65240d591b10cbe65eab0cd61929e2414acbdc6d30d8149eeac789fd35c6280c503927b32f5427684e95f3215f6ee4857597b940a1fd40a88463047606041f688c110de261ccbd9a8b33be58dc96a944735ea128cc82996b34b6500c9a89007261a42f44189915127e18d4361527b940a05442318a03047606041f6886f098a62c406f97952212076c0ec927b281a58dc96a84572ea664fa9e0cbb713fa2e84a6893c11b46364cde39702b1cf27f406f98e7371253d4b70523988c25c4c8c3923937116f1ede393a6ab1f28045039ae32b1e11844ff987707da4e7643789d5327a58cc9ce87d30946500cb28906aab1f27fcd458a04b43b68745025753a8066bd40a88463130e23443fb82e7261a65acba9893f2b1e638c7658ffaadfb679cd6b4f7393fe4924d6e55e5abca234426299dd20d21674d6b5525aa4a3dccb7e527bb5162812bb3c3ad0582131424f846107da0a0c87a966b032a064cbb3809b215a0d52d0ec96534396b8e5059ae3140e49ec4c3867532b553b65d094ed316949ee93d8a00b51f389cc90527ba4326b8c93d8a07351e6b8cba689ff0dea1e047ba859f24f6281cda98a071012281c93d9ae3300622f495c5b5393fa6d4cb149b1f0a6a4dec80f860b0c1255049d4880b100a6294c4e94710c761d9c9509840a753239c2cf88af2752173c7975a8fb51e1f4c4ea898d0dea590485f888129b2668ac20d841225648da95cc6f50f02167c33a99250eb64ae44729016b00728247ba927b35c66eb450386f50f02167cc0188af0eae239446d875b2573261c4a992b9360a57c2dd6c32f098a6eb27badae324f6281cc6d8a04b52b31dc5d09b2318fe3254d4a8f751eee6b9cde85a9598ee6c8c63f8c95187a4eac8229a9521116f469229bd0a113422485793b6a9db53b49d69a951eee49129bdc9d126f5673663b8c3d276e67348445943b16a6b9cc415ac5830208ec24f846331026b12d71ca0b140e6b8cca14f71931a27f43c589d51ee16b8e5008a0724f6280cd71955313fa164c473934b0302677c404954aaa83282419792af08d2060411d8a09093e0a0cad29637215259242109adeaaa7280493d8a072aa66b8caa0994308a2112c9a5880908d2280c0c08a09248608ec82c9a8f13aa190482787d323426cfc9178881286e60c481988fd2c663ff429897932825) (ReplayFast.packedGroup 6 0x250c7dfc7d5229168464fe937901be6dfc500974d0c82282446096cf13a668449368fbf23562824b678a0136fe27f47f3958f05720f5c83351ab92fe46a48a49b2929c63ef4bc487d523553efe936989512fe6ca2d08d58f1fce5b3c4fe8a0107ae4de406f9b7f2e9a282415c917f20cf19048339975308e1124c9e904f0b3a142cd569034b5c361748d5d1290a1646aa9bcd6cf13a628244359b7f1406196c3b088c10b3e4de4b0292d70ef26b848ba89b912fe5d94d088fbeab070ae4ab6c05b061e59e2c75cd591ac263aab77c78b0c8227544bf865f23ad6d0e955947d2bea4b1cda156cf940219044ea8a09174241fc63b93db3646541c7f39b7f2d9e5bbc65c9947277a367c9658d8d1bfe31fc61e865f12fe595c8468921140a350c859960913fa2edc8a2956d18524eacdc18d4b37666f24ac19b7f2cae28247f3958f2d9e5bbc4bf8a010cbe275484690b313fa281493d8c3d176e4b2cab68c291972322ca9298f31bfe350c5d0907f18ee4f6cd919507328e36349de9609228a31fc9d59b8337926ecc6cf8d5927824f646a599c901be6d34437977d2f66190446098dd288e4824d718953094650247c3917f30be6174a7286c51f7a1a448d555839b82560cad38d5933924f04ba48e0f1bfe62349f08d9f1b1a364c6d18a0917426ee49d398f327ea5e647018e132a524eccc90909f1c3e4ec4218893b24c659d4cf14f8785721124955819328fa4c1ca0f9b4325523e1ab77c65b1402275432086f50f026cf44bf91d6ad9f6dfc501974d14016dfe5048fe72b1e27fcdbf89fd2d9e5bbc1f684633572566c40985932d4d5bbe50196ef14015b3e7f38a0913fe118c50096cf03026dfccef815104764b544fe859310de6bd446097ad0c8227543c58593047606044bf97b325f23f5c4909291094664547fd98fb0d7e17847da52918dba4a42b67d21914015bbe43783ed08c61bd43c086750b3e5bbcb67959ab6ff3f9c4ff8a0914024864ab6c23b030227549679795312a48228bac9b322e96ee6ddc9187320956fe11f95be9fcf282c7f3956d13fa462cdbf50d98df24362dbfd56d1fce280450289fd36fe642c504943b2ef627fa85cd505376d55b65008fe72ef655b2828cc7721365f8cb8f97fd321e4142bbdc97f34925e747f15a8d92fe63744a3556d9fce21e4dbf8a012432275cac789ff2ada231c3ff9a8d14023f9cab69b7f2ef621e437a859f324a66ecc9d90b92f956a36504849f302a6a34bbc9b151dd64bf42ce98952252400ccb15a8d893e4864c0a887913ae037caa296e732464bf292ecc3d24b942e63ad8767217155b64ff8a0102a23f9c43c9b7f2432563c5028473319e56c4ab684a335196dfe5009b311fcd53b6bce9a48b217275c883990b0df24822761cec3373556c64ff943b1412525cdc95b3190f265d4a4b9b58b76318448aa5b71987a6dc29e8d3d12e42569cdeb58eb98ee2e84b6298eb1ef2645c922971337614146b899050adbb3b8cd9c98c72ec9628e23991b531453f9e5058fe718ee2e84d918c7f187a5b74d9892cb0cbe56c4d9896dd1fce53b45009b5d187a31dc5d09b2318fe4b2cba68cb937066dfc9d58c292432563c32f9769140a633c2398cb9056e5dacd1b80df191654d464a81972be64a54c875769a13a2edc2c991652ed217d48a3897f241556c65048a012e9a32e4dc193ab185250ec50289650ffe25fc4a55b7f97426dfad98cfe729da2e845009093366232e2d46c1db29e2518cd4656dd9fce563c63b8ba1364631fc61e897f2dba4b2cb2b9b331fc628148da88132b62282424f828314025d3432089d52f3a32e449097d337064eac61481512d3a0feca74c431085e6b7aad8d8dd14015b767f394ed17422804d988cb921253f9e7f38a0aa16723042c9878b28b242ca7f3d4ed1ab2367c6ff958f174241fc63b93db3646541c7f38a012e9a32e49de99472a2266bcad696dd2b6228246c791952b5e4f3ca6893d929d256c45048fe72b1e595c32f8a052e1e25fc4a354e99b82595c8ca8d592b5e5344ba491531c5e37fca8c8d931b465c8470195d929d13bee14e984f2a623bec768591daa1e42acc8e977d053a457402d881335d24c6aad8cfe71402197c4bf98dd128d5b76ac78ba120fe31dc9ed9b231fce2804ba68cb9277a53b4a8399472a223564cd795ad0cbe4b2c6cf8e2f1bfe30f4707897f0c8227549619b33369a251c4908a051a8654648da88132f3a352cde4940129b64f64b6e91952e1e0a0cbe98dc12e926234ad8865f12fe251c4079497327956c66c78d932b62368c70f9721086210bccca9adf1daa4fe4759969d1d9a4fd4614919731e60f6ccd656dd92fe197c4a3880f292e64f450459ad976a4e9ab87d70f37953f9e4ff8fe7140266b4b6e943b140a5deea4b92c32ef619c487b56ddb35a28047f38a03141221bcbbd8a09140a21bca4b97b337255dee3ff89ff140608ec0a894972f664b0cdd486710cf63b5c8d4977b2cbe038cb19946309465b742015b9392fe27fc239963331ba128c4a3867b20a566b650089ff1fce280c11d815112fe525c32089d5124266b424f9b930ffe4b0cdd486710cf643dc76b97b325916e4eac78ba120fe31dc9ed9b231fce32e49de94ed2a0e651ca888d59335e56b46cf99ad232a4f3c4bf8a010c822754490949713fe38bc6a195191a96)) (q (ReplayFast.packedGroup 6 0x483c7ee9291301a5ff47fc95af2d364f3ca6896ab26624f64c418d412b56426cd714fcbaa064b0c3388feb141219e4af197b3187a2e8432f8c2b275627fc11d815120fe31dc9ed9b232a0e621465c9947277a19ec4bf8e2f1b1a37fcac78c7f176e673cbc78a01191666f48a2864113aa611c6a68921209e6d9c87d92c9327a5b6ccf38fcb1ab256ac9ea9ba928026b8cb1b988124ba60347fc99431a81540e7f58a091fce2974cee897f089610f4bd996572c6e27fc0a8823b140219044ea92c912425b6ca8154e3b5ae2802964c9d509464be2a02d2c30cbe27fc11d81510ce219ec4bf849f140246cc32089d5376e61b4490940537525ecc9644feb9fd64b0c32f86710cf619e44bf8a010c82275449089ff0476054424f90f731465ecc96450fba58619c433c90fb32ea480c37d9bb6a59358dc9644feb893e3f9cac784c514ba231c22884450ffe595c4bf844b087a27fc7608151302a08ec9bc92d52bee6f949c298191d7e68947f552359eca3d8c2ce92a4a6f327fc11d8151093e0ff4140953936ae026cb0e821503de3bc4b9256cf8df258527f3d58f1fce5b3c24f9379246a0fb4a719b7734a22814bb3959908c26bac0c981952d7a282c502846105060ae423f849f1402482cb71977f35be4604766830f22425ad2d28d58f1fce5b3c9bc92352cae538adbbd58f1fce5b3c9bc923513fa6ddc502959903260654cec5767940a0a0cbb39a5122930eb4dda5b77ab1e3f9cb679379246a595ca71c3ed08fe127c4ff9ac5302a6b34b0581d925a148d691a8a0ab38728043c58641223a1494ce15235a46a595ca71509d98ee2e84d918c7f1916325484e8a00a46b4de4b6792351fcd538e9bc96cf1fce28147b98a0129c66ddcc2d54e39fce538cac78a05174231dcdbb8a0126f25b3c7b9974d1972452415c8dc11f625db41fa8a0126721e2c83f93db3646541c9df8d43278a651cb048a0505724ac463f8c8b192a19044ea83db24866764b9595832bea633c8d28ebf12fe6dc488b911d27de643c2929883338663cca0491989f631e2c2c9864113aa110c4bf865f369a530c8eb91b12b46556aa71ca0122921e2c2c991b326f25b3c7f38a051ee61184141958f057219044ea849f2c42197c4bf97f302a65fc4a718fb136c63fac7de8ff70f92401c2b591c32cd6448c54694071f45616e43c864112fe65d4c2d92ff2ec660147f698fcb3b3490cbbf58fd8b3a2044c7e90f933b245528a4c9fd14024de4b678fe7140a3dccba6958f057219044ea976d07b6490cafa897f2292413cc9583f5258e5cac8d28ebf22fe49b488e883908864c128cccd4b36ce639492f96c51b2a4662c95c6412bea25fc49084610506127cb10865f2fe665740a4972b1fea45fcac6926d1ff2401c8eb51c3940a3fec8fa90072156470a8d6d007235a59ac7fb94070b3a64aa8ffd1ff26216ddedbb8a0a9f4747d47fd8fa30bb16ddeac78fe72d9e4de4dbb83f307ea44d4c309657140944d67f39b7707e64de41fa973f1506280432089d52b1e0b34b67849f13fe3dcc0a89815030208ecc9192c712fe58dccef92d5221244d4d9e99c31d7e42344909915203e659c7c292910d7e27f47c483d72cf24bc4b988f411e363cf4b0e81392f8a04ec75e925906556ddeac78fe72d9e4de491a976d36ee5cfc0a496212cae2812dbbd58f3796595c50252359d8248d2d02d80d093e4444cae9a04a46b28044ea89ff030208ec4bf9923242e4bf47e692349d8715b48bb5a51aa8a2814d28959908c23b0a9bcd379141556de104974eb68b1d84da295b7221a5aa446391012c0e6ddc7f09073336e4fb49f48566b43f27fcad292c7343e3f7a9bcd219140146ae50186f50f0259049ff92dd0cde43dab67d6cf14156d5e4ff815136ad5b3e5008a092d9e46ac7f3937936fe563cdcb920b8b264594460886f0572197c9c291472efa250482b920aa0a3549482856cfb6fe5b3cdcbd65714095b3edbf8a0123565d3465c8a0910de563c9bc96cf1fce0fb415c84612b36511c61484a3136626e4d759167372e275c904979d2d96238446c97f921f3197c4bf864121f26f7c3625b979b1a31dc5d09b2318fe4b2c61e93ab37062edc4fe9239331a56ac6c98d5920fe4f6ca8399471a9a6e5c9de978f228a28246e091531bfe563c6cf93d32b4e4f04ba48da32cae64728b3c65f1012261c8b396cb12b254aac8eca0910de37046c6991d31e64ff2a95d14b107a1deca9551abb6fe46acb2b8a04a357563c7f38a0126f2282490c91ab3687640c2309599059a11fc14e83d1368651f49838ed303b6038ccfd82df220a6e228d5d3792b1e28247f38a01243221bc16689fd118256640ca819308c26d0cbb5947d2356076cb4c92a9283e128c24d83a92b72639a8d5c3ed35d60f5c0ca819308c20b34da1976b03b64aa485590dd00b646fab67ca030cb6167c96b9605228d4ff6b9093f51c064fe49fe95d9351d4de67f39379141228048b296cf36fe46acb77897f1eee42ca9bcd379140a595cdbf505198ee2e8484d90511ef240247729964a13b4fbc84e9b70b1d7352cc75537994125b3c500910736fe5d3432088c126f23f9c4fe89d323566844d948fe736fe5b3cac782b91402282488391ab13fa0f6c8335b2992fe45243ea9b2911825e34c6e8eeab65345fc9369b2929c66b847de51aba96e) (q (ReplayFast.packedGroup 6 0x11cc8da9b2f13fd6d9e7e5910736622814504943b13fe5dec500572594021bd4500878133a56cc68839b30a77f4f6c9df5b31b6622802823ca0508c20ae413f830926316516502849f05065bc4b3597f33289441e88392191401441e8838fe70b3e088c10d82132b1e473452e89fd1f9628141ed96711402411cb9286f50f025d2cae694db13fe3dcc9cf8a093132230430a98faa20f37fc7f38a03098a37044fe910736ce3f2c502958f057211841f6985b33ba2804a2384a330220f6c4d989b921ea45746cf92b1174241fc63b93db3646541c9df8d43278a32e4ca396091ab261bccf293cf2b4e48e45db8c8b213a645c6a18d4b140a11841f6981108fe0a748a983db1b3e13146e084bb09820ae46ff9b412a3247f4bf58ed32802469418698b92e923634c418d931b4664744ff97df27ed43d687a916713fd6d9e7f3844b14063f2c502958f057225fc4fe910707b6367c7f3985b33ba13144608ba120fe31dc9ed9b232a0e4efc6a193c51972651cb048dc1097613045db8dff140242744ea86411a966d9cc729bc92b4e414ca8c94012e921114bd99b4d288e560c8fe97eb260a128c8d29869236236349cf8d9313fe368c32f97333209414e834859d2df9441e7f38a0330b667742628a5d1f96281423091071402275ccbc9209288e6254bce84a313665b2c82988d911c25fe487c51079fce280c262985b1402441ccee897f1f7e3d942ce9146a34b58840a499d89f7f3efcd6b585b9fce112c7e58a05140628247b992cb174241fc63b93db3646541c9df8d43278a32e4ca396091b1e4514141849f1fce13146e08a5d08c2563c15c8bb713fa4ac46ff8c7f187a6b74b1097f3312630a40a493ab3706352cdd9985b1b3e6f241ed92432eda4654cec95a71402322cb9594d136c2469475f95252e92433492f96c51b26368cb9084451c065764a94993923c246fc04d82e3268d64e61ed9b4b32726d348fd585b94123f2c502962102923f9c50184c513fa563c921976d30b65c34db9585b9f9628145018a091ee628047f384c530b53f2e7e58a0ab2a7167cca952dfaf121d8499053f7889653ea9f8cdff27e24fdcba49721311a380c9efd3e12a524f7a96bca030b3e467432d92d725be58143c39b449f973f2c90c8a00a02328248ca849f20f662349f093af2f464ec492d8e272f920e34d874fcb9f96282ab2fd52d0d813f2e7e5867b2cbe25fc9605379893e55149bc4fcb94023f2c80899771fce563ca81965f1f9643cc4ff8a011eda08ecc1a88d107a20a744ff815107420e743ff859310de5f2cc5197bf240e511c47592d512c2255c25189b335ea559c2ec8f7d03e207bcc4a8f0f2412523cab59a611e6e3fe2c1ad0f313fe563c7f395032cbe3f2c7b6997707a20a7426184bd0476282424f98151412127c4ff815107420e343ff97bf1ef66c3c7fc89ff02a25efc8f0849f240e6ea4d32931325aa60d40e681cf1d7e652c20c9054b2ef462c7e54f6dabee41347b48f6d376d43ceb2f89650cbe25fc8794fcb9f96282a9bcd8152dcd3f2e7e5965f2e0d5c266a594d11ac25d24b62970927a13f2e7e58a0126f2563c7f399772406597c4ff950307420e74c51886f288e128cbd989fd07b627fc11d8f270cf625fc9604f2793fe0544b6d97bf310247847fc840307f63c9c20c9a00a6f32824a81920313fa563c1ed9977065e613c7e589ff093e6054aa296e71fce130c25e8a49053a597c11d815107420e34c5197bf1ef660d4ce893791ff247f40e781cd0832652acbbd65f2e0e597c6e08a01176e27f464599771f9656545d0907f18ee4f6cd919507277e4f0cbc792031b3e30ac4ff8e2f2a06454c6ff958f1ab266bcad698eb2fb621bc2cf859d197266f46a695ab313e50049e993d92e925a549d797a32762496c71390eb1c065eccbcc9b931a824972c75d58f14022edc4fe8c8b32ee3f2caca8ba120fe31dc9ed9b232a0e4efc9e1978f1ab266bcad6965f0ffe370490195031b3e27fc71791531bfe28246c7943b232a56bc6a094d12e924f446d19b39197263aa901ca012cbe480c85c58eb9ab256546458c2b13fe2edcac78c77174266f4c75925d1b29480e43592c32406541433c9128a173540cb2f8fcb13fe280450490b90fee261c43c984d36b225443e891b520f250e285cc9fd1f9627fca818a092172563caa2849f302a5b9c1eb8fe72cbe08ec0a883a110f25efc7f3839d071a282424f89ff04763decd558ff92f66628cc4050b9acbe3f2c4ff95030ffe21e4b599235314642e44ff8a092872500c500966936b13f2eb2f865f25856e364b2865f12fe43cab2fd5031fce131452e83ed1416231cb2f85932cae27fc0a8846304761ffcb1b9385371a5a9c9178a09093e6bdcc1b95ed013665fab2fd5031fce29741f684c52cae27fc23187ff1416563c7f58a0910de597cb1b823b02a227f450094470946696cb6d961d042a0294b924feb93fe118c52e8ec126f141465db905113f9540e5058a012a063f9c961867b0ce23fac50486792bc65ecc32f89ff047662147e5904d2bf249b426184bd187a2e8461593ab02a241fc63b93db3646541c65c9947277a25fc71788d11b1a37fcac7864113aa4594d6b9847211a643487d92c9124261b47e2904f1ab254446cf939f03e25b6c4a89ba9228a54247be9a652c6e62046459093316a) (ReplayFast.packedGroup 6 0x4ef49e59507328e27fc6ff97b11c1e5e344fe8a0301be035c06d98cd30b6350cc3799e51c5e3704c03825513aa0194bbd8d9f27223acca8797132bb65c7405293cf21425bfcaf98ef51dfa352ca8c97153366500491890230a22368c2ea8d9330ba48246c753919c5e51ac4bf8fe2a8d7281c95889d51c1e6374bce88111412363c97e90f7332e18fcdec946b061e46f2c2dc8c7224e1ffcb5994c6b19b063496398cca20f27fc7f3d6571409601e251849f300e511abc2c4310c825e12877ca0721566d348774fcb829e4accdb4506393fa095406b9062a8d725fca359ad8af63282cbd8921914015ec6bd88fcb140a3f9ca1d910730b6640c5044fe79fce563c7e5910730b65ec49c889ff098a197c4c38809128d4e464c38a052242164cc8188092e222824b009a3910fe0a0c24f8ef927224604aa69b9b05765c1c1f691f0af633f2c883985b14024864502933913fe11cc3c58535131a190435f97b10cf667444ea898d33e64234c8a585bb0b64864500534194120a0c1d69add376a4b1ac2dd85b268221bc9318fe7098a3f2c50294972f666e4c32f9a8d14016e4edc98a00b0b74d0443792631fce13147e58a05220e5eccc2d89ff047628040a8886f22ea25fc4608593351a637432089d524524b2433d8951124265e40f898e11fca3df4c4456f1afbe0feac2dd34124c63f9c262865f351a28029a0cfcb140a28241419263075a127c7f3839d35aa3be49a08f7d220e164c7e58a05075a127c1418fe7098a12f4261958f056e616cb78990126323fe4186830b30d2053c1fd8f451e2a5d0c50a92b3042a0874bd9931d33a2227cd115263a20e164c93196a71022203c43794e2a78f4b1cd6e58f9a32664d43b5877531f1498e7f391070b2637047e58d43174241fc63b93bf27b66c8ca8393c52b1e28149588d59279631fc61e8a091b1e45149318fcb1a862e8483f8c77277e4f6cd919507278a563c50292b11ab24f2c6c791451412370463f8c3d278e46ec9e391070b263f2cac78ba127c24b2c65c974d14014b2e6ff8dc1141246546a1907f18ee4efc9ed9b232a0e4f1450292b11ab24f2c6c791451b3e454c9658c3d287630a49d58c7f32fa6dacc37999729a25d2432f9b832a32364c6d193d107da58844bf815314025ec44ea97f1325246c487b924b2d725ba29e8ce2f27a14f8688393e1292e25fc7f1880f27be5e1c65c53dfa7c225fc7f18813366646d47178e0f259637fc6e08a09278e46547e58d43174241fc63b93bf27b66c8ca8393c52b1e28149588d592796363c8a28d9f279e569c24f910718fe30f4ca3986f332e5344ba4988d37b24f7c70f8e211c0624ec21889392e42368c6c9951937064eac61481512d3a1a6434d97c5219a4ecc8c451bb93fe30ac7b9943b275638bc4bf91bb197219d4b925263996e46744ff8c2b35ba4eac9318a0311c621e4b2c9812a4c746ec2258e2ea3772814a1d8e0f093e0a0c239815107f637fc8ca8d9f279e569c6ac8d4318ee651cc37999729a26f64ba48e21311a24e421793df20e2380cdc191baa767026cb8a53e1a7c232e4ba68a00a7c33f9c7e58a052b1e0ae470792cb1bfe370450493c7232a350c5d0907f18ee4efc9ed9b232a0e4f149588d592796363c8a28d9f279e569c88395cb18fe30f4ca3986f332e5344ba4988d27c211142259add18524eacdc195191b26368cb908e032a52384c9d997a32762498c9fd93f927ea63cc500998d369a2ed48fe91a4a78f441c43c85932f42203cbeb94e2a20f441cb8393c71f9628149f19b6713fe19d4a1d897f2e496d9e50492cf14014f1e9f18fcb140a441c50193c736ce5a94ad88a00b6cf441c4bf8fcb1fce6d9c9f18a03278e563c50282b72f3237fc6a18ba120fe31dc9ed9b232a0e32e4ca38c7f13fe2edc61e8c2b3336673c95893bf278a35649e5986f33ca6f246a5951928024f6471789fd14023e944ea864131e62484d7199611b195e664ff823b140a11cc0a88a090506127cb7883fb250e3c54959821d33a14f1e7e58a05174231dcd918cb918fe4f8c4ff8bb7187a30acccd99cf220e280cdb38e2f13fa4f1c43797991402525cbd99b92af3337046ff8fcb1a862e8463b9b2318fe4f8c4ff8bb7187a30acccd8cb9339e352cdb38d5920fe4f6ca83994730de5464a0097491c1e6234883958f140a4ac49df93c527966794de493d913fa38bc7d298f32f32380c9ef53c79b8237fc7e58d43174241fc63b93db3646541cca3958f140a4ac49df93c51ab24f2cc3799e53792352ca8c940127b24f1c4ff8a091b1e4654a1d8d931c1e4fc47d298f2a7c74f8cba68a00a7c73f2c50289fd220e197c50193e32b1e0adcd97829d361e6a345005b0fb46e2824141849f075a490c9439b0f1ef668bcabd94632faa47f2d97db2f14014f8e50093e31b8232e4883865f25966d9c7179a8d22a6563c7e58a052562350c5d0907f18ee4efc9ed9b232a0e4f146ac93cb328e61bccf28d9f176e27f461e8dff1412363ca1d9195332e322c84e8c29279e5344a8c90512b4e5d24bcc93f537b54f8e5009b2fa20e25fc7f1880f365e258ca4b865f36ce2754320892120ee1f749f19a8d2c663fb4bb85b67b6ce441cb6e557bb46e4784abd927eb6cf6d9c7e58a05220e21e45019b31292e5ecccee910712fe6d9c7f198dd14016776dc98a00b0b7)))) (q (q (ReplayFast.packedGroup 6 0x280cbd898fb140e2804a028a050ffe231c0b9823b02a2127c241844b087a11448f283fd28060a04ba092d536ae6bd4a78930d1ffa018c49e9a2531a9596e502965b13fd63ee50598fb330663ec9a79107312a4e5a9a7d7b1140e441c9a798fb312a6c6450483d1093e59c40a88a05239a05ccc0a81d92f6650bc50094f313aa21fc44090272f365ca4d2992df310a280424f8a072efe018c8b7864131ea56dc9ba5b199412441c9a797b12ce263ecc4a93970b2228144639127093e62548e6823b02e660540ec8217285e2804bd99b1924262754914888122826f94daf87ff2f366074a4398cb1fe2513c9ba85ed0c7e5f1c826534fa20e164cc7d8a032ce25ecc91797b103b228245029107269e2824c7d8a032ce2281cbd98a012f62076424f9815312a281488397dd2c226cd45028a0712ca145ca7983d1118e3f240b9849f02a24794bbf973f114a1ffc4408ffd00c650bcaad975f24e23f1c8b794e7355d5f765028517230e231c3ff887f11025dfcbaf92711ffa3f1cbee94e70d2a46229a7d34f280a127c5019815140e53cc1e881730476054423191e533be5dfc7609325323e018ccfd825722de6b24c7a8207356d4d3e50498fb14065ec40ec9671093e6054bd98173312a2814883914137ca21fc4409405303b281c50287ff118e28044ea84832efe4b447608ffd00c66074a178fc722de689431f934f123a6cf449e926729566abad9ac965366a6d6acc1d8951402275490458fb941663ec502998331096206b6d98811dae64b4c2b5983b306441cc7d968d259e2802b46d7b1140e1644504968d07a20b34a3f9453140151fea3f941914015a36bd88a05118e28242c89141224e1ffcb59902722fa5a3424f817708c6054450391cd0476677cc6b9b912db606c4c7a9b8f28455a369478a00a8ff127c0bb846302a2281cb6d91e9241a4c949908ff931ea0a3cd6c528f8dea4a3a8bec7ff0b22449cdf2917d0bce1794a3f968cb30763ec4ff87612fed63ee50598fb2f62441c501998302e608ec9c18a0125da2814503978513aa459407180e53596445490486f930da521c502978507a22754468978d02a25ec4437980724520e8c8ba997903e2559c7be85d930ae1434d7a91b535ae4cac3d9902d036206ccd035115940a145c4b293ef298d63ee5059983140608ec5048a072f62441c5009383140a501411d98a11efa127cc0a978d2f6205cc50288c731f63b0428b91150d121a54db18fcf01ca6b2a7e7ca0512ca145cdf28fcf2b4269ba83dcdff1c1e28248ca8d9f29a2363c6c98da320f662349e793d9257e614cbe491bd332a3dbcb8f93f924425042a63d93d22ca200ca6357858b265f6acc1ca052cae27fab38ca052cae27fa8c3c59330b566062c99980a7df28143fe90e4b24f281446889ff0a2e44542ad855f24e228144ff8965324d42be504849f01360de41979344b24f649c7f95107a20e282ac83d07f18ee4f6ca839625320e495a853c47302a2011ca0b942502f247ba847cc77176e423c63f8c8b192a28045d0907f27b6541c4fe99f5214e42bc9d654b398ee2edc8478c7f192a27f45d094b32be64fbc805990f230e4eb2795c23b1e4152ce8478c7f17423254af993ef377652ca883d1071401587e7fc961f140e42ac7fc8f2b35b1441e4fe8a0707b65ec48839219140e4734b3894d4a85b2824a169340b3fb231c3ff9729224e5acc8135aa393fa58740529aa2a20f5ec450389fd220e67f40a88473140605cc11d96cd319e09544ea806533065ec450389fd220e67f40a88473140605cc11d96cd00ca5e3406f98071fd6282414183fb07b65e1475d8ef3245e5f7abc2d7b113fa441ccfe978d1406037c0a8847302e608ecb668feb300e27547f359839e42601c1ed81db03b253c4b2290df04f2660cbc283fa9fd76374b534fe794120a0c1fd980d0c8267b2cfeca052f62441c5018173047627f412a89d5140e67f4790917f312a1ffcbd99209110221fc5048fe72dca112c7f559fd940a231c50189fd140e5e3406f80d701b61ffcbed912722365de450496e5093e2814463815108c64b1cc0c8ec107fa3d94a0199fca20f27fcba69106a5b3281c15b9ad935b661a496c510793fa281c1ed97b1220e27f44ff98712a1e204c4bf8fe2aa1f5ec44fe91071406095450380652a1e5914c388e2f174237fc7078c292562356483f8c7727b62edc8478cb9277a4f2ca83994718fe27fc4ea977b1b3e43bc64590091d6a3b9464a91bd2be666bcad696571a8654646a59bc928024f649ee93af2f464ec492d8e27311a66c4c799883275a25fc8469244b0e3281c0329871209e611aa87cba11bfe5ec46149107300e281c9588d5920fe31dc9ed8bb7211e32e49de93cb2a0e651c4fe8a0313fe0194bc680df01ae036ca87820f043e5c8c9c88a07057245bc9638fcb21554e46c2d8d4330de67949c8881312fe3f8a9c8c9fd01be3704bbd9390aa1f27f450180df1b82036c06b978d174237fcbd88c29220e601c50392b11ab241fc63b93db176e423c65c93bd2796541cca389ff13aa0194c668e2f30b6350cc3799e52a1e061cafe90df04f25bfcd24979d12fe3f8ab7fc97f1fc66374bce946b2fa63bcaa87c9ff2f62441c4fe8a03140e035c06d98cd2a1e204c4bf8fe2aa1f281c88392b11ab22e8483f8c7727b62edc614908f1972) (ReplayFast.packedGroup 6 0x52b4dad89feb0d727f45038a050ffe0f6c24f972b30d65de414b827b245e429498d9a2f306e54c4cb791b537155f864fe8a0304aa519c5038065093e0fb41ed97e12aa2591421e9836afc3281c06b972b25a25f82d1aca072c8a68d47fc57f793fe1d84bfb5a79b4f2280cbef92cf14015f7ebef97b136ae457cd3c91071416280c2c8981f02a2282414190af28462804a13ca032b8e506437a8783284e5bcad3cca0136ae282cc0f97df140e0adcbd88151047611cc0b996cd07a2457cd3c961f10de5bc2b0fd10713aa4824c4a859310de2304c0396db03e2587c7be900930ae3f548fa5a799f1a054411d847302e65b3450493412de221fc44088a72dc93e360b982b700c603947c657dfafbe441c5008a0314162754d269a79251d69fe0bb8a09093e280c50589d52b8e5064d269a872b4a48bcd3f57df9416441c2c997df1fd62802b78c47302a20a0c24f96f0afbf5ec4c0f815104766d5c23981732d9a2824141849f07f65f7c504849f141628044ea8fe6afbf282424f8eb91d766b7cd1c97deb03f607c500517d918e45f2c0fd81f141653b488389ff2b5227542c9922910de2304c6e88b722ea65e4a2c88dd30de4cf44ba8a172ace6f8c3b599350baa142cc9e992f1ff64564806586f93fe441cbd894ed141656a4c0f89d52412514c65c8ba12b9661bc8488bb52f4a4084d46586f940e6d5c9588d59174241fc63b93db185242648838a0b13fe5ec4a7695a928a632e49de93cb2a0e651cc37965713fd61be6a1986f33ca2754c0f92092812629ca8c8d4b379237fcc53940127b2441c4ff97b129da282c9148593303e2304a2c98dd10de22dc46e98f91b3e514cdab8c292b96383c5d09049336263cc9af915f1972281c15b8c7709065e94cff8bb5321e6f829afc97f1fc55026717940909064d7ac0fd4ed36ae281c8838a0b13fe56a4a298cb9056e27545d095cb1412607c8488bb501be6b944bf933d114e576ac0fd1072f62281ca768a0b13fe56a4c539b5714120eb49148593093e57ec7be8283250a0dec6cf9195256235645d0907f18ee4f6c614909928a632e49de93cb1b1e45149e79bb52a0e651c7078dff2b5e53449ec981f2cae27fac0fd5191b26368cc0f84c51c5e4044302856b26ba5c6439c8731117a232c4508a1712ea4cf2c0fca0707a20adcc0f970f01ca63344bf8fe2abb75e7497e58a79416441cc859b57220e282c4ff97b1314e53b2848cc771852426463f89ff21424244aed58a794120a0c24f8a07056e0f44857928506ee0dcc1b0836335b26b6c186814f314e514c50184bd098661a443c97432f665ea2c53c30d23da21e4a8b98a72f6661a4ba197a8a9db282c4ea8ba120fe31dc9ed8c292132541c63f89ff140e6d5c95891071c1e3564bd88dff277e37042c995c729da595c6a193c52796514c7f5911f1972363cc379145332e63eca43989514c207640ed97b32fa6322cd998eb333fe25fc2418fe31c5e41eca3583db20556cce505887f13fe22049388a0731f64ac46ac907f18ee4f6c61490992a0e4efc6a193c52796363c8a28a09300e37fcd999bd914120a0c5038483031a5dfc7fe806321ee5ad4db1830d06160c240a99adf2c420fecd13844b0856547ca5d5bd99c5e6f6470f94e91c41521e6ff8e0f1b82281cdab92b11ab227fc6148a0b220e164cbd894ed2cae350c5d0907f18ee4f6c84c9507223e61bc7f58d8f332e28249df93c527964514a4390051d6667fc4bf84831fc638bcdec946b23263ee41ed86050ad645daa43ca0736ae4ac46ac89ff1852282c88385932b8e53b4b2b8d43174241fc63b93db2132541c88f986f1fd6363cccb93bf278a4f2c8a28a09300e37044ea8e0f1bfe6ccca438a0b220e164c7f58a0936ae5c5c25d9516ae2f5ec40c68a0709066d5c50591070b263fac5048283300e5c5caa1960d30f6025492a830d061659ac85592c7029e018c1fd9a27085652eab8bca0b220e164c7f58a09140e5db4bd8848336ae0a0cc0389d52e2e4acc503848314123af4184828f34fa40a4b5a9677102202540319818a5676b7c0a797f307f60fd49598f151e2e3c2c21584272f1207cc99b809507766b9aa43ce2f37b2387c71091bd085e10c404d837935be5c54b8b58fb940e27fc40982b912fe3f8aa8bc23f2a3d6b9ea5d9aa0ae2f692cbce97d2b66727fc23091b53665447e2c98a0b13aa651c88f8cb92e2e6934333866310fe3f1adc1c06329e153b650591070b265e84a768a0aa0f732546a18d5920f66e0ca8c55dbabe6576cdc1cc77370657ccd739516b6af282cdab8a01259e63ec502910736ae5e14b2b8a0122ca2754bd889ff140608ec0b984c52412625437c986d140a521c4ea965713fe0544468859310de601c914917532f207c4ab38f7d30ae46d44bf8950b6af2814dab988537ca63ec5029657098a282421e965b08965ec422984bf26c6441cdab832f140228240a8849f07fa0a042c89419229e4c84a9c809b373e081cba74f7b94120cbc24f9aab1ef63fe2df2d10736ae1644b2d8a0931f6281450388c7224e45f4df287ff33fa5accd2590272afe4a3c500557f918e16440a8849f2f62088c11d817331ae67449cf96db31426bd4a118f7d2afe438cc4099890e7e1d04a465b57b1f62814dab8a03098a441ca028a08b6af441c50288c70ffe4e14df28a092cb6)) (q (ReplayFast.packedGroup 6 0x69e44ff94592fc26d6cd675459a8b245942629b86a2cb3e4c50383d1053a28144ff851712ca4fbc2438a0122ca49c4c9e858f10065194c93923d2f120b24a905459a8ce3e4c82d8a0707a20a74502851712ca4fbc46884872f1a038cb9f945929e65d54b9a9307280649d498791d9201254c4c108a01331244a49045b5bb3022812bf0d7b1140e654cd3c946713fa698cd2e5953940a6b3cbd899532fc205cc0c7818d36b627fabf0dacf10de370450288d11a825ec45039a79090e454c6ac8dff174241fc63b93bf1972425cbf08d8d2fda1ffc9c0923513fa0f6ca6a971b00ca0954777954f28ce5df2aa7ce2f2a9e3af4bf18291336a68d498d914522fa3ccc4ff8c2b1b5e054411d95551402322c84787b329666d646cf95aeb2a721bcca9577d940e27f403284872efa418c8a19b72afc36b3c4378a0511a25ec45039a79090e5fb43ff938113fa5f841ed94d500ca0954874971b1dde6e34c4a8a612a9e27fc97a8ebd02a2221cd1a9554b59f282cd3c97b1140e121cd67805d36260c3c81c8a09287627fc14191ed346e0eb44fe9bb5362a57f48ce5b15b62a519cb9f9aeea3db6c4cd3c8a09287627fc8f69a792f62519c5039b13090e6b3c02e830f14120a0c8a08593053a67fc825931b1026437c457908128854506d3c9b132f626a9c4fe51eda3da280281cca07052e0ad481c5b1394165ec4d679a7936264504aa29a7936265ec4d679ab5362955165038a0913fe551490c8a00aa8b551424f9467239a4de2d5aca050a2e519c4b29ab4a28369e45048a0736265514d67849f2f62280ca33973f22825ec4d3c9acf3626280ca338a050a2e2594d5a514193fe4de69bc981535dd6ad65048a072a8a0174243829d065e3e4cb519b951fea204c19092bb356a510eaa19180b6272814bd88a07359e017475b8eb334f2121c4639b130b3e449cbfb9b650ffe0544a118fb92d660a74813931b06423b648be944326564a3c5005443b59e281c5029b1336ca3ee4bd89a79090e017414e931b1dba510c90c8a00b6272814bd88a07359e0174d3c848714066c4c14e914126360c8476c8edf277a45f650287ff12ca5202d89c9fd140e28143ff83db2d666b3cbd88a0334f2519c463805d090e0a74831931b36263b7482e978d224e6eda9dec9ff02a24cae11d817326553cae7958a02b59f282cd6793bd34f228248be943b13fe514c50053bdb4f228248be8283140e5ec45019467277a55141d69bb51f263fd2b82ca032a2e5c129ded17d34f2281c50197b128ce28241419acf093e121c2c993bd1d723aec04d829d06f26b7cb06971534725b8cdd2968911614ef6bd88a0722fa37046c792b11ab22e8483f8c7727b669e4504943b1852426465c93bd27964514a83994705066b3cae591531bfe6e2471791871a864244d6785932fae5e8443c880f36b22802848cd9f232a6a9c5da90912b5d461e1419b892876461c4ff517d941645f490c8a00a2fb69e45048a0722fa55148c597b128ce6b3c24f9709302a3e4c7fa570993fe514c50055afab5e5c228bed18b140a6b3c504849f34f2281c14e917d01365fdc8a087ff02a208ecb3081ef1de260928beca0734f25ec4502829d28ce164424f84872fee45f48a08151302a478c7fa8063260a67f476298d6a317282c8c58a0334f25ec4a338a09140e551424f95d1302a3e4c7fa55d1a31627fcbd89a791f26281450189650a2e1ffc46397411fb2500c504832f140e69e4d6795452f62519c24f8ff5012a57449a29789219a40248c44f93940e121c03182cf20a9436686c8a00a3176b3c5018a051412127cd3c8593118e462c75c809b0ffe58bc7c99a4b2bda054411d997ea317281cd3c97b1359e28148c5829d118e164c50194671412127c24387ff2c5e4504d258f9302a208ec0b9981534b6568c8c38a04ab47478c7fa80632b464c6c76298d7265611c40dd942332820c4cc5b51e384f6478a7c9dacf140a164cb178a09118e5ec450387ff34965acc8939a79053a519c24f848713fe5d0493894031f265e24ae89b5d00c65dfcc2d5b5dab464b44dae55d19412076c04a9886b0b7164cc2d5b8988c26e22d67dacf34f25ec4d5389fcb59f6b3c5059b152f6269e450389fd28ce698cd2e5b15a4322802d67dacf140a282cbd88a0713fa2824d3c859f118e0f6c8939b152fee1ffcb3096b3140248bc813984f2ba2486450287ff140e27f40328487239a05ccd179a0931666e62d67d7b134f228245058a052fc227f4501825528ce281c032848707b66b3cc35936b259a6af41d08f292a9e063c9bc967cb0d72814bd89a7914125f84501986b031e05ccb3e586baf6269e45048a0313fa282c50383db090e0194a33986b04aa59148f097e1093e6e344ff815134120a0479492a307f5553e12a8065090e6824dae89feacfb6d6c4ff5b8db71a2812874ca07090e27f40328a0328ce61acbf089fd14062814874823b371a27fad17ca0713fa019412a9645093e121cd1789ff02e659f2d17ca052c8a478498988c70ffe5d04a409403345e68d2c35c9fd01ae036ca31986ab59f5f844fe8a0304aa519cd67936b2a9e4b340c7818b29e252b2d67d7e113fa280c12a9467359e0fbcb95917f031e062ca7894acb59f28144fe8a0707b65f84501825528ce019424f848730d645fcb22818f306e46d4d6754ad940a) (q (ReplayFast.packedGroup 6 0x68c44be9655359a08ec500991f13aa49b4c88989529e254bcbd98ffd30356446501849f302a08ecd668151210e5b6cbc680e532226194d8e966d1e7d5956d678a0512fa409c4ff93932caa1994d96581ba1ee606c8414f999402282cd188a05359e5ec47cc922f065e28247958a0b1f3248bcbd89a312c825e92795ca0b12fa1fdcb208f2a9f33282c8138a05359e3e643fb920d31ee5be48e0520db46228147cc8a0b241a6e1cbd889ff359e1fdc4be894702f25bd45018f2b047658dca18838d1ef548365058f99359e28143fb897d204e68c4bd8920d31ee5be48e0520d9fc658444ff4f999416409cd188a05359e5ec4bd285910f061bd4c7b9987259e59047cc89ff14120544a3a920d34d24334832897d07aa282cc6a86412711409e5059027359e28143fb897d13fa68c4bd88a0122fa4b3c795517da04e6b3c50287f7367245f2795ca031fc6037c4ff8f2b312a672a8bed7b1204e6b3c50287f712fa27f4d188a031fc627fc0a89611047605cc4a89a65037e06ec1c68f7aa04f409c4fe97b134625e949678a00a04f68c45009027098a4862813dacf2f62409c50489fd34620f54500917d24322754d66817729d6054424f89fd2f4a037c12a99572f3e58dc7fe805f2c8a4f34d265027b59e2814bd889fd3462661cbd2517d940a6b3c4fe97b134625e94cc389fea8af037ca2b5a31940a6b3c8b58a0b346245f45009acf140628143fa88c70b3e449cb308881312a44ba8beda3114066b3c8be97b1140a1fd4b308881118e167c8939b6f1402280c81394eb362205449329a751412127c2cf9a5f23de4b7cc0596db1dae50c4a1180952f8a0a048d183fd347e3f42db7db6f140145f6d1897f7140568c64fe8a05359e5ec4d18917d34ea21bcbd99838a2fb5ec4d188173047605448be8d5713fa095450288c7359e1fd46e092991a8237fc5d0907f18ee4efc5048d8f093e5acc89294eb1b3e46549cf98951402322c4ea93db278a4f2c8a293cf2b4e25f4bd997d310fe6f3461598d72c6e50c484790cd33325344ba491bd1c06614ccac94b3197247342cf9b651e0e088cd4c91e5274a55e47fe9645279960e6c1c8f2aa79b43dcbe291a2a37b37fc707988d1412127c46387f52a52384cda59a8f10a646f49a88ef71dda026c9e653db976e27f45d0907f18ee4f6ca839625320e495cddd973ca73f6b3cd188a0929d65c1c11d98a11efa127c0a896db273e28144639acf13fa5ec412a8173302a1fd4ce88151093e47947be8a05118e145cd448f2b2f1a036cb9585d3258e625c34c9ad2b3a358dcce894311d823fe40e08f2137220a042cf9179098212ec1fe83fb3532615c9638f471e7655e482e5a31940a6b3cd4589fea2fb27f4d678a052f6245f411d9a312f6245f40b9823b02a227f40328255140a6b3c3fa849f2d6653acd519953140225f4bd999f110fe6f34c3f5953893e45f411d81512f6227f40328255140a6b3cd5194eb02e6654cb1b94312f8a67c45005a31941269d443798392f663c82c3fd63728625f12cf8c7f533e2468cb65987f21ed654e4be87f52d66231ccc39bcd1e565e34893517db59e27fc50089d50c8225f48be882d12316b3e5059acf32a6280c9678a00b2a7654cd189acf2f62281cd3c848728ce08ec0b99aa71fd60adc7c692b1053a5dac1e8905b14025f34d6c973f1fea0c34b969a19350a4dfca29820303fa68f48d452b1aed653c27f5ca010b263faad53daa713f968c6ca997b134f227fcd189aa713fa56a45005a31940e654cd1882b7174241fc63b93db18524264a8389ff25626b3cbd89a79090e35646ff93bf28ce4edc6cf829d2ed6457cd539a6307a23e4c82d99ff2f9a643c5da95cb35b253c47fa8a0119164284af9830d28a64eb4cfa99af19724f0ca8899e5310656ac6a6989f28024f4c9ec9153098612f4c34972d35b647840ab814f265e4b640e29beea2a7281ca339a6328a65dac7c994f1053a0adc1e89ad92e7e121ccff905b22a637fcc3099fb27063634172859336865e246c998f31c5e64d46d193f533624ed48b952d9940e0f4414e94671f26416cbb594f11fea5cb4d6d814f056e6b64c3492d92b7e07cc25291c4a2e745ccdeb53b7b59e4edcc858a00a76f69e4bd8946734c668c2af9cc291742572c85089ff2be64edc65c93ad28a63232d18da792f62654cd679aa713fa164c7f58a00ab7f08dcadf5953b2a66b3cd188a02b2a7282cbd88a0732a60174d679a79090e3b7414e96a3372a204c1908ed91dbe4ef4502851729693b7676e8a052f0a6b3a76ed7b134f2519cd3189fd2f62281cca9805d34f22814d678487053a0f6c98d8edd2702603aca9ca0b14025ec4d3c946732a6698cbf08a0502e627fc28b9acf12ca4fbc0c694c6afc32804bf092cf359d698e50389fd34c66972bf0d7b1140e654cd3c9467359e281446884872fc251640a8823b1402660414e83d11f26416cdad995334f25ec4a338a0707a20a74a2c8a0104760544d678a0511a2121c071973f29e65d54801966720aa500ccc1993d2bf2200c28681b134ca4c32daddb5b098612f48b295f7140945968b2900310ea1ff43d994f11fea511caaa90e709460944b6d81f1302a3df4770935b06de0e141c0994f207e4cb47fc5165a252672adadc23b330646a2cc0dacf2fc266045025459afc25ec4ca98a05359e) (ReplayFast.packedGroup 6 0x6b7ad75c9fd35165794d6797b114060954d75823b02e65544b0898292bf253c450098952a36076413c99cb305205442398a09093e42b41d6962b1df225f4a1193eb10124cf2aa8d7b1359e27f4d758a03047605cc12a9551118221bc8349afd2c2a2802aa8d7b12bca6b3c5049a152e0d6bae4fe97b135d65e94d679a9f13fd6baed759acf101221bcae1955113fe5794d4f846108965bf49ce8a00adfb6b3cd75880910de570cb7e8a00b2ab6034216842932a95546d7589ff2f6227f4d6795512f4a6a7aaa8c809353e5544b535349829207649a45aebaf626b3caf29a8b13fe6a7c4fe8a0304aa5e940c69aeb1406112c1f983f532996bae500880935d627544be8a0913fa490c2308283093e5884c498153029263fc90e90b736c66ebc7b18f671ffa19b42ce9ac31fea5b8cca88ffb286e69cc4b18959235a4104aa1876b126e5b52dd7d0f72c4205244fe924308c20954dd79805200644b4b958ff536c2017cb229a04b6c71994db15a8baf626b3caf29a8b2036640c3fb916b362245e42c89987302d45e63fb9b11140608ec504849f22d649dcb2b9a86b02f11cc0a8941714120a0c24f9277250e50a4d4294271401406eb2b89fea29328241419148aa2f282424f9517203649dad45d5e5359e5ec4d45981722f253e4a0d92cf1401506e3fb847302a2282424f83ad283660b4d88941710363decafd81bb1efa4b7c87154f9af6245e4af2981713fa60a4d458a01259e4d028bcda8b359e661c4ff5817b5165794d679a750fea2824c0b943b13fe45e4a7c5817abca6b3cd459a7514120a0c24f87f52d66231c2cf9817224e27f4bd8926508c245e40a89b1135ba68541fd9b6f282e687c5048283093e02548c0934505d261d2d0fd2c7343e3ff40208ff736923eb4d6f842f349e61ca8bcd5e508c26b3cd459a7514120a0c24f87f52d66231c2cf9817224e45e446d89fd2f6227fc28b876135124434a3496a92c0e6b549a2907305b60ba42b393e523fe5ac496b51ff93fa5fcc8ff90cd1f863e3cc4856b1a4860634963805f2d616bae50489fd2486127ca33825507da1184bb79aeb2d7a6e6cb959b6100be4374d6f90812c896a2ebd889fd2bca6b3cd458a0324a621bcbd99838a4a7280c0b9823b08e605445048283342a6a7cb0d91b7350e58e492994f13071685624f9add302a6b341fa92c72e566f3ad45c9ff35166b3aaa8d78d2aa1579650595e5140a6b3cd0a9af9359e2814d0a90270fee5172813da152f622814d6795e522d6409cbfb8a090b220fb40bb846326c65af4d688151141240f424f8a010f061bd4a0c95392642026c0f78ef104123bfccf4832f373e0f4c9c559e9b3d22802bfbd7f7342b6b3caf29903204e5ec45019467140a6b3caf2916b1412127cd0a98152b3e44ec1979aab140a44ec89c5aab87420e34bb99aab1fea50c47fe91b5365a19c490f559faf622814d6795e522d668545048a03204e567ca759139140953ae463916b0fee28040b9823b02a2127ca3389d529d650e4c6b943104f64d4480396db01365cfc85e989503de50bca465a15940657945029acf342a44ec5049027140a6b3caf2916b140627fc28b97b128ce5e940c6896524821fdcb9f917f24da28049c988c711ce164cd968fd92dae557ad0aca05359e57944ff91398fee231c4738593366a22dab6bc6f92a01567e501817328ce567c16996d6abcb282caf28a01259e44e2af2ca0124325ec4d67902713fa44e4af29a1525a657248bd8a09065e0f54c278a050fee50c48da915aa86305cc11d94312c6e59fca1c5457893e58dc88555c9abca44e4d678a050fee5984b59887f24c94b4e89c8a052b7a6b3a8bdd17b14096856bfb9138abcb282cd6791392bca6854969921914016856bd890272bca27f45009139359e69d4d0a81772b920b4c16a94572431685650295e511a244e4d6789ff0a2e1d84d0a87f7227a6874334896522623fcc97990f10f6668cc307859b12a644dc4c18a171366280489598e8abcb282c504849f204e5ec41f6913913fa2814d6795e502a205dc2319af729f656ec9b183d520623d3c20e8a09093e637cd63901b3576577c7bd900f267d56ee23196bd02ee0544add91790fea231c2cf8fb91402605cc2786f528464b7cbab55e5a2722814d678f4f13fd40c624084bf094e40c289cca0b22725c1cd675139940a44e45019acf14025794bd889fd140a44e4bd293812aa144e65058a09093e409cbd88a0328ce27f45029acf22723f8c504849f2f6227f45018255204e519c5029acf07da063426084bb0fea490c228843d2ee66044b958ff522c2017cb5890cd306e4064b229bab013604948409345297e500c9899232a27344e44be89ff2dea05440b9823b302a50e4b1b9431050209ec7fc972b1fea026cb0e81ef1de2467a7f1ca0b14125ec44fe8a0304aa409ca338a05359e3f8c50490272f62280ca3389fd359e2814bd295512f1a3b04b9587f5118e145c4b290032c624aec41796b337993f8e4be87f71fc627fc0b994eb22fe584ca1c50279416409cb839acea04f282c8139acf320668c2b6bc2d52dae54d2d18ca0b359e409cd1885911f3228148d398f70dfa5142c7bca0531ee47028d3dacf330e27fcbd8817731ee25f489d91cd140250bc37a9641234e606ad18ca0b2f62409c7cc8a03031a2814d67913b1412))))) (q (q (q (ReplayFast.packedGroup 6 0xfb4d6287ff12da5fbca40949f1f5e5acc9259403364e48d4b248efaae5f6d2cb2189fd2f1a164c5058a05118e449ca62578db696590c502978d140e280c11d9a9703021314bca8a0b13fa2574b97578db6966a5c50184c504760604bca9087073e5e34afc8a0535965ebcc1e8a053696590c4ae9acb14066a5c11d81812bf21314bca90872f1a0e641d189fd12fe5b0cbd787ff073e49b482b9565140160f650089fd140a1ffc505964312ba25fcb6190f7307a23ac89f926d0c8258cc4ea9565308e67b44db85251f5555964fe8a05141643dcc1e88eb227e231cb2186412c663f1cab286bf094626dc4d8970b200a6672d65ca03352e131484380e301ca6b2ad4bca053696590c3ff9a96a10f280c2629086b6976c24da550b58aba184c2eb5b5f918e282c2c991270ffe580cafb9b5f2c5e5acc82697e711d640cc86290b52fd2559c50b81532ad21da43bf985735ea1c049b6964ab6976d2c80a8a0aa447488c5055015940a27fc80a85170eda280437588c70ffe5d7c32f855d374249342e889cd13a26ec2da5ca0536965bb65058a0113aa281c3fa86eb2c066134ace89b5307621fc44090f72066535cbf499290e065734b76878d0ef64a0c8a590c31f3e588acd2ca0b14022754c1d887f352227f437583f5258e5cac7fe99a529aa492c80f90b50e064dcada5db4b08c6280c0c08a0b14021bac50288c70ffe526cb2b897f13aa1904bec959d3076282443f88812eda40cc7b789fd176e5f244fe83db14162754c1d888110fe40ccbec8a092eda6d34375959d09465f4c320897f08c6280c0c08a05118e01948318fef214a4c6cbb6846314161bac1f69af7272a6accb95977ea637611c490931b309a20dc9259819226642d406d958d2a7a054cc06844b22214c6e24180652a6e4c6c8fd82d1089a051ca2f989730320554a01953130cd5f26be498471242675c93697b51b826684c268837249644cc80090b52f1a40ecaf5815325de12ec260844b1e3a4444b269954b34337fc7078a09232a367c65c8ba120fe30ac84c90a33342651c6a08d8f187a4eacd9196d937665344ba4988d141628044ea998b19164ab49dc90972c1245149e793d91a9619044bf8a03140a41dcb6287dd30a6454470190751c266a3c0a8823b2c6e1c1c38595551f2248c2bdaca03098a5ed2be4ca0914020f6c50586eb2fa6118c501818107da613ca2b577fab1a5dfa7b7ca0b14022754c1d888110fe40cc375959d0f1657dcae6924b0e0642d277dd22f1df5526e5058a010dd626fcb9b949b0b3a695ada5ca01140a4b0e505949713aa4b0c33890f7307554a66ff8e0f311a54a4da58e131ede144cd4797c92e3a5914bc695689fdf280c2628feea607282c43789c126055b166ac8d612d894e8633893a0ae5f261cb61972ea937280450288c714161ffcb01895d245a526cbf189cd13a21434afb86791fb255a44fe95e7206a5fa4a5e8f5107b646c435c86b529165d82bf1ca0b0dd626fcb9b9a56aa7b164ca9e903aa193282c4df9a909ef325fcceb56c5ad8a3de45d090c92d8a5f8c8385b2397426c8c84a9433179a2f2cb898613208953163ff97bb2d6640cabafca0513fe145cbaf94c49f775eec33c8fbab74328042ae8729374152a681997bab34b1acccd294d49e5306c479452eb92fa4baaa52ca010f164d82802ca052c864014a5294a9294e3df4a019886a94727f447194a2b6c718acdb15643b59e282a8fad1f5126a590ad67dacf35d6640c50495e522425ec4d679a8b35d650b4a1d89ff050642bc9a9927d14120a0c24f928506ee0dcc857976b2292280ca33973f2bfa575c7fa955923c24a1c0ab814f07f611ac2379705098668f4a2699eea6a70a0c230935337114486a1695e5141250ec4ff9aeb359e6a2c9c98283093e44842c9960d2e22026c04a90f720025c1c23083ed216e47c2a16dacf35d6640c500942d1412127cb109aeb2bca6b3cbd892772b522824141849f0b266a7c4ff9a85214e4a1aad4ca032b5216444ff81512852509aa16d6212bca6bacd4597b114020b04a1689ff14120a0c1d6846126a6127c4ea99452b526f742c886f52c821d84be9889f266d6f762629149258e11845048283093e6f7412b8251250e545c0a79a7ab28b65145045a7b884e0feab10d62135d6640cd675643ac8647d2b10daeb0b265794d6797b11412127cb109a7b353e5264aff98bb2e22280c4ff91b502f248bcd428151282e5a42b10ca012c422824d7585932bca5ec4924964110fe220480e89ff1ee669fa924dacf35d6164cb1095e508c22824141849f140649249c9897d2242202422697112c666354b06960110fe43dc4cf87cd1efa49c4db1950123ea626c34995c0ac436bacd67990335d6164cd4595e5359e282424f828335ba27fcd4f84612c42052489097112c1a48bc04a9024b5d76bacba592cf14015d2e50097b12e9657948d59acf13fa60a49a09aeb2c82202443f888124c946ae5009aeb0b3e46acd759acf13aa69d450486f52fa65ec42cf90ff2bca5d2c8538283093e11cc0a889fd350a635cd0a9af52bfe1d0cbfa529f812a40a287fdacf35d669d4504974b13fa5794bd89a9f342a43fc5005945858211841d69944a1ff1d842cf90ff253e558cb20574bb5d627fc2cf974b14015fd650490cd268a5a44bfa58339412127c7fa96e33066) (ReplayFast.packedGroup 6 0x69c423089ff350a586ca248151379e4b1c2038ea9125e3cfad58da71098a5eec1608461031a27fccef961b356254d40d980e33055468e504849f14162754bdd90bf2fa64bf4481890f2d2222048d1922734ed6f3ed3897bb1412490c85b8461031a08ecde78151258e5b34c195bcd92fa6f3296ad2d52c864d2cda7544194165104af05b4fb4e24b54ac78a0b2c866d3cbdd89ff140227543209a6724866f3cbb791a1125e0a0c96390a8aedf490cd3897bb2ede5caad33ca010c82282c4ea92d5369e563cb21898d13fa699c29a859311ce1e2c2b893651ee264cc49287cd21063fdcd3889ff284a5eecbb789fd34ce407c3c58a0b1eca3ff47fa92af2e213fde7fb8a0b225219c47db52d5b69e26345059a712f761184141849f25aa063433d92ab0302064cb7189ff0eda435cc3b9af5248657d496390b72006589ca1599851fee413ca57855931363e6c50089d521921904bfd999ea5ab4b549d08a00b33f667c20253a19416435cc3b90f714161bacb0a5af59416435cc3b898d13fa14d49b291b31fed4b56bdd9a7108c227fcb0d9b4f25aa490c9639add2192280296ac9fd13fe0544bdd9a7108c258dccef961b369e127c14196f71e2a27f44ff898d0a6a4d94bdd9a7108c208ec0a892d535ea4e8278adadd07f60fd49638f15253f5b8c94f53a1941626fc9d0957d2fcd6d3e5049b4f25ea2802da7db4f2c854bd65048a0b13826a42da7d7a714014e4e9c991e6a61726ec985580d85066034c899b4f07f5695e0529824a18f1e3486357e794165f9cd2b56f79416270443796f725ea202c40297e6ae2327f42c988092e2262ecb14960110fe5602d38da712c862804d9b9497121658ca792c6751e496cdea4b897f366e5bac7e35a7194026a443848a0b13aa1bac97e888110fe25fc8199a70a44b4894ab45277af7627fc2398283075a0adc93b889f350e4cda8dbc9ff02e608ec0a891b7202949a693489fcb50f5e24d4359d592fe6752b72c87f1102229cb724ec393fa18147615a71b4e23f6a7c5c6070a4a55a47c586c8abdf49b4af7528fa3f206349478a02ad9f5b3c5054ea99d6205ec75459bfb37e280a841d08313f9411e82391d2a6574cac4ff5175a2ea282aa6ed4dd13f96f4ede98a02a95f1bc4a5759bfb19e5b9ccdf521bb0d2486c0a581f6b64b6c94d6f5a3baeb668ea934c52b24d15eae15b8a03098a11a484397ab2b356b16d6289feb59f282c43797cf288e2704d675a3b857268eade7c0db379d6716ce28a010dea5f04bdd82b908fe5dbc3c086f507b60a74921859f2e9a57d44ff8469319e51d4bad94f11fea19d4acd8145321212ec26097a90c8661a4bf58307130e6deace2d9c51401516e8fb945b2b095caeb95942587f205640ec99a8ae575cacde78ff4a89327fc239961b02e6512411d9425350a519c5049a870506127cb719647302a0b64a319832a02b0a0c11d9a872c8d5eee50297bb2dda280480a97bb3696625450589d526054056bdd8a01202a4b0c5025015b6964054c4a9a48a02b282cbdd901528ae282cbdd9ab927ae06042318a01219237fc32089d519162e8483f92ad277255bc1ed8a092eda46546cf8a05118e37046c79b4b312a35043ff99c52c063dbc4bf96572b3a662cda6911b19722edc4908c2b218a60ecbe997d1212e426443f90a3374640ccca390432c1245149e795a71e02281450590433696625450089d514125f4c5db9b4d308e5eecb018ead1dd23b9c831836f26c20dec936878d0ef657ac7a892833342213c41b93549e033c04a508483088630f49b0995d275649b43c690713646669cb6c99a12746352cdd982f9309a664ca68981930a65d2406d91611c0654a2a50ca0b14022754bdd983b10fe40ccda598952fa25f4c320897f12426d3450296571ede4f5c0c0846321920f6cbb68f012942087c106844b32ba6ab41ed806122c24294c4b8ff8b55b6064c269aad230552865058a050ffe28044ea97bb307621fc819904336966254862959d1ede580c9eb83db118e5284b0593611e064b1c936878d2e5657ac7fe80612a92551c7a8922334aa17443829372b12f0534a9c4f0188c6281446382d1089a4b44c0c995d1e02625c286984d23064444a0191b108624c3c8529a5906423fe2a2bca092f76280486483ed14164f5c0c0846313aa55bc1ed9b4b312a2814b2b97d3309e515aab7c9fd140a3dbcbdd54d19b3e4654a685ab994165eecd5c859f0ebe2804ab7866f0ce643dcb205ab994126ae4501976d141628044ea84c507a2281446382cd2f766d2cc4a87ff12fe40547b79217211a0604862978113fa3f3444088a9114a037c81994c12fd252847bc926d22125e2480c97bb140a580c85a9bc31ea23fecab4850d29ad4066af59019200246c4a3b9222a943528483199a4b573280c50597bb35724052bddca0b2f76590c9e48a04a9b342fc97e94d921ed5eee50296433696280c4ae97bb2f6625fcb619a42b6976d2cd4b95e5338a2802d4bca0527926d2eda589ff2cae2812da5db4b352e281c502978d1416563c8b589fd140660e43fa888110fe590c4ae9830b52f2804da58a0b2f1a6a5c5028879246a590c7e987fb28aa224cb655a9794026d2c50296432f1a282c5019a972e5e2754c03864114162754a6299ed1ece240cb1958079416601c23197a714120f6c50288c708fe)) (q (ReplayFast.packedGroup 6 0x244b50555985aa0644aac4fe99fd2280ad95d26d0f024bba788cf113655590ed849642b7835bb4de08a02b6136c24c81567bacf6640abb0d26d2b994f5eb7693d71415585e8da89652c2d4c9e0eb9326a1b30ed4160941ea9230b34a48541f898a51f4a0f56edadda282c43789c1288e2802b76d8592dd96aa6d5490d8a9731ffca5c598f82420114187998eb0f346c429a98792ec15bb6b768a091402282c37590d49e63118c0a88f3129f55bb6d848a052dda28143ff8a0123665cdc5059ba91402282c375973723662814a8e97d913aa5f4cbe89687309e4b0add4d65713fe6ea49618a010dd62754be897d92fa65a1c4ff82432a3a19044bf83db01925db40c09bcb2c9e488cce9926d2212112ca9c814d028e42c4af5584f87b62754be9984f2cae27fcbe887ff375219044bf80c907da0604d7b910b304e42c402d918f24461b12b9bca051402282cb9b8fbaa36754744fe9bcb14155d064639740b7972804375897f13aa6f2c8d9959d3076488c381887f2fe24c7ab27ca0134d6593cb1f50d9abea46a28eac9fd11ce4752cdcca0113fa66e486c9574afd711fc14e97eaa2af1dec8ab580f93fa0324c074f23813a3c8c24b958ab79728043c595cca54b6614b5992a4a6af54b428a9356b6eb08ec0c09b7524f1640e50597bb34e2640c50382b9379655b450083db369a54daab6d903140e55b49819bcb141669c4ce28a012c82220443f947112fe5c92ab6ca012ada590cbf7956d140227fc501823b37965eecc818a07319e282cb219303248669c415c9b4d337e130425d844508965fac95a986929e25ea47fa59bf92fe282cd389903140e6f2c98197bb1406633c921864113aa5e54cdf9a3b312a5ecc8018921217e220481988fd120264a4ca857a9828a5ea2ab6ca012ada4c0cbdd90c9050669c42308a0b0dd619044ea9903140e6f2c1ed82b90cbe479cda6983b2fa216742859a57206a46c4b3c93052156110cbf9556d940227fc98197bb21920a0cd38846114161bac4ea9903140e6f2c1ed82b92ada5f4cda0984f22064812ab6d7bb34e243242308a0b0dd619044ea93033206281cde583db057225fcda6892130765f44d2b956d30194c0e5008a0926065f3cb215303941628244ea86eb26055e56501823b03025e52de5c9fd37965e74b21929d14015e765009bcb2fdf282cbf789d512be197c4bf979732a25e7444092fcb79727f45059bcb14026fb4d389903140e6f2c24197bb057267fcd4889ff08d228044fe8593141650648f490cd13aa5f3cb0d86f50f066a74be9968b35be5a44c00809b20160c24147991322c66a6c8d8947925c222bca2d91f70c0e104c31c89412d6d586e50090c913fa164c4ff8a0b2f76640c5039bcb28326a44d388177090611a415c8a032c36677c0a8849f2eda53c4a7b98152d6a06bcd8e5bedac866fb494f9972b523282c5048a0135222824be78a00b523590c4e09a90b7976f2cd6789fd14021e2c3208a0b13aa69c4bdd89ff08d2640c503921912fe08ec0c09637245a57dcda881512eda586ccef94f125225ea4d6298a12d6e62647be86050ad63ea49ae563793fe69c45008a0b24320604de59acf2f7611a44fe9643287658dccc55bcbb59e5eec5008641141627544ff9a713206281c90c897f098a6f2c07280e3347624849e39acf2f7669c44ff8469125e054424f8283258e101ad67ca09359e2802afbd5f712ba5b0c826529d8eda282c94e86eb13aa164c98591e72452433c33690c52fa25f4c28592250c161824d7694c912ea6542cc5d22914162754c1d887f352226ec9eb86eb3206281c4ff930314125f4c86497d12f760a0cd38818108c2164c320878b12fe662cda69b5f2446248483b91f5301a1f747768ef924de6094a038fb91f1655a44578f8120dd488e33886792445640ec818a0314162804b20888110fe1bd48975801b4e25eec4ff8469300228241d69a9d28ea47a4d9259039416640c50089d529b66f04b2199c736c64b54bdd94db32066f04b2199c71412282cd388a010dea275497e887f1102167cbe9849f031a4074c009a85289246dc93b91a2b6c727f4db19bcea9b7282cc8192d534e2280437a97bb08c22634ba694db13fe586c79292cf14120a0c92199c533b24b1ca6c98489e4b3c944fe59039416640c50089d52eba2804d6799032f4e280450589d521926d8cde7575dac861bacbae93a1253d5e9ec8189fd2f4e590cb7b929f27262802bd3c9fd25aa5e9c2c9990334e25db450090c936c669c40c6849f2f760a0c23082b913fe586cd5899df04760544a78916b29ee634c98b5903b2064d249a59902a693590c9d08a00b2074b54d3897a72eda640c92195f52f7626341418461141627fcb0d99d9258e4d24d6e90a90c8624bc20b892113aa2802c81c9fd32064ce45005903b2065e9c24f97bb050669c423089ff2c3606040a899df2c6e3c5496a9a712f4e5db4bdd84612c3653c44fe859311ce282c5008f7121926b12c81c9fd3206282abd3ca09141628044ea886f2f4e590c37589c125ed53665058a012e4a275437a867329b141a6460886f20d15e9ebd38a00b38f282c4de886f338e280294fca09093e5eecd388461031a27fcc009a852c3608ecd6e83f5253e5692db1ca0b13aa25f44049b6312be254c3368fc721ee502c91b5bcf9412490c24f97bb0506) (q (ReplayFast.packedGroup 6 0x44dcbdc852b0b9a4b8287ed0fd14153dae5049aff141556f650590fd2b7a282c37a8a00ab7b55e45008781059a281c4c695bd14163dac7b18f691402275492555bdab7a282cae699e713aa3e74cd1947121a156f61668a070582281450595bd059a281c1608a0531b66beca388a012b1e282c37a878107360b54daa886f2a3a676adaadafb1402563c50586f513aa6d544fe901f07360e5497b84a3225e0fb416982d529e25a84aee83ed05a60b54a7896a129f61044cd455dda9f666a420a8366b5f72804505887f249d6d56166957936aa281c473881335f65774cd18a00b6ab15c45005579aaf2282acf5c60d01ed50d64fe83b1286a67acdaa555981a65562abcd57914014ffe3c293ff304555e6ac7957914121bd44ea9441361a563cabc8a0907625104ab8960eb61b27f424f9bc10492282404e83b101966c349a190d52199583e124817702a2118cb07943d264155c6ac795790dea55c4a20951d37a555e6437924eaae3563cab882d5140227f42d694352af246c44ea86f525c6482450483b133d7034c01e8249013a67aaa20da39249e2802ac7d9032b1e574c500558fab1e640c50588792c865eecbd28a0113fa238ca209b092b1e5e944fe8593320628042ba8a03098a08ec505887913a6590cbdd82c109065f3cd8592f91412421cbd5927909464d8c1cc926d04ae4a9c975921b238d510650387d73602618ca208a09075a0cbc1bd9647292a6d62ac7d903141621e4b219b092f76563cc5899032ba62802c58ca0312fe6924bd998b12f566344c818a031416274cb2184c5030208ec4fe99b90b26238c8018ec3323e57bcb3d58c594166314d4950b79402076c0ec8a09013a063411e83c3216e4da4a7891df281e4cd401f89fd236255e42c980f70c1a4b8a7adc18d1eb63d7c7ac8f551eba5edc440887f10de2824ac69bc1245e67e422c9bcd2d7d5edebdb89feab1b21e4503958d03b26cd40ed97c310de2824c81823d013a6254cf79bc12602128c0f78f0d040a5db2980d58d14022754c4a9300aedb120cbb69aa124da5732ac6c86f14126f04c81823d271d5f0ede0886f1412640c04e823d2f865634de0886f1412640c4ff97d9219a6cd4900818d10fe027411e8a07245e60244378a0913fe5f648669201140e120c0c6809d245e07640ed81e12e8a4b449a18295348a4d141de9a0b03fe3bc4db69824b01307c424b98091d5a5184a6781ff1de22804dc19b4d06dd60265049903047a6f0404e81f1092e6b34c0489ff2fb243340c68a07242a3fe4cc48251037a637c78f820136ea2804995843b301e10dc4ea803d24c23fd48ef911920c26c1c80f86f526e16626503990313fe5f647fc828f141208f4de0809d03e2125cd669809219a4804241818d37060dc45009989246e3ca41658273287e3d847919a931e32130493c4f29b2062804503818d141227fc900823d378202740f8849737065f647fc9acd30123ff4d49990323be06344ff9b0724d6281c241843d08a23ca499157c3893e07baa67ca0932066b3411e9bc1013a07c424b980913fe5f648669201031a3fe414794cf37060dbc1b88a012f866a4cdf4906d20fa12b4c6184c104ae5d62a67c9ff031a0944c6f843d36e94856c8189ff240206340ff8ef114026e0c1b78295242a3ff4a675b8393fe0f34db6c3d92f6f5edcdb653459412027450390cd1ff24d14d229b831e5960fec1f8a08ab1b6f045039903047a21bc504809d366a120c43f922f2eda4e3cd60849f315a6a048ef989503b653c45028a0125a23ff4ac680632e8e1ffcb0b89d524963fe4b5a92bd2a02401c8ec9308b66b21bcc81922f366a1ffcd608a04b66b220443f9903047a21bc504922f240e6b0424f8a05366a69b4b0b9a6513fe6ea4a149680b3f308f4504973733f144669368783360d48564ea9129260155760489698a73727f4503853503024e6ca179895140255744ea9214a9632804a5886f52231598eb768f0525f2128cb31529ba536282aa37ca010c821e2c2b5936eafa35f445055acd813a5bb44ff823b359a127cc56981528dd5f46c4a929b25f93c16505989524124a6e4ea8a009e9b21e4505560fac1e2822b64d9032f76204c15c96c92d956fa611e9be89e87282c4ea9a41a5fa493cd2054cfa3be5b8ca674f57a3f2196c8d4595f91c614942ba8602b373640c4e989fd0b26238c761967b0a4a66e2a51d4a332bd3d867b08f571e456db68ee9322a96352c4bdc552daa5a3fec31b9b6cb26f196c4af99369e333c647a18f4d1429493e50589d53499585e11e9616b527282c4ea9a92a5f75e2450196ed047a27540a7938f312a4824be992fd358221fc4409bb714095e263c086f513aa19d4bc49b092dda4beabc4c6f50f0219d4bc4924f013a6924c81524f893e275437a924f040a053c0f75789af124a6a784cf091e0a07ba97dd2fb0e0e4c02cf7cf0537823c2424f81eeb7836f04d8450d58492052c0f78205249d3c3678690d4b3f353c49c7566fa9e259bc7fa5bbfadda08f404e9243315a6efad54c0c935513fa650187811fd13af675e8eb933f267babecc043037e4caadd4d6ed37515476b768a0937026ea6d79827b29e15cde504827b37015996b7681d92cc9533ea7894cea36727fc0a58181093e677c86acf1303dd480625d9200b15b0764c5656a185aa0b4ca78940d20b6) (ReplayFast.packedGroup 6 0x4a6cbe9951d013a6054124966f20064a043ff96b3376d4a6e94d928134e20544b0b87ff240d4a6e501859f2e996bced79989525364bf2be9d2812fa6621450157d3b4e22824b769af314024eecc4a97d2a50369c494092fb27ae0924504809d140a0f0c0248151050656cc999849f03de575477f96dea5f74bec504528194124a04a0e9a70a50319ec40998aaa5f74bec50051d78c82475aba6d74d2502229c9278a00a5034a04ba696432d5e2824c2c83b1065e2814a1094032e8227fcac79b38a5034a04ba698db1dc6631cbb299372b1e6ce2c9bcee3318e5d94c9b89fea5035abc50458dbae9a636c503990307620cbc33a928112fe4f2450298ef0cea640ccea9937233658f4b029764b1df27fcac798ef34426ce4a4b99012dca282ac80d901101e44dcb739775093e6b7aba6d92513fe5d345005ac19e9a68e4d609902ae831ffcba05925b24a2814bdd97db14126bfcb3096411402636c0a8958d1fd15986c928a050ffe5982c92d92521da2802c92da492c8264945005a49b492640ac92c0490cea649496e817308e6694ab20d6413702281433a98db14024eec87692dd0f024d848e692091411473650391cd21da4eecd38824900920f0c04e943b25f6127c07b98bf318a5994d4997d304ee5a3c14e902931523b3c87090df06b63a9c7575b81b10a5906b2087ff2cc25904bed8a0937023d34c8180991d663ae48669a39285e6c0c3ff90070cea636c5038a01277643b496e8781093e59949b0962f2d0240a423f829d1f72500cd2b982513fa407c05194b11f664b44d66930712ba4764bde5641940a5904b298f4d34726b04c815641ac822802dc0db81349243b45005b81b2066e04bed8a092526010cc81978914014a4e2319b812fb62824c819aff3702595cbed867525265c94c8198db140e55cc504867514024b740c09243282a4b44ddf572592fe5c92949d9030cea6e04b2b89fd2bd24a4abc4d7891ff2127c9278281348d6e0650299032d5e6162b49c9ff04920514b4958dbb1b66e04c818a052d5e6162c6dca0131b6661c4ff880921da19d4c928fe92bfe2824ada908b2ca66934c9d88db11ca66ecc6555ffb59a57fadc0da4921da28029ccc9ff030262bab9cd6432ea242ecb9c92f8b55308f4d544eaf819e3abc9cc50df8092437a952d2a51415657e3c5995eacdf5bb4b3751b3adda46caa39d4731405576e9dd95dab6fb08f4dbe5be9b7d2280ad66dacd2c854beed3892fb141562b6b7698acb02b5bb4c0a56c9ad9269c2cfcca032bea4b6ab76d6ed36114f5e9eb9b08adcf5b9c505558dab1a282abc4d78914154b7696e8a0aa96352c450555dbabb6282a9ddc9d514156f064378a0ab4af695c5055725ae4a282aa52d4a51415679ecf38a0aae1b5c34505563bac76282ab68d6d114155816b028a0aa337466c505574dae9a282ad7fdaff14156096c128a0aa6c34d84505573790f2282ab59d6b314156c06d808a0ab18363045055925b24a282ad40da811415691ed238a0aa117422c50557dbafb6282ac23d84714155a3eb478a0aab6b56d450555e3abc6282a893d127141544a68948a0aa85f21fc505538da71a282aae3c9b314156c0e4408a0aad4326e4505550b8df2282aa3dc6fb1415594e4378a0aad5f4b3c50056e7af12280286fd0df2dce5abad20da710cf6197cc574f31ac8627fc1248f30a5bb280c37a878125b94a3e4fe85350f166c7c88e863b31155e965008a0b13aa5e949479a39073a0e7cd2057a594162754abc958f13fe27f406597a507aa594c37a947b047a1314a8581d92d426c0c9048a08a8f7563c4fe97a52af251ec505528f91ce282c94795792b1e27fcae380d5098a50bcb9b9bc11d4e4e6429a9488b783282cde0957927760b0416a940d140a052484599f8a7775cdc26280d5378208f49dd8a0b2af26e04d60886f1e856e06502908b14126e041d8809d093e6c0c1409513268659bc1e9837706ba0d641ab95591ff2053cb168f0934263af4cb88f5b2f655cde26280d514165cdc4378f42a8f727fc37a878128f555e6abc8a012d321bd45055699ad32164c4fe56999402280c5059579312a4b6cb4c8a0114065e2cabc9895047a4bbc93684c52b9e4b6c95591f91146563c4ff8f832f2240dc503947d2aba4364afa92c7245624f49725699a252400cafa80912d3144de89b8a0aaaf32804abc89d51415648e1ea9b02aaf322a497e558fab1e55e4501818101aa13145008a0b32462754a9f88a925f954feabc8a032b1e060496d81d903b650345058a0113aa131406a99232a7e49b47b597b32b3a68e445288a710de21fc44084a314120ec4abb963d28da4e6c85b8fb9140e2804ab0952f21a653847fd50b7a16e28127b5d5792b1e282c7b59a39114a229c437887f1102280c0c092db03b2076ca0684c501aa2824abb83d3076251b4ac4963d013a282ca9f926d284229a49cd934331e250d41bb975b23ba555a7b5d5791406563c0c08a0b1402275426280d532464bf2abcd579141569365059579aaf228044ea9a4caaf3563cabc8a0b10de3daaabcca0b2b1e55e487e8f97115268e4ade886f10fe2824a3883b128da51143c08a00aaf343f47cb88a711522294abc958f13fa1e14bdc8a0b10de21fc9ff8a0928e258f4503898731795ee687e8f972b1e282c4fe8785114e22a4452887f0dfa)))) (q (q (ReplayFast.packedGroup 6 0x42c6ae99b892b6a032411e8a013656281c15c992533c242c49cc8f57206e574cc9295b52e9a6e249cc80c9047a3d5c977825914026cac50382b933c242c41e498690c82657c7fc998f12fe45b281bd04732bf574c5008641140e0f6cdc480c932be25fc81b5869aba65bb411e98689ffb574cada82c1076a6e242628ffd283e48fca78541faba66e24ba6941f25b56496dc495b5324a206440a979727316496ae99b892b6a649416083b5283e62bac92d47314024eec90499252b6a51ccdc493990fea2804c3b91290f66259480956d1ada214c4bc85399aba608f49cc5925aba6280432099252b6a281c15c93bb3506574cada8a0136f619048b4950b28f64404c92926d140e0ae4a3988bf1ffa6e24b2993bb2ea2449c04b809121564b1c4bf88b5288e3ee4251967936f23cc2893d26d2ba66254dc4823d2dda4adc50086412a1651ec88088bf2ca64eec8939a2907b6511cb319235254a17042dd84a313fe421480191af03e259bc0a998ad332246e48d88fa9223a4d5c489952cb507047c07f80fd35055d4650096532ea2511a8b4d65314024eec97e58afaba608f4b2b98aeb24b574cdc4974d019208f497798952ca628049dd92fcb6f7574cdc48255019208f4ba692ef312a594c50093bb25f956d6ada9b7b324a2812dbdd58f13fd40de80f8641206e6dec2f79168b2bf574cdc496ed012e08f450093bb32be6afc9b755b5940a1ffcada9472b15b574c11e98acab6b574c50295b50b86594cae19b8914024eecaf48a052ca628049dd92fd12ca439489455e993fe57a40799662b15b0274c564ffdaba66e240ca8ffd28e60324b29823d14024eecd1c95933552503c95596c136c2281c8d896151d763fe480392fd0cbe20244c3989522526cacc98965eac2b594c50096d12c296aa6ae99b89032a564cb2b8a04b4735f3c5005a1baca6686c500592592ca1ffcbcb5473aba66e2411e8a0928e6649426296ed3472231cb298a013552542ca3d9101115a490cc4a94b9271e171488954b9b4722574dc49a3912ca52e2921c5c32ba56aa6b298a0127764bf2a39d5d33712649450480c92e9a51cc1989aa9312a280411e92432bea44248bf8eb12dc65034ab990b13472231c8b095d337125b8c064965314024eec4098ec933ee4e148b4901f0c824a5a8b0d1611ff269ac1049760a8e76494b298a01277651ccc9192fca8e751ccdc48a091d6264945008eab093e3adccec83f32ee6281c9ac904f2c7551ceae98a09371203249218eb1324a5d34ab995f528e66aa48bf9161312a3fe4d3582092ec1648eae9974d3712032411e989508aa46a2a06d5d3324a2824a0699229d63574cc928a092e9a3ac40ec9aa8aae76e24d1c957334725f44ae98a012ca64eec97e950b28f644045049b892dda6bcc8c689feafa35f44b2b89feaae7595ca5c57d1aba6594cdc497d11412490cc9296ed1402281cab9944709466304b2e96e334893ab6ae98ead1d620764cfc5a39aba661645025653aba66e24b76965314120274c929a39047a5e0c4ff81812402127c8d995e92b263adc0a89a8100863bdc7fc5201b7125e0c50089fd0f164804b299b03285e2824c9294a935994806ae989fd2ca62824c9289ff2402060404e8f4d2e9a68e411e8a05078660bcb49804936fa6a94b399493253667acd0b94fd1db6164cb149029307e4334503849703ca3bbcb1c9683057247ac7a5926aaf075e0cb299ac0af0728143ff9782b7135d345014eb7aba608f404e924304f659bacfbcfb907aa22d2798c9ff03023cc2ba6c59f2e9962b6c5699d8b05f574cb29982f33ed3aee75d8eb704fe6e22cfbda392ca667da955d5d32556417aae9d5d31406167cba655d3aba627f4d249a712f766eb4c8197372c8642ec504975125f16926500897f2c86640c7a690bb25f26924b8696cf0c8251eccba99ed206623f4ca8570dae1a167cba6570db4e2640cb868a072f76590c8f98a091e9a42ec97c84a334926254ae989fd2d926c245018a012fde27fcbca823b098212ec90d97eaaec35d845055069a0d2282a863d0c7141548d691a8a0aa24f449c9dd923aaba728042c995d332065eec9c69a70aba7640c4718f4d2ba65ce43eb8a0930c60decc819b010fae5ce47a690bb2f764bf497c970d2252128c83c9284b2bf625494b55d3ac86640cae98a0332be527411d97ef13fd657ec8190bb34e21904503995f251a238c2c9906b209e6014dce9268a0d7640c85d995f20d55276c8195d3293a42ecd38995f25de41acc8190bb34e21904503995f251a238c2c9904f300a4c14934549db2066254a4e5305820604149825805b2061f547a69804b2bf590cc81859332be24ac471944b1f8214ac8d8878b125a528cd3893270faa68b4c645327b2063d34c02595f8c0e657a99fc3cd342e4cfacc7c05b331e4c9cb5657ebafd6281acf0ca0508c26782dcec11137394b3e500992534e24b3c501823d25822814d209bc12bb662aac34d0ab30d2623a960d925259e280cd3893bb12fe4824960950b28f6197c33d867930da25444ff95e3236a598c0799590b7836f04c92516da2da1b14361926d2d754c9e0218121264d4a6e04e83c301ed52e65049acd324b69c4c92985914096496c9294b913fd649650099252536280c92788a92e99649694d8a030b3e649277bcef703dd4a6e5049a71093e) (ReplayFast.packedGroup 4 0x3c4478992cf33be11042278402b3bf677c8d4965708966da45025473a59e574ca399b892e9a67840c68f0537d16786ae999e12b6a6e249cc80c9047a42c4d958f5728e63ff44c39653378a2024b298a010c82431cbcb915722ea5322d95c4512ba62804a399b892b6a4e64cf080c9047a42c4d9596d108c26494834827f25163cd4be79892a0d3574c5009473371256d49cc99e1019208f48589b2b2da23ff4834987728060a0c97e95d32ca62804a3d950b311665b446085c1330a5b2c8e888e52b8e5a848aa9367106a20cc32f86c0a5fb2804b2993bb25f95b469dd83ed2da24822c3bd5b53712678450093992ca64eecc3b98692ba656d42309b8928e667849cc99252516686cc4980c92e9a08f485892ef04b2094c25d8a013656679ca5f8f39064a3fe405298792f2161a689492fca1633c14a3959e1a8e63c14ae98a072b6a0ae4c9299e121626e24ba680c9047a4bbc12c84bb30d2411c95b8ff900b6280450393bb07b61904b3c52b7aba6280450382b937125d34064823d25de09641299b2b2dda4e6404b92b7040e5a5c23d96b5236219047635047aba656d42308a0705726494dc4974d019208f49778259216212ecc34825333c25bb482393151d666e9cd058eff2ba656d450382b9324a678450083db2fd64cfcc3e904f308d)) (q (ReplayFast.packedGroup 3 0x5bb44fe9b892f6606044ff80d5059a3a9c0c9818d29220ed450295972af25d34aa1947d23f258f450483d1140208f43c59653294a6254a85947b22524bbc8809003205a1ecc7fa9a0d29be3abc8d8901f29124b9ca9d96fb23b647647d08fa726b55296dc496ed2f6606344fe91f9294a6e24bd982cd031a47e41e896ed13fa28043c5905729855eceba695d33712594cbd992dab3875bb44fe8a012776670a753d5d31d4e3aacba699f93712594cbd956edaba66e24b7697cf14120274a399653047a511c25197b32c59511e5009653288d5f3eae9947337120324b2996ed047a2804ba697cf029e5ecca2384a322e2) (q (ReplayFast.packedGroup 2 0x4eec5038ea737125bb44fe8a010f165d34ac795792f4a3ab44ff905b363e53748ea901f1d5e3fd480194b7130e5bb44fe8a070a6a239c500928f24214eeeae99b892dda27f406a8a010f16594c9dd963d2f6647e40c68181292227fc1da8a052b2e550c4bf847f3386190489491d728de3ea4d015543aba6) (ReplayFast.packedGroup 1 0xae988c12dda27f4b2992cf270a576c50055d3aba6616450292cf2dda27f4b2987ff118e4e12967d2cf2ba6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088408000000000080002000000000040020008000000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088408000000000080002000000000040020008000000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088408000000000080002000000000040020008000000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 87, 101, 114, 157, 175, 219, 226, 231, 235, 250] 0x400088408000000000080002000000000040020008000000060000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
