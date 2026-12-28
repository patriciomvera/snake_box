import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13ee764ea)) (leaf 0x16e2cc53897)) (.fork (leaf 0xde19c31847) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe37c6785f)) (.fork (leaf 0x340580a012223044010) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3346588d)) (.fork (leaf 0xfa1ec3685d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c230450891) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x164ec2298)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e21c437831) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1762744d893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e430841) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45588b) (leaf 0x127e48276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14785e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1c43684d) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x10b13f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466851)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10f1fb)) (.fork (leaf 0x16e2a453827) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x17def42a6)) (leaf 0x19231c44849)) (.fork (leaf 0xf21dc3a859) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1ba2744681d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x4004047f0fc1f03c060080)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 40 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 51 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x148689288)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe21a424829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a2644a885) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x16fed85ae)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10d19b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3185309611021c41006) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45288d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x157ea854e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1de1c43784f) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422644a889) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021fc3e861) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d22a453829) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1578fe)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10d1ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a27446885) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x64048)) (.fork (leaf 0x1762d4598a3) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 54 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 47 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x143856)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21a433849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6c861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d42e83d) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1161f5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x14e86c)) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17626c4988b) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1c236464859)) (.fork (leaf 0x3105209411822042804) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1546a1540)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1de1c43786b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e25c43817) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ae35469853)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x184f022aa)) (leaf 0x1d234464849)) (.fork (leaf 0xf21a42c839) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1962ac4788b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x14ce9228a)) (leaf 0x1762cc5583b)) (.fork (leaf 0xde1ac3182b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20238468861)) (.fork (leaf 0x10f195) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a2b452885) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x176ee62a2)) (leaf 0x1ae31c43847)) (.fork (leaf 0xf21dc33857) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x15226448889) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023fc788c1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x15eeb6294)) (leaf 0x2023045f841)) (.fork (leaf 0x10a16f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43c861) (leaf 0x123896))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x2b3)) (leaf 0x19a32c4584b)) (.fork (leaf 0x10317b) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1e23b458871)) (.fork (leaf 0x1422744c821) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda19431845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 44 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 56 6 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 49 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(start h 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x14167b284)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x9a11406805))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x116a2b)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0x1021f43683d) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x10e1f5)) (.fork (leaf 0x1101a1) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x14d8ea)) (leaf 0x19a32462885)) (.fork (leaf 0x1e21c436851) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762744d81b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3043085109211421842083) (leaf 0x124818))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a2ac4582b) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x15369f53c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x10216d) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1ca38c51863)) (.fork (leaf 0x16e2644b817) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1e234464851)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x121812))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16e2bc53827) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x181efc2a8)) (leaf 0x1b232462849)) (.fork (leaf 0xf21d434839) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c45883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x112201)) (.fork (leaf 0x1822c4568a9) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 41 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 46 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(bitC h 63 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x14585a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xda1ac3184b) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1c236468861)) (.fork (leaf 0x13a25442815) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15a2a452825) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1736df2a0)) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x19214424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1422744d88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444885) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14a864)) (leaf 0x2023045f8b1)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c718c7)) (.fork (leaf 0x13225444819) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc3c841) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x158880)) (leaf 0x1b63346588b)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f899) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf3)) (.fork (leaf 0x1ea2d459895) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x145e84286)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c237c50861)) (.fork (leaf 0x13a2644a885) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1fa1f43683d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x16ced229c)) (leaf 0x10e1c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x18e23c43883) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1622b45588d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x156ea6290)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1de1c437867) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b22644b895) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ae34c49853)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x122814))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22a4538a5) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1887092ac)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11b806))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1121dd)) (.fork (leaf 0x15a2744888d) (leaf 0x12789e))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 42 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 53 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 61 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14f69728c)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe21b43584d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13225c49887) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233464891)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x120810))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e05c09807) (leaf 0x17a6ed2a4)) (leaf 0x1d2344648c7)) (.fork (leaf 0x106a0b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744a81d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444809) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x2023f4708c1)) (.fork (leaf 0x1de2c45788f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x161ebc296)) (leaf 0x20230450841)) (.fork (leaf 0x1e21c43786d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0x2022043e871) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x2023fc7d87f)) (.fork (leaf 0x15e2b45582b) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2bb)) (leaf 0x1da344668cb)) (.fork (leaf 0x1fa2043e87b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c458871)) (.fork (leaf 0x1822844c891) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1be36c6785f)) (.fork (leaf 0x1a22444788d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x17e2dc598a7) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 45 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 75] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(start h 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x142854)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xee19c31847) (leaf 0x11221404805))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1a626c4a893) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x165ec4298)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b434831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1131e9)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1c23646b899)) (.fork (leaf 0x12621441803) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x2023fc6f87f)) (.fork (leaf 0x1762b45582b) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x152e9e28e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1da1c43684d) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2644b887) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234464891)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1141fb)) (.fork (leaf 0x16e29c51887) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1548f8)) (leaf 0x1d2344648c5)) (.fork (leaf 0xf21dc34839) (leaf 0x11a804))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3846e85d)) (.fork (leaf 0x15623c4688b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x10e201)) (.fork (leaf 0x1822c4578ad) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 51 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 46 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(bitC h 63 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x14968b288)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xde1b435863) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237450861)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x15a2a452885) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1706d95b0)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x19214424847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11719b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1f636c698cb)) (.fork (leaf 0x19226444887) (leaf 0x12589a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x15aeae55a)) (leaf 0x118a2f)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644a819) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba35469895)) (.fork (leaf 0x1021fc3c871) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d22a452889) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x18c7112ae)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x2702e02003906c0d014018) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2344280d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x70060)) (.fork (leaf 0x16a2cc52895) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 100] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 48 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 20, 12, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x144e82286)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21a432849) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c68861)) (.fork (leaf 0x16a2644a893) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62cc538a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x16bed029c)) (leaf 0x19a31442845)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023c4608b1))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1b23244c859)) (.fork (leaf 0x12e23c44887) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1161ab) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1488e0)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21bc3384f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644b895) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1aa34c49853)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xced96242))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1622a4538a5) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15687c)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1f43d86b) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1be2844f88f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2744688b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x5602c)) (.fork (leaf 0x1822c456831) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 42 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14685c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd618c2582b) (leaf 0x820f41081d))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x20238450861)) (.fork (leaf 0x115195) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b452825) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x152874)) (leaf 0x1d2324638c5)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x119882))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1e23b45686d)) (.fork (leaf 0x1422744a88d) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a44c889) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x2023f4788e1)) (.fork (leaf 0x1622bc5588f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x14b8e6)) (leaf 0x1822c450841)) (.fork (leaf 0xe21bc36851) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c69897)) (.fork (leaf 0x1021f438861) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762bc568ab) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2b7)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021f43d875) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1e23a468871)) (.fork (leaf 0x1822844e821) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1422444788d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea19431845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(start h 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x14267d284)) (leaf 0x17e2dc53837)) (.fork (leaf 0xe21a433849) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d43683d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1111f5)) (.fork (leaf 0x1c629c528a3) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x168eca29a)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c434851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1b235464899)) (.fork (leaf 0x113183) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1762ac5182b) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x153ea053e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1c43786b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ce38c51863)) (.fork (leaf 0x16e25c49817) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e29c43827) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15587a)) (leaf 0x1d232462849)) (.fork (leaf 0x1021e434839) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fa3746689d)) (.fork (leaf 0x15626c4788b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x42004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 46 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14be9028a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf61bc35863) (leaf 0x14226410819))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1c236450861)) (.fork (leaf 0x1aa2d44a885) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x173ee05be)) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x19216424809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1922a444885) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15deb4294)) (leaf 0x2023045f8a1)) (.fork (leaf 0x10716f) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043f871) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18ff182b0)) (leaf 0x1d63346588b)) (.fork (leaf 0x10117b) (leaf 0x11c808))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e899) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x15e23c4580f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x7e07c)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 44 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 55 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 49 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 63 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x144858)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21c434829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1c2374688a1)) (.fork (leaf 0x1aa2744c895) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6588f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x16a2a4528a3) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14f8ee)) (leaf 0x1181c5)) (.fork (leaf 0xfa1e43a865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18e25c47887) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a754c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfe1c43782f) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x820e418821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c897) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023f47a87d)) (.fork (leaf 0x1d22c4548a7) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x188f0a612)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x43)) (.fork (leaf 0x16e2d459893) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 54 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 47 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x15069928c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1c436865) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x10413f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x13225c49817) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1dc3785f) (leaf 0xc958b240))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x16e2a453887) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b812) (leaf 0x153876)) (leaf 0x1d232463889)) (.fork (leaf 0x10a177) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1c23746a89d)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x12681c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14c868)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc28831) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e438861) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2ac5188b) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2bf)) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1c230450899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a22844888f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1201c02803)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 45 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 27, 43, 75] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(start h 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13f6774ec)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xde19c31827) (leaf 0x9211404805))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1a625c4a893) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c4684d)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c230450821) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1656c3298)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21b434851) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x10e1e9)) (.fork (leaf 0x13a26c4981b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c430841) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1478de)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1da1f43886d) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x16e2644b887) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb215424819) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e6f52a6)) (leaf 0x1b2344648c5)) (.fork (leaf 0xf21dc3a839) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13623c4688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1622bc568a9) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 40 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 51 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x148e8a288)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a424829) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023846e861)) (.fork (leaf 0x13225442815) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c6388f)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1706d929e)) (leaf 0x19e32463847)) (.fork (leaf 0xf21d432855) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11519b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1be36c6989b)) (.fork (leaf 0x15226444887) (leaf 0x12581a))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15a6ad558)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1de1c43782f) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22844c895) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3e841) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1622a452889) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18bf102ae)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e899) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19a2b446885) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 48 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1438d6)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21c434865) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846f8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x14e8ec)) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17626c4981b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23644c859)) (.fork (leaf 0x3105209411822042882) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3dc778df)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x148860)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfe1c437867) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b635469853)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xce595242))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1131a7) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1857032aa)) (leaf 0x1a232444849)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1660ec19813) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15a2744688b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x54028)) (.fork (leaf 0x1e2304588ad) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 60 7 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 89] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14d69328a)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c234450861)) (.fork (leaf 0x114195) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1ec3785f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1776e72a2)) (leaf 0x1b2324638c5)) (.fork (leaf 0xfe1dc33857) (leaf 0x119802))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226448889) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc708c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14b866)) (leaf 0x202304588a1)) (.fork (leaf 0xe21bc36869) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43c841) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2b5)) (leaf 0x1d636c678cb)) (.fork (leaf 0x104a07) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c474871)) (.fork (leaf 0x1c23045089d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xda19431825) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(start h 2 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x141e7c284)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21c434867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1a626c4b893) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1d43685d) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10f1f5)) (.fork (leaf 0x1151a1) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1686c929a)) (leaf 0x19a32462845)) (.fork (leaf 0x1e21c436831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d81b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1c23646a899)) (.fork (leaf 0x10ea1b) (leaf 0x124898))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1d62b45582b) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x153ea028e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10616d) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae2644b817) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1e238468851)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x121892))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc53887) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x181efc5f6)) (leaf 0x1d232462889)) (.fork (leaf 0xf21d42c839) (leaf 0xb4561234))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19623c45883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x116201)) (.fork (leaf 0x1622b454891) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 52 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(prev h 59 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1458da)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xda1ac3182b) (leaf 0xc216410819))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023846c861)) (.fork (leaf 0x1aa2d44e895) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2a452885) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x173ee02a0)) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13222442809) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14a8e4)) (leaf 0x1822fc58841)) (.fork (leaf 0x10616f) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c718a7)) (.fork (leaf 0x14226444819) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc38861) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x158900)) (leaf 0x1b63346584b)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23b474871)) (.fork (leaf 0x1422744c891) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1c237c6b85f)) (.fork (leaf 0x13e2444780f) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x7c078)) (.fork (leaf 0x1ea2d452895) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x146685286)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xf21c434849) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a2744c895) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x14f86e)) (leaf 0x1151c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14e25c47887) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12b64f278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1576a7290)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xfe1c43784f) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644b889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b634c49853)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x122894))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622a453889) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x188f0a2ac)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11b886))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1141dd)) (.fork (leaf 0x19a2744888d) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x60040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 42 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 54 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14fe9828c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1b43584d) (leaf 0xfa1741e81d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16e2644b893) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x120890))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x17aeee2a4)) (leaf 0x1d2364648c7)) (.fork (leaf 0x108177) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1922a444809) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x2023c4708c1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1626bd296)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21bc34831) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1d2394648a9)) (.fork (leaf 0x17627c4e89b) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f430841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2bd)) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xbc571238))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1e234458871)) (.fork (leaf 0x1c22844c891) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x14224447889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x17e2dc59897) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 45 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 50 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(start h 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1428d4)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xee19c31827) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1151df)) (.fork (leaf 0x1a625449883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x14d86a)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b428831) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1b235c64899)) (.fork (leaf 0x14621c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62b45588b) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x15369f28e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1d639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c234464851)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1161fb)) (.fork (leaf 0x16e29c51827) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1816fb2a8)) (leaf 0x1d2364648c5)) (.fork (leaf 0xf21dc2c839) (leaf 0x11a884))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623c4688b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x110201)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(bitC h 63 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x149e8c288)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf61b435863) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023846c8d1)) (.fork (leaf 0x16a2744a885) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1508f0)) (leaf 0x1ae32463887)) (.fork (leaf 0x105175) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422744d895) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x15226444885) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15b6af55c)) (leaf 0x1822fc588a1)) (.fork (leaf 0x1de1fc37867) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b22644a889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021fc3c861) (leaf 0xd259d244))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1622a444829) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x18c711620)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1822844f899) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x105139) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128820))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x73)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 48 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 2 (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x145683286)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21a432849) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1fa1f43685d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x16c6d129c)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17626c4581b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x14e23c44887) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1622b4558a5) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1566a5290)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0xc216428849))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15229c52889) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1568fc)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1f43d85b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x10f1dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x12781e))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x5a034)) (.fork (leaf 0x1e2304588a9) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 42 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 53 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1468dc)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1c43686b) (leaf 0xc21741081d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13e2644b893) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a29442825) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1528f4)) (leaf 0x19231c62889)) (.fork (leaf 0x105177) (leaf 0xb0559232))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x2023f4788c1)) (.fork (leaf 0x1622bc5388f) (leaf 0x12f6574ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1616bb296)) (leaf 0x20230458841)) (.fork (leaf 0xe21bc36831) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1d239c648a9)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021f438841) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62bc568ab) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2b9)) (leaf 0x1b632c4584b)) (.fork (leaf 0x1021f43d86d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023c468871)) (.fork (leaf 0x1c22844e821) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1622444788d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea19431825) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(start h 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x142e7e284)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe21a433829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1141f5)) (.fork (leaf 0x1c62ac528a3) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1696cb29a)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e21c428831) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1c236464899)) (.fork (leaf 0x12a23444885) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1546a128e)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21bc3584f) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1d638c51863)) (.fork (leaf 0x16e27c4b817) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1131d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1558fa)) (leaf 0x1d2364688c9)) (.fork (leaf 0x1021e42c839) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14227c4d88f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746685d)) (.fork (leaf 0x19626c4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc216428821) (leaf 0x4c018)) (.fork (leaf 0x1622b454831) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 41 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14c69128a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xde1ac3184b) (leaf 0xf21641c819))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x202384688a1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xc6585308))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2a452885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x151872)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3846e8db)) (.fork (leaf 0x15222442809) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10615f) (leaf 0x2023fc788e1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x15e6b5294)) (leaf 0x1822fc50841)) (.fork (leaf 0x108a0f) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43c871) (leaf 0x123816))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18ff1862e)) (leaf 0x1d63346584b)) (.fork (leaf 0x102a03) (leaf 0x11c888))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c476871)) (.fork (leaf 0x1c22844e899) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c237c6785f)) (.fork (leaf 0x19e23c4580f) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x7f07e)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1448d8)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1d21e438869) (leaf 0x420740c815))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c237468861)) (.fork (leaf 0x13a2644a815) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x10d1f7)) (.fork (leaf 0x15229451885) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x16fed829e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c698cb)) (.fork (leaf 0x18e29c47887) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x157ea8290)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1de1fc3886f) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b22644b889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021fc3e871) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a453889) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x15787e)) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a27446885) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3)) (.fork (leaf 0x16e2d459833) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x150e9a28c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe21b43284d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc3783f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1538f6)) (leaf 0x1d232463849)) (.fork (leaf 0xf21dc3a869) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x113189) (leaf 0x12689c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x4004047e0f81e038060080)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14c8e8)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c437851) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xca15422805) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x13a26c4988b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e438841) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2023fc7b87f)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x63e)) (leaf 0x19a32c6288d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a22c44888f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x2a04c02803)) (.fork (leaf 0x17e2dc59837) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 45 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [99, 116, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(low h 128 [126, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(finish h)⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3de67780f799be03de66580f7998a03de6028cc6804f009c07bc23d01ef090c07bc03d01ef08e407bc1ef01ef36ec07bc0c301ef366c07bcdb901ef369407bcda301ef348407bcd3301ef350c07bcd5301ef35a407bcd8301ef358c07bcd6501ef356407bcd5b01ef354407bcd4101ef34c407bcd1f01ef345c07bcd1901ef03dc123c6ad17a1030e01e80c3846e030e12080c3847a030e12180c383de030e11c80c3806a030e06182478462091e6b3824799ee091e6c082479a1a091e6ce82479a42091e6be82479a66091e6b182479a86354a01ec03d048f08e46aa403d807a091e0f78d44807b090c01ec03d1a69090e11e82438486349211ec23d048f0904687423d846e08f611e8cfc846f091411bc23719c1091666c824583d6336a118cd8b046308c46c44027804e091611c824583de091601e8245848609161208245847a09166cf82459b4209166c482459b16091601a82459b02091606182459ace09166aa82459a8a091669a82459a4a0916687824599f608c66768231981a33ba061cd8b01873624061cd59018730846ad40359b1600d66c480359ade00d66138d70804f009c01ac243006b00f401ac239006b07bc01ac241006b08dc01acd85006b361c01acd6f006b35c401ac231006b343c01acd25006b34d401acd45006b355401acd67006b35a401acd59006b356c01acd53006b350c01acd33006b348401acd0d006b00d4061cce1018733dc061cced018733bc061c0c3048b195c5e7403599b200d601a8cda846308f4118c237046333ec118ccfd046333bc118cce10463042c66d40278462009e11c802783de009e01e80278486009e1208027847a009e11b8027845a009e6b580279ada009e6ac80279aaa009e6a280279a6a009e69180279a4a009e68b80279a1e009e67d802799fa009e676802799c6009e0138245998a332a121c2410487090c68842419a0a09060f68d06846308e4118c2311aad08e66a482398006352a118c1ef046308c46a341ef9a7207be0f78d3a846300f4118c2311a6d00f6123803d848600f6693803d9a5200f668b803d9a2200f6682803d807a341a118c2310473091c6954231847208c61188d148473090411cc2391a0509061228241848233aa122c249048b091466b4249a1fa092687d8cc2848f08c4123c2431a2508c611c82318462340211cc241047308e46744241848a09061208cd4848b43ec122d0f91981090e1188243847a33fa118c239046308c46734239848208e611c8cd2848343e4120d0f7197d08f6118823d846e3392118c239046308c46684239a1ee08e687a8cbc846f08c411bc22d199d08c687a8231a1e632ea116d0f3045b43c465c4225844a42ca113d0b1044b2f9c857400b80163d8a111c00b1ec1086e0058f5e8417002c7ae420780163d6a100cf5900172f747ab40098012002e638800a83ff00240ffcc6f0015001e004800798da002a002c005000f319c00341f9800a07e6632800683ef00140fbcc63000d07d600481f5987e002a001c0050007307400340018002000e60c800283e700040f9cc17000507c600081f1982a000a0f7c00103df304c00141ed800207b6607800283d700040f5cc0b000507a65f481e997be2fea0f3cbe703cf2f745fc41e597be07965f48bf683c32f740f0cbe717e9077654c800a83b32a5c00541d7952a002a0e9ca930015073e546800a839b29c400541cb94de002a0e4ca6b00150716532800a837f298400541bb94ae002a0daca53001506ce00581b3949a00220d8c00b0363291400441af9352001a0d6c9a7000d06ae4d280068347268c003419f933e001a0cec99d000d065e4cd8006832b2664003418f92fe001a0c6c97d000d061e4bd8006830725e4003417992ea001a0b1c973000d05864b7800682bf259c003415d92ca001a0adc963000d05664b0800682af257c003415592ba001a0a9c00702a725440024151924a000a0a7c9210005052e3df800282931ef4001413f8e2e002a09cc713001504de36e800282671b5c001412f8c1e001a096c60b000d04ae30180068253000c094c5f10001049e00181278bda0002092c5cf0005048e2e68002822b172400141138b3e000a088c59d0005043e2cd8002821b165c001410b8b2a000a084c4310011041e2178008820710b400441018856002207fc427001103e6203800881eb100c00440f388020022073c3ff0011035e1fa8008819b0fc400440c987de002205dc00901770fb400540b9801202e61f5800a816f002405bc3e7001502d61b3800481670d8c00240b186c20012057c35f000902b61ac800481570c9c00240a3864a001204fc32300090276190800481330c740024097862e0012049c00501270c4c0034091800a02461888006811f0014047c30f000d0236002808d861a001a045c2eb000102261738000810f0b94000408585c20002041c2df000102060da800080ff06cc000407d8362000203dc163001101ce0b0800880df057c004406d82ba0022035c15b001101a60ac800880cf0554004406582a60022031c12f0001017e096800080b704a40004059824a0002029c08f000901460448004809b021c00240498002012603f800280870004021c07b000501060368000807f019c000403d80ca000201dc063000100e60218000806b01040004021807e000200ac03b0001) (q (ReplayFast.packedGroup 6 0x2fca206c943081b251c248440b97b6102e5dd84078fa621ea202c7c5080b1f445f9440391121642200c2f909210ffe1de849887fb2f541fecab307f71f4c3d343f982ce0fe60b483bc87ef2fb41fbc4d707ef157c1fac52717d90fce0188bcc87d70fac80b43e987d241e21f8c3eb20310fbe1f5901a87db0fa483d43eba0220fae0fc901287d341cc1f4c1ff20e90f9e1dc83e783ca0f9e3ee87f486b31e0c1ac43e5890e0f96241819a86cf0d9c81743d986ce40c21e6c36720650e8e82083a38746410a1e5d09b0797117c84e437986f20c6a1e4c683079303ac1e4c151078b07e40f043c1800e0fea1dec453077b11340f343bb907e2f621dcc617077318ac0f2438f93a20e3e5f6838f871e2f8a1dbc1f7076f127c18d41cf97aa073e3d381cf8f62073e0e7835886c32fbc1b0c55106c30d841dbc45303cd03ae34480eb81d62f621dacbdb076b1bb443d43ad89360eb6623849487232b141c8c38517d90e2628e8bec870b136429043838d3207921bbcbd506ef1e9c1bbc7b106ef073c1bbcabb03d10276423887e81332fbc04cc099013b02742aa43738a462fb21b8c51f17d90da63d58bd486cf40a41b3c00520550d9637e887a86c7105c1fd43618aa20d86081855486bf0c743f6435d93d607920a8c9b502a327240f2414b97de052e5d1814b9742052e0a5815182a22fca1adcba117dd0d663bd81e886af1f643f943538fb21fca1a7c075069f01c45f84349893e14721a2c0f503cd0cde20d8336828b05141a2c6f117a10d0e24c834398ba124a19fc12b03c90ce60c181e4866f0c04249433383ca0cce3ee83338c762052196c947065b0c245f2432b871e1472194c38106530df4194cbd1064f179c5f143258e660c9639081e8864728e45f2432197ca0c861bf83da863f136c18fcb3917dd0c7639a8bd486332f3c18cc63b0633185433943178aae2fba18ac1ff03cd0c4e19e831386620782030cbcf00c30154030c06106272f34189c6210cd90c462aa8bee861f2ad45ea430d8c421fb2185cbdb0617097443d41478286051e0a382ed90f62f6a15bc2b717c10bae87790fe85d343b487f400180023faa173c0011fd10b960008fe685c700047f24237846e3a6a170c2371d310b7e11b8e9685b708dc74a42d9846e3a4a16ac2371d21009e0138e248183030470642d18182382a167c0c11c110b360608e068597030470242438486378a164c2431bc10b161218dde8587090c6ee42c18486376a01ec03d1ba10af601e8dce815302a46d942bb815236c207bc0f71af50ad607b8d78814b02946af42b3814a357211cc2391a9d0ab611c8d4c83df07bc69f42a183de34f2077c0ef1a5d03b60768d1c853f03b468d42418482342a14ec2411a1109161228cde852f091466e422d845a3332147c22d19950a368788cb685132fa459e428797d22c72142cbe9160d0a0e5f384b484e32f74142426b97de09ae229826b8966155a134c15d04d326b40f2426797ca099e51b82679472099e0ae8267994e0792131cbcd04c700b4131cbfd005d09865f2826188ea098629e83e084bf2f9412fcbef04bf0e6412fc55504bf154c12fc09d04bf11d41f0425d8dfe097609e8bce84b721fc5ed42598b4e09662db8037806e2f3212bcbd704ab1c8c3f6424f87ae093e04c83da849b2f84126c26d049b0bdc157423d88a208f622c81e680033f7c000c0011fc108de746823783e63a3a061c3d917c900f6054803d9b6e00f601e80c2815303dc054c0a9046d00f6054803d807a360a07bc0a501ef03dc6b040a981ee02a611e8d64814b3564052cd5b01430284052cbd1014b187c052c629014b2f3c052c0a51799028605480a1814209365e6824d8c462f3a11bcd7f046f365c11bcd99046f00d46bc40f781ee08de11c8d5081ef03dc11bc1ef1a8103de07780f7846e34c2077c0ed01df03dc68f40ed9a2e03b668c807980f203b65e880ed8bd22f5203cc07901db2f34076c5e517a9009e0608027804e383a060ce01018307d47014027804e030601e80c1847a03066fe80c19bce03066f480c18496030607680c19b3603066c080c19b0603066b780c19ae203066b180c19ab203066ad80c1818203be32a8bce81db090c076c02701db03dc076c23701db07bc076c23d01db08e4076cdfd01db092c076cdff01db378c076c24901db373c076cdb501db03bc076cd1f01db34c4076c0ed049b3504126cd511ac9092e6f4824b9bce092e6c4824b985a362a124cde90493379c124cdbd049330e46df40ed81ee03b611b80ed83de03b611c80ed9bd203b66f380ed9b6a03b66db80ed9b4603b66d280ed9b2e03b66bf80ed81de03b668f80ed9a6203b66a080ed9aa203b66b080ed9ab203b66ad80ed81da09263538bd081df3694077cda301df37a4077cde701df345c077cd1901df03bc124c6a917a1009e1218027804e3792121cdd7048707c46ec4027804e090e11e8243807a090e6e982439baa090e6de82439b7e090e12182499ac609266c18249818609266da82479b46091e6198da48187030c6cd42439b7e090e6de82439ab2090e6118d5a807b08f401ec03d1ad108f611e82438472354a11ec23d048707bc6a1423d846e08f61218d32804f03dc013423781ee08de11e8d2081ef03dc11bc2411a1903de11b80f7848a03de11680f799ee03de67c80f799da) (ReplayFast.packedGroup 6 0x95e5eb82578c36095a204c1ff081106de0f981b68b4b2f942d2c37d0b470bec1eb422d845a33d22d0c22d19e5147e28f8ea08b3f147c751459d8a3e3a922cdcef71df5166677b8efc8b2f3bdc77c45959e3e3c8a2c8cf1f1e49163e78f8f20845708ac799458d84563cd22c5c22b1e61147628e900a8a37146c81d45198a3241ba20fc41f2105145e28b908c89cb139485c44f189e2430228ac51521a1162628f8ea68b0f147c75445859dee3bfa2c1cef71e01160677b8f028aef3c7c79345739e3e3ca22b6cf1f1e5515a61158f368aaf08ac79c45558a3a40322a8c51d201d152e28d903c8a8b146c81f45418a3241c229dc41f210914e628b908e8a6f147c755453584563cea298c51521a500f601e8e208a57139485d452789e2430a013c0271c79148e3e985238faa1242290c78b0a431dfc0f444af895e2faa233cbed08cf0e2c233c4d908cf157c291446588ca119e23381e687f70fec5ea42158942085227ecbd109fb0dd427ec0e102390d464c8835197ca0d464ca835186a22f3a1eec12f03c904e609c81e887b72f5c1edc7dd07b718543fa42bd97de0af626c8bd8851f2f5c147c7dd09f9092e3ec87f484931a04124c68703c909160ef8bea84870f6c5f242418442102a118c7a717a903b65ea80ed8ef61eba072cbe501cb0f7c072cc6107b9031607281e0818308c46c94027804e00f6060803d848600f607b803d814a00f611c803d83de00f6077803d81da00f6120803d845a00f6679803d99de00f601e80c5979a031602b8cec807b090c01ec0f7007b029401ec239007b07bc01ec0ef007b03b401ec241007b08b401eccf3007b33bc01ec03d018b2f3c062c5ab19d900f6121803d81ee00f6052803d847200f60f7803d81de00f6076803d848200f6116803d99e600f6676803d807a03166fc80c59bce031615a80c5818a35ba121c243048b02a4122c03d048b37e4122c24b1b25090e01e82439bf6090e16482439bf2090e1248dca846308c4121c03504870ad46ca42318462090e116824399e6090e120824381da090e077824383de090e11c8243814a090e01a8d74845b0914116c22d04870a34121ccb5048732cc121c28f04873314121cc01198d00f6121803d807a0af615d82bd9b4a0af66d182bd857a14866de8521986636fa28fce9d0a3f070c74f422b8a3e08ae5ec822b8a4208ae5ed822b9e5e08ae1158f2c8a3f147c293cbef0a4f3cbc293c85d1e591486797852190a23cb228fcf2f0a3f08bc796451da00a14760fb90068a372fb428dc51b0a3b2f4428ed0350a3b0e4c81b451ba06e146e1c790348a3341a428cc00720d5107e83f841f883e41f228bd0870a2f002484445158a2a145e5ec851797da145e8678517863e433228ad0cf0a2b111c86644e589ca2fb2278d0bd09e342fc278c4f10a272c645f744f189e22faa288c1e70a230ef4288c40f0925143e1de8316822f10ac28e409797a2025e08d8097822e025e60d809787ae025e1ed8097849e025e04b850f81660782018c0330063301c01845078e9a2fca282c04717e1140e0c0850382ee2fc2280cf650a03222c7b344ff9efa13fe7bf84ff915a13fe4518bf289fb18543f844f99896134a27acbd909eb1a4c27ac7e3077510ce2198bd489e72f8c279c88909e7178c48b44e9843e13a2219c7c90865139e5ec84e7908e139a278d0bd09e312bc85f44ef8fea2f5a276d0e121c913ae06d84eb81ca0c4a274cbd909d31e0c5ea44e78fb20eea272d0b509cb10ac85b44e38fb205f221ac1e317d5085e10b8bd8830b19c45e7416d82e205b60b68bf082e705cc0c2c18503cd0bf617e8434898b15c426244e19ade13863248d7089b7389c26dc7411c51107e20f8bea89a3301c08d44cf97c6133e48a84cf993a244a1bdc36f06f70dec0f044cd8b222f3215bc2b1056f300c15b44c9848203b2263c57d098b0d1c1eb44bf9eca12fe44a8f66865f0c04197c32f07ad0cee31d833b8c8e0792197c32f06770cec25044b5922a2f8a259cb9f17dd129e06d811c894b19bc5e744a38dda2f4216ecbe305bb0b5c16ecc0905b90c9e220832788860c9e19387a688d70e54235c39903c1097612e846b8dfa11ae235811c89430364250c0e103c105f6423881682df05f40b7c16f03cd125655a848d8a422fb2242cbdb090b097443e448191c612064768bf280c319b4030c061090316e45f0447b97ca11ee4d6847b93c628ea23ccbdb08f31bb443e44718dda11c637e8471836611ae1c08be4845f08bc235c85117b505ee4c3817b931a0792075c0e901d703ac0f0417582ea05ee0bd8bf088bf212443e445997a2116603b811885a70b4c5f1425584aa2f5a228c6cb17a1112e03681e686c712741b1c27506c511261d08bf0888f111c224c4e717dd111e59c844797da111e2708bd8888b0f745f2404d809a11166018036809b2f34026c04d088b014c017412182422f4221dc675179d10d64a08be288671c8c3d344318fb210c63ef842f842a2f621a4c34917d910b63e98bd484f32f8c13cc27905a50ff603c83fd80ee0ff61fe8be2885712845f542f797c60bde17b842984da0b4a0d9c11717a106c60d981b1836210a622f8429882a2fba157c2af17c1109e5e884278d92109e64386ca884b2b2c212cac703d1105e25087ec882b2b5420acad903d1104e2e984138bb2))) (q (q (ReplayFast.packedGroup 6 0xfb4077420787da081a115c3ed045514ae1f6852a8a4f0fb4293451f87da147a14ec3ed053914661f685188a2f0fb428b44f187da13c2272c3ed09c90b361f682cc85870fb416143f187da0fc207bc3ed01ed0fbe1f683ee8bfb0fb42fe460395c61d4a25ccb21161911be5a18b4087672d0c4eb43b187660ec205fc3b3017d11b6237846c851711bc14544b7897212da060cb3f163d02a606080a88c0303046d642b5856a02a22ffc2b51b590fbe06083ee8bfb0ad42fe45fb856a17ea1f8c3f11b5102960528da887df0fbc6d745fd87e236ba2fdc0a51b5d03de05280f68a6314c486d4225a14a08922c8d0a50b211666851859087b30f6484c458f8b1e42621b3c3670b3116362c685988bf30d9c82740019f8e00022c5cfc70b1517de7e2858a8beb3e547d645a19f263eb22bbcf951f5d002e0058f788aa315dc7bc42db8aa20b6a2b6c5510ad9152e2a5856c8b3f3b1476d459d9d863b6a264cec31db908de7388236804f009c72b42c9804e395215dc2bb059102a605484c88b370aec26443ef87de363a052c0a51b1d0fc605283f08b2b437c872428d998e0a321f4ccc707d10f361e6909685c30b842ca459985c241422cbc2e120950b7e16f90468b2b0b7c82640a5814a35d2060c0a501810fbe05283ee8a6343242984515a18e1452112d0ad044916468558224844f42a411343d9a0c20f622c7d05f07b10d9e7fd83668b1b3fe41b340019fba00022c5cfdb00010b9e7ec82e68b133f5c17342e59faa0b922c3cfd305c90b8e7e882e28b0b3f3c17145838b063e7a2c0c5811f09160e2c08f8081df03bc7b6458181de3da2005cf55001515de7a9800a84473d4411145739e9e088a10dcf4b0435082e7a3820a840f15cc10342019e86081a077c0ef040115ce0778f4485b73c7416d456d9e360b6a16ccf1905b115a678b82d885ab3c5416a45579e260b52165cf110595155678782ca8457155411542c19e1608aa077c0ef058115560778f0c8aa33bd42c0454b9de616022a2cef10b05150677785828a773bb42c245399dd6161229bcee90b3114d677385988a5714ac2cd42b39dc6166a077c0ef056514ae77280ef81de3b22293cecd01df03bc758451f81de3ad211bce89046d0ab674382ac8a3b3a1415642a19d060a8228dce8105410a7e73e829e853b146c14e42979cf20a72077c0ef052d146e73d80ef81de397228cce6101df03bc72145179c8e03be0778e2a89e338bc077c0ef1c2913960778e1885a337d416842cf9be20b3a166c4e5059908e66f682cc81df03bc11c44e581de37ba164cdcd059113266e582c8858b3724162441f9b8e0b12161c41f058507be6e182c281df07bc077441f9b8a07be0f78da681ef07bc6d540c181ee030215ac2b5018107be0f78d8c87e336440f7c1ef1ae50fbe0f78d76845b08b426443ed8b421322174d0e905d10fae87582e8851b32cc14643e9996a0a32112c2250a4d089e11384f0844b08942954227844e13921ecc3d90a710f361e6851687b30f6429d43cd879a107a1ecc3d907d90f361e683e887b3419c2a043cda0ca14621b3c3670a890b86170854a85bf0b7c28d436787d60f32170c2e107b10b7e16f836687d70fac81342e185c2409216fc2df20450fae28e83ee85c30b841f842df85be0faa28ed0030aa10b86800855485bf3ffc28e42019e82080216dc56d0a690b662b9855685ab15dc2b442cb8b221632115c59504550b062c582c19e12163a159cee10b2d08de11b8536855b0b842c342a185be162214fc2db0b390a7616c859e852f147c14bce7705a908e66f582ca81df370416040a581de02920f7c1ef056503be077823883df0a5c15640ef81de07ba14bc2a1052f34b414bc29f052f33c414e428d852e0a361468cc886970d2c2f9c35117c117c62158bec85d7439c175c2eb0be3438c2f8d0e10be3437c2f8c2e90be343ac2f8cc7d21d10f9e1f38bd6812f025c5f244718dfe11c212ec25d17a101860308bce84c331d41304363800e0d8a22fc45f17b512160a18484898b13145f2409d813a2f6a1b2c36517b50de60fb837886a70d4c5eb403180622f3227cc4f917d502560018094808b07ac022421984322f62109c21317b105960fa8164841f083c5ec45ef90862f622f6c87d17b517ae3d78bd48bd31ea45ea45e58f562f522f0c88117b50ac61588be08bb72e6c5f7403380662f32017c02f179917564208bd88ba31fcc5eb45cf8fe22f5a2e6ca3f17c90a0e25782828b9724645f145c992262f8a2e3c009153517160fc898083e323645f0413183e204c22a9c55317dd08461088bd88a9f153c5f745598ab22fba2e1c91717c5170648d8be28b7f001c52e4287895e0a1a269c4d317d50f861f08be48a4b14945f645bd8f622f522ddc6c717a116de3618bd0849f093c5f2411b82362f422d9c66d179d16c63f68bd6823b04745e8411f823e2f4216bc2d717c50f5e1eb8be4863707dc18d43df87be2f9208cc11917a116be51b8be48b5b19cc5e7402d805a2f322d5c8db17c1169e46b8be083a723545f0413983a604e2289c5750a270bec248405d80ba144e2d58bce888f24445f1431f888e0c7e18f8bd885bb29ec16eca7703d102be0fb896c815b02b4057c0af05b9072656e81c995b62fca09cc1c9027112be257851287bb1b0c1eec45107bb05541eec19d07b9) (ReplayFast.packedGroup 6 0x4e609c8816819f0c7c067c503019f033c31140d58dfa03565f280d585f603565f180d58dfe035637680d597a203561c080d58c2203565f080d5865a035618380d585ea035608e80d5816a03562b880d580be03560d980d58076035603c80d58df2035637380d5863e03560e180d5890e03560dc80d588e603565f880d597b203560f580d58c26035619280d5857a035627380d5856a03563ec80d589ea035627580d58d32035634b80d581b603563ba80d582f603565f980d59142035606a8175911605d64428175876e05d61e281e481ab16ac06ac66101ab045c2e740cf8076033e18f80cf8a06033e26a80cf8c3e033e06a8bee80bf2f9402fc05f019f033c30440d597b2035627380d58fb203563a780d5962a035606a817582ea205a281c03b0a0705dc281c0d509cd11ce24384738e6211ce5e6847397ca11ce183847385ea11ce20e84738ae211ce01d8473816a11ce1c0847389ba11ce068847381b211ce1898473888a11ce1a48473871211ce2508473898611ce0558473813e003a22bcbe508af15c422bc38108af0c7c22bc3d708af093c22bc33d08af13ac22bc4a109cd062e0b6818b8a06079a00fc075003f00ec00fc4dd003f081400fc209003f034400fc1fb003f007c0c5c499031705dc0c5c3e5031711cc282417780ea05de0b6817783ce05de0c0817782ee0d3a00fc075003f062c00fc19b003f011c00fc01f08af0d3c22bc16508af115c0f34473836e11ce239863988ae18e60cd863983ce18e600f81648c272a9c309c78306d117fe02b819a884b1e0c0f442b597b20ad618f82b5857a184a0c9c9fb03c9031e37e80c797ca031e37680c797a2031e1c080c78dfe031e18f80c797aa031e39880c78e42031e39980c7979a031e04d80c7814e031e60380c78236031e05a80c78c1a031e063819390e6064e43381938fa6064e3ea81938aea064e5f581938626064e3058193883a064e222819397de064e05181938736064e2598193882a064e24c819389f6134a063c6ed018f2f44063cbd5018f1cc4063cbcd018f1bf4063cbe5018f0e04063c6ff018f301c063c11b018f02d4063c60d018f029c063c09b018f1ccc063c721018f39cc063c31f018f2fac063c571018f0c4c063c60b018f025c063c445018f2fbc063c39b018f031c0c9cbb1032710940c9c2bd0965031e72080c7863a031e70880c7807a031e16480c78dfe031e6f380c78dda031e6df80c797a2031e05a80c78c1a031e37e80c797ca031e1c080c78ae2031e04d80c78626031e22280c78156031e6b780c7856a031e16880c79c3a031e71d80c79ca2031e11b80c7813e031e7be80c78736031e82180c78146031e02f80c78106031e17480c7814e031e30580c78b2a031e5f780c7a03a031e76380c78142031e82a80c7863e031e85380c7883a031e30880c7860e031e17d80c78612031e5f080c79f2e031e5f180c79f92031e7f780c78a02031e31c80c790da031e43c80c79e7a031e86280c789a6031e86b80c789f6031e21580c783b6031e29880c7a122031e2e780c79dbe031e3ec80c78fbe031e3ee80c797b2031e78380c79d5a031e26e80c781ba031e10480c781c6031e2ce80c79cb2031e6d280c78a96031e73580c78bfe031e2a880c78a3a031e20f80c78b42031e75f80c7859e031e76b80c79c36031e2a080c79c6e031e2b480c79c9a031e2b980c79cce031e7ba80c78a36031e7c780c79d76031e7d480c79da6031e2c580c78a72031e2ab80c78436031e7b980c79f16031e7d280c79f86031e2c480c79fee031e2fc80c7801e031e24c80c7882a031e84e80c78bb6031e2cc80c7900a031e58a80c78b1e031e0f480c7a0b6031e2cb80c79fea031e0c580c78b0e031e30780c79f7a031e06381939f66064e473817a831705b41a2400f8372003e23e800f8316003e0c9800f97e2003e204800f808a003e00781e68c730af431cc1df04b5040e08184988c6f00fc31bc00f17e118ce5f2863398f218ca1d2c39f074b0e945f846359f6618d64758fb08c5b3e44316cf8d0c5b17dc316463388d61112318cbe30c63190c318c33b0c632fcc318c1ad0c630674318c92d096918be180862f8842124210cc4a1043118b67d4862d9f4a18b67e0862d9f7a18ae2c486298b0e18a67fb86299fea18a62fc86298b2e18a682d858e857b211c15ec84f0579188e0048623864a2f522e3c4810b8d187e26a861f89ba187e5f7861790922f62309c7d90ba9103e034840f83ce103e207861381ea1262308cbe5098f0c04263460f9892066a063c0a1018f031c307c057030901760ce805d80f2111a02bc05700bb01745e6460d8136183605381e08c172f94305c46b0c130c4c222435586aa2faa182c30517c1181e5e786078b6a129228cc5191f7518067ce8fba8b073e747da45819ed63e0a115cf6b1f110806115820085830b0410045379d9614da159cecb05650a5e14b8eb2853b0a7475c452b9c8a397a272c4e51cc9149e7228e648a3f385c71642c39c2e38ca11cc2c3047107be0f782388a33160c077c58101df03bc103c207045708ac28cc52b0a33149c28bc51f053b0a74278c51909cb145c1f6c4f107db1394166c2c305990976376825c858703dc161422d845a1802052c3ed014917ee1f685fa81530fb4054460587da18022c1c3ed0b0516061f6858081df)) (q (ReplayFast.packedGroup 6 0x1bfc0a5c6ed02972f440a5c0b502972f940a5c0a1029718940a5c615029706cc0a5c079029708c40a5c8730297219c0a5c30702970cf40a5c4eb02970974273401f803e052e1258bd8810b003c042c115010b120c042c6fd010b2f94042c309010b1104042cbe3010b2f54042c6ff010b1bb4042cbd1010b0e04042cbeb010b1844042cbe1010b110c042c4fb010b13dc042c0c7010b0c7c042c621010b178c042c5a9010b2224042c4f3010b08c4042c447010b21cc042c867010b16c4042c195010b056c042c9d5010b2764042c4b9010b02140a5c28502970d2c0a5c1b503a504560078115888204565f1811597aa045637e81158dfe04565f281158dda04565e88115870204565f581158c2204565f081158886045627d811589ee045606381158df204563738115863e04561eb81158486045604b81158696045619e8115869a0456058811580f2045611881158bd20456439811590ce04563ea8115883a045624981158a66045608a814b979a052e067814b84ba05d208ac621022b16a408ac889022b061408ac4ef022b164c08ac643022b201408ac1150295021627c808589a602162578085860e021619d80858fba2052007c00f010b10b4042c00f010b219c042c873010b1bf4042cbe5010b2fac042c571010b031c042c6ed010b2f44042c381010b1bfc042c31f010b2f54042c7c9010b1f54042c41d010b1264042c491010b0214102c20506b72f341adc0cf06b70d6c1bbc41706ef12741bbc42b06ef127c1bbc0a106ef17441bbc1b306ef132c1bbc44506ef14cc1bbc7d906ef2f641bbc4a106ef007c1bbc39b06ef059c1bbc23d09650d6e376835b97a20d6e37e835b97ca0d6e1c0835b97d60d6e2b88388860f1114183c4d3060f0c1c1adc4af06b72fbc1adc19306b508163108205882e0e22007c6fd001f2f94007cbeb001f15c4007c6ed001f2f44007c381001f003c102c42b0711003e37e800f8dfe003e376800f97a2003e5f2800f8702003e063800f97d6003e22b800f979a003e067800f8ae2003e20e800f8806003e0d9800f80f2003e03b800f8b7a003e5f1800f8712003e1a4800f893a003e2e8800f827e003e1bb800f88e6003e436800f801e08163ec8bd883f741040fdc193208506de84e81b7882a426a007c1ff001f01d4007c03b001f2f94007c381001f02d4007c571001f017c007c31f001f1374007c4d9001f1284007c205001f0824007c1fb001f0364007c1e7001f2fbc007c24f001f0cc4007c3c1001f059c007c2f5001f1114007c177001f02ac007c09f001f028c007c165001f2c54007c637001f003c0dbc5db036f118c0db447383be11ce15e825a88af2f9422bcbd108af0e0422bc57108af188422bc41707110a7614e8bcc883307a420cc7e108331dec2ea4403814216c2197c32f17c90a762d48402832727fc0c9422d87da08b6116829d883e0a76167829d9c360a76166829d85860a76724829d8a4e0a7614f829d8b360a76168829d9c3a0a7671a829d9c9e0a7601e829d85920a7671d829d9ca20a7611b829d9cd60a7628e829d8b3e0a7628b829d9cce0a7628d829d9d820a7675e829d853a106676b84199da6106676784198ada10662a284198a76106629b84198aa210662b484198aae10662aa84198b4210662b984198436106610584199eea10667b984199ede10667c784199f1610667c384199f5210667d284199f4210662c584199f8610667df862a878b13145f043c197ca0f060f083c186260f061cd8444818f031c1e0c72317a90c765f2831d8ae20c761c0831d81b20c7612e831d86260c7605383b6860f1114183c52f09a504e613d83c0818f031c09ccbeb0273106409cc49d02731bf409ccbe5027315c409cc31d02731bb409ccbd102730e0409cc6ff02730c7c09cc43d02730f0409ccbd502731cc409ccbcd0273033c09cc27f027302d409cc25d027304e4183c313060f070c0f0425d97ca097606c825d8942097618981c3888a070e05184d282732f4409cc0db09cd03565f280d5888a035662b8242819f1bf4067cbe5019f1bb4067cbd1019f0e04067c6ff019f134412e40c7863a031e37e80c797ca031e37680c797a2031e1c080c78dfe031e06380cf823a033e0d980cf816a033e5f580cf8ae2033e02f80cf819e03565ea80d58e6203563e980d5979a035609c80d58386035617a80d58912035623f80d5860e03560ef80d4860f01d4183c03b060f1374183c209060f07ec183c18b060f183c183c1b7060f011c1a741c397ca070e2b881c38702070e18f81c387ae070e12781c3867a070e27581c38942139a0bac4eb09cd04e65f281398ae204e61c08139863e04e6247813987ae04e61278139867a04e627581398942139a06acbe501ab15c406ac38101ab0c7c06ac2bd01ab139c06ac25b01ab13ac06ac0db01ab2ec406acbef01ab0d2431940cf8dfa033e37f80cf8dda033e5e880cf97ca033e1c080cf818e033e08e80cf816a033e5f580cf8ae2033e0d980cf863a033e18f80cf883a033e22b80cf85ea033e18380cf97aa033e39880cf8e66033e5e680cf81aa033e00f80cf97b2033e06781398c1e04e6014813983b604e615e813989ce04e615a81398fb204e6275813981b604e63c18139888a04e61db8139864a04e6305813983c204e65f78139873604e658a81398bb6) (ReplayFast.packedGroup 6 0x6a63c281a983522f62334c3250cd31f842e84667839a07c2289c9350a25197e853865f8796166232bcf7f0caf22a47be46538fb22062133cbe304cf175c13342bb85c20aee15d8653a0b6194e2cc86538b22194e1e68653a13a194e82c86539702194e82182de8c5b0614316c7e9102917ee5f285fb866217ee1cc80c28a8f151c24944b3928612ca289c44117c50dae1b582428a0b179c5ea44f1892613c624884f1887e0ef2253c5b7094f1904228426791d2133a095c12b04cf099c191410980d2042217ec2fd094f252c5f244578882144a1a8c4a717a1052e0a58bce85770d4415dc2bb08ad123e15d848f86a2123a14ac2bb052b0d44316422d86a208b615d850482d705ac116c351045b0a54116c2bb04590b861a882e081df05ac077c29501dd081e0b58207852a081a1f6c29507db05ac27842cd82d60b3614a83ec846f0a541664027804e08da052c2950149139614a85fa87e30a541f840f7852a03da01ac29500690b4614a82d182d61392161c16b058508e614a8238815302a41684605852a181228cc16b0a330a5428c458d86a216321b3c35106cd0f6615d83d88a3f05ac28f458f8576163a1e6c2bb0799165e1a8859685bf0d4416f4201852a08060b582008c9b05ac70d464582d6387201ec03d1c7519060968641833a0792009c01317e118e649b86399276124231bcbe50c6f24d42e6426f85f609ba2dfc7810b7f1dd45f9458380ee160e1c681b2868b23a41a2c8e117e50426084834489e72aec2df44dd9f6613764778fb0833f17340cfc4b5033f060c0cfc19f03c904de0c18137826e13760f284dd93ba2fca057c885015d0e762c2839d85c60b26266858284df107424842478442091e1ce8bd6804f00f4013c2c9004f3904013c027048f389c123cc431c5102a614a80a98152091e6df82479b7a091e123826e899b3f24266c4f31f950d4680e835186a213365f084cd86aa407a1a8d01d06a30d4480f42bba1260aee2219090807b00f40b5c2bb02d72f340b5ce1302d705ac70842bb97aa0aee70982bb8e6e3842013ce39004d09be30282ba82bb09bc0aec4dd17c105660ae815982b213322dac5b50b6518ce5f68633863e18ce1c6848c88af0b8422bc3d908af416c22bd05d08af415422bc45705bd18c65f68631863e149204bc2f9012d110e2218bec812f025c5f1462b9eca18ae13b8f66842b08545ec409780ee025a01dc1b3007700ec08e462997da18a61c683888bfb06945ec450f8a1e2fba1f7c52b052d00d62fe8035806a0fba313c38b03c116be5f285af8dfa16ba2d1cbe50b470dfc2d146238836187e18084908c132f64304c3590ba917e62ef85f98e6208c22cfcbd10b3f177c2cfc6270b6d166e0d282128b2709dc15745178a8e410208ad09d022b045484d45059f2214167d485059f8214162c485058b1614167fb85058bf2141631685058b1e14167b78505a0b6141610585058b2e14162aa85059fea141629a85058b0e141676785059f7a141675b85059f4a141614f85059f16141673185059efe14167be850591560ce211ecfef047b0cb47f64115822a08f2281cf7f0a0731547be44f99eca13e613e8f6689ef12ac2ac44039b4a100e3448da2875315541d4ce63075314d41d4c4031d9d0e9e82083a7a0860e9e1d483a7874e078227ac887088d13ce7d984f398b63ec226ecf6509bb22347b3427197c609c65e68271912a09c220cc41917b10a467bf829185223df2268cf871f41131618a8520897304240f344b3926e12ca15fcfb3057f0afc7d844738d1611ca259cbe509670dfc5f1448f8456123e7d3848f9f86123e2c4848f8b02123e7d1848f9f7e18a2241c731179911ce07584738d0611960fc81e4880310842004457a082115e4f9904288ab01e4118442d8e9e10b20d1ce29034705cc713408583460212227d041089f410c227c397089f0e6c0f0442d8e8e07a2215c889088d10a684e842988ca426a212c455084b113c0f34403853e3ada137cf6504df09bc7b343fb8faa2f521e0cbd10783128408e439d8c362f4215bc2b717c10dde5e883778bbe0dde30c85b686b72f8c1adc9b506b7179c1adc6cd06b706b4267424d80aa0932133c18304cd0d361178bee8673396c19cc5211cb10c3e5f0830f85f20aba132c26505d90c1e5e883078492109a178c63f05e30cec178c6950c610a56676829580ae33ba142cead050b1f7c757425da13a097611e909a840b3ecc102cfb1040b031c102c8e517e505fe714817f82fe389a0e1c39d03870bc41f0414b8c42052e2d485b2822b07d420a40e38bd6038e0768424819f3694067c0e31b45031e7d980c791e23ec205acf7f016b0a547be409788522f8a007c00f17ad02160968338803f2f9400fc3d7003f090c00fc0b10625003e007801f803e02162448085801e021600f8085861e021627b8085818e021637e808597ca0216376808597a202161c080858dfe021604b808580f20fea00fcbeb003f003c00fc4fb003f13dc00fc0c7003f1bf400fcbe5003f1bb400fcbd1003f0e0400fc6ff003f0c7c00fc43d003f110c00fc115003f0bd400fc483003f121c00fc085003f2f3400fc0cf003f02d400fc14b003f05d400fc60d003f06cc00fc079003f10cc00fc01f038700ac0e1c31d038713bc0e1c7d917b105d65f281758662070a0a5c6fd0297)))) (q (q (q (ReplayFast.packedGroup 6 0xe0e05083838c2a0e0e3128383823a0e0e1c183ba847b3e9411ecf87047b3f0c11ecfa1047b000411e441b8cbe14c2061cbe50187106c061c33701870c04061c4d3018714f406146bd8d7a09ba0eec07903bb01dc0ee46c397c61b0e32386c38caa1b0e134819e803b0a3400ec01d07d11b0682086c186ba410a35fc69917b11af63bd8bd48d7712ac26941dd84de07760ee84b48d73057c35cc15b088d1ade739851a8a073e44281cfa90a073eac281cf970a07140c7c546b5895e134a359c4090d670a645f846b182f61ac605781e48ce3165c338c2df0ce3416c33846ad81c21ab623586ad83c21ab62558310848309045ea45fb8b5217ea33ecfbd0cfb3ee433ec2e70cfb0b9433e46ab886e1aae21e81e68d5303ac10746a79fde1a9e1828fec8d4b2f6c352c8470bc10e4e1c98bd487933e1c1e4c58707933e9c7de421d89b2087610e852481d3109c074c5b701d303a41e4410397da040e21b8103820612321d4cbd907533c141d4c4f907510cb65e8832d93820cb2345cbd90d170d64345c68b0c111a8e18f86a389b20eea1e6c31f079909265e88249831e0922350c2bd0bc102be0a880ae89ab1354350c43709191a7e221848c80272f34009c03700270054009469d88ee154a2a3c2510a8d1a6e15e848c8d2b2fbc34ac0bb0d2b135428741d997b2076642381d98fb2076627381d983b217ba349c4430d271104349c4330a0b14145f14691806e1a46601802e8d1706bc2f7451388861232059c30108410146059805181560142206c5130819099609e826587f609921e2cbe5078b15841e2c39908890c361868bd685fb0bf41e2c93d078b24dc1e2436d87760db62ea836d8d320db60d6836d833a0db63cc836d8f360db622c84ce801300240b9434d97da0d3626b834d86da0dca128c251069b0fec1a6c2ed069b17841a6cc9b0699094e09e825384a617b2344c1f117c104c60688131826a04c2196c5e70b6d0c1619683048d0f0ef4343c50f0d0f028c2a9468586961a164c98be48d07102c5ea44f189e21a0e1de868398ba12621c7c41717d905361c7814d829a2f42340cbcf0d030cec2d644138c86104e31f8412885b00141894009801210b20b7c16f0d0305cc40b467f82a216da194c38f06530ca433fc3810b6d19d67cc86758a063e5a339cbed0ce71104314464597da19161be8388828b1f4c5ea413d827a05160a28bce879b1364304422d877208b218ec31d17d508961e682248b230f342c8403d807a394a311c03d1ca102a6054864487271cd45eb414d87262fb209ec13d029b2f440a6c6f5029b05345ed41458dfe05160a28bda82ef01c40bb405f80b2017a071c0e317a905d60ba8bea87bb0f745e84307860e2f42200c7d3080110863e984208c27077c5f545fb8ce62f3a2c1c58317a117e62fc8bd48387070c5f245bb8c262f5222ac3fb08a90e867d083a19f460e861d08f988a473ecc291cfb10a473dfc291cf7d0a4723ac291c8a903c9063e423818f8fb2063a280c57d0c450d764f1835c877305741dcc50117c50c1e37683078c3616da124c249060f0c1c1dcc5bb077326d41dc41c78922071e29181c687f70fec0e3c1c717b5169e5ed85a78dfa15ae5ed856b908e17b2117cbef045f08bc188454f97b6153e42785ec837b0fec0dec1bd05d9125e5f784978622125e63a854e88931124248433f831e0cfe19f8818889331d424b43df8cea2f421d0cf970743140c2c0423d9f7e08f6173823d8cf208f21cacbe5072b15ac1cac493072b090c1cac45d072b116c22442638bf6098e5f2826386f6098e1ef82638486098e1ca831282630e8409841f183e2098e64e85a6807f2f3401fc263007f00b401fc02f007f012c01fc03f17e108f632f823d847a19f67fa84b6887310e406d426f80f217a206dc57d04dd031606d80c488030fec200467b85ce19ee25b867b9fea19e62c3867985ca19e62668fb888430fec210c493084119de42386778676206233ac11f0ceb30c40d943df97ca0f7e1ef867598d20f5a1cbc1a50629000e1cd8003872e000e0c9800380060782186c731061919ce37686738c3216ca126c24d17c10dde5e883778dda0dda2fbc1df17d5014602881e0831f205c0c7c18f10310c265f2830986120f5a24dcbd1093706cc24dc12109370e2c250412b979e04ae5f2812b931e04ae37e812a87b30be41ecc41b09350d9e2fb83679f820d9e2c483679fee0d9e7de83678b0e0d9e7fa836786ce0f667dc83d98b0a0f667f983d985c20f661ec8673a0b619ce82e8673a0a619ce1d182de85770d9c15dd05505772f9415dd0a705770b8415dd05b05770f6415dc67305770f3415dd05905770b7c15dc3a305772fbc15dc59505770aec2984673a14e19ce2c886738a6219ce17586738b2a19ce86c8673879619ce28a8673a13e089a1f7cda507df368c1f7c40307df03ac5ec431586720c56335831485971554165c2cb07df3c1c1f7c2b307df13e41f74671a0b219361e6909e80372f3400dc28d0037006c1f442cf859e1932337cf070cdf20cc78244f99cb613e63c28e58896f3fdc25bc367096f165c33743af9efe0ebe4558f7c86d712dc1d740ad97ca02b65f180ad815a0daa0aec4f902bb05745e6466fa0b6163a336ce290cdb10b4713466997ae19a633481e8825716cc095c12b094919ae72d866b9cb2) (ReplayFast.packedGroup 6 0xcec1d041018752040608081458c3605163108145979a0516050814597b60516428814597da05161c08145828a07565dd81d59762075664a81d597d607565f781d58bc207562b381d5827a075632a81d588e2075600781d58b06075617e81d580f207561fe81d58a2607561b981d597aa07561b481d58fca075639981d5893e075629e81d597b207561ac81d58706075658d81d583aa20521c1c7e50707186c1c1c625070718541c1c1e507070e0c2aec1ab0abb065c25a453d823a14f627e853d81b2182a0a2cbdb028b21440a2c14504b5101e84e859887532f941d4c6130ab90e8658b881482032fac080c1010743101c1d0cbed0743077c1d0cbdb0743003c1d0cc950d410a1614283a882bb05741d042cf8a7a0b3a25bc6a7096d0d9e353836685970a14165448f82ba123e353848e852b1a9c14a422d850a08b6353822c82d714f40b5c15d02d71a9c0b540ef850a03be29e80ef82ba03ba103c285040f14f410343ed8a7a0fb2166c53d05990b4629e82d0847314f411c41ef8a7a07ba005c15d001514660ae8519850a146629e85188b0305742c0458d8d4e1632115c15d0455080614282018a7a08022a8c15d0aa10a5e1428296804f009c2cec2850b39132614284c9804e1322371c2851d6d1b860ae8f6e8dbf1a9c7f9403d807a39aa054c0a91c6d1b7601e8e6c8db70a1475d46d9850a3afa36bc15d1ee51b560ae8f748d7f1a9c7fa46bb8d4e3fda341c0a91c69188e2f885d0880f0404203cbed080f101c311c00f0c472f6c0ef4407880e188e5ed81de880f2f54203c1df080d050e0a1862397b6188e3e981468b373e942cdcf870b373f0c311455d8d062f6a294c1670a5305a40f3447b866a1aea080cbeb0203040423dcbdb03bd10466d28411819e1afa191c4a906471044269431197ca0c4623d831186ba0c460f28311930a0c8a026cbcd009b014c026410197d604063108101979a040630d8101814204062ae81018a5204065dd81019762040664a810197ca04065f7810197da04061c0810183be04062898101891a04061b981018d8e040624f81018986040618881018732040623581018b36040603c810187fa04065ea81018e6604063f2810182021b560ed86d5827a1b5632a86d590da1b561e086d586a21b5640a86d590321b560ec86d583960c922cdc3810b3711c42cdc1190b371ab42cdcbd90b37211c2f045298aba14a630d8529814214a65f6852983be14a62cd85298d0614a65ea85298fa614a612d8529861614a642385298a522f62369cbf10da3011c30746cf80f210ca2cdcbd50b371f4c2cdc84f04b515762ae859b9776166e5f2859b8ae22fb22aecc4d0abb2fb42aec5710abb15742cdcbe50b372fbc2cdc6fd0a9d04065ea810186d204062f081018202166e4238bd8820320a4080c6ad0203084c080c59b02030404262452997de14a65f28529870214a608e852981b214a6356852984c614a624f8529891214a2356cbef0d5b036435644b9893a12e624f84b9894212e60f084b9885e12e610984b983a212e2365c05709491a0e37e86828d933e44364c57707911b1e1b986c781921232362c35d0d8b264c2e6406780ca019e03382168b37166c5ec4459871a116233ec3930ba109d65e6827584ea19f60b4802c87931a9c1e4cf9107933e341e4cfab07933f041e4c589079300041e4c4b707930a541e4cff5079319d41e4438597da0e162af83848cf73e1c311cfa109b71a9c26d439d8c020e722d0c0a90b4314f42d0c2850b4305742d0c6a70b4338d42d0ce4d0b43399c2d0c51b0b433aec2d0ced30b4314e42d0c4e50b43107c2d0c2cf0b4338c42d0ce490b43398c2d0c29f0b433adc2d0cecf0b4314d42d0c2d50b43086c2d0cf730b432f642d0cf070b43033c2d0c5550b4302942d0c20b0b4307bc2d0cf6f0b43147c2d0cf8d0b4314ac2d0cfa50b430a5c2d0cfc30b430acc2d0c0010b430b042d0c22b0b433e8426dcfbf0cf512fe05484bf804e12fe01e84bf850a12fe0ae84bf8d4e12fe73584bf8a3a12fe75f84bf9dae12fe26484bf8ada12fe2a884bf9c8212fe71b84bf9c9a12fe73384bf8a3612fe75d84bf9da612fe2a284bf8ad212fe2b984bf9eea12fe2fa84bf858612fe72484bf9cc612fe14f84bf9d6e12fe76784bf8a7612fe2ab84bf843612fe7b984bf9f2212fe7d484bf82fe12fe2aa84bf841612fe7b784bf9f1a12fe7d284bf9f8612fe00084bf877212fe7c384bf899a12fe7d0867c82ff0a140bf43b981520ee601e83b9804e0ee635383b982ba0ee614283b98b3a0ee673583b98a3a0ee675f83b99dae0ee62b683b98aa20ee62d083b99c820ee671b83b99c9a0ee673383b98a360ee675d83b99da60ee62a283b98ad20ee62b983b99eea0ee67c783b99f520ee62c583b985860ee672483b99cc60ee614f83b99d6e0ee676783b98a760ee62ab83b984360ee67b983b99f160ee67d283b99f860ee62c483b9896e0ee67fa83b98b0e0ee67df83b99f420ee67c383b99ede0ee610583b98aaa05fe29a817f8a6e05fe76f817f852e05fe0bf83b98a3e14aa013c03d004f39cc013403d815200f601e83b99c6a0ee631183b989b63902142c28517ad05761dc815d97c205760ae84bf897e2f8a315cbed0c5715841c240a9815214f66f4853d827a379a25fc4bf0a7b18ac5e6438397b2)) (q (ReplayFast.packedGroup 6 0x2f6c309cbd90c271884309cbcd0c27076c309c8470c271784309c7d90c271384309c4f90c273cf4309c61b0c2736fc309c6250c271854309c0a10c27047c309c2750c272f84309cf970c27065c309c1e50c270cec309c2250c270cfc309c1f90c27195c309c8150c2705cc309c4af0c27066c309c4d30c270fe4309c46b0c27124c309c3d120a9065e5ec8197908e065e3ec81978d32065e27381978bde065e0d58197832e184e3cc84ce805300ac014c02907c9182e5ed860b90a2182e2af860b887a182e21b860b908e182e2a7860b8846182e0b3860b8c1e174603485d180d6085a132c55f04cb06f4132c2650ba31bf429e45bb83aa16ee068859d83aa1676123859d81ba2fc22c8c5850dbd005600a81d48673205419cc1cb0ca506c685381b18a6a06c62aa81b1841606c637081b19f0e06c67d081b19f7e06c633c81b189b606c617381b18d7e06c62cc81b18d7606c62cb81b1a13a06c684d81b1a0b606c60d883398b220ce619c859da0b21676295859d85be167614b859d8dbe1676159859d873a167616085808837106c276422d8aae08b6116856784361b5a2aec68d09fd0c6e5f0831b9f2e0c6e27f831a8a67078c5f540c397d6030e2be80c3868e030e13a80c3820a030a11ecbe1047b3e5c11ec6570479144e6d28513818a368a18dcfa50cf505fe720817f9cc605fe14f817f8dc605fe767817f8a7605fe0bf831b8aae0c6e2aa831b84360c6e105831b8dae0c6e37086c8837715dc0ddc20b037509fe13f831a88931814224c41f08930b3c224c1c30893195c22440d79cb6035e72c80d7834e035a123c247179912b614f86e288970fc40f742758afa09d65e68275866e09d602a8275889a09d6229827587f209d613a844b806e112e225860e872b124c1cac395095b0ef4256c1710da104fe390813f84de04fe09f85d0877f2f341dfc1e7077f0cec1dfc225077f00dc1dfc06d0c1d076605281ee819b2f6c066c4af019b12b4066c847019b07643524015979a00562698015879e00561df801589260056226801588ba00561fc8015819a005600a8496848309040f244c194ee13063b984c1839a07c21cbce5b072f0e5c72c448f8416123e7c5848f8dc2123a120c847048111ae272846b883e11ae167846b867a11ae275846b894211ae6d2846b9e0a1126052844983de12fa0e1cd6f0387192c6b840d389821562064c33701930d1c064c5010193070c064c05501931134064c3f901930984064c4d301930324069c1770c1d017e069805e87733e5c1dccbe10773186c1dccdbf0773368c1dcc6050773107c1dcc2cf07731b3c1dcce73077318941dcc615077307941dcc65707733b1c1dc44238a1e108e25481e687430cdc1d0c34707430e8428043fd84161b821d4cc510ab1035e0d08bf0802b04d400acbcd002b116c00ac45d002b14b400a40cd826a03365e680cd889a033622d80cd8a7e00561a78015808e0056307801582ee005600a80cd87e6033606b80cd819a0ea626983a9879e112201cc13b0073362401cc13500730fe401cc0390753124c1d4c66b07530f0c1d4c529075312a42ac4247808e091a01ccf07007300f401cc51d00731b6401cc4c90073152c01cc55100732f6401cc0cf0073181401cc41f00730b3c01cc0a90073390401cce4d0073399c01cc51b00731b6c01cced90073150401cc569007315cc01cc6d50073029401cc1ef00730b0c01cce490073398c01cc29f00731b8c01cced5007314e401cc5570073086c01cc6d700733e4401cc57700730e8c01cc3f900733b1c01cc3370073124c01ccbe100733e5c01cc2f50073140c01cc4bf00732fc401cc5a100733df401cc0391c4d0e8629983a188ea0f821c1c45b07070bd42494379814a0de60f18d88848f183c123c015006d089602a822580ae08965f0822582f612920eac1d50241076632a881483ab30dc08c41bb8dc20f220dac52b052d04063488bcc809b0404026cbed009b091c026c21f009b2f6c026cbd9009b211c026cbed009b0754026c101009b091c026cbdb009b0e0c026cbb1009b2fbc026c561009b2fac026cbd5009b2acc026c7d3009b087c026cbd9009b0e04026c5e1009b04f4026c665009b198c026c661009b1954026c2fd009b01340dac5f1036b1fac0dac5eb036b07640dac653036b18b40dac4af036b072c0dac359036b06d40ddc1bb044b074c112c423044907660ed8bea809b0404026cbed009b091c026cbdb009b0e0c026cbeb009b0754026c381009b2f54026c7d3009b1784026c13d009b0bf4026c655009b1984026c663009b2ec4026cbef009b1584026cbbb009b087c026cbd9009b1884026cbcd009b186c026c625009b1854026c0a1009b0e84026c653009b1f64026c353009b19f4026c815009b1ccc026c1cb009b1a2c026c669009b0794026c5bb009b0764026c1f9009b061c026c079009b047c026c4eb009b0314026c04d06f3127c1bcc37907530a042d543a197d6076a1c1c10107072fb41c1cbd50707091c1c1cbdb07071f4c1c1c21f070702745ec42418676090658d8814844b0d1c26940d5a0b6035616f80d5a0b20892026cbcd009b0154026c04d01ab0354120c02d048309cc2354225844a09061e5864c83ab04040eacbe503ab2fb40eac24103ab091c0eac6fd17b5040608081d583be2faa0a2c1e5028b) (ReplayFast.packedGroup 6 0x7d62b981f58daa07d62fa81f597c207d622b81f59f9207d62ba81f585d207d621e81f58a1a07d621b81f583b607d676f81f58ca607d63ec81f58a7207d60b981f5902a07d62ab81f59c4e07d625781f5843607d671881f5a18a07d626981f582ea07d636b81f59c9207d619e81f58a2607d628181f5850a07d605281f58b1607d610581f583de07d637081f58a3e07d67c681f58a5607d67d281f5852e07d67e181f5856607d62c481f5858207d635d81f5845607d60ae81f59f7e07d633c81f58d7e07d615d81f58dbe07d61ce81f58b0a07d62c081f58a463ee2078cbed01e3087c078cbd901e32f6c078c0f103eb1f240fac8470bc1075e64485bc81e30134078cbed01e315d4078c0f103af12440ebc30503af115c0ebc21f03af2f640ebc38103af2f6c0ebc62503af18540ebc1d703eb326c0fac5e103eb076c0fac7d903eb07740fac14503eb2cdc0fac3bb03eb17540fac1ad03eb06740fac7990969075e5f681d78aea075e07881d7843e075e5ec81d78702075e5ed81d7908e075e2f081d783ae07765ec81dd8fb207763cd81dd8f46077615a81dd8c460fd20ebc04d03af2fbc0ebd0d703af2fb40ebc57503af0ba40ebc4ed03af43140ebc53103af197c0ebcbdb03af1f440ebc7c503af087c0ebcbd903af076c0ebc84703af1f640ebc49103af0c140ebc45703af0e040ebc61b03af18940ebc61503af075c0eec62303bb1e5c0eec7a103bb06ac0eec5d503bb17bc0eec4b503bb06bc0eeca2303bb27540eecbc303bb0ecc5e341d797b6075e5f681d7843e075e5ec81d78c42075e02681d78aea075e30f81d7908e075e3ec81d789c2075e1d181d79f2e075e5f081d78922075e24c81d788ae075e7e481d789f2075e73981d79e0a075e76381d78702075e79e81d78c36075e6df81d78142075e1fa81d787ee075e29981d78d46075e29681d7856a075e6c481d78246075e26981d789ca075e19881d7867a075e1e781d787a2075e18981d789d6075e20f81d78a26075e82a81d78036075e08f81d7859e075e11b81d78772075e2ae84be81e32fb4078c21f01e32f64078cbdb01e303c40ebc7c903af211c2f040f1809a03c65f680f1888603c622b80f1843e03c65ec80f197b603c631080f1979a03c631280f18c2a03c60ed80f18fb203c642380f18bc203c607881d7828a075e59b81d78776075e2ea81d7835a075e0ce81d78f3204162678105896a04162e4810597c20416182824081e32f6c078cbed01e3087c078cbd901e31884078c04d01e310dc078c43d01e3076c078c84701e31784078c7d101e31f14078c7d901e31384078cedf01e33904078c50d01e3110c078c45701e313e4078ce7301e33c14078cec701e315d4078c2e901e3435c078cf3d01e3186c078cdbf01e31894078c61501e30284078cbef01e313b4078c1d701e30414078c13b01e303c40eecd8903bb368c0eec4e503bb02940eec41f03bb07bc0eec2cf03bb0b0c0eece4903bb0a140eec20b03bb1b840eec27503bb3e5c0eecbcd03bb076c0eecedf03bb13840eecd8903bb13940eec41f03bb0b3c0eec0a903bb02940eec1ef03bb0b0c0eece4f03bb399c0eec51b03bb1b6c0eeced303bb14e40eec55703bb086c0eec6d703bb3e340eecfa503bb2f840eec03d03bb14740eec6d903bb3b5c0eec54103bb15a40eec57303bb1b540eec50303bb39040eece4903bb009c0eec56d03bb15440eec5f503bb0e8c0eecfc903bb43140eec53103bb197c0eec59303bb41540eeca2303bb0f540eec3d303bb124c0eec4d303bb114c0eec3f903bb12bc0eec3bf03bb20540eec63503bb099c0eec63f03bb0d9c0eec4ff09a1075e5f781d78746075e02681d797da075e2ba81d785d2075e27681d79e7a075e10f81d79e0a075e76381d79ce6075e5ec81d789f2075e01e81d78a3a075e36c81d79dae075e31081d7979a075e21b81d7887a075e0ed81d79dbe075e2a081d78ad2075e2b981d78daa075e5ed81d7908e075e2f081d78fb2075e27081d79c82075e28681d78886075e22b81d79f92075e01381d78ada075e2a881d78702075e86b81d78c36075e6df81d78c4a075e30a81d7a18a075e29981d78a62075e6c481d78cbe075e27281d7883e075e16781d78152075e72681d79cce075e28d81d78db6075e76981d78a72075e2ab81d78436075e36b81d79f22075e2bb81d78c26075e03c81d781f6075e6d181d786f2075e0f781d78586075e72481d7850a075e10581d78dc2075e7c681d79f56075e0fa81d7860a075e18081d797c2075e7cb81d78b26075e82a81d79446075e25a81d7888e075e0d581d783ba075e35e81d68b27009c2c9c03d0b2714742c9c6d90b273b5c2c9c56d0b2715442c9c17f0b2711241cac63503c907d603881f580ea07d603c81f597b207d60ed81f58fb207d672081f59f9207d627c81f59e0a07d65ed81f5892607d628881f587f207d60fa8395872a164e51185939462164e25a8593888e164e0d5859383ba164e0eb859397c209061a3824180aa164a0ebcedf03af3cf40ebcbdb03af221c0ebc1e903af19b40ebc3af03af147c0ebcf8703af14ac0ebc29703af0acc0ebc2c103af09040ebcfa703af05740ebc63506cd06ae5ec81ab908e06ae3ec81ab8f2e06ae2ea81ab83ae06ae0d5862d84820c92309c5330c273624309c3a30c27))) (q (q (ReplayFast.packedGroup 6 0x6862a081a186f206862b481a183de06862b981a18586068636a81a19c9206862fa81a19cd2068635b81a18db6068676981a18a7206862ab81a18436068636b81a18a0606862c581a1830e06862ca81a18a6206860d081b1893a06c624f81b1831606c61e081b19c4e06c60fc81b1813e06c628f81b183ca06c67be81b18a4e06c631a81b19f1606c614f81b19f8206c67d281b18dc606c676781b18362072e55d81cb910e072e22381cb832a170a0d0c2f5034303440d0c075034315d40d0c38103430e240d0c31d034310f40d0c18b0051061e26c81878a7a061e24f837280732f6401cc57500730e0401cd0d700732fbc01cc4d50073136401cc62b00731b1c01cc3730073127c01cce73007300e40c3c0c1030f05040c3c135030f0f1c0c3c3d5030f03b40c3c2510d3903b65e680ed870603b624980ed87f203b622e80c98b3a03261a780c982ee1b42060cbef01830f04060c331018312ac060c39901830f8c060c4750ab100e67638039888200e67e48039893e00e65ec803997de00e626c80398aea00e61c080398a7a00e6060803984a200e601c80c997c2032618080c9868e03262a383e081832fbc060cbd90183097c060c42301831ab4037c21500df01bc10940399b7e00e65ec80399c8200e606780398c0a00e620f8039859e00e605480399c9a00e609d80399b1200e65e6803983b600e62708039814a00e60f78039858600e672480399cd200e635b80398db600e676980399e0e00e636e80398a3a00e636c80399dae00e676f80398a8200e62b480398ae600e636a8039826a00e682a803997de00e61d1803985d200e62768039a18a00e629880398cbe00e601c80c18b2603067cb80c1819209d201cc1db00733b7c01ccbef00730e0c01cc1350073050401ccbd90073396c01cce590073035c01cc1a10073069c01cc1a50073011c01cc18b007300e4060c3e50a2100fe5f6803f870200fe5ed803f843e00fe5ec803f807e03061fd80c1818203b639180ed830e03b62f080ed827a03b633180ed8cc203b637e80ed8df203b637380ed898e03b60768be0830f211c5ed40c1807e03065f680c1843e03065ec80c1870203065ed80c18c36030631280c18c2a030605080c181e2030609e80c18caa030643680c18182061e0ed81878ca6061e3ec8187902a061e0a281878396061e5ba81878d16061e27381879576061e39981878d32061e22a811e8227368c089c5130227104423240fb89ca03ee20f80fb859e03ee5ec80fb89f203ee78280fb814a03ee22480fb83de03ee0f280fb897e03ee1d7868a819b0cc4066c513019b009c066c03d019b1474066c6d9019b3b5c066c56d019b1544066c4e5019b107c066c2cf019b02a4066ce4d019b399c066c51b019b1b6c066ced3019b1514066c569019b15cc066c6d5019b17d4066ce31019b3924066ce63019b0a7c066c6e3019b3b3c066c53b019b155c066c21b019b1b5c066c503019b3e34066cfa5019b3f0c066c001019b0294066c1ef019b147c066c52b019b0a5c066c2b3019b0b04066c22b019b0574066cfbf019b19e4066c2e7019b1afc066c6bb019b0aec066c6df019b0e74066c581019b03bc066c657019b006c066c42d03c9030630d80c1809a03065f680c197b6030679e80c1a1ae030610f80c197b2030627c80c1807e03066df80c181e2030609e80c18caa030637e80c190da030633280c19b1203061c080c1898e03067cb80c197c2030682a80c19ae203061fd80c19ce6030678280c19d8e03062ba80c185d203065f780c189da03061d180c183b6030632980c18fb2030640a80c1819a03060e580c1a18a03065e180c18a6203065e280c18cbe030606080fb850e03ee0fc80fb8cae03ee22480fb9b4603ee28980fb88d603ee24f84d281e30fec078c21f01e32f64078cbdb01e3211c2f0403f97da00fe10f803f97b200fe1c0803f9e7a00fe5ed803f809a00fe30d803f9b7e00fe312803f8c2a00fe310803f814200fe078803f827a00fe332803f8cc600fe330803f8caa00fe37e803f8df200fe373803f90e600fe436803f898e00fe6c4803f97c200fe01f80fb8e4603b607180ed957603b664480ed8982073a071c72301c72f84071c21f01c72f64071c43301c717ac071c0ed01c7175c071c4e901c71dd4071c2dd01c71dcc071c1f101c70734071c11301c7038c07dcbf301f7221c07dc92903a500fe1c0803f898e00fe5f0803f88ae00fe10f803f97b200fe27c803f9ce600fe782803f9d8e00fe2ba803fa1ae00fe0fa803f893200fe248803f8c7200fe17a803f83b600fe329803f8fb200fe40a803f839600fe01f80fb828a03ee5ba80fb8d1603ee1dd80fb957603ee44380fb835a03ee0ce85c0807f431401fcf97007f2f8401fd055007f0ba401fd0d7007f429c01fcbcd007f2fbc01fc4ed007f2f0c01fc3cb007f0e8c01fc45d007f0fe401fc531007f2f1401fc599007f030401fc287007f07e401fc449007f061c01fcda3007f144c01fc5ab007f03ec01fc05f007f0a0401f41f5843e07d678281f59d8e07d601381f59ce607d65ec81f589f207d601e81f58a3a07d636c81f59dae07d62b681f58aa207d61c081f5898e07d67cb81f59ae207d627281f5883e07d616781f5815207d672081f59c9a07d673381f58a3607d636d81f59da607d62a281f58ad2) (ReplayFast.packedGroup 6 0x186c006c625001b1854006c0a1001b2e14006cb7f001b0e0c006c0ed001b0f0c006c021001b1284006c00d00530754014c00500530794014c17b00530514014c33b00531714014c7e500531f7c014c4a500532294014c8b7005322f4014c26f00530844014c4f30a41008623a8021979a008625580218ab600861198021805200860bb8021869e0086023802187ca0086010852880532f34014c1d5005316ec014c0dd005314a4014c1890d65008614c8408801b11d4006c5f1001b1284006c1e1001b0754006c177001b130c006c55b001b08cc006c34f001b011c006c00d00430f94010c529004319f4010c40900431f7c010c0210129006601f801997b2006678380198c4a006630a80198142006631080198c360066026801997da00665ed80199e7a006601c801983f600665d98019993600662f0801987f6006601d8019826a00661c080198aea00661b9801989b2006626f801983b600660d0801997c2006630a80198c4a0066026801997da00661c080198aea006605080198c42006630d801997b6006679e8019807e006601c80199766006664d80198bc200661fd801997b20066783801983f6006601d8019826a00661b9801989b2006626f8019979a006608180198712006621e801983b600660d080199f2e006676f80199c8200666df8019819e00663028019883e006616780198152006672680198dba006673980198a3a006636c8019827600666c4801989c20066052801983de006616180199c92006673480198d6e006636d80199db200662a080198ad200662b980198daa006686b8019a18a006617480198b2a006629880198282006622b80199f92006682a8019a14e006600c8029867a00a61db802989a600a67638029819a00a6769802985ea00a623a8029a13600a62cc80298b2600a672d80299cb200a60d38029841200a60c580298052075200cc6150033189400cc04d00332fb400cc381003315d400cc0a10033188400cc61b00332f6c00ccf3d003300fc00cc03900332ecc00ccc9b0033178400cc3fb00332f6400ccf07003307ec00cc03b003304d400cc3730033136400cc4df0033076c00cc1a100333e5c00ccec70031068618081a1868e059606684d280332f6400cce410033186c00ccdbf0033033c00cc6050033107c00cc2cf003302a400cce4d003300fc00ccf070033189400cc6150033028400cc6210033013400ccbed00332f6c00ccf3d003300e400cc1fb00332ecc00ccc9b0033178400cc3fb003300ec00cc13b0033362400ccbcd00330e0400cc5750033040c00cc389003310f400cc1db0033138400cc0a5003307bc00cc2c30033392400cce6900331adc00cc6db00333b4c00ccedf00331b7400cce730033147400cc6d900333b6400cc541003315a400cc57300331b5400cd0d70033431400cc2e900330dcc00cc4d90033165400cc5310033137c00cc443003304d400cc1410033115c00ccfc900331f1400cd0550033429c00cc01902cb134c0b2c4af02cb03340b2c30502cb0bd40b2c47502cb426c0b2c59902cb164c0b2ce5b02cb39640b2c0d702cb1e640b2c77f02cb069c0b2c20902cb06940b2c20302cb07ac0b2c04702cb062c0b2c1d502cb1aac0b2c31502cb0f940b2c1ff02cb12c40b2c88702cb008c0b2c1e102cb111c0b2c5c302cb02540b2c19502cb19240b2c9d501cb2044072c9db01cb180c3a840cd87c2033624980cd8326033605180cd8116033607380cd875603361b5828280333cf400cc62100332f3400cc5e100330fec00ccbed00330e0400cc04d003315d400cc10300330e2400cc43d0033076c00ccedf0033390400cc61b003336fc00cc0cf0033181400cc41f00330b3c00cc0a90033393400cc6dd003339cc00cc51d00331b6400cc4c90033152c00cc551003304ec00ccd890033138400cc0a5003307bc00cc2c30033392400cce6900331adc00cc6db00333b6400cc541003315a400cc57300331b5400cced3003314e400cc5570033086c00cc6d700333e4400cc5770033115c00ccfc90033140c00cc58b0033435c00cc2e900330dcc00cc4d90033165400cc5310033137c00cc4430033415400cd0a70033028400cc34b00330cc400cc31300330f3c00cc4a10033006c00cc4930033075400cc2cd0033149c00cc29f00331b8c00ccecf003314d400cc5550033082c00cc6e100333e3400ccfa500333f0c00cc0d10033059c00cc019019b0334072c1d101cb0254072c64901cb1294072c81901cb16e4072c1730335033631080cd979a03360b380cd89c2033672080cd8c3603366df80cd8c4a033630a80cd8fca03363ef80cd84de03360d280cd9cb203360b280cd819a03960b98e2881a310f4068c6ab01a30974068c0f301a31664068cf7d0cf500ee5f6803b809a00ee22b803b9f9200ee1c0803b8aea00ee081803ba0aa00ee862803b9c8200ee30d803b9b7e00ee067803b8c0a00ee20f803b859e00ee054803b9c9a00ee36e803b85d200ee86b803b9e7a00ee310803b979a00ee312803b8c2a00ee050803b836600ee01d80d1823a034627e80d1898e034673980d180f2034603a80d181a2039606c80e597c203967cb80e58a3a039618980e58db2039607281a187ae068618481a18992068676381a185ea068676b81a183b606862b681a19dbe06862a881a189c2)) (q (ReplayFast.packedGroup 6 0x4ec006cd89001b1384006c0a5001b07bc006c2c3001b3924006ce69001b0ab4006c6d9001b1adc006c6db001b3b64006c541001b15a4006c573001b1b54006ced3001b14e4006c557001b086c006c6d7001b3e44006c577001b127c006c135001b0504006c457001b3f24006d055001b4314006c2e9001b435c006d0a7001b140c006c58b001b0034010c62b00431234010c61f00431264010c49100431654010c4df00433e5c010c2f5004314c4010c02900431664010c021004707e4011c1e5004718d4011cfc100471624011c4b700471afc011c58700473ef4011cfa500473e2c011cf7f00473df4011c29b0047035c011ce730b25008601380218a9600862a880219c82008630d80219b7e008606780218c0a008620f8021859e008605480219c9a008636e8021814a00860f780218586008672480219cd2008615680218db2008635b80218db6008676c80218a8200862b480218ae6008636a80219da6008629c80218aae008610d80218dae00867c880218aee008628180218b1600863108021979a008631280218c2a00860508021894200860f0802183aa008600d802182ee008616680219ce6008671380218a4e00862c9802187da008614f80219cb6008672c8021852e00863718021834a008615980219d9e00860f380218582008629a802181e600862aa80219efa123a006cf3d001b3c1c006c621001b2f6c006c0a1001b1854006c625001b186c006c04d001b2fb4006c03f001b00e4006cc9b001b1784006c3fb001b0e04006c575001b040c006c019001b1274006c1db001b3b7c006ce41001b36fc006cbd9001b033c006c605001b107c006c2cf001b02a4006ce4d001b1b74006c1fb001b2ecc006c03b001b04ec006cd89001b1384006c0a5001b07bc006c2c3001b3924006ce69001b0ab4006c6d9001b1adc006c6db001b3b64006c541001b15a4006c573001b1b54006cec7001b3b4c006c49f001b17c4006c135001b0504006c457001b3f24006c7c5001b4154006d0c5001b0ba4006d0d7001b429c006c443001b13ec006ce73001b0034010c595004314c4010c02100470c14011c30100470bd4011c47500473e5c011d09b00471664011c5930047396c011ce590047035c011c79900471dfc011c1a700470694011c1eb0047062c011c6ab00470c54011c1ff0047221c011c4470047170c011c19500470794011c33b00472754011cb1701c90086026802197da008673980218886008679e80219e0e00863108021979a00862f0802187f600861c080218aea0086081802183b6008676f80219d8e00865ec80219c82008630d80219b7e008606780218c0a008620f8021859e008605480219c9a00866c4802189c20086052802183de008616180219c92008673480218d6e008636d80219da6008629c80218aae008610d80218dae008636e8021855a008636c80219db200862a080218ad200862b980218daa0086281802188ae00867e480218c4a008630a8021814200865ed8021807200860fd8021a14e00862498021804a008625080218042008e0ea8023800a008e049802383ca008e0a280238676008e1128023962e008e3f280238fbe008e21880239022008e13780238422008e04080238476008e0b98023834a008e11f80238336008e3558023884a008e05f8023804602560798095869e025605e8044804b2f34012c1db004b3b7c012c027004b152c012c551004b3904012cdbf004b033c012c605004b107c012c2cf004b02a4012ce4d004b1b74012c2c3004b3924012ce69004b0ab4012c6d9004b1adc012c6db004b3b64012c541004b15a4012c573004b1b54012ced3004b14e4012c557004b086c012c6d7004b3e44012c577004b162c012d055004b07e4012c331004b0794012c3e1004b18d4012c08b004b027c012c0ab004b3f04012cf7d004b1624012cf8b004b00a4012c599004b05fc012c4b7004b3964012c0d7004b1afc012c109004b011c012c045004b161c012c19b004b009404acfbd012b0ae404acf971f4900a65e68029a13a00a612e802988c600a60b380c8804339cc010c44300432f34010c1db00433b7c010cf0700433b1c010c0270043152c010c55100433904010cdbf00432f64010c0cf00431814010c41f00430b3c010c0a900433934010c6dd00431384010c0a5004307bc010c2c300433924010ce6900430ab4010c6d900431adc010c6db00433b64010c541004315a4010c57300431b54010ced3004314e4010c5570043086c010c6d700433e44010c5770043140c010c58b00434154010c57500430e04010c4a100430784010c1d50043006c010c13f00430b34010c52700430a7c010c6e300433b3c010c53500431554010c20b00431b84010cf8d00430084014cf9700530d1c014c05500530f84014c08b005305dc014c60f005314a4014c02b005303cc15c40219ce60086221802197b200867208021819e00863028021883e008616780218152008672680218586008672480219cd2008635b80218db60086769802183f6008678380219f4a00867e1802181a200860e88021842200860d280219cb6008613780218b2600863998021836e1662006cbed001b13ec006c443001b1884006cbcd001b1274006c1db001b127c006c5f1001b04d4006c141001b04ec006cbd9001b0134006c575001b) (ReplayFast.packedGroup 6 0x96c033c3fb00cf2f64033c84900cf2fac033c0c300cf076c033cbe100cf1f64033c81500cf0ce4033c14500cf2e2c01fc68b007f139c01fc5d5007f221c01fc1ad007f067401fc7990b9100ee026803b97da00ee2ba803b85d200ee276803b874600ee10f803b97b200ee763803b97b600ee5ea803b888200ee7e4803b9ce600ee21b803b887a00ee002803b870200ee86b803b8c3600ee6df803b8c4a00ee30a803b97d600ee862803b8a6600ee298803b9b1200ee423803b8bda00ee242803b807200ee37e84c680733cf401ccf050073390401cc1a300731a0c01cce4d00731b7401cc51d00731b6401cc4c900733b5c01cc56d0073154401ccbd9007313e401cce670073146c01cc6db00733b4c01cc545007315a401cc57300731b5401ccf97007317d401ccbdb007317b401cc65500731bf401ccd710073415401cc1db0073139401ccedf0073107c01cc53900730b3c01cc557007338c401cc21b0073392401cc6d700730a1401cc3fd004500160028bea80531f245ea40258a22009603380258ba2066a00bcbcd002f0fa400bc28d002f004400bc01717e1006611580199f4e00660ae80199f86006200ec01d1799008e5f080238a06008e85380238796008e2cc80239f1a008e1e48023847a0e5200cc00109b500160028bd4802b326c2f0400597da00162ba8005870200165ed8005807e001600280158f92005600c80158bc2005600a8023908e2f6200cc0a1003311c400cc00f00331a7c367401597da00562ba8015870200565ed80158c360056050801590a2005664d801597de00561c8801589b20056367801586e600560ea800d893e1ab2002c03f000b2fb4002c575000b0e04002cbdb000b0284002c005001b04f4006c655001b1bf4006c471001b003c006c873001b21b4006c079001b1234006c443001b0da4006c231001b1f94006c733001b003400ac359002b076c19c400d97da00362ba800d870200361b9800d893e0036246800d8c360036312800d8c2a0036050800d97b20036783800d87820036060800d849e00360fd800d890e00ea002cbdb000b0034002c005002b0fec00ac8470bc1001605080058c42001630a80058c4a001630d8005809a00165f68005807e00160068005803200162ba8005870200165ed80058206001600280158be2005624e801583b600563ec8015908e00561a980158cfa00562f080158f2e00562ea80158bde00560d7801583ca005619d8015867e005640a801582e600560b180158c1e005621a86ca800b0e04002c575000b0064002cbdb000b2f34002c373000b0c7c002c1db000b1f64002c847000b139c002c5e1000b0054002cbb3000b0514002c00500470db4011c69900472f84011c11d00470c04011c34700470e84011c13502c9005642380158fb200561b98015979a00565f78015869a0056011801597c200561b68015802a009619d8025867a009635a8814804702cc011c347004714b4269401597de00562738015908e00563ec8015979a00561b6801583ca005619d801583f2005640a801583c200560628015895e005600a835080332f6c00cc01900470fec011c8470bc100662ba8019870200665ed8019979a006622b80198206006600c80238be2008e24e8023893e008e0ed80238fb2008e423802386ae008e2f080238f46008e3cb80238f42008e011802597de009626c8025804218aa011c14500472cdc011c845004706b4011c19d020900865f78021818200860a08021826a008607680218786008623a80218986156200cc45700333f2400cc381003315d400cc103003313e400cc03d0033390400ccdbf0033033c00cc6050033107c00cc2cf003302a400cce4d0033399c00cc2ad00331b6400cc4c900330ba400cd0d700333cf400ccbdb0033429c00ccbcd00330e2400cc373003310f400cc4d90033137c00cc20d003339cc00cc1db00332fbc00cc5950033075400cc11d0033146c00ccedf003307ec00ccc9b00332ecc00cc075003304ec00cc13500331b6c00cc4e100331f6400cd0c50033415400ccd890033068400cced90033029400cc145003314c400ccf970033150400cc1ef003318d400cc2db00330b0c00cc5510033392400cce6300330a7c00cc6e300333b5400cc53900330b6400cc57300331b5400cc5f500333b1c00ccecf003314d400cc2d50033086c00cc6d70033068c00cc51f00330b2c00cc20b00331b8400cc2950033166400cd09b0033427400cc4610051003601f800d809a00365f6800d8aea00361c0800d9e7a00365ed800d8c4200365e6800d8c360036312800d8c2a0036050800d97b20036783800d807200360fd800d993600365d9800d8bc200361fd800d8206003601d800d826a003600c800d893a003624f800d801a00865f08021860200860598021868e008602a8021856e00861f08021811200860798021813e00862948021894200860cd802182ee0752006cf3d001b1884006cbdb001b0284006c615001b1894006c61b001b0134006cbed001b00fc006c039001b326c006c5e1001b0fec006c381001b15d4006c103001b0064006c49d001b076c006cedf001b3c1c006cec7001b009c006c54b001b1544006ce41001b36fc006cbd9001b033c006c605001b107c006c2cf001b02a4006ce4d001b1b74006c1fb001b2ecc006c03b001b))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3402ec62500bb185402ec00700bb04e402ec06700bb1b0c19c4039843e00e65ec803997b600e65f280398dfa00e682980398ad600e679e8039843e00e678280399d8e00e6739803997aa00e65ec803989f200e601e80398a3a00e636c80399dae00e67208039886e00e621e8039834600e634180399c9a00e673380398a3600e636d80399da600e62a280398ad200e62b980398daa00e622080399f9200e6284803985d200e62868039804e00e62b680398aa200e65ed80398dfa00e63608039979a00e65d9803997de00e6276803997d600e68628039908e00e629880398bc200e632f803987f600e60ed80399dbe00e63ec80398a7200e62ab8039843600e636b80399f2200e62bb8039804200e620f8039859e00e671880399c9200e61428039841600e63708039804600e61e4803980aa00e631a80398cee00e619d803982e600e640a8039833600e6257803987f200e6294803989a600e6210803985461022010c4e100431394010c1e31b1100165ed800597da00161c080058aea00160028021804200e601c805d80ba024e2468093801e024e176809397b6024e3e48bd480bb2fb402ec03900bb2f5402ec21f00bb2f6402ec00500bb2f6c02ec7c9013900e60108039800a00e65f680398aea00e61c0803997b600e601c805d80ba024e2468093801e153a02ec05d17d5019e5ec80678cd2019e20c80678be2019e18f83f480bb013402ecbed00bb15d402ec02100bb001402ec03900bb2f6c02ec21f00bb2f6402ec84900bb096c02ec3fb00bb187c02ecbe100bb2f5402ec1c700bb0c1402ec45700bb117c02ec65500bb04f402ec38100bb186c02ec62500bb185402ec0a100bb076c02ec1dd00bb1f6402ec33900bb051402ec19700bb2cdc02ec68b00bb047c02ec3bb00bb221c02e403980722faa01fcbe1007f24d401fc5ab007f063401fc111007f079401fc269007f0d1401fc5cb007f32242e0403997da00e6010803997de00e601d803997b200e65ed8039908e00e6026803997de00e65f680398aea00e60108039800a00e65ed803984b600e61fd8039893200e6226803988ae00e67e480398bda00e632a80398cca00e66c48039870200e637e8039890a00e626380399ce600e65ea80399d8e00e601d803997b200e61d1803985d200e62768039a1ae00e630d80399b7e00e631280398c2a00e6862803983b600e62988039807200fe3ec803f800e00fe24e803f867200fe1e683f480770e0401dc21f0c550086002802197da00861c0802197b600860508021888600865ea8021804200ee367803b886600ee3e4803b8bba00ee1b2803b85da00ee0a3803b8cc600ee330803b88e200ee373803b81c600ee2638bea80432f6c010c0210077213c01dc021007700ec01fcbdb007f013401fcbed007f2f5401fc441007f110c01fc005007f15d401fc2e9007f0e0401fd0d7007f3cf401fd0a7007f186c01fc625007f185401fc0a1007f17b401fc485007f096c01fc665007f195401fc6fd007f003c01fcd89007f35c401fc373007f019c01fc595007f024c01fc03f17d5024e73980939c82024e21e8093886e024e0d180938d06024e72680938dba024e28e80938db2024e76380939dae024e26480939b7e024e2728093883e024e16780939c62024e72480939cd2024e28d80938db6024e76980938a8a024e16d80938aa2024e1c08093823a024e0fd80938aea024e0678093865e024e05280939f2e024e0f780938a3e024e2938093853e024e37180939d9e024e29d809385b2024e2b980938daa024e2fa809397d6024e1c08093823a024e06c809389fa024e82a80939c82024e22080939f92024e739809397aa024e2ba809383b6024e24f80938626024e76f80938782024e1eb80938a6a024e0fc809388ea024e16a80938596024e0f28093a136024e10d80938416024e31a8093a18a024e36b80938dc2024e298807587921662033cbed00cf0e04033cbdb00cf2f54033c00500cf17b4033c48500cf1bf4033c65500cf096c033c02100cf1104033c44300cf1894033c61500cf019c03ac03f17d5019e5f680678aea019e01d80678702019e5ed8067800a019e2f680678dfa019e24280678c36019e0508067830e2faa010c04d00432fb4010c57500430ba4010c4ed00432fbc010c03b00432f6c010c0050043435c010c6210043186c010c0a100432fac010d0c5004314c4010c0670043008403ac84717b100865f78021886e008621e80218aea00861c0802189b200861b98021893e0086132802080cf0e8c033c03b00cf2f6c033c04d00cf2fb4033cbd500cf1104033cfc900cf39cc033c43700cf10f4033c00500cf15d4033c38100cf186c033cdbf00cf1894033c61500cf0284033c5ed00cf1214033c66500cf1bf4033c18700cf131c033cd8900cf3b1c01c403b97b600ee5f6803b97aa00ee220803b888600ee002803b870200ee312803b8c2a00ee10f803b97b200ee01d806797de019e22f80679092019e09e80678caa019e37e806784b6019e5f5803f97b200fe424803f83b600fe263803f97c200fe3ec803f867200fe0a2803f966e00fa01dcbed0077087c01dcbd90077143401dcbdb0077013401dcbd50077110401dc4430077001401dc6210077189401dc6150077028401dc03b00cf117c033c84900cf1954033c6fd00cf) (q (ReplayFast.packedGroup 6 0xe679e80398d0600e672680398dba00e628e80398db200e673380398a3600e636d80399db200e626480398c0a00e620f8039859e00e671880399c9200e67318039853e00e637180399daa00e62a2803985b600e62a880399f2e00e629c803985b200e62b980398daa00e62fa803997ca00e63608039a0a600e61f8803983de00e628f80398a5600e614b80399da200e629a803985aa00e610d80398dae00e601180398dc200e610580399d8e0b2a012c04d004b2fb4012c437004b10f4012cbdb004b0014012cbe5004b2fac012cbb3004b2fbc012c035004b3cf4012c621004b2f34012c61b004b1894012c615004b2f64012c4d9004b009401cc8510073108c01cc167007300e4037c05500df1744037c60f00df11dc037c31700df12ac037c06300df130c233406397b2018e250806e804b186c012cdbf004b2f64012c0cf004b1814012c41f004b0b3c012cbed004b2f6c012c005004b2f94012cbb3004b2fbc012c4d9004b3c1c012c04d004b39cc012cbd5004b10dc012c43d004b435c012c2e9004b13b4012d0c5004b14c4012c65f004b2fac012c035004b1bf4012c625004b1854012c6c1004b414c012cf3d004b1884012cbcd004b0284012c5e1004b0fec012c4e1004b00e4012c02500c71084031c30500c70c0c031c2f300c7024c031cec700c7018c04acf99012b0254055c167015714a4055c423015712a4055c0b5015708d4055c2330157005c055c3f1015707bc055c4bf0157035c055c2930157060420440959e0e025672080958346025634180959c9a025636e80958a3a025636c809597b2025606780958c0a025620f8095859e025671880959c92025673480958d6e025636d80959db202560ed80959dbe02562a080958ad202562b980958daa025676980958a7202562ab80958436025636b80959f2202567d48095899202562b680958aa202562bb809580aa02565f78095833602560f18095898602566c48095862e02562d08095846a025672d80959cb202560d3818a80c70bcc031cbeb00c72fbc031cbcd00c70aa4031c2a500c700b4031c52900c712a4031c189081100b65e6802d80aa00b60cd802d805a018e261806382ee018e18b806380c61562049cbcd01270154049cbeb012710dc049c43d0127076c049cbef01271364049cbe501270284049c3730127119c049c14d01270dd4049c093012b0d7404ac5cd012b1a1404ac659012b0c8c04ac4d3012b14a404ac4af012b066c04ac1731021024e5f78093979a024e2a980938ab2024e11a80938466024e25480938956024e294809383c2024e0cd806782ee004a012cbcd004b0154012cbd9004b11d4012c45b004b1174012c3f9004b0ef4012c02500cf066c033c23500cf05c4033c06d00cf0d3c08040399e0e00e673980399c8200e621b8039887a00e60d180398d0600e672680398dba00e628e80398db200e65ec80399b7e00e606780398c0a00e620f8039859e00e671880399c9200e673480398d6e00e636d80399db200e65f2803997d600e60ed80399dbe00e62a080398ad200e62b980398daa00e62708039899200e62b680398aa200e65d9803997de00e622080399f9200e686b803985d200e62768039a18a00e629880398d8200e682980399f2e00e62fa80399d8e00e676980398a7200e62ab8039843600e636b8039804600e63708039841600e62aa80398a6a00e676780398dc600e614f80398a4e00e628f803986f207ba01acbdb006b001401acbe5006b1bf401acbed006b087c01acbd9006b2f5401ac03500731f2401cc8470bc100d65f68035843e00d65ec803597b600d6002803597ca00d637e80358ad600d65f68035843e00d65ec803597b600d6423803597b600d6002803597ca00d65f58035976600d65f78035977a00d631080358c2a00d631280358c3600d66df8035809a00d65f68035a1ae00d601c803597aa00d610f803597b200d661d80358dfa00d65e68035814200d62f0803587f600d60e38035893200d61828035889a00d61fc803583b600d60ee8035806a019e200806786c6019e02a8067877a019e0cd806782e6019e03680678ca6019e08080678cb2019e03c86c2806b2fb401ac21f006b2f6401ac621006b013401ac615006b189401ac61b006b36fc01ad0d7006b001401ac039006b2f9401acbdb006b2ef401acbb3006b2fbc01acbeb006b1bf401ac5e1006b0fec01ac1db006b1f6401ac4e1006b2f5401ac1c7006b0c1401ac499006b0ba401ac4ed006b431401ac531006b197c01ac4f9006b39cc01acf05006b3b1c01acc3b006b1b0401ad053006b3cf401acbe1006b3e5c01ac05d006b127401ac49f006b188c01ac3bd006b1e5c01ac01d006b175401ac5ef006b00d4033c1af00cf107c033c1e500cf0b3c033c1f900cf195c033c51300cf112c25f405d97ca01765f0805d931e01767cb805d97b201763ec805d83ba0176270805d8c4201765e6805d87f201763e8805d8f8a017627c805d9e0a0176763805d8c4a017630a805d8d820176829805d8c3601766df805d87ea0176351805d8a5a017615a805d89a601763cc805d8f0201763c1805d819601766c4805d89ca017620f805d859e017602e8067877a019e00e806781ee019e0f78067897e019e32b806789fe019e34681e480bb2f6402ec7d900bb2f9402ec62100bb) (ReplayFast.packedGroup 6 0xba4011cbdb00472ecc011c4ed00474314011c53100472fac011cbef00473904011c6fd00471784011c3fb00471264011c1db00471134011c3bd0047068c011c01d00471f64011c023004b188c012c797004b0094016c48d005b0e1415a40259ce600963d080258f46009627080259dbe00965f2802597c2009649a802597b600960a68025871a009625a80259f9200960d58025819e00e2011cbdb00472f94011cbeb00472ecc011cbef00471bf4011c5e100472f84011c98f004724d4011cbd500470e24011c631004718a4011c52500470534011c4d900470ad4011c5cd00471e6c011c799004713d4011400797ca001e5f08007931e001e5ed800797d6001e5d9800797de001e37e8007800e009624e80258712009631880258a4a00960a680258b9a0096423802389b2008e5ed802383b6008e3ec802389ce008e1e68023810a0ce2010c62100432f34010c04d004300d4010c0110043435c010c2e900432f6c010c00500432f94010cbb3004313b4010d0c5004314c4010cbeb00432fbc010c6fd00432fb4010c61b004336fc010c62500431854010c0a100432f64010c38500431364010c14d00430dd4010c38d00431494010c4e100433f24010c49d00433b1c010c0210047008c012c3fb004b0944012c5e1004b0094016c4c3062d00965f7802597b2009626c802597ca009623e802588a6009625c80258956009619a8025845e00961ae8025813e009615b8025931e18da011cbcd00470154011c49900471134011c3f900470ef4011c19b0047103c011c06d004701ac011c211004703f4080402197b600865f2802197d6008624e8021976600865f7802197b2008626c8021819e008678380218dfa00863608021a0a6008679e802197c200864c780218c6e00861ae80218042008e12880238aa6008e24b802388a6008e25584b880433e5c010ce4100431814010c41f00430b3c010c0a900433934010c6dd0043009c010c4990043076c010c44d00430ef4010cedf0043068c010c01d0043152c010ce3100430fc4010c55100433924010c1ef004339a4010c6b70043147c010c2ad00431b6c010c52700431b64010ced900433b4c010c541004314e4010c5690043155c010c5730043086c010c6d500431b5c010c5f50043008c010c6e10043082c010c555004314d4010cecf00431b8c010ce73053d0046026801197b60046002801197ca00465d9801197de004686b801185d200462768011a18a004629880118cbe00465f580119c82004601a80118dfa004631280118c2a00463608011a0a6004679e801197da004630d80119b7e00463108011979a004605080118886004621e80118882004621b801197aa00467398011834600467e48011804a004627c801180220086782802180de00862f08021804200b61fd802d8f8a00b63e8802d80aa00b60ed802d810600b6270802d8fb200b6210802d812a00b6016809389f6024e26b809389a6024e0658093866a024e1a080938556024e15180939b12024e0f080938a26024e7cc80939efa024e7638093803605aa016c421005b0bcc016c305005b2f34016cbe5005b2fac016c3fb005b076c016cbb3005b1bf4016c093005b17c4016c623005b19f4016c7a1005b06ac016c02d015709dc2e1409386e6024e0a68092812b12bc04ac4a9012b05bc04ac52907c9024e5f280938ab2024e36284d280df211c5ed40219f2e008679e80219ce600867208021886e008621e80218346008634180219c9a008636e80218a3a008636c802197aa008627c80219cce008628d80218db6008676c80218992008678280218ada00862a88021888200867e4802197d600860ed80219dbe00862a08021804201be2b4806f883e01be2b9806f859e01be36a806f9c6201be2fa806f9c9201be731806f853e01be371806f9daa01be29c806f8aae01be10d806f8dae01be011806f8dc201be105806f9d8e0a12008c02500230134008cbed00232f54008c43700231104008c43d0023110c008cbdb00230014008cbe500232fac008cbb300232fbc008c03500231bf4008c62100232f34008c61b00231894008c61500230284008c4d9002301bc008c3fb002321a4008c7c500231f44008c0110127076c049c05501271f64049c08301271084049c30501270c0c049c2f30127024c04ac5f1012b188c04ac67d012b1e8404ac3e5012b00b404ac173012b09dc04ac18f012b09a422340838fb2020e3108083979a020e02a80838c4a020e30a80838142020e1fc8083877a020e0cd808382e6020e0368083831e020e3298083867e020e080808387e6020e13480838c7e020e321808380f2020e13b8083868a1722037cbdb00df211c2f0401197ca00465f08011931e004649a801197b600465d9801197de004626c8011819e00465ea801189f2004622080119f92004621b8011887a00460d180119ce6004686b801185d200462768011a18a0046298801197d6004672080118dfa00466df8011979a00461fd801183b6004676f801189c2004601c801187d2004614680118036004600e8011802201be355806f877a01be211806f8a2201be03780838952020e11a80838466020e0fe80838a16020e2ac80838232020e041834e80df2fbc037c4d900df2f94037c37300df119c037c14d00df0dd4037c5cd00df0d74037c4f703c1))) (q (q (ReplayFast.packedGroup 6 0x1bf4012c5e1004900a63108029800a00a65f18029871a00a622080298ade00a600680298c3600a60508029807200a61288029827a00a637e8040801b077c006cbd5001b0014006cbe3001b2fb4006c38d001b0034014cbe5005315bc014c44100530094014cbdb00531bf4014c5e100530af4014c8470053013c2464025814200963108025800a00965f1802597ca00960128029808a00a65f78029979a00a60178029888200a65ed8029883a00a62b7802980ee00a630d802987f600a60e38029806a00a624c802985de00a617f80298b0600a622c802980b200a6014804d81be013606e804d89ce18ca022cbdb008b1bf4022cbb30a9d00a60148bcc806b2f6c01acbe5006b15bc01ac005006b2f8c01ac02f006b110401ac41d006b0fec01ac499006b188401acbcd006b0e3401ac06f006b2f8401ac40d006b185401ac625006b028401ac025006b076c01acf97006b0ba401ad0a7006b1b0401ad053006b138401acf3d006b431401ac61b006b36fc01ac21f006b3b1c01acbd9006b39cc01ac847006b169c01ac7d9006b435c01acbb3006b2fbc01ac4ed006b0f2c01ac531006b166401ac05d006b127c01ac623006b044c01ac733006b03ec01ac1e31b1100365f6800d806a00362b8800d800a00365f1800d871a00365ed800d801a011637e8045805e011606d804587f601162f0804581e21a6a006c621001b2f34006c005001b2f8c006c077001b0e34006cbdb001b186c006c0a1001b0114006c7d3001b0034026c21f009b2f64026c847009b0274026c5e1009b198c026c661008f0bdc023cbe3008f0bec023caf7008f2bcc023c2d3008f09f40e940458ae201165f18045871a01165ed8045979a011603b804581b6011617d804587f6011613c80458082011609e8045809a01162f08045857a0116423804597b2011610f80458d5a1162020cbe300832f34020c07700830bec020c2d3008309ec020c3ad00830b5c020c0870083041c020c2790083036c020c1c1008306e4020c11f0083168c020c0ad0083090c020c05f00830104022c313008b0144022c18b008b2fc4022c053008b011c022c037008b011403ac0f30a5100d65f68035800a00d62208be2805f00d45ed400d97b600363e9800d80ee00361c6800d805e00362b8800d88b20036238800d8bc2003615e800d908e00361b9800d801a2f62039c37100e731dc246406f812e2f8a012cbd5004b2f6c012c6fd004b15bc012c7c9004b0bb4012c5e1004b1104012c847004b0094027c21f17b101365ed803f827a00fe00a830a8073115c20e40358dfa102a017cbdb005f1f4c017cbb1005f050c017c25b005f0f7c30b402d9f9600b65f1802d817600b615f802d885201d2014c45d00530fe4014c24717e1008e4c78be080432fbc010c43d004310dc21140078956001e04c84d2800b2fac002c1df000b0014003c41d17d50016003800597b60016002802197ca008637e80218042008e01482ec80432fb4010c00500432f94010c03500432f6c010c0210047001c011c023005b1bf4016cbb3005b2fac016c029005b1784016c851005b211c016cbef005b2f64016c385005b1364016c38b005b1494016cbd5005b1274016cbef005b2f64016c4d9005b1c8c016c623005b1f7c016c217005b0854016c687005b0694016c1d70bd50096428802597d600965d9802597de00965e6802597aa00963918025908e00965ec8025870a009626c8025871600962928025893a009631180258fbe009610b8025885e009610a802581fa0096255802584d6009634380258d2a0096294802580e600960cc803680472f6c011c6fd00471894011c61500471884011c443004710f4011c441004710dc011c6cf004710cc011cbd500471774011c72300471f24011c2ed00471784011c5eb00472ecc011cbeb00472fbc011c85100471bf4011cbcd00470284011c84700472f64011c4d90047108c011c16700470694011c217004701ec011c10100470964011cbe10047263c011cbe100472fbc011c14900472144011cbcd00470284011cbd900471364011c4230047059c011c1a50047085c011c07b004700bc011c03700472134011c88b0047013c011c03f0c0d001e5f68007800e00862b78bea800f00d4003cbdb000f0014003cbe5000f1bf4003cbed000f0134003c625000f1854003c007004317b4010c2ed00430084011cbd50047071c011c30500470c44011cbeb00472f6c011c54f00470af4011c5250047130c11740218c4200865e6802197b600860028021800e0086008802197ca008637e80218bda00860de8021806a00865f6802197d600865ed80218a9e008615e80218c162fba008cbe500230154008c0570023013c008cbe1002324d40954007806a001e002800797ca001e5ed800797da001e02680078c36001e6df80078c42001e31280078c2a001e008800797aa001e0108007800e008e42380238c42008e5e6802380aa008e5ed802397d6008e5d9802397de008e37e80238142008e2f0802387f6008e3e280238fa2008e0e380238802008e24c802383b6008e226802387f2008e1b180238336008e3ec8023877a008e041802380da008e0b780238f46008e1f98023895e008e3118023854e134a003cbdb000f211c003cbd5000f2f94003cbe1000f24d4003c007004713e4011d0d70047) (ReplayFast.packedGroup 6 0x18345e641158cb6045632e8688822316b4088cc830875041e3ec85ce818f1814063c07b018f38c4063ce49018f0b44063c4ad018f3b3c063c3ed018f0a5c063c537018f1554063c3fd018f0acc063c2c1018f0574063c13f018f39a4063c105018f3b4c063c539018f155c063c567018f3e34063c22b018f3e9c063cfbf018f041c063ced7018f1504063c569018f0324063c027018f152c063c551018f3e44063c577018f3ea4063c001018f0e5c088403184ee00c2061cbe30187178c2154099908e178203acf0500eb39cc03acbd500eb2f6403ac4f900eb00f403aced700eb150403ac56900eb032403ac60500eb01ec03ac13f00eb399c03ac10500eb3b4c03ac53900eb155c03ac56700eb2f8403ac50300eb009c03ac56d00eb154403acf9100eb15dc03ac0a500eb04c403ace4900eb0a1403ac3fd00eb031c03acf8d00eb049c03ac12900eb1dd403ac01900eb030c03ac09900eb006c100402d9f2e00b6782802d804e00b65ec802d89f200b601e802d9dae00b62b6802d8aa200b62a0802d8ad200b6064802d8bea00b6853802d97de00b60c3802d82d600b61d1802d8a6200b603a802d834600b621c802d805a04567e480c797c2031e28180c78002031e7cb80c79f1a031e1e480c79f4a031e06381159f860c6a069c24301a71114069c47f01a5044608a811181de04460888598831b0ef40c6c3ad031b10dc2884189857a062600785e0830307940c0c61d0d6105ae0b58180830f13b40c041858b2a06020bfc17f030b189c1b9418185d2060604283ea815338c4054417f86ea05fe26b837280b3283c02cc98b00b3261402cd04300b301640f24171803a04aa088c6010221013e72d804f9cb2013e335804e808f12a40234091812205c61d380d082bb08ac0ae40c5979e031637e80c482d7106c5f741659cc6059629381658cd605960d1802482a711ec5f5414597de05161de814587520d8208bc5190b21044608b8111828a044682d811185c204462c88111859204420a4c3550be505162c6858e82230b8c36f41078dba044201ec03d020d050e36e8106815302a4727413f8152393209dc6831c9904c60f782c2825708e428f411785ca1afa089c2230da9044615686d8820f147436c41058a361b6a05bc2c5059d00b605b802c81c3038418e41018aca108a074c0e917a100866398020815f054c05740c197660302059c0b3179d03f60ed8bea81f7157c26a40f1871e2f5a076c563043903960428bc281c717c41af403b80762fb206fc1d517a101ce0398bec81b708d409840d790a2094a06ac14d022d03465f080d19f320346148859a80074104001c003208503165e780c5818a03462d980d193160cea066cfa9019b140c7cc4093836e024e0f4809381261662065c5890d7503262b986d480132044004c185001300242ff40c5830a0316646843a818738a4061ce2701871d2428340c18dfa02d205fce73017f2f5405fc285017f0b2c05fc0cf00dd02f682080bda08602f64fa80bd93de2fca05dcd6f017735c405dc1c3017718f40f240b5909e220a059c6e9016718fc2d640ad815a02ce2bf8bea815b02b4059c0b3016b2fac05ac57d016b01145f240b3979e02ce0f18bea8003162c000c001016713347e040ad97de02b62b28bea815708ac055c15d01573e9c055cfbf01573ee4055c67901571614055c6bf01571b7c33840a197b6028637e840a81332f5404cc5e5013331fc2f540978b2e035204ac9ad012b26e40f2409389ba0f22043c03d010f1474043c6d9010f3b5c043c027010f1504043c2db010f1544043c683010f1814043c41f010f0b3c043ce31010f393c043ce67010f146c043c6db010f3b4c043c539010f155c043c21b010f1b5c043cf91010f15dc043ce49010f398c043c29f010f1b8c043cecf010f14d4043c555010f082c043c6e1010f3e34043c3c9010f3eac043c019010f0b04043c2b3010f0a5c043c52b010f147c043c1ef010f0294043cd6f010f35c4043c64f010f19441024041814a0102042c57917d900e60f78038810738a4041c0091c4d01ee20f82ce80eb2f8403acf0500eb1a0c03ace4d00eb1b7403acbd900eb13e403ace6700eb0ab403ac6d900eb3b5c03ac54100eb15a403ac57300eb1b5403ac4e500eb107c03ac2cf00eb38c403ace4900eb398c03ac2a100eb1b6c03aced300eb14e403ac55700eb086c03ac6d700eb140c03ac02700eb152c03ac55100eb3e5c03ac5f500eb0a1403ac20b00eb1b8403acf8d00eb006403acfa500eb0b0403acfc300eb0acc03ac00100eb0a5c03ac52b00eb147c03ac1ef00eb029403acda500eb368c03ac69700eb1a3c18d406f83b2147a02ec84f17dd016631a83c880a7087c24d405197b6014642785ec809f06940f3404d8f123962020c1ef0081011e35583fe80830b0401cc51f007306d41594035859e00d620f8035858a00d66df803588060292014c5870d7d00960f7851e800b2fac002c00503bd00360b9860e800b0014006c025001b0034014cbdb00532144014c25b00531f4c5ea400597b60016012800597da00165dd800597ca0016002802997c600a61c68029992a00a6006802990a200a63108029979a00a603b80298bc200a633180298cc200a65f180298882011a012c00d004b2fb4012cbdb004b2144012cbd5004b00a4012cbe5004b)) (q (ReplayFast.packedGroup 6 0x25e3cb80978f02025e3ba809786b2025e2f080978672025e09e80978df2025e37380978cb6025e32e80978c86025e308809797e6025e5f080979142025e3448097837e025e0e2817c811f089c047c597011f02ac047d05b011f1374047c64d011f0c94047d059011f0ebc047c2df011f1604047c6010b2101d6016807597da01d65ea8075843e01d65ec807597ae01d63988075844201d679e80759d8e01d60568075837201d6720807597ca01d61c08075979e01d600280759b1201d686b80758fa601d65d88075a18a01d65f78075830e01d62988075834e01d60e780759dbe01d62708075813201d63ec8075827a01d637680758df201d637380758b9e01d66df80758be201d61fa80759e0a01d6739807597aa01d65ec807589f201d62728075806a01d609f80759cce01d608280759da601d629c80758aae01d62b38075807a01d676b80758a8201d62b48075819201d65f28075874601d65f5807597c601d655980759f9201d60568075870201d682a8075883a01d63088075886e01d62448075887a01d60ba807597c201d67cb807584c601d60d180758a0601d60478075803601d671880758a2601d610380759c9201d6077807580ea025e142809787fa025e7c6809782ba025e7d28096839f076c5f540978c02025e7e180979f7e025e2c880978196025e0148096834f2fac0d3cbe3034f2fb40d3cbd5034f2acc0d3c7d3034f2f5c0d3c733034f087c0d3cbd9034f08840d3c381034f00140d3c31f034f0af40d3c5e1034f04f40d3c6f9034f0bf40d3c1a7039f0ad40e7c7d9039f139c0e7c775039f0d640e7c79d039f173c0e7c339039f1ae417841a783b62faa016cbeb005b0754016c1d3005b073c016cbed005b0884016c21f005b39cc016cbd5005b2f64016cbd7005b02b4016c1b9005b2f94016c381005b4154016cbcf005b0014016d0d7005b211c016c485005b1844016c02d034f0fd40d3c5f1020d00b65e7802d88f200b66df802d8bda00b6373802d8f2e00b63e8802d8f8a00b61fd802d97b200b627c802d9e0a00b679e802d9d8e00b6720802d9b1200b621b802d887a00b60d1802d83b600b609d802d9dbe00b6733802d89c200b63ec802d820a00b6272802d806a00b60d3802d8b9e00b62f7802d9da600b6718802d835e00b629c802d9c9200b62ab802d850a00b62b3802d87fa00b6862802d805a075e59a81d7864a075e19c81d7962a075e32d81d78cba075e19d81d782fa075e0af81d7838a199a0eacbed03ab087c0eacbd903ab088404e41d397ae074e5f681d397aa074e10f81d383a607563cb82b483a72fb40e9c21f03a72f640e9c2210139073e5f681cf97aa073e10f81cf97b2073e11081cf8fa602720e5c5f104a9070e42881c3909e070205acbb1016907065eb81c18d5a10c20dccbd703732f540dcc0ad03731c8c0dcc7c903732fac0dccbd703732f3c0dcc005037306d40dccbed03732f940dcc3810373105c0dcc3730373003c0dcc2bd037317840ef41b597da06d65eb81b5843e06d61258bd88367003c0d9c2bd110506c61d784d083572f840d5c055035709b4187411d979e04764c785b481bf047406fcc0701bd069e5ec81a7908e069e04e81a78f2e17520b4c4d9056904c65ec8131872e04c60d18130827305a409c4131804e04c678381318a9604c65ec8131819e04c63028131814a04c605b8131827e04c60a181319dae04c62a081318ad204c60058131819204c62fa81318262069e72481a79cd2069e08281a79da6069e29c81a78aae069e2b381a78a06168209cc43f027102fe6df80bf814a02fe5e680bf8c1a02fe73980bf807a02fe76b80bf8a8202fe09f80bf9cce02fe08280bf9da602fe29c80bf85b202fe06480bf804e02fe16d80bf801602fe82a80bf97ca02fe09880bf9c9202fe73180bf895a02fe76780bf8a6a02fe16a80bf8ace02fe7c880bf8aee02fe1e480bf87fa02fe16580bf817e069e16681a78106069e00d81a783c2069e1bd827e834b0b2c1fe4039807a00e676b80398a8200e62b48039827e00e67338039820a00e676980398a7200e62ab8039822600e601380398a9600e600580398ace00e67c880398aee00e609880399c9200e67318039895a00e676780398a6a00e62aa803987fa00e67c68039879200e67d58039803200e626e8039858200e6336803882372f9408dc3370237098428040df8236037e06f81a586de18320d0cd8903432f3c0d0c6ed03431be40d0c6e7034336fc026cf07009b39cc026cbd9009b033c026c605009b0294026c0b7009b04fc026c143009b3b5c026c541009b15a4026c0c9009b2f84026c131009b3924026ce69009b0414026ced3009b14e4026c557009b159c026c503009b3e5c026c025009b149c026c4ad009b3b3c026c535009b1554026c3fd009b3e34026cfa5009b3f0c026c027009b152c026c551009b17d4026c001009b2f54026c5a1009b0c6c026c04d1cb506665e681998e6206662f1829c832f41040cbd043032f27ec0cbc9ff066506560288bee831f2f84088c111179d04a68208129874a410a093c851024f08a412d4023979a008e030802380aa008a061c4a101872f5c061c3c10187030c093c079024f301c093c4830461048626981218a5e0172061c1210187046c061c14d018712cc061c37f01870dbc061c0c3024f) (ReplayFast.packedGroup 6 0x5e11380178156005e326801789ba005e1028017a0b2005e192801783e6005e16f8017875e005e00b811681a702c4069c84f01a72fb4069c02d01a72f3c069c00f01a71784069c1df17d5030e2e38324802b005417640b197d602c601680b197da02c65f280b1870202c605a80b197de02c607d80b1874602c62ba80b197ae02c65ea80b18e6202c60dc80b19c8202c682a80b1979e02c600280b19b1202c686b80b180ea02c60d180b1827602c605880c383b6030e76f80c389c2030e01d80c389ca030e22080c39ce6030e5f180c39f92030e0a180c38992030e06180d390ee034e3cb80d39e7a034e72d80d382d2034e73380d386e6034e08280d380ee034e76c80d39d8e034e5ec80d39e0e034e2a080d39da6034e06780d38a96034e2b480d38a72034e05280d38aa2034e06480d38aae034e05b80d38ace034e71880d39f22034e72480d38aee034e73180d3895a034e76780d38a6a034e2aa80d387fa034e7c680d39f56034e86280d382d6034e1e480d38032034e26e80d38582034e19280d38566034e0ff80d3852e034e0f380d382e214aa061cbed018702d4061cbcf01872f94061c02d01872fbc061c1db018739cc061c4e101873b7c061c381018701d4061c0fb01870e8c061c57501872f5c061cbd501871ccc061c1b901873904061d05501870014061cd890187435c061c0c301a70dcc069c5f101a7127c069c07701a73b1c069c5cf01a72f64069c1df01a70704069cf3d01a72144069c5e101a704f4069c6ed01a71844069cdbf01a72f84069cf9701a704c4069d0c502d5030e5e780c3805a030e5f680c383be0622058c1b9016300b4058cbed01632f94058c381016302d4058cbef016303ec058c0750163068c058cbd501632f5c058cbcf01630e8c058c57501633904058d05501630014058d0d7016302c4061c7c501871e5c061c1db01873b7c061c4e1018705a4061c373018717c4061c49f018701dc061cec70187173c061cbd90187077c061c1c101873cf4061c8510187035c061c5ed01871844061c1a1018743140b5407597da01d621e807481632fbc058cbed016315d4058cbd701630e04058c005016102d65f580b597aa02d63e980b597ae02d65e780b597ca02d606980b5976202d60a380b5815a02d601680b597da02d61c080b5800a02d605a80c38366030e37680c380e6030e1b980c3892a030e24f80c380ee030e5ec80c38912030e30880c3849e030a069c0ad01a72f5c069cbd501a71f4c069c02d01a72fb4069cbe501a70e04069cbcf01a70014069cbef01a72fac069c03b01a7110c069c0e501a70dcc069c5f101a7127c069c07701a7173c069cbd901a70704069c85101a708a4069c5e101a704f4069c6ed01a7034c077c61101df0e64061c0c317c103965e780e5805a03965f580e597aa03963e980e597da03960ef8188816306cc058c373016317c4058c49f016301dc058c5cf01632f64058c127038100ee5f6803b870200ee5eb803b800a00ee2b0803b807602c61c480b180ee2f62006c43b001b2064006c0570019025e5e780978c86025e21d8097821a206203bc5f1020d01d65f680758ae201d624e838880df3624037cbcf00df14dc037c29700df1384037c06f0a5500b65f6802d97ca00b61c0802d97ae00b65e7802d800a00b6110802d843e00b65ea802d815a00b65ec802d8e6200b65e6802d805a01d603b8075888201d617d80758fb201d62e780758be201d61fa8075863e01d615a807589ce01d63cb8075813201d609e80758dda01d62d28075864201d61278075816201d63068075823e01d62758bea805b2fac016c075005b429c016cfc9005b2f8c016c02d012f2fb404bc221012f3cf404bc21f012f3c1404bcec7012f009c04bce73012f2f5404bcbd9012f13e404bc03d012f3b5c04bc56d012f154404bcbd7012f1c8404bc733012f02b404bc393012f06e404bce41012f2f9404bc381012f2f3c04bc005012f362404bd0d7012f025c072c1db01cb3b7c072c4e101cb1f64072c84701cb1504072c4e501cb00d4072c5cf01cb15a4072c13f01cb17c4072c0c901cb399c072c3f501cb4314072c10501cb10dc072c43d01cb3b4c072c1a301cb14e4072ce3101cb155c072ce4901cb159c072c28501cb3e44072c3fd01cb15dc072c0e501df03bc087c5e1021f0fec087c797021f1754087cb75021f2cdc087c815021f05bc087c33b021f183c087c15700c103be5ec80ef908e03be3ec80efa0aa03be09e80ef8df203be37380ef8c2203be5f080ef9f2e03be077810f830a043e298810f8126043e820810fa086043e5be810f96ee043e500810f82fa043e40a810f8baa043e08785be81df2f64077c84701df1f64077cb7f01df2de4077c17d01df2054077c60901df0714077c1cd0229039686280e597b2039642380e58fb2039682a80e597ca039686b80e597de039607280ef82d603be1d180ef978e03be1e480ef88de03be26e80ef8c6a03be14480ef864a03be27380ef8baa03be19c80ef826603be3cb80ef8eea03be32180ef8bc203be37c8204812706dc049c5990127140c049cf8d01273e94049cfc301270004049c09301df06c426d409797c6025e5eb809797da025e5ea80978e66025e10f809797b2025e110809797ca025e1c08097979e025e0ed8097857a025e15a80978fb2)))) (q (q (q (ReplayFast.packedGroup 6 0x4e29c801385b2004e0648013807e004e09a80138282004e037801389f6004e009806797c2019e19b8067868e019e02a80678602019e26980678562019e307806787c2019e15780678146019e044806780fe019e13980678c1a019e03381e080272f94009c141002704d4009c0b50027006c009c3fb00272fb4009c381002700b4009c57500272f54009cbd700272f3c009cbeb00271074009c10300270e4c009c1b9002701d4009c1db00273b7c009ce7300271e5c009ce5b002700f4009ce410027068c009c13b0027399c009c10500273b64009c5410027398c009c4ad00273b54009c53900270b64009c0c900271324009c2db00271544009c45700273f24009cbe300271e84009c7a300271f44009c7c5002702c4009c84f00271cc4009cbcd00271ccc009d05500270014009c111002718fc009c64300270814009c08f002702bc009c60f002705cc009c4e300273b1c009cf0700273b3c009c557002714d4009c56700271554009cf9100270ff4009c57700270f24009d0410027410c009c19700270f0c009c39f00270e6c009c1f70027124c009c17700271834009c1e1002701fc00940af979e02be08880af8c7e02be5f180af8c8602be10280af8c7602be32380af9f9202be02a80af80c202be7cb80af931a02be0bd80af8bea02be0fd80af868a02be76380af845a02be26780af9e0e02be32080af8fb22112037cbed00df2f3c037c41d00df115c037cfc900df2f8c037c57500df0e24037c62f00df1244037c07700df2f84037cf9700df3b1c037c3c300df3c1c037c11100df17d4037d04100df18fc037c64300df0814116403f816a00fe00d803f87f600fe5f6803f97ca00fe1c0803f805a00fe2ba803f97aa00fe5eb803f979e00fe5f5803f883a00fe081803f837200fe03a803f83b600fe76f803f9ce600fe3cb803f9cb600fe01e803f9c8200fe0d1803f827600fe733803f820a00fe76c803f8a8200fe6c4803f89c200fe272803f856a00fe067803f814a00fe05b803f9c6200fe724803f9cc600fe256803f9daa00fe29c803f85b200fe064803f8e4200fe399803f816200fe0db803fa14e00fe86b803fa18a00fe0b4803f830a00fe298803f8b3200fe26f803f801e00fe18f803f899200fe16d803f8aa200fe22b803f9f9200fe5f1803f8f4600fe3e8803f8f8a00fe427803f8e6200fe5e6803fa0aa00fe002803f8c2200fe5f0803f9f2e00fe088803f8bea00fe31f803f8c7600fe321803f840a00fe01f806f89f601be0ba806f8c1a01be047806f817e01be03780af820e02be76380af9e0e02be11680af832e02be0fb80af815e0f02037cec700dd02fe5e780bf97ae02fe00280bf822202fe31d80bf8e6602fe39880bf872602fe72080bf8fce02fe0b780bf9d8e02fe0cd80bf80de0182047cb7b011f2c54061406f9b1201be5e7806f89c201be272806f814a01be05b806f9f9201be5f2806f97ae01be002806f869601be4c6806f82f601be0fd806f86b602fa01fc63b007f191c01fcbed007f2f9401fc381007f184401fcf97007f2f8401fcbd7007f107401fc457007f3f2401fcbe3007f213c01fc575007f415401fc005007f0e2401fc349007f126401fc5f1007f01dc01fcec7007f173c01fc415007f3c1c01fc22d007f201401fc5db007f410401fc44f007f27ec01fc39b007f036401fc6b101bd006e00d803f83be2faa014c35b0301006e5eb801b97da006e5e7801b800a006e5f2801b816a006e2ba801b805a006e1c0801b81a6006e1b9801b80ee006e783801b9ce6006e0dc801b9c82006e246801b886e006e363801b8346006e09d801b8286006e763801b9dae006e5ea801b8e66006e5ec801b872e006e733801b820a006e769801b8a8a006e2b4801b9b12006e270801b89ca006e067801b814a006e05b801b9c62006e724801b9cc6006e256801b9d9e006e29d801b8aae006e089801b8882006e7e4801b97c6006e390801b8162006e0db801ba14e006e398801ba0aa006e86b801b9e7a006e01f801b802a006e2b3801b97d6006e862801b8dda006e308801b893e006e6df801b97c2006e7cb801b804a006e037801b8a06006e295801b8aaa006e14b801b87fa006e7c6801b9f4a006e7e1801b8196006e0ed801b9dbe006e159801b8582006e0ae801b9f7e006e014801b8016006e298801b85d6006e0c2801ba1b2006e1d1801b811e1452005c13b0017050c005ced700170e5c005ce6700170414005ced300171514005c56900171394005c0a5001702dc005ce3100173924005ce63001712b4005cecf001714ec005c5570017044c005c5670017140c005cf8d00173e94005cfc30017032c005c027001715b4005c00b00373e4400dc5770037024c00dc0c70037006c22740178276005e7338017820a005e769801789ca005e0678017814a005e05b80179c62005e72480179cc6005e25680179d9e005e29d80178aae005e2b380179f1a005e7d28017804a005e2958017852e005e15980178582005e0ae80179f7e005e01480178286005e76b80178a8a005e2b480178226005e28180179f86005e0658017804e005e2b680178016005e7c880178aee005e5eb80178e42005e3998017836e005e85380178e62005e1d180178706005e06d80178126005e2cb80178a62005e82d801785d6005e86c80178a2a) (ReplayFast.packedGroup 6 0x2e1fe800b97ae002e5e7800b800a002e5f0800b8332002e7cb800ba14e002e26c800b97de002e26f800b97ca002e1c0800ba0aa002e030800b8296002e00f800b826a002e0a0800b8056002e0b3800b84ba002e2cc800b809a002e0cb800b83ee002e582800a805736fc015c1a30057429c015ce410057066c015c02b007f01c401fc177007f012401fc043007f0bd401fc129007f124c01fc04d007f1184203403797d600de82a803797ca00de04d8037814e00de3068037862600de227803789a600de0268037814600de2cc803787c200de23a909a80572fac015c119005700dc015c0d9005701b4015c3130057079c015c0f909a5007e26f801f97d6007e5f2801f8702007e0ba801f8c1a007e06f801f80a6007e00f802b81c200ae015860e805b16c4016cbe3005b179c016c151005b0d6c016c5e9005b1b34016c3e7005b048c016c15f005b1014016c929088d007e26f801f8c1a007e5f2801f8702007e06f801f80a6007e02f801f81b2007e0bb801f85ea007a014cbd700532f3c014c00500530024014c24b17b100965eb802597da00965e78025800a00960048025802600960da802597ca00961c0802586e6009615e8025801e00962f685f6801f2fb4007c00f004b15d41b9401b8af6006e2b08194802f076c5f540138be216c2004cbeb0013077c004cf3d00132f54004c01b00131e5c004ce5b001339cc004c7a300131f44004c7c500130fec004cbcf00131384004c0b100132f94004cbed001302d4004c5750013429c004cbd7001300b4004c393001306e4004ce4100130e04004d05500130014004cd890013435c004cbeb00134314004c41d001301d4004c1030013115c004c1db0013068c004cbe300133f24004cedf0013004c004c373001317c4004c0770013127c004c28f0013173c004cec700132f64004cf0700131f7c004c0cf0013002400bc03f002f04d400bc141002f009400bc60f002f132c00bc04b002f2f8400bcf97002f044400bc647002f18fc00bc649002f190c00bc029002f36fc00b404b97b2012e5f2804b866e012e180804b81ea012e084804b87c2012e0f3804b8422012e045804b81ba05b200bc4e5002f033c00bc0a5002f02dc00bce31002f392400bce63002f12b400bcecf002f14d400bc555002f0ff400bd0a7002f2f5c00bc721002f1ccc00bc731002f002c00b402980522f8a012cbcf004b1384012cbd7004b1cc4012cbcd004b0014012c057004b0154012c43b004b2f84012cf97004b18fc012c649004b190c012403f97ae00fe86b803f979e00fe002803f97da00fe5f2803f870200fe0dc803f97aa00fe05a803fa14e00fe058803f803600fe1fd803f8f8a00fe3e8803f9ce600fe3cb803f9cb600fe016803f80ea00fe2ba803f883a00fe081803f83b600fe0d1803f88ae00fe5f1803f9f9200fe1b9803f893e00fe2f8803f851e00fe763803f80ee00fe5ec803f9e0e00fe067803f801200fe76f803f9c8200fe6c4803f89c200fe272803f814a00fe05b803f9c6200fe724803f9cc600fe256803f9d9e00fe29a803f8aaa00fe1fe803f8b9e00fe3ef803f8f4600fe390803f8e6600fe398803fa0aa00fe308803f97c200fe7cb803f822200fe323803f899600fe222803f807e012e0c2804b8a62012e005804b805236fa01fcbe5007f0e0401fc3c5007f153410a40259b1200962728025819e00960528025816e009671880259c9200967318025895a009676780258a6a00962aa802587fa009601e8025827600967338025820a009676c80258a8200962b4802581920096264802585b600962a880259da6009629c80258aae00962b380259f2200962bb80259f9200965f18025a14e00965eb80258e6200965e680258e4200963998025979e00960028025809600960308025931a00960bd802583f600961ad8025812600966df80178a62005e00b818480133b7c004c03d00133904004c13b0013399c004c10500133b64004c541001315a4004c0c900133b4c004c5390013155c004c56700133e44004cd8900132f3c004c4e100131394004c0a5001302dc004ce3100133924004ce63001312b4004cecf001314d4004c55500130ff4004cf8d00133eac004c41d0013213c004c72100131ccc004c1b700131cc4004c39300134154004cbe5001304f4004c6ed00131b9c004c611001336fc004cbe100133e5c004c0250013002c004cfa5001314ac004c53100133f0c004c29700130bac004c1850013032c004c2b300134364004c3a300130b04004c5150013089c004c0ab00131374004c63500130814004c325001305ec004c64300132c5400440139e7a004e5ea80138036004e73980138f2e004e72d8013807a004e0dc80139c82004e05a801387f6004e5f6801397ca004e1c08013805a004e2ba801397ae004e5e7801397d6004e20e80138206004e03a80138346004e09d80139cce004e08280139db2004e26480138726004e0ed80139dbe004e2a0801385b6004e2a88013a18a004e3e880138f8a004e6c4801389c2004e27280138e42004e39980138162004e0db8013a14e004e3988013979a004e82a8013800a004e86b8013863e004e007801382d2004e15a801380a2004e0c28013819e004e26f80138a62004e05280138b32004e05b80139c62004e72480139cc6004e25680139daa)) (q (ReplayFast.packedGroup 6 0x965f68025803e009621e8025886e00965f5802597ae00965e7802597aa009620e802597de009600680258016009600480258dfa00960028025823a00960e580258f9200965f0802588ce00962f0802582a60096428802580c60402011cbed0047007c011c43d004710dc011cbeb00472f5c011cbcf00472f54011c00900471bf4011c00500471f64011c84700470264011c3fb00471f24011c025004712bc011c16f0047092c011c39300471cc4011c0230c1d009679e802597ae00965f68025979e0096002802580ee009600780259dbe0096739802597aa009627c8025807a00966c4802589c200962728025806a009600480258dfa009604c80258f9200967208025827e00967338025820a009676c80258a82009600d8025803e009621b8025887a00960d180259c62009672480259cc6009625680259daa009629c802585b2009606480258992009616d80258aa200960058025801a00961b980258702009682980258fb200964238025812e00960a680258fa200963e2802587f600962d38025888200967e4802597c60096221802597d6009620e8025a18a009686b802582d600965f7802589a600960a48025820e00960598025863200962d6802580c2009676380258496009610280259d9e00961c980258e6200963d080258f2e009629a80258c1e009616a802582e600962b380259f2200962bb8025804a00ae067802b805200ae182802b942600ae288802ba08600ae00e802b879200ae09581a48053111c014c15f033d009676f80259f9200962ea8025850a00962f7802587fa00960d780258792009633b8025a086009605e802582be00965098025824a170200fcbeb003f006c00fcbd7003f2f3c00fcbd5003f107400fce73003f431400fd0d7003f05ac00fcbef003f362400fc4e1003f139400fc00d003f3cf400fc00b003f002400fc6fd003f001400fcbed003f149400fc073003f00ec00fc5f1003f01dc00fc49d003f072c00fc417003f076c00fc38d003f414c00fc5cf003f3b1c00fc28f003f2f6400fcf07003f390400fc393003f1ccc00fcedf003f2f8c00fcfc9003f009c00fc0cf003f020c00fc397003f152c00fc0a5003f04ec00fc03d003f154400fc0b7003f399c00fced7003f38c400fc105003f150400fce49003f3b4c00fc569003f398c00fc539003f032400fc4ad003f155c00fcecf003f159c00fc535003f3e4400fc555003f15dc00fc3fd003f004400fc059003f02cc00fc5ad003f018400fc643003f1fec00fc5e1003f0fec00fc7c5003f1f4400fc499003f183c00fc205003f0ef400fc3c9003f145c2e840118be200461868011979a004637e80118bda00460de80118022007e428801f8c1e007e261801f8ba2143a00dcbcf0037002400dc0a117a9003e5f581da801b2fb4006c2bd001b2f3c006c009001b1bf4006cbd7001b0014006cbd5001b0114006c5e1001b2fbc006c4d9001b05a4006cbd9001b1e5c125400b97d6002e5e7800b8012002e37e800b97ae002e002800b97da002e110800b843e002e61d800b97aa002e5ec800b80160036007800d836a00363ec800d908e003603b800d820e003604c800d87260036391800d812e00361fa800d87f600363d1800d8f4200363cb800d886e003621e800d888200362ea800d8bde0036006801b97c6006e0d7801b825a006e099801b8c8e006e19d801b812a006e0af801b8b92006e223801b824a006e4958404801f2fac0ed400b97da002e10f800b97b2002e5ea800b8442002e5e7800b8012002e37e800b97ae002e002800b836a002e04c800b8f2e0ad2004cbd700132f3c004c00500130024005c1b500172fb4005cbe500170e04005c0130017003c005c00b0037021400d400b97d6002e0ef800b802e002e5eb800b979e002e004800b800a002e277800b8fbe002e125800b87b6002e5f6800b8026002e0da800b97ca002e1c0800b86e6002e15e800b801e002e2f0800b87f6002e5f5800b804a002e014800b89b2002e5f7800b9762002e20e800b89be002e1c4800b81fe002e005801f866e007e1a3801f8c22007e180801f89a6007e09a801f87c2007e073801f8146007e045801f8506007e25d801f897a007e236801f8762007e1d5801f9702007e0c9801f88d2007e0fb801f8102007e03e821880173b7c005cbd700172f3c005c00900170014005c4ef00171f6c005c24b00170f6c005c5b100173b1c005cbd500172fb4005c013001706d4005cbe500170e04005c37300170af4005c00f00171784005c7d100171f14005c3fb00173cf4005c1b900170e24005c0ff00170094005c02900171364005cbef00172ec4005c43d0017068c005c67300173f24005cbe300172fac005c41d0017429c005d0d700174314005c185001714c4005c4df0017110c005c4e100173904005d05500173624005cbe100170444005c1990017191c005c63f0017190c005c805001700b4005cdbf001700dc005c00b003f0d2c00fc98d003f07ec00fc04d003f166400fd09d003f426c00fc25d003f11d400fc1c9003f118c00fc461003f059c00fc3d7003f07b400fc135003f050400fc18b0da5002e783800b9dbe002e739800b9c82002e6c4800b89ca002e067800b814a002e05b800b8346002e718800b9c92002e6df800b82ca002e256800b9d9e002e29a800b8aaa) (ReplayFast.packedGroup 6 0x76c5f5400f801a003a00ccbd10033369400ccda3003311cc00cc61d01d10006272800180f6000609f80019cce000608280019da6000629c80018aae00062b380019c62000672480019cc6000625680019d9e000629a80018aaa00061fe80019f1a000601e80019dae00062a080018ad200060648001804e00062b680018aa200067c880018aee00060058001800200660688019803200961f7804080471fec088401f97a2007e5e7801f979a007e30c801f8b6e007e00f845080371abc00dc43b003716cc00dc1550035007e21d801f8b66007e0ac801b82f21902008c41d038d003e0d484c4801b1e142fe400b9f220332004c1610013060c2d64007813a001e4238007991e1782002c0ad000b0014003cbeb03bd00165e780058012001602280059b1200165e7800589c200162728005801a001679e800580160016862800597d6001600480058dfa00165eb8005800a001e86b800797da001e5f780078036001e0b5800797aa001e7398007803e001e2208007886e001e21e800797c6001e7e480078046001e5ec80079e0e001e0678007814a001e05b8007804a001e72080078346001e09f80079c62001e0a180079c92001e26480079cd2001e08280079db2001e2b680078aa2001e003800f8be2003e24f800f882e003e0ed800f81c6003e186800f8b9e003e147800f9d8e003e399800f9dbe003e3ef800f9da6003e1cb800f8a82003e29c800f9cc6003e2b4800f8aae003e256800f8192003e2b3800f9d9e003e7c8800f8a6a003e2bb800f8aaa003e1fe800f801e004600880298bc200a61fd80298f8a00a63e880298f4200a60158029a0a600a602c8029816600a62d6802980c200a632380298c8600a63078029812a00a61028029879200a61d3802981b200a62618029805200b6034821080572f34015c44100572f8c015c44300572f5c015cbcf00570014015ca23005728c4015ca2b0057111c015c4b5005702cc015c5ad00570184015c6470057190c015c8050057183c015c48100570d14015c32500570ccc015c1ff00572214015c6ab00572f84015c06d0061004679e80118046004678380119ce600466c48011979e0046270801189ca00465ec8011819e00460528011816e004601280119c82004609f8011828600465f680118036004600f8011886e004621e80118346004671880119c9200467348011820a004676c801197ae00460028011801200465f58011800e00465ea8011801a00460ed80119dbe00462a080118ad200460648011899200462b680118aa2004676380119da6004629c80118aae00462b380119f2200462bb8011882e00463998011872e00467318011895a004676780118a6a00462aa801187fa00467c680119f56004600080118be200462e780118fbe004624f8011a18a004686b801182d600465f780118016004637e801190a200460e180118ff6004610a8011a0a600460888090801f2f5c007cbcf001f2f54007cbed001f001c007c005001f17c4007c5cf001f0094007c0e3001f2fac007c49f001f008c007cbd9001f007c007c441001f2f8c007c43d001f0034007c00b001f0024007c6fd001f17b4007c1c30021001e73980079b12001e5e7800789c2001e27280078046001e5ec8007819e001e0528007816e001e01280079c82001e09f80078286001e5f680078036001e00f8007886e001e21e80078346001e71880079c92001e7348007820a001e76c80079e0e001e22080079f92001e5f180078886001e5f5800797ae001e5ea8007883a001e8628007a1ae001e0b5800797de001e00680079e7a001e00580078012001e37e8007800a001e1b98007801e001e2338007829a001e1c080079dbe001e82980078a82001e2b480078192001e003802b90a200ae128802b8bc200ae3e2802b8fa200ae015802d895600b6254802d808e00b62a1802d8a7e00b60bf802d894200b6027802da08200b6249802d83a200b6763802d810e00b6182802d842200b66df802d80ca00b6034802d8bce00b6366802d8c1e00b625a802d835a00b602b80c480572f54015cbcf00570024015c6fd00572f5c015c00b00570034015c01b00572fac015c41d00572fb4015c01f005710dc015c43d0057008c015cbef00572f64015c4670057001c015c85100571784015c7d100571f14015c25100573cf4015cf07005739cc015cd8900571384015c4e50057033c015c0a5005702dc015c02500573904015c13f0057050c015c1a3005738c4015ce49005739a4015c10500573b64015c00f00573b7c015c541005715a4015c0c900570dcc015c3810057414c015c14d00571324015c56d00571544015c44100573f24015cbe300574314015d0d7005705ac015c0050057134c015c149005702cc015c319005716b4015c06100573b1c015c64300573b4c015c205005714e4015c5570057159c015cf91005715dc015c029005702e4015c04f0057398c015c4ad00573b3c015c53500571554015c3fd00570f24015c3a700570364015c1d100570844015c065005701a430740298fa200a63e28029888200a65f18029887a00a6221802997de00a60a28029831a00a63558029860a00a60ff80298b9a00a64f78029880a00a62eb8029805200ae25a802b8b6200ae2408324800f2fbc003cbeb000f0404003c00700c50096011802597b2))) (q (q (ReplayFast.packedGroup 6 0x60188001801200061c380019ce600062db8001979a000609c80018002007e342801f931e06aa000c5d90003174c000cec70003009c000c54b00031544000d05300033624000cbcf00031384000c4e5000301ec000cbd7000316b4000c5b30003042c000c7fb00032024000c413000302f4000c4ef000338a4000c72300031ccc000ce31000302a4000ce4100030e5c000ce490003050c000ce670003000400fce63003f3b5c00fc105003f13fc00fc92f003f12b400fc541003f3b4c00fc5cd003f3b3c00fc569003f14e400fc14f003f14d400fc0c9003f155c00fcfb3003f155400fcf8f003f159c0dd401783be2faa009cbcf00270014009cbd100271bb4009c00b00272fac009c0110027005c009cbe500270cb4009cbe30027004c00fc393003f13bc00fcbd7003f038c00fc003003f2fb400fc327003f007c017cbd9005f0304017cbef005f0fe4017c0ed005f1784017c02f00671fec019c3d9031d007e1258bd6802f002c00bc011002f2f5c00bcbcf002f038c00bc393002f001400bcbd1002f1bb400bc003002f005c00fc5b7003f179c00fcbe3003f2fb400fc327003f00c400fc24b17b1005e0a680178016005e00880178726005e2d8801797ae005e0718017800a005e5e880178006005e5f68017864e005e06a801787ea005e627801784962f62009c00b00272fac009c41d00270044009cbcf00270e4c009cbd70027038c009c00500272f44009c6ed0027000c009cbcd0027177c009c3770027007c009c14d002716a4009cbe10027004c00bcbe5002f091400bc301002f0d1c00bc5e1002f0f8400bc121002f2fb400bc32707e9004e5e780138022004e1c9801389de004e002801397a2004e37680138bbe004e2288013825e004e1bb8013833a004e2d8801382b6004e0f28013930a1a02008cbcf00230014008cbd10023186c5eb400b97d6002e2b78bec8007000c005c1e317d500260a68009871a167a001c03d00072f3c001c00500072f44001c00300130024005c00b00232f94008c98f00232f84008c2f900232f8c008c32d0023186c5eb400b979e002e001800b8012002e002800b97a2002e01e800b8602002e17d800b97c2002e5f1800b97ae002e641800b930e002e4c6800b8bce002e30d800b894e10ea004cbd7001300f4004c00500132f44004cbcf0013186c004c5ad0013000c004c30500131f14004c7d10013191c004c63b00130044004cbe300130bec004cbe500130024005c00b002726f42d7401197a200462f3867e801721dc005c08500170014005cbd100172f3c005c61b00172fb4005c03d00171f24005c0610017000c005c30500171f4c005c7c500171f44005c3fb00170cb4005c04500172f8c005cbef00172fac005c2fb00170be4005cc5d00171074005cbe100170d0c005c5fb00172f34005c3f90017066c005c009001726f4005c307001701e4005c7a100171e64005c417001705a4005c13900170fd4005c4f100170b1c005c06d006500262d68009979e002631d80098c8e00262d98009821600265e880098d0200262538009936200262e98009826e1732001c7d30007000c004cbeb00130024005c011001711045f6400997d600262b78bec80070024001c7c900070014001cbd1000700f4001c03f00072f8c001cbcf00072f5c001c61b0007109c001c01b0007015c001cec700073904001cdbd00073624001c9c9000726d4001c0bb00071394001c07b000704fc001c7d300072704001cbe500072fb4001c5750007435c001d05500070534001c5e700073f24001d0a700070fec001cbeb00074314001c41d0007076c001c1df0007183c001c0110007124c001cedf00073cf4001c437000710f4001c109000703d4001ce7300070cec001c6810007068c001c17300073964001c6ab0007050c001c11100070d2c001ce3100070924001ce6700073b5c001cbe100073e64001c3e100070abc001c2b100073924001cbd900073c1c001c10500071504001c09f0007398c001ced3000715a4001c4ad000714e4001c0c900073b3c001c557000714d4001c56700071554001c00b00070ff4001cf8d000700dc001cfc30007032c001c01300071cc4001c73300072f34001c01d000709cc001c003002f0fbc00bc001002f05ac00bc5490075004e5f280138696004e5f580138aea004e009801787ce005e269801782c6005e08d801780ba2042004c00500132f44004c03d001300fc004cbe300132f3c004cbd70013186c004c4270013006c004c05700131f4c004c9c100132f94004cbed001315d4004c9b500132724004c14d00130fec004c39300130644004c0e3001313bc004c1c70013124c004c12f001310dc004c43d00130544004c1f90013002400bcbeb002f005c020c33b00831a04020c11100830d2c020cbe100830f5c020c3e100830abc020c2b10083134c020c05b0083022c020c0f30083046c020c283008314a4020c4bb008312f4020c28b00830ec4020c271008302341d5403f800a00fe5e8803f97c600fe2f3803f979e00fe1838bd6807b00f401fcbcf007f0014251403d83c62faa01dc1850077031c29840379f4e00de7d280378cea3e1a001c3a30007000c5f7403186fa00c60188644806b053401ac32b0063313c1fa402d977600b65d9816a805711042824029810a00a622183f4804b) (ReplayFast.packedGroup 4 0x2e272800b97b2002e0fc800b80f6002e075800b872e002e00c800b841e002e052800b9ce6002e007800b8072002e2f2800b95de05aa004c1df17d5001e011824c800317dc000c00500032f44000c001000f2f94003c00b000f2fac003c41d000f0044003cbcf000f1bb4003cbed000f0ca4003d0d7000f4154003c013000f3b1c003cbd7000f4314003cdbd000f3624003c003000f3cf4003c3b5000f0054003c5e1000f2fbc003c851000f0094003c3a3000f3b7c003c4e1000f0264003c2bd000f1394003cbd9000f3c1c003c3f5000f00a4003ce73000f01ec003c327000f1a4c003c441000f10f4003c02b000f0084003c25f000f17e4003c5e5000f1ccc003ce41000f2f8c003cfc9000f16dc003c451000f0074003cbcd000f0034003c397000f2724003c9b5000f006c003c0f7000f1a04003c057000f320c003c039000f1a14003cbe1000f05ac003c301000f122c003c2af000f183c003c273000f01ac354400197ae0006005800197d6000620e8001802200068628001979e0006002800197a2000637680019b7a00060018001865a00065f180019f9600065f68001a1ae00062208001802e000679e8001876a00062f08001805a00060038001857a00064258001909a0006012800197b20006783800187ea000676f8001806a)) (q (ReplayFast.packedGroup 3 0x6aa003cbcf000f0044003c001000f17c4003c5cf000f0014003cbd1000f1bb4003c003000f0024003c5e1000f001c005c7fb0b59001e5f28007979e001e0018007800a001e5e880078dda001e0048007802a001e5f780078746001e2f0800790a2001e1da80079e7a001e000800797d6001e5f68007893a001e24f8007a1ae001e82a80078be2001e1868007979a001e12b80079c82001e5eb8007883a001e008800781e2001e39980078b9e001e7638007a18a001e6de80079b12001e3428007800e002e07e800b97c6002e7e4800b9dbe002e213800b8bce002e270800b8132002e3ef800b857a002e337800b87ba) (ReplayFast.packedGroup 2 0x4001c1df17d500065ed800197aa0006000800383c62faa000c00300032f3c000c00500032f44000c6ed00032fac000c41d00030044000c001000f17c4003c5cf000f0c34003cbcd000f001c004c32d00132f8c004c0090017077c005c7fb0bc100265e780098b5a002608880098d0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1100000000000000118000000000000000020000000000000210120000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000000000000118000000000000000020000000000000210120000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1100000000000000118000000000000000020000000000000210120000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [41, 44, 52, 57, 113, 183, 184, 188, 248, 252] 0x1100000000000000118000000000000000020000000000000210120000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
