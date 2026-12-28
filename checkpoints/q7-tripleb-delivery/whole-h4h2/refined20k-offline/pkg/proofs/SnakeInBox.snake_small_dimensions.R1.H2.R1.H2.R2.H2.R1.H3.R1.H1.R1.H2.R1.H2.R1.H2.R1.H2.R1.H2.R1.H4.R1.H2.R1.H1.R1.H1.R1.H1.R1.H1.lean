import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153ea028e)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c29813) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x109159) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10d1c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c8e8)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xee1642b817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15d6b3294)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1642a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13625449883) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1887092ac)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x104a07) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14f86e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x149862)) (leaf 0x17a2c4568ab)) (.fork (leaf 0xaa14c22815) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x181efc2a8)) (leaf 0x1e62d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x168eca29a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c632c61883)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10216d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ea1b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x151872)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10f1c5)) (.fork (leaf 0xd219c32849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1181d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1566a5290)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1a61cc2d853) (leaf 0x73066))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437831) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e6f52a6)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3584)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c29817) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023c4778b1)) (.fork (leaf 0x110197) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee2e45b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15e6b5568)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1a625c49883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43a85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x150870)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 49 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15aeae292)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1742c855) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda19431845) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x14e86c)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x161ebc576)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215c29817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2bd)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f879) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0x1da1b43584d) (leaf 0x12781e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1776e75cc)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0xe619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x5702e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148860)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe616c29843) (leaf 0x6d05a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1538f6)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61742d853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2582)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4b817) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(filled h 44 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4566)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15787e)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61ec35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16fed829e)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc5a899)) (.fork (leaf 0x10218428821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 49 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x159eac292)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1aa15429815) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1558fa)) (leaf 0x1762dc59893)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1696cb29a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x103133) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15226444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1161a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb296)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xbe1642b853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2b9)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x176ee62a2)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 56 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1576a7290)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xea1742a853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1762ac4d83b)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1548f8)) (leaf 0x1762d459833)) (.fork (leaf 0xf616c2984b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x165ec4586)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18ff1862e)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1736df2a0)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822e45b899)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfe1bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14a864)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea1642a815) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16c6d129c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21642b855) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101e9)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x63e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1528f4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x10716f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1546a128e)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x6a054))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235462895)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba16c2984b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1111c7)) (.fork (leaf 0x1d21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x164ec2298)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023045e8b9)) (.fork (leaf 0xde1a433863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2781f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x188f0a2ac)) (leaf 0x1722d4598a5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14f8ee)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc7c881)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1498e2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xea15429815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15587a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x168eca592)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x101133) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x10716d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 52 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x160eba296)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1518f2)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x106a0b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x156ea6290)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xb215429815) (leaf 0x79072))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61cc35863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x154878)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x165ec4298)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102175) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x117197) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15eeb6294)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x18c7112ae)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1508f0)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ca33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15b6af292)) (leaf 0x1622b45282d)) (.fork (leaf 0x1aa1642a845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc29833) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x185703604)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x14e8ec)) (leaf 0x1622bc56891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10aa13) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1e9)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1626bd296)) (leaf 0x1de2c45782f)) (.fork (leaf 0xbe1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2bf)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12789e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x152874)) (leaf 0x1121b1)) (.fork (leaf 0xf21642a819) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d21c434867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1488e0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe616c29813) (leaf 0x72064))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe61ac31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf61742d84b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1656c3298)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee15c29817) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4778e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5294)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1578fe)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1706d929e)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 49 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15a6ad292)) (leaf 0x17a2b45582d)) (.fork (leaf 0xea1742c855) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1a432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16224446889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x184f022aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16629451883) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb594)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x108133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33827) (leaf 0x121892))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x161ebc296)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2bb)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f87d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e72a2)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(start h 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x157ea8290)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x107163) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14224447889) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1816fb2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14d86a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14b866)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b3)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x173ee02a0)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10f1d3)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14a8e4)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x102a03) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16ced229c)) (leaf 0x1622bc56831)) (.fork (leaf 0xb215c2a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1111e9)) (.fork (leaf 0x19623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14c868)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043e841) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a6ed2a4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x102159) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x6604c)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5e08d81888593321c24942c78ffa2c2a156cbcd14da2c32154c9e90309083e1078bf8854f124460242a5892a3012151cbf7104e32ec41242a18a7a31c429f42819d520a04755429f87c6126214ec967170a2a0a136c26d18050a6634e8c0b14da2c2a14bc3bd18010a560cc867e85270b9415e408981121cd46014291831e223c3d2879e851f302c4478b8916dd0a360c787a50ff21e7a143c46308be061a13bc20917f109d648c891b182d09c653a8a77030909be605888f198a061453a8b7684d728bc135426d82aa283c135ca330311099e5fc8855196e213a099c1310266061a0aacc0314160554507426397fe2fcc13184b303060c6c1c3426587de0fac0c1426397e612cc12fc083020509661e183c9030d095e85690bc83af075c786425583ae3c2a129c1d71e1109460eb8f068223044470e424f8222386a126c1111c31092e0888e168493044470a41a7834e383a123c1a71c19090e0d38e0a847b069c704423b834e381a0d6c1ad1be108e60d68dee846706b46f64229835a37aa108c1ad1bd1080e0e88d8c840307446c541ff83a236220fec1d11b0d07ee0608d6a8397072c6ad41f9839635620e6c1cd1a9907560e68d4a836b34f40ea81b51a5d07de0ea8d2a81572fbc05541f5895a30120f9c32b12da301a0f8cbf5014a134c09141ef87f6060a0f6c7bf10a507ae42b87ab10590196032818283d3049c5fa41e79e423c8c0ecc3491801075e78080011e05074e6f987b31be9073e47088e311ca239c0c489d113aa305a0e4c4b1092d071e1028bf8804b2fd40918025025106e659a8bf900a630020d9ca7914f60612054c74501522ff20d6cde5031e379a0d3ce031c0a06060c087cd181106065fc818117fa1f3c604419f9be631446fa419d9c3e388408fc1b3037e2fdc3fa8bf8822338440c98e12818736e40888dba8017002c6e58db91b76047c00581c103a2372c0618d7d1b1a367c0058dcd1b5236ca08fcd911892364a061cdbb1b7235cc61d8d748017075c06181d11b1e07046c081cf1ae2072c6b0811f033e069c0d681b9033a002c85d90b919e1002e0058cfe833b067468641b9838e345a0d6c1b91a49069e0d68d34833f067c6a2411f8392354a061c1d1038203040e581cd1b4636946c88d931b1a35f46bf8d731aea35b46ad8d4d023e06d40d38d2d1a5e34a468e80c31a35047e69e8d371a72047c0e941d79b5236da0eac1d51a32062c68d41d5834e34720e9c76d17e907466c181911b09070606081cf1add03060e881d3038206d40d38d3f1a8234e46968d2f1a5234740608d1a83a707346a741d1839635720e7c1cf039a07246a841cf8396357a0e6cd47000635220e5cd55031a355a0e4c19f0382350a0cfc1ad033e34ca0d6c1b9035a348a0dcc1c7037234520e3c1c7039242e485b8cee8393002c67e41c7833a342a0e0c19f036a34c20cfc1ad033e34820d6c1b9035a344a0dcc1b9038242dc85a8cec8383002c67d41b9833a34220dac19f034e347a0cfc1ad033e34420d6c1ad036a42d48598cea836b002c67c41ad833a341a0d3c19f1a1e069c0d690b1215e339a0d6c00b19e9069e0ce8d02833f067c0d390b3216233a20d3c00b19ed067e682819d97de3402005cbeb19e500260048ca30015066e0048ca1001506660048c9f0015065e0048c9d001506560048c8f0015001e0048c6d001500160028c27000d064e0028c25000d06460028c23000d000e0028c21000d00060008c1f0005063e0008c1d000506360008c1b0005062e0008c19000506265f88bed1825061e5f78beb182106165f68bf1181d060e5f58bef181905fe5eb800a82fb2ef4005417b9776002a0bbcbb9001505d65a5800a82e32d1c005416394aa002a0afca53001505764cc800682b7265c0034159932a001a0abc993000d05564c8800682a7263c0034151931a001a0a7c98b000d05364c480068297261c00341499296000a0a2c9490005050e4a2800a827f250c005413b8fd2001a09bc7e7000d04d63f18006825f1f8400341218fba001a08ec7d9000d046e3ae800682331d5c00341178eaa001a085c751000d04263948002820f1c9400140fd8e3e001a07cc719000d03de38b800681df1c4c00340e18e22001a06dc70d000d031e3718002818b1b7c00140c38dba000a060c6db000502fe00386d9000902f600386d7000902ee00386d5000902e600386d3000902de00386d1000902d600386cf000902ce00186cd000102c600186cb000102be00186c90001027e00186c70001026600186c50001025e00186c30001024e357800881231a8c004408f89c60022046c35b0009022e1aa8004810b0d44002407f869e001203dc313000101e6188800080ef0c240044075833a0012039c19b000901be0ca800480db064c002406b83220012034c18f0009019e0af800080cb0574000406382b20002030c1570001017e061800480bb02f4002405b8176001202cc0b90009013605b8004809702d4002404781620012022c06f000901060368004807301ac002403380ce0012014c0650009009e0308004804b017c002402380ba0012010c0290001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x29dc17e4491909e2fe2247c8db17f9122e46b8bfc891322f45fd448591762fea241c8c117f5120646c8bfc88ff21445fc447d90a62fe2234c82f17ed10ae2158c0288cb00044aa4461950a301a22ecab11811116e5568c0888a72ad4604445189363012226c4991809112e24b8c04889328446014447941a300a055c0a701550c5600083148887283c601444193922ffa21fc9c717fd05860c78160885310a4601442d885a300a217c42f180510ce2198c02832b0654273443d831a01f2081c10317e504160828bf2870f0e1c5ff402b831600aa105c20b17f10e161c28bfe887714dc60344398a7e301a103c20717f1078e0f18bf683bb07745fb4071800601c20efc1df17ed07860f08bf6886f063c3cf427984f22ff213dc27b17f90e3e1c78bfe871b0e345ff438987122ffa21aca89180d10c64158bf6884f20945fb4425905a2fda211c82717ed10865458c06883b27045ff4419938a2ffa1dfc3bf18010ed61da8c00882f2dc4605441396ea302a208cb6d1815103645c8bfa87db2a04603423396ee302a0ffcb73181507365b78c0a824b04945fa412382462fd201fcbf70fe62c7c415403d807e00f45ff86f517ed033611980cd1bb2376c6e88dcf1b522fcc09c8db91b7e36b40e680d99b22364c06c8c04819b07fc6dc83ed17e636a46d681cd1b2203346c9440b88aa0a1c230845d0446089460a41db83b62fda204cc0b1752225c1ac440789620a92202cbf902e6084c1074403979e1242200ce5510be395a14ec29d180d0ffe27a8182825304a45fa41ed97f2215c0f6411d97f2099c08e885b03110ee651b8a3f182d010660083b507720cec020818687f32cd41facb0b19aa2c0a1d4c3a91a7507fe0ff8dc285e30bc484043f385e241fa1f6c1ff1b890e661cc8d66840b08146bb43eb965e2c2a1f3cc0312ce292450543e1909a2fe21efc9c317fd0f6e1ed8c0887bb300c25584b117fe259c50943dba0c22cdc83143cb9eee0f2c7bc43d79d5223a475543d39f9228d47e5408b97fe0e1c0458388879f301413284a709310f36436823703120f060028186877b3b9c0fd8ee487773adc75c8ea91d563a746348e94876f28e460b43b391a62ff21d8cc050922310c24d438b97fe0e3c615838a875f300c1438c0307c6128c21943ad87e2125a106c20d17f10eae5c18b7f182d0bae1f1849685c7267c37889c084031fe43ff818483f70b8c1758bfd127a2fd20e8c2c5056907065fc87c9067906b61dd8c00834f20344078184833f062c375412d9012200c0c2411180ce01e40c1410f97fa1f0447188d681d72fd40f48c390259030e230845d182903067bb83db1ef1002e0cf83ab0222069c0e58e01035a08040fd800b018207040e88de11b9e378c6c88da9018636446e78d6301d62fca061cd6b1afe030c6c98d911ba2373c6b98d75021e1d9c5fa40c39b1a35ec6c58da11b66030c6e341fb83f6366c6d48db0840336a41008db31b92002c6f143ab833a38aa0cfce3f1c7a0eac716819f1c5d0eae0e58dfd048e093c11cc19d1c51072e11c83ab03fe37240e582011b690eae6ef81ff1b8636e46dd8ddd1ba231346e741ff839636a46d841cd836a365a0e5c1b503f636720dac1ff07560eb40e581cd075206d21d6c3991ad10eae1028d78875330041d583a917ea34e43818d3687572fe469c80571a6d0ea669b80551a710e8e77980071de90e8679780051e610e7e6008f3d180a0ddc79f42ff9ff20bfc7fd439b873e0e6c603905b165241621cfcbff073e0e6c60390591656416a1cfcbf720b2172c82d439ba0b20cfc82d42f185e241f41a7907a85e3301c1788c0a840742740cd909e8013429400490a6840307ec6d08203040a07046be41fb84020e6c1cc81fa873708146bd43999ac62fec6b2808917e509ce1398bfc872b2fec5c382098f6222e2102cd73014e35d2034cbf9040a01a4104438398162e1c4418b7487031efc428437f948e291460b437d97822c74582437b917e2fea1bcc7b1117d0d9e81f858920810d8e601836119b228421b0ca0918050d7e45b8bfa823b2fe419e811d109d0d7604e818686b73f247e5830d1482300a1accc0b16da33645ba41ef87ee07ba13ec27d17f90d5e5828cbf16190d566058ba714da2db2042c44f010a11521a9ca6314ca06121a8c82917ed0d3e5ca8bfa869b301407184cd0929033e06780d303050d2e4e789d903110d265058c02868f2a0c6034345a07e2b0c8204343947a290c0c4433f8b8e2c845ff433d90962fe202ac05518010ce6754828b1d550cd6841867121090bc683d907d05e22e2c601433390a6329c4284331933a29e4582432f98a6082a196c2a916d90cae5388a6f03090c861dc8c00863b396c738402d805a2fca095c12b17e90c665098c028627163c60a43118f4e1e7a0cbd069032e41aa187cc6305690c367e484651f950c2e81f9041158e2b240c443098312258450940a9980a12546418490814f029c0548bf4860f3e6c7d84305a00a06548034301a10e0c02093cbf505ca049a181c8dd17f906660cc90908603066484742f585ea300a17fc4d518010bf63f687c505210bee5d08b99182d0be6196896b180d0b6e16d8bfc85ef124c60242f5885e31c421842f39612339458342f1a0f6191c83e4199a116066484642e984e22db216dcba90f92234a154c9eb0551)) (q (ReplayFast.packedGroup 6 0xa522c5c919118516267d485859f7a3f422c1cbfb090a32c424441b59b5206d22a7c03d0205080e162854f17f50756101803d03a916067aa8f6a8aff39544388e568afb2fdc0d185748af72c0457d81cc8af3300c043846305e9086e72a821b1cad15de7e484751f9515d65fb818709fa15ce01a85188aa72fe43df8453026e11f229dd023206910c62a98bf886a30d4421841c185960b1429d40e197f207043e480e08ae339544368e568adf39fc743456d83b211622abc2010aad15a653c856886873f241a18fca822f046c08b84428ad72c7c582437b97f61eac48c837a82330c6408c83488ad3256c232456785960b145fb8b1f03d515961ba83710305158e11f82410305158616281a3056d157e72a88651cad157678782f91e2112d67f684b51fdd156e78781f31e21156675488f91d550a766038a61162e1ebc14e45578f4210da2aac1ff19ca105a2a9c7c9166a0704070c0e108f9151e47085468aa325842208159063110fe652843e8a472ff447185228a9f1ec45fb4379858a2fdc165837917f515360448102828337446e78141028e061a2a5c437030904d609a837a8a932fd417281228a8f239c60b45459f823f522a1cf0f06523c422a0c1bd056514fe028850085ef129c17b40f7884603dc212453d84022c1201fc03f06a332c41a8453b97ee1bcc58f885b06a114e647281888a6f30142258c7d05ed14d67438e9c8a672ffc3798b1f0a630f7c66684188a5f2394240452d8566316c15c419f8dde067a295c13b0242123a184cbff162e09b64b380f9883a03e4220426b980609b4135873306111126135818912c21122294c5d70b59149e16182d3057114965fa80e305be048a1a7cb97069e300a284c40d022e0dea181cc070a0a142206ac30317f9034606880d503050ca60f983291805148e3e0848e8a3f2c4c586451997ee077462781e28a2f300c192845f086514565fb808b09fa0772287c1c3038a07ba286ca7d1815142e1c48c6f071914266038421086a258c3d7818882af10d40ab83468a0f2574232443998061ccc244811b08850c0e39b88e5060632e4240422380ea10e210ec21d04460a1a282cabf15820622281cbfd04f630f413e432f97f20cbc13b43ff89e60ffa27fcc0309fe13f404382f48a0300bc06a81a5005513fe1098217050d13f61098217030d13ee5ff83270b8a0e1a1a7c34f0c8e301a27ccc0b170a29840e644b5896a292460144f794d229ac0c244f191062fea0f9c1f312d22ffa277cfd51fae0c347de8f9f1f5113b67d28fbe89d73df47c944e99ea23d9a11ecf511ed907f60fe823c89cf3abc76144e59d5e3b22271ce831d310f367418e9e84930924738419d833a39321d1ce331c990e860ce8e46873f38cc723439b87320e8c762439985e20e8475842f184ae0e7c74d425784ae0e6c742425784920e6473942498476092472e423b833a08ec724419d8422067471a425590ca08bc1e6419b9236066c5238b2d17222f620fbc69f0ba106d60da8dbf03ee095c6eb4211836a084412a8dc0832f065c17843a987520bc2270d03d2099137e81d904c89bb40f482544dba076412a26cd01b2059135e80d902a89ab3fa412844d19f8e3f6a267cfc51fb5132e7e38fd8898f3f147ec44c39f363eca260cf731f1112fe7ba8f8a897b079c7ae41d79d9e075a25dced103ad12e67538eba896f3a9475d44ad9d4e3af2254ce791d1d002e0058e68894b002c73341b5894a06d46cc44a59b2a36ba004d0950011093e8498008848f425484c4239a1264262066c0cd1ca107e60668e4e801703340058e52839707e471b40cd894a08e41278247019a072c6ff44a583f238ea1f9c1f91c71002684b8008833342240cc42f1a0ee0bc21ded07507e5065e82b8196875341540cb4253a0a6094a182d05104a509467fb8250849b3fd412642ff9fe60c1417f8ffe860b0c1480541e79e3e079a125cf1d0495090e78c8242847b3c5411e41d79dc6075a114cee10451081676e820483fb3b640fe43a39d5a0e8674b839f9d020e6e73783999cb20926722823b833a38c2108cdd503ed067612b819d049208ec6fb8dd3042106760ce8e2284af36f412acd951b55075669481d48407349c0ea400984aa002410190a280130024855425584ae095410190a084ab00248544197832e419c1cd905e832f065c837425384a641941cd905c84a7065c836425184a20bfc8014251860a403a126c24d05fe4002126c3052019079e126825103ce3cb2128c3a11e7509361cf8f488497092c12681e71e5509361d08f3884970e7c7a342438486092c0f38f2884970e8479b4243873e3d1211ec23d0486079c793424387423cd211ec39f1e85075e0eb823d077a3bc211ec3a31dfd08a612a8229077a3bba114c3a31df908161298205077a3bb2102c3a31df507f612881fd077a3baa0fec3a31df107e60fc824d019a37ec12141f9833a389a0fbc1f7049608f41148df883ef067471241d583fa08141cc81f903aa07dc1d4449f8f6a2fea24dcfef03ea3fb21dbcfc91f960d6c1db43dd894e0f721c0cbf910ae0e0224cc19b17822f62188c0e3047e0b7c34b81c3057d063e0c7831080fb0634051807c87d3063404183e900f90a6634b829883d707ac5fb449798162e1c5348b6e892b0ad462e82b889272fec4608ca9117d0a861508c0685fb) (ReplayFast.packedGroup 6 0x332411944d98ec21d8c0d944d7980a0fdc30142f99eee3de41e589d717fd094612882f88487094426b4205840a090a0fcc1f91cc512d60668e6485f30be426c424b85f240a20f3c24b096a079c7af462b84963d6a2fbc24b1eb109367f3824c81d3039c0744553861a300c1a1886b10ce0eda230cc09166a17dc5fc42d188c20b445f9446197ee24745fd40e581ca1d945fa4353816e1182058c0b106a513e62a98c08887310e45fd42cb8d3a13e2101c2c50596080c2124629980a13141b2844c88470b141658203084516862d08c0a8ad326742b44627898a3002111cc0702ca088a171c2e317fd0a36059828c8007164c00145ff8bfe300a312c24101ce0fec03e45318a622ffa285c50b17fd0e8e1cc83a28c472e9c11946219116073230fc96717fd18767f2824c851f302c53d828e88c31184603405180a200aa2d4cc0b13ba2e2444185a881d303a40c144618a0a1ebc230461b8f5210da2e7c5cf14da302a13ecbfd05ba05e413e46198b4e06222aac555181510f6073843c851b02bc04c887f051904a65fa8129185e04aa1f9c3f309ad0f561ea83d91829185e11d8249063a086c720405780ae1c0c5fc460f9fa20bfe3078fe105fd049e5fa8053024d167e42d859e8c2b24b44884613826e0622308c01d003605045f9430b861630221eccf7707b23de21a9c35312be11921eacf791eee0f5460043d987b230020f1cbf703c630b40f0434f869e2fea2e9cbf505be04a22d7c1ab035e060a2b6cb35025a2c0a1bbc3771801023604681868aa32ff474983d706733a7475941d397e636a40e9428186720a0460a43bb9d720eec7498e9c86cf2fec5c4873306bd0aee15d8c41056506b660081ad18e60c82067c183019e00aa189d03f20820d9c18944d59d521814755423597ee0b140ee4231846208d460a4085810a1ecc5fb40038b2230240c38ac70005127e8238fe5206e0934216c2f9204d0ca66018325085904960918c3f024907ce19481f317fd10b66018433186a10b2220c9790ad90ece49683b2811302245f943f191162e245bc439597121032001c003031105ae5fd888b072902160b5849f180d009626a8025010a061a0accc05094e0fc429b40f9888203e40ac8188848b174c1228bfc8a532ea420844d597ea04c404d812880b3040c02c8104893716bc294423787c6035c2628550845f395472b822f046e061a1f4c4d3014a113a037c1db00de0772174c0a307d1015e02b8c008423302c5d482e883a706d410881391b71072e0e98e4317f22fdc717821b0396392c72f43f38936135217fc49b05fd0e660e983f283fb12d40fe4243896a090a0eac1d303aa0e64764424b896a092a25ec4b5097907e60e981f88a87074c0e5419d83aa074c0ce40cd83a60332178c1d303aa0bc21d0c1d503a60e821cdc1d303aa0e6a254c1d503a60e64761424983a60754124423b83a6075411d421183a6075410841b583a607540da425783a6075412b8e9e87b7002c25443a987b60ea20cbc3db032d094e1ed8252860b0f6c18244d98a86136226bc54309ad093624d824c84a3126c7f582508c1f150c80b42f98a8640620f9c1f305f2300a019c1db00660782306c1b70376060a305c2bb18960af20e2cc03030a17f44ad83488387070c0e281828c13222c4418bfd05ba178462582ba8c0f0eec73e8e868c0b23f447c81888c0713141534195832a3052300c92f100e24422ffc447199a110a2fec9e313ca06122d0cba9170a16822fdcc0307c60a1c17a45f997fe0f2401b838c811302245fd45f38d3a2f2c24a45f186d60dbc0c142eb980a129c17545ef97fa2ea43e4848e8bdb300c25382f481b303645f9458998063e8418685888bd706f416e82ba8bd307540e9823b063a09242008e428bc70f141e38c148bc3220c4458bfd048a0b7415e45df9ec630047c28f870bb70f2c7b58f4b1ea90a7e60284a7053d17662a1849b203e3d8c6008f571ed63e1c7cc8fad1f823f547f2824d2032409c2709023202e0bfc7f08fd11f7a3ea47cb85d79f023e0c1e58f4b09d113861ed90390b3a13840cb83050bab06641de83010b8d174e4428bfa8ba32c7c29e45cf8d3a0d622e4cc0508a214dc1b880d086db30141b685c189560b2616482a48abb2c5c58644a5922a2fea005c1d3094a1574720855b0b82002a2aec1f90015156e10d8e2c8a874044286901283a737cc2a18df31bea156c0e98bfa8ab705ac5fb4543980e127c6fa41d583aa2fca25ac55b1806150c2ae8bfe89372fcc24d84b517fd171e84d80088b83072c06644498892300a2dfc0c905ca15820e0c2c503821fcc5fb4415880238ba207c2cb0406103217bcc0501ae0bda021c415081e040a016c043005a00aa2ddc1bd037e2c122d8c5790a2e061a09ccdd10272373a2d3c5a708a51546253849c8657300c2a88bfe807f1fcc01f428d830a0cac3e3828c85ef0bdc60245a998162eac2aa452f97fa1cdc297449996520cfc60343df963612620a9c3df02a61072244cbf70fe607aa097c40d025e12221f0cbf910ae1efc1f045a782a2116a2d2cc0506e6168e26283b088d311a45fe45a194b6105a234cba90a4510fe21f844087a30f440c341eb97ee215c3d581eb194a11a22a0c2dd0a81167e42b81888b3b412481790348b37256423242279caa089c72b45978802390c1cf458f8c86))) (q (q (ReplayFast.packedGroup 6 0x43e655810e8e13064c06045c18b822fd2383c3d71d291c1658b86608e07001432346c1824a2fd2357c6c117e90a167548eab050a1aba092c0a505da049237dce951d6616e437d84d485133aa475584d505120a141e046fd9d523aac144828504b1092e12590368df715c418e46f99c5e2fdc5fc8e430436177a37bcbf7058a1a220e8c0d703a11bd67b586da8de70ddc2d18c008ddf3f247e586ed88d611cc60a468997ee00ec34446eb87c6030c22c46e983661b9e09683f48dcb3b2c11446bb97fe00ec35d46e38caa0236022808c8dc3397c3524385870a0e1a36fc2df05791b7612a8e568db73e0435446d998162e2444881cc8b830bb40f8439786ca17021c2c3970709177e1cf831c8b47168c602437786ee30122ebcfc91f961ab4239846b046113be80f85df0d463eb47da8fc109a20fcc8178c090bae17643548fc91f9615dc2778a4300051b5e5848cc116191b5658b8a590d86330458445918b224102369c31d1d111b4618e84e28d9f0f8c143835c8d9b131460044098812302a365cf571ed509767c086a91f51096e12d825d089d164e07085928d93395472b822f03221922277cfb51f5e13ba1aec45908aa0cec1ae46c79d8e0812362c31d1d123a72035c0a500d513be7e084d109de0fcc30e84db085a40dc82383050ba90e3e1c78bfe862b0d0418a46c394b215721c7c38f185a0e3230cc3e516190e6e1cd81fc8b2713e430c40dd81ba028409145918b22164c0c342c98592301221bc7a30f7610da360c0a502491afe1e58f4a89d732a413543f194da2f2c5d383f0829f13a4275414b829e052c18c458397f61ccc08b85828d7b28cc2ff46bb97fe12ac1c346b9824a2fd2310cc0b17121882104cbfb1726082233fcea90cfe3aaa35bc43903111ad621c86b48703329c1c0459b92ea166a35ac155031104760f68bf903121bfc08e46b3898e0fca33dce4117f20e8433d46b187e6136a357c67f030d1ab62bb81870d573f242378fca8cf70c7420a80d88baf3d8c6008f571ed6175a324c86510da062230bcea91d65180e57c8aff039915560f782a6877b18c430142d591062ea42aa41c5911e22440e242c185820b5415b4301877a0c022e3c53d18110cd619a85c681b319ec06c861689c30cd427045d9866a19242ec45e98cf603642f444eb8c9213aa0eac0d90cf60752261c64909850c1e3248306833b03640ce42f181b219ec17843a181b20e821cdc0d90cf60e6a254c0d90cf612a2124c0d90cf6092211dc0d9047506d606c81b4863b19ec18e42578cf6036412b43db8cf60f6a005c67b001639e47484199866a0662180c33506011aa63248f968d4f19ec73b46a58cf639d2351c6491f311a8626680e3054d14e647185388d3f059c0b0416f82de05822eac335032e175234ccb190ffa2c1234ac7a90c5d1a4e33d80d907420c742ad824887f329b41fc44e589ca081219ec18106791a465fb803b0d15102653684088d1f302c5c386208d172fdc0b386898b8a076a343cb1714c22c12341c6f303111a065ff85c507090cd619a8c0921062ecc8424335866a2ff21ddcea3077514f66058bcb14da104a10ec21d0a7a030a09ac13b026919fe474828917f919f640581a917f119ee73582451cd9181e5fe8e951d42181a33cc039030d19de34e82328ceb10b481b4673900e0fe2273c4e703f919be22b8c3d08b119b675482851d55178606b81a3058a178219cc2891cfa3aac74383388bd71a5c2f5466b980a133406582a48cd3301426680cb0899074e06c81d28ccf3a2474e85b88ccb17dc7b74663933a267c0c24421980e2c5c2104661966a29645844451980a1144625844c886f203421b465f840a3acc763465d80c609ca2e5c5cb082112d6215805d0865081625a820483fb12d40fe4229896a08a225dc4b50975075e25a81d688b730245d4845a8cb71594067434998062e241a445cb998a08ca1f2c4990b962ffa19bc3e5066e0c5232cc2dd0565174e05285d28cab1164026844e8ca7302c5c489dd082d15265fa80530a91171e7d48fc309a20fcc26d83a90332171c18083bd060a411c81b842d0c3a3f5427783d31f6915be75b83bb07ae15ba309cbf500a603aa302c60517f517ae2f58c410a8115662ac8bfa8b733ad473e84e2884b03dc309842487a316e424c8bfe800740fc8208ac9000503067bb8f7901820f42042c08517f5112605c80bd089101ae5fe82df04f201ac1394651911e22440c2434b9eee0d2c7bc459588c21654585464f8c621042326c34f0825172e19f85cb180e2c645fb44b59daa0b4476940cd896a03343258e4a819b0334731464b9caa395c7218c611c8119267c786311f19000e81f8003208111862308c00881b2fec5c3840c8a9713dc2a543ed980e1ec44b383ed19ba0d1a323c7890f1e0622322c34f0825097e5f9818301a2097a320c7610ec6061231fcc0100a613341da463d8432085460a463b961a32f4581463997f62e2444185828c6f38bc1d18bf71cbe398410d8e41073d18d606b82c5061f0c3c15b4443888617fc0fac1f517fd015e0fd82dd0901015602b805517e9116e60487c9166a116a319c1b9038d18c61fe8c0486db035c1b6453d843e089414344b9963214f2256c4b9095a3aa47558ea11d2a31a4749462f980e2e1c1a34013801e004c0f78341098a113a316cc0b039a) (ReplayFast.packedGroup 6 0x40e22380890205080e58c82028c432fe459a81ec88e711cc60340b3974e02cc662841089a33d547c28f6b0d4e1b6c7d484d08bd3302c530838283672f2c0d9856a83bf2fdc0b4821303bd173660585fd0c41151e60582a906a9110e0e9854681b317a406c8bf6870f110c0f9838683f307e472a80cd0a8638bc7168c5f1cad155e5ff84990b990466255811885e31d045fc424985e22fea0eac20503a902be0578556840b0924102400f801e1aba252c753180905ae252816a8e0f1c1c60346d78ea22fe228ac3730a29188e38b8bf28b6f16dc36b446f88de300a1f8c9dd07e1177e605841319b60732091c1fb024514fe1ba853e8b2f177c2b7432d8b2e18da059c6231815027e04f80b318162e9c196468f803e006c113451f965e147a2a0c5630a810a1e143866e8cf72c7c3f982f280cb2984376402180f20084032465d94c21a3a181cc0714b62e1c181457f80ce19721c0c3810239151e33d8546877f09640ffcc01052e30cc1df413583fe302a07bc0f702690c7634b871c844336a45f98db917ea0c742f48e551cae15fc11087028eaf222c5c384128857300c25380830855155e3dc85568e830cbc10680490e811d561068027038d073e0e78b06885f118c2174753894e19a2397cb19162e2fdc01d8bfe8d33298434c456f8ade18da046c4b5011a10ca0b5c08902d51c1e3d88b87086915ae3fe856a89a33f0c26883f309b60ea40048301060a411c81b842d0c3a0c347ea420984122fea350c6a118091bb658b83568bbf1b8420086368a8f39045fc8bf71c5a10042ef450982e608340398502872b02241ca8bfa88e71ec4317423188e608c222ecc0308c6011c217412b97ea04c409541358a1204d40c441cf99c22c120a6c14d02b6117202ec5471396073a023c05d008e1152357c60d00a115be1cc8bf91c86392c357433f9d0e181c751856e8443217c1108bf883eb29240fa41e1867e2c7c0f0451586ee0d943438bfe84af2fdc5f98bff0076016428a420583a60e6472586e11d12095c1028bfa8bab411c258c305096115265fa84cd01c6152208cca49094e0462003ca390dda290400342f185e21c1a0efc1df17ed12c62ea8726845f12c45f942279caa395c1178bf708022fe4113872e8247029c3bb81228a53302c44b85288cf31464037867889e3091432c84f117f91d4610b8049065d1d3e07485630cb11d36342868d18291cde5d4873711bd1d2616f85630a5902c633180b103091cfe39f837318090fb61f68c068a8f151c4e681ce8e7f2fec39f8c090e721d245f9474b864201fc1da47498a561ca213dc92d04f51d1e52d8c0882170fdc0854745860e131a3a0c173030d082639882088e7f2f2c605473b971209aa136c26d17fd10962128a8c87db2e4c6038b2707d91ce6605888b171207fa39ac1bd0d2e16b2397c221030d1cb66038b190e5729841a3427f84fe178a21fc43f17fd1abe2cb855b0dc10bb65fa805305da1aba2cbc3a30dc2165c35241e997ea01a40f446af97ea134c357449d898a1272394c6310b45185e73e8e870c2e2fea393cbcb181507fe0ff8ce303991c7e75982288daf0f942e2871f0dad0ece5fe8bb107651c5e01d84ab0209187e6058897175214f22f7c017002a00642ba44c39f0a130a2b0c0d70ac113be2778c068a571a5c60243158c3e1072070cc0914da0382085c371062903865fe8c0917522fe43e482db0bde0384085852a832303040c8834a8b9f12ac31445a79752173a295c4530b4e14ac0c441999ed60972004c199001104ae04d812a8ae72fdc35685d70ae51c1e272870703a91af601d871688df1ccc35e4119823203e418c423188de08c2126cfd104991c760d886348e3318ac7b747098e120d2a003c007182d185e1e68204849f1f242d342398472093a19cc3390c2d15462a886c68c8f37443238dce8e2321844318c168df706d41cf44759f0a1a9a235c1fb0c1508c623a846b04611b767a585b88d473f0c7ea45b9847a1aa47b184e886733a545fe86fb067216e2324c6dd1ca912ee72a86491cad124637f8490886f29c4443843686db301434b836c83cf12ec0f341d783ae079a25ec4bb0979091e0eb84bc833306641234239833208e2261c6a309851a9e3518fac83f307e435340cd819a1a9a114cecd04511a9673086a48ce330245d9867117f9071666281c48b07160c60146098e3a30122cac7111805037606e8bf485ab0b54605435381760d4a058c09f01610cde1228608862f0c5c19b456987ca1652254c9e30ad107f625481fc87671f1c1d94713807612ac38947039ba2373c381814087672ff43a183b283d304cc0f44667834a06840c145918b2240fa13dc87d122109ce139804b04f5081638c866683ab0754102472591ea0622275c4a704ca14da224c4eb08911c8e18e83cc895339f4254472187ca17142ca871f94b2301a2c2c5850499077e0f08c2903bd072e0e586a48c6f18dc35246a99f061aa238ec3650b451c6e5fb82c503561a4237acf550de91c663838eb28e2f12ac1c846e38236285235bcbfb02aa071409786b685170a2c1af44598dc6116238acc0507c6128e251844c872f0e5c602471384b20e4219cc31d000a0ce411742318462061a388c733148617fa387cdd11b9e1e443c982fa8e1b302c5e586208a47035429181888e171a740e68b891815)) (q (ReplayFast.packedGroup 6 0x12946004113962a0faa036c115022601b4099443d980e2c5c31743ef8b9e3012174c2e918050ca60ef813285d3117c194406b97ea014c2e0402597fa2fd405282df00d6009204acc05098a0a7c17485648103020404a83ef048210f21a9cfb50b110c0e6038b8714b60c0c0c48ccf06a511de5fe887d125a035222dc21b17f10576605888302ba168222ac6a91ec613a2070cc09166a0382221c47908ee18f2129c697046d065e0cb8253060208e434d8008887f0ddc226442f817e1812214cfc914723f2a1a6cc0506e60d32213cf6318020dec26086bf0bed10961bb83650dda2ffa058c42d016110863a9874880ff18fc03f8320882f12ac1b2866a881b13241fb82a6836306c418743e797f2390420082d687bf0cfc372425597f2068c12a41378ce21042090c137024211fa013cc05045e14da011c023004e077213ccbf301ae301204ec44309c5012e5fe809d009609e21eec25517f10f061a0807b0cdd0efe5fc850917f90e7e1bb83e50b320d5a1cac695180d0dfe74a8e9c86f712fc7b18f6e86f305a40f0433983a60e7a18cc3390d8d0b5e72586e083eb40fc1a28513180d01ae0358bfc8207300c18c81f50205098e2b284a484af300400e801f05ad06965fb825703420694131436786e60d945ff8363979629b4339436197ea13242e94105820a016433c431598162fec4418a6d02e9017e7508eb68097012c02f845482a30dcc0a84309834e198c343428787c60a1a17bcbcb0d310b5e26281ac84430e7c11042c796320b1a165cc0714b214140c48963084109d6338841284ab05cc109820e849f2fcc06b8c04816702cc605415186ee0d940a8424988c22cd43aa407380e6083a104c66300c9080e73e824883ab1c7460541d188c218ca0e4c4c50d9d06b66008365077d066e3388644831f05a421d417f873617620bec66d078213520bdc807166a2c0a0bbc3e50b662c2a0bac34f0bbd05c65f980d7180905be5ff84b3007613ea0b5c21d05e10596601864308f610a2085c31f0215058e60183e30a2d001606c8e7d09c6074c196861717f613940ea867f09aa0014113415b82ca05ba0a8c6d517fd050e72b8e551d523aac33f88fd04a904fe23081ac8277076422d411b9806021c21740fd849e3022058d03709ba1752021cc05170e1ec40ae8bff12ce29845468043048a222c448888f11062ff409d8bf30cc603f409f8bf902c602c45ff8043111622444478663170e1ec40ae896714c22a34122888317fa04ec0b18bf3027e259c5c387b114c22a340a88bf901fa05740a1815b03a20ad4168811b084902c605886f105c6108c0fa830f059216ac3308c0882c71a5c34e868682b707ec5fc89671812188433081190b560b220a1c0fd170e1ec40ae82b90a5a0b442b380d302371ccc1b3811b0bfe189c175413f911603f4448888f0cc6220c5fe824512ce2e1c3d88a61151a05742f58b090d0e17cc21186f101622a4c604413b97fe2fcc53087ff0fe6047c0588bf905ba0aec602867715323022021cb8714c20574021813b15fa073209dc7b102ba2ffc4b38b8714c2010c1bb899d133e300460282cb01fa2a3420b8c09180a2e1c54d854b0e62131416480a907cd03f606b8bf280872ffc5c38bf3031e058c0fa8a47148a010c5ff8163180a29145238b8702ba2fcc0cd89670f62298454689b102ea04ec07e814302fa01741bf8bfd027e20c421387fd0cfa0b2c31a414394c205745c381430f6224642494143982e05dc20b413b92ce1ec4546817502b605ec09d87b10e66121209dc189159e0dec1bf40438a6214cc0bf8c05170e05745f9818f0336259c3d88a61151a05f409d8043027600f40c78a6102ba1ec409f88f5028606240a8850702d60824100416b840615342064043982e2b2c0b8853903122ff4399811b0bfe0b2c5f9803d081e153c021816b072a0bdc18788150b560bca0bfc03d0f620de42a6848482f705d40ad817d02761c941bf4163970e05745ff8bf3031e066c4b387b114c22a341848315087e056c0b1813b03121ccc371416392ce2e1c3d88a61151a05740bd808917e605fc0e4816307ba30120e4c3790a9d05fe5c3817f12ce1ec45308a8d02b605740bd873303122b3c0ba8c1712ce2e1c3d88a61151a056c1bd8188833729845e281cc831f035c602417f833605fc1ef417b82ea2854461817b02c609d20aec7b1170e279431889e3180a14ac5308b190402063c1be84b916122d8c34e8bc517e6035c16b8bff12ce2a340b88c01098a05640e48309087e0b8c0ad854b02420624399836102ba162c1dc42d78c6214ac0c789e313ca298425c8c050d3a2fcc3048c0082bb2a341b1815d05ad063e4f18c050c620ddc0c78651133e30045ff84c50d05063e6028631031e1a743798bf2831f0ddc60286311802131422886ff180a278c4f2820114c2063c3318bff09562fca37fc52b1632278c4f2820114c22c2c6048aa306b11a0e22884ab17e514ae5f9852b0c621694600461597f21bfc42d826681a72fdc3418350806327740ac8c02801f034c018800e841f2fe41068c33041d081e44b861480db01b4103475d8fe61d6e5368b3516151d663f9811f0ffa2fe416e82bc8ea706bc31a471d94c21c721a8cbf70fe6167c1a84751980a132438a474183f624ac15b471d970e177a38bc21302d20792357c34f0825) (ReplayFast.packedGroup 6 0x9240e8821d09fe0e9c2d88457043e088c055855703ee02b2001c2bd052607ec6dc852f097e1c240018e7d1c96130481781f90dc20c1c2498e870dca3a74332865f09a1026e0c68bf9163e2fd41498041013504261bb829f17e5026e586811517e501065fc8bf505ca3004230804103a201842b2405785221ff462587f90ffe047c58f869d0eba2fe46008a6d05a20cdc5f983df18060f8c093818d026e06346018c010ff21ffc58f875d17f2047c1688337098a204472b88171c5a2fcc40a87fd14da084458f875d17f20b4419b8c0307c62fcc2538da91232390c6008a6d013630042628a6d209e300c7d084a707c60c3412982d1066e151c7da826303a61b841b483390da60eec00584ad1d7e1b940f38427060e131c0c08c01098a41c47b18a6d165e2ccc551817d082604245c388af07563f742288629203e39f4755805706d60dd41b88f4b07e61c8c15e81d10ac6199432f8db91d2605fa129cb0d06ee0a7a04dc663030a18ec28f8b33154605f4209814901360eaa108c2110eb208fc2b2829e84232ff45d4873d0662104a09bcbf5022a0b94149863b03a20184129412785221a743fc87ff163e1d745fc811f05a20cdc2a38a6d07be300c1f18bf3094e300426288151232246c62586850d1a198c0c2863b0a3e1184599812702be104424b8135026e08445508c07069e11745fe846502c60b740f982fb05e10cc6457848a85f70874219415f8292026a093c3ab05f6104a04dc6290832057c20e4041980213145fc8bf50a92049c31f81b905ca026c1a080410c1a01a2148c69d163e29b4582829118063004262837718960a7c5f942918d3a2c7c5368b05133e0cc45858bfb14da1a74328870b06b217f4551829088b7085c10981c8889b300c1f185b0887b13f4233846d0c790ee61dc859e836b06d437086a50c961bea217c4bf1c961a941f38e2f0df50f6e19086d31c5e100422d8e2c84cb0f6c132441786460da42568493082d10961918369095a181c20b419d897e0672206cf870d4d0dee315837a879b18ac7b843a38bee0dea114ceb504510e6675a86c683f307e4745436d83f23a32005c1f9001503360668e8a86d303347464323819a002a06cc0d907990c8606c8e8883a7074c1d1426383a60e620dac1b5074508162c98c088407081410140e181c22fe2129c263180908861b98252840f0dcc21241d7881a30120e8cb3503a107363ab8c0a801f0da400741b38646302a0bec5cb1815051e05b842e815f0db40e68e4303f2074c2b78485087a073472181f903a615bc242848703ae0c847a680af028e29b4604414781922f2c445856b180a0ddc255844c815f075c5e583211e9a2c7c3fe8331122a222c6d481cd1c862fe45fa8db904421a4c7168dd11b9e184401d82c503461e3c0a3817d040e1d8c26c8641036602bc4d4870308fe11ca0d9c7fd179606cc3b0820682fb073472181f903a615bc2428bfd1d2a13540be81e704523acc74e8e7d1d0d121e25281e70c2e08a221ec6f9094a079c30b822887bf17f4385434d9796136410341d7839a390c0fc81d30ade3a342428ebf03ae1b9473e833e8443074c110432d8d3a3012191cbcb0cb90496264812484cb12b41ef41cd869a36e40da8c05039a09941cc80cd1106222c2438ebf03ae1b9426a832d07ce1784716426589ca30041328c0501ae0fbc602836501ae0e5c643871509c5099660280d7095618c431441cd980213941a68db9036a0e6406683211e9a18dc2428e8d09d2301406b888b179607345fb8c0501ae12ac38d8323055e06bc29b826508790c8e5fb85c5058a00ec06b86f70a3201bc0428322839b301c5c383ef039913a675f81d70dca39f419f41cd8c62073221ec6310e1a300a191c03b06ca12ac3118059007209640c386bd064607cc21e41b1858a06c2272ca6d18110d361a68a6d1811105e37281d6869b0d3420b8c0087bf0f7c0eb434d869a03241908f4d180a12ac34b869d18021fcc58f8365160a0cc44cf865108990d361a681d30c6d113660282c90ea21324601844d0c621c2a1a6c34d1d7e38bc2a180cd090a3a340eb86e51cfa0cfa271c70b180513567468606869b0c847a6834c804b134c012434d980a12ac600872709aa1a5c1a644d5900e0fe460444bf836a0e62252ce8d1d120eea190c3210a8603340e9832d090a3a3425e8e7d067d105e20b8c0489272ff474983d700bd0e2e191838a86433004190836518090c8671781d307320334005849306da0c82249c3e71d1a12b425e8e7d067d121e00584ad1cfa3a2a242c00b1d1a12b223fc5c50e2d0c860e98399019a002c2528c05090a302c71787fd1c5a300413c81d30732033400585970ade11fc73e8e8b095a12f424984ab179600ec60085590cda1bf42438053099a0c84604872107f20e22243cbf51b72121a249ceb71d423a5424944a59d1a12b425e8e7d067d124e1f786310926302223fc1d3073203345fe8e9308fe12f425283d717f5129675b8ea11cfa3a2a249cbcb14da14a2243c7031b520672242c1d3073203340058ebf048e12b473e8e8a88ff3a4c5fe800b096e12b41eb8e7f1d1511ee2eb822b045a1bba23cc2750e8d0dbe33885c6864b0dbc192444393ee27ec171436b9ba21e4c6e74325894e0dac01d825e80ff300c27e832500fe110c243843287d715ac5ff411586ee)))) (q (q (q (ReplayFast.packedGroup 6 0x4045ff802b17f6015417e83e1012a300c5c4814b02aa1cc42548184812b07046018bfb171202540c440fb814213cc27a80e9011218940e18697061e0b440698c0307fe02945fc822f06e6062c60583bd18120acc1228bfb17120bf421c80fb0e622fcc0c284ab063a2ffc2448109029612a2084c1c1031103ee605869709e613d407480890c4a070c159824501a6300c1b983bd17f62e24050822f061e0b4421c83ff014a2fe40aa812f03122fcc25581c117fd029634b837300a21cfc187810117e5028627984f501d21a5c1b982c881130dcc34b84f309ea03a416480d318060dcc34b84f309ea03a41de850d0112318c1208bfb0386028407f8bf281431c3415b408981f60b745fc81fb045e02240528c0b01a6300c1b9869709e613d407483bd098a30245f984ab01fe2ffc05086970a1e0a9a050c30f166a1fbc0f68615054e07bc0c58bfb171202840e286b481f7302c0698c0306e61a5c27984f501d20ef42628c0917e603fc15f82b90a1e100c39c8bfa814b13cc27a80e90d2e13141b980a503de0a9a069c22117e502962628bf5014a013c29240ad86e6179c39a409b8136035c5f9409b81362fd426280a50a4a013c1b08697098a0dcc15282a703de0c4407d8bf281371a5c2628373054a0a9c26b80a90a1e300c04d873f0a820c3c028810117e5026e1b984c50d2e02a460182a70a1e0ff4152822f09ae16d45fb85b317fe0f446058c0917f22cd404d82450ac62fec0c58b890b0602b42da8bf70b662ffc6018c0918162fe417e8b89166a0ff41e8873104e206142bd80d30c06166a069cbf717f20e0406940ad82aa02b418782d1025e034a056cbf9125e1fbc08e409b8d2e13141b982a70a1e30245fc8b3507f60ff4152822f0152135c2da8bf70b662ffc6498c0b17f6028404d85b517f2302c1b984c50d2e02a46018bfb171216cc153850f07fa0a9411783d10e661cc40568bfb06e6131434b80a91806302c1538c0907fa2f2c39c40ad856607ec0568373098a1a5c05485b517ee30246058bf905fa300c5c48b350b662ffc378818502120dcc2628697015216cc5ff82a707fa0a9411783d1133a0caa084c7f3023902b615188a90c06054c1a8409b8136300c5fd8b8917f202d42c181170d6e222c1af818b0e021fc41598085030607ec19e816081371a5c1b984c5054e143c5fc809b18122cd40548c0307fa0a9411785b517ee302c5fd8b8902aa1fcc08e40a185a2245415a409b83f624bc15940958e661ada03bc37706ca0faa034c1d30dc21a94325833880c31184197405b9cfa2fec32f839907ae3a543684037806e142a023c6970007000c5fd404597f2014c172806880831b842ad81b480070a443fc87ff14da1a740208651198a267431d806118060a4408f804111062c7c34e875d17f2000c53687ff0ca2267431d824518021fe419b86850d1a01142538bf2808b0f8c2628a6d00ae114402380450ce217f40be404597f20b7423083bf098a29b40238671187a195c0be814908e6012c022801500b5018653685fd09522a841194057855202ca025c4c500320cec143404597f20bc40c3821d00ee011411280390329011e5fc82dd0096026a020c291163e1a743ae8bf900060b74342868d0ff21ffc08f8c0114da151c1ef8c03098a0f8c02b867117520104040863b00c2011c04d845080af2c7c34e875d0522312c0018c010ff21ffc2a384c514da0f7c60186af08262e1c60381090c76118460183e3098a0104228837506e2158c6018bf9189601040b183e3098a114416e86850d1a047c5f98c0317f202542bc817900ae0bc204dc46107c613145fc82dd06ea0dc42b183bf0392006412482f102f2102c051856481030ddc228406198062fe42308a910e0e0bd4231845f02d5016e04085fb0aca016c13e4057838e08741d3866e8083129c5f9400385221ff40018ebf163e1a743ae8e4300163a4c5fe83d7096e300462587ff1106169c60187f90a8e02ac7a58247061a3ed45368ba90706407c6038fa11fba193c35790711ec6413c5f984a705d20b141318579044e39f47168e4b0dc207e419f86e5084e199418386b30135000e14887fd0d3a1fe43ff8bfd1106151c5368ba90d5e169c625811f163e1d745fc8c010006198c31d804117e629b434e82910ff22c7c3ae811f0ffa015c5fe8ba911061ffc2d386af0a8e104c5c180030cc618ec599846102fa06140a4851f1802300c1868fb50706407c6038fa11c86002c74983d7096e3f74327907118963afc5fc8f63209e0fbc25382e91e9615e4113824700c20a6c73e81f909261b942138665060e131c1f9809b1c5a206427e80a102be083445983ab0302249c24740a190262064241805d083101065fa85490526028402040ab898a0d9438a409b87ae390c2a18e4b0dc23a1c74e865f0bb2139c19c86d080c33afc0058e9317fa0f5c25b824718060c347da8fa1057a0a4c0fd8db90a5e12fc3848e4b09821b841838369098e124c1f986e50cca11d47e08fd50c3a10b4270902305fe0d4c36d8f6b1eaa197c74e8e7d1d0d000e60084c50d3a2ff41c1901f180e3e846018e4300163a4c1eb84b71fba193c8388c4b0d0a1a3475f8bf91ec6413c0c6809b021218ec5f983ef094e0a7c1748f4b0af20dd42b28227048e000c603857905d211846018bf905360444030820d038e) (ReplayFast.packedGroup 6 0xe9404a4061980e2e1c23c815108b60182063cbf702e6084c0ef81b3041501b60258186807b30245fe8bcb018e024c0428bf7179630245368bff0ce62ff45d4806d125a30045f98c0511160b1460183e3094e2fdc32682e909fe15e41bb80550aea04140ef803d07ca2c34230820b039a05b42b2842b03e6036c20c814d0a45031e60381ea81272fdc0d18bf70436098c717806906d22f2c6048a6d010a2ffc3398e4306721b4c1dd840902fe3d2c7b18665180a2fcc19184ad097a0e8c02a808f18122f2c406880f0315023e600809317ee13145e58a6d0ce610245fe888b171209d41fa8461027e0cbc3a586d70426086410a84fd0e7218c4394835d011e11c43a6409397ee13145e5840917fa222c5368b8904ea0d64339904f1f6a0ddc7ee809307ea14540e784611522301c80f83e5065e1b5c817904103be116c3568f9f060e131c1f984db20e21ce42588631208e40dc216861d1faa3f0423a8f7707261162049cbcb14da203440785cc810b2fdc5f982c5010902461b28c0307c612ac5fb85c50af2077c1938712810b2fcc5fb803b180a12ac6048a6d00aa2f2c042815f0a0202446018093034203ac12f8c01098a0d041da84610e420fd41c240938122300c6048bcb180a29b4042812517e62fdc01d8055111604cc6038b8708f2300422d81dd07ca15a43ad832e812330245e58c0517e6057c2558c01098a1ce43188450810b3014604812517e62fdc01d84ab14da01544458bcb0352201c0958c030266301c5c380c708f23004262836508b60cbc0f181dd08c2024c2ee808507ca02442db834703e626a41c685f9073a065c16c86ea8267300c1f18bf317ee00ec255868b0bde11fc3448105064a16c4280851d062e097a095c80f101a30245e5818a824b2f2c5fe840918062fcc06b80d3180104165fb84ff0a3103ae5f984ab0636097a06ed04f20e212c47ee849e81a32fdc5f984ab0076171434880d1020901b602a8c0900da2fcc5368bf517963014264812501962ff42048c03053e01dc600406d97ee30240f6863117ea01545e58bf3180a132409280cb17fa102460184a7087e051c0e783e5180201b460386870a2a1cbc16281a480db2f2c0928bfd0812300c5fa80cb099218c4253843f180229b45818461039e0f940bd8ba917ee222c32682e901de1a1c1728bf50992032c09584fd01ba1ae407581e9026601b43338169063e10ea0a3cbcb17e604945fe840918062fdc5fa80cb099218c4253843f175206a41d68147180e05aa0a3cbcb17e604945fe8ba914da222c357840917ea032c264817b05d20b94075814703d107d637a833483db30245368bf500aa2f2c60284c917e61b045fe8528828f0ca423083e5055902fe75581471d51007600f801d018102d605a80b7021102f605e80bf0211071e00a8017018106ce2308618818f031c0de80c717e606cc0d18bf6818f30145f980c717ee06cc600873f18060f8c2d241b398160bdc0d98c0106ee18c42d140c783da2fcc6028c0103ea01546058b87111606cc5e58a6103860dbc31885a30c120ddc28a820717fe031c406855d0bfa11840e38c0283eb06cc31885a483e3222c4f189e50bfa069c30d41ed97fa302c5c3861f1811070e605888b038507ae6058ba902d5074e347870281df2ffc01d84b3064e05bc63c868081b703bc06d41d198162e9c3294125824a2fd2054c4c506e602a20e6c0550302210c105405b8e46016a0e3c45b065d071622a8fa88083392c02041c3979607520e0d03f03ea164428884b48337190c21d412f9d2a04ba01bcbff06ca0f2401b417f8da605fa08ecc0313ba047203fcc01099a0abc34b86850d1a0fd4230807f04ed05fe74a8e9d02fe08a209bc719026d02967aa80a4825f1b4c0974197980610140e4819b075d06560b882a6814b0f34052418b981617f439c418993ca1ce20bfce7d0da105ae6058a5b0399058605b80bb017e0c0a0afc3651801054e24c85b506ad052e5fd8e7d11063a1c1bf413788ea176c206412f9d3a016a093c3270721047e7da8fbc823b1cec6014071842e0124038411797ea0b9430941159eae08f206dc0db083104261a58bff07963002060c0c1180103ee5ff818704b200da074c06907ce38ba01bc4ab006d034e0558c04815b390421740a5881a3d8c7b540898186195c044402b80563012027cbf5009e07c2050cbff07860e2a04dc39b09dd00ae1b984c50d2e09e40548c0b005609e41b9869718060ef46048a6d17f61c32015c02b17ee0c745f94095818619ba044c2830b1a163a015cbf3013600ac0568e410016022418e8e2d0a860f9c1b484ad1d7e02542558f4b048e2ffc25084af045e0dcc605869701a6300c39480d717f210047cf84c518121fcc58f8fdd054e41c428785ad09360c3c2f2902f05a20b0c0e0828117f639f43778313171207ac0218e87067e0ce413582d5203e1b943918fb51d2a0e8c02d86d1060e3d5427384c7079a08f42dc83f3081a3ea426d8fc11f7a3f547e8861d05fe10b481190370b3a40d48218196812b0dcc34b80d70591022660580d318060dcc34b8279077a3024536870d17f500ae27984f501d20dcc069802b0d2e0ef42868bfb0e1a300a015c0d3180613cc27a80e9011218940e183ff0142029407d81fb0d2e0c3c168837318122fe459a822f0316302c1de8bf30956)) (q (ReplayFast.packedGroup 6 0x302c60281ef01f61bcc0238c0881f72fdc6058c0501f6011c60440fb980200540db81bb180a07bc06b85370b46159407d824100fa03fc24a40fb98162fdc60280d7036e06ec0f78c0107de009c07d8c0317122c7c0df81bd05e62ff46048a6d051a2ccc16a837d0bfa1bc4171853113f6017431c412780ee002207dc4eb180903e65ff8fc91f9615cc52189f30326077c24c80f8801f003c32f406981f601a207bc2d1058a03da092c565046d045e827830480e70a0c03941059ec6066207ec9271276305a048cc03064e12cc04840dd87e6037207dc55b05ad026e0da855b0135039626f80e481bb151406e40ed80ee08e2075c4df205d034681180d081bb136c30e807f0cea002482380dc81cb01fc823823901bb0c1403b40d9885a1372068c42d2071032e7e18fd681533f0426740999f823f5a049c323096d002e00584b6811f002c256407fa0e20ea203bd0710601015e117869d0895012e02b8c0a803f007c02540439632010a030c0fb1801003e00c80d8801b0034007404d826e300200cc069064100566028099180e00f4605888b179630241aa804d002a005c00c8c01006e01dc5fb82c50af901366028c0b007a30241f88c03094e2f2c445835514da02646038175009a300403080ef049e0b7401886970ce60954226407787e2300c6028047049e0562030cc01180a302c01e8c0907e2300c5e5888b06aa29b45fb824f00621a5c03b8060809b302c5e5888b007a2ff45d5804d125a1d0c2408c090a7a29b41aa809f076622bc4f581a701250136602803d17fa16a460184a718162eac5e5888b0132301c5fa80cb181229b41aa809f062a193c4f581a718021334029808f006219a40268bff008e0d9c5fb82e500fd01365fa80cb180604c40438129009a17b204dc19d0dc1026601e81c2812b171409340938c8209ea048c2590bc6021c0b2408f86ca128a01ec171007a023c6018c050d2e02a4600408f807a1cfc600408b801612b473e81f8810b14e439b403d807a302a039c27f04b101c659a80fc80db2fcc5fb8bff0076171406883650956022a024c35b08520122035c339025d01263888552807b2f2c445803d17ee3024536806b007a2fdc6028c01012230240248bf280d7301c5c382c70f622c6421a8a910a7901861f184c501d901260758bcb14da01dc262891511160bb40308bcb01ae011c14f8049076101860308601010a0394601406185ba2ffc07d80851806024c11b817305560abc0398502809303cc601403d807a3004048888b17962fcc0248c0914da30140308c07034603bc1fa84610ce61b5c03582dd07b901ae25383e3039201b433883590af101865e58049007a30045f98c05098a145425383e308a10126131832317e600f410d8c0101222f2c40687fd100e203c0d48e2f0396390c19c83690da612b41dd806b1e9612f460283e3094e30240c5804905ba0242024c3dd009640bc038880f179620340c58fa10ffa201c0d48fdd03963004048803d061a086c7b1888b1f6a2e1c1a2847903d607240bf81c70092109c33284c308ea01842638fc1012a3f5480e86b101b901c660385790aea01c4036406b97e600f460084b3180a13141f1836508a100f60d18bf3179630246018c05180202440358a6d1f3e086c0828117007a300c6048c01179630140798bf3098a0d942558450807b2ffc7a5867307ea0f7423086d7007a01dc042403d979606248388fdd04c60c8c53686731c86392c3708369095a102430384bd11160d641fa8a9120822a84254902f15462cbc5f98e951ec63004048803d209e38bc19c817f084e1994183808f037236e40928099133e0c245828b1b0e1e1d8c7178da9033e0a2473e8005013504965e584091b52098c53686731c86392c37083690c0e0ce40bf86650e7241c45f9904f031607c421b901f03221c0c23a820303e9045e16e8090820b2f2c6048c03101a203c0c540fb8676095a035c27900d502ae0558bfe81cb039414f40f387fa1ce2048cbfd1802024460480eb9796102460180eb17ea134c4458a6d1752193c602807701db065402382b101a62ffa075c7fd122a2f2c1a6827917e6301403b80b1898a0a7a048cbfd179630240488c0703d502465fe8bcb181210246018bf3180a129c5fb8c01098a222c5368ba90c9e0c347d08e2f0a8601a41b4849307ae3a4c19184b70436413c7da864d01de15e417486731c860ce43698e9d0e3e079c13c81a3058a02042be80eb012217bc0c984771e96164408483a31ec60c1c33284c708ea3f047ea8fdd0c3a41c40f58251203e40bc05840eb97ee068c5fa811700a6134c1728329036607a206dce9d0642074c36940c787fa18b201ecbcb007a2fcc6028c0901ae29b40638bcb14da300403b8084818f300c6008077098a0a7a049cc03094e0f8c2bc80fa810b2f2c06b87390c621ca41f7804717fd00f65fb81a3180a30042628bf30126300c0428bcb181229b45ff867300aa00f40308279053d00f6602803d0126300c60084c517e6035c14f409597ee0b1460183e3094e15e42628bf70bde01b400f81df080a04142de85c305b20bbc061829f01da17b2038cc29059e0b342628c0307c61b5c2fa85dd018617b433780f3073a01c2030cc0317ee29b44458bcb00c20ddc2628c03094e0f8c5fb8579018e012c03685750dae0b3416785f50bba) (ReplayFast.packedGroup 6 0x29b45e28ba1046503a6071902f0a75026e07384f8807b08ec04d812f04063afc01e8e4081cf07ec497852c81cb098c04d83690c0e3a5411d807102fe050c38f406984c601a40094041815a12fc02040e3a092045a06fd047022d03767ab83cc80ff413c03f40a9860e02a206ac4c30995006600c83ba818b1b4c1dd400f818a003a04fc09f180902f62ff80bc81a70cb435740c581360f6a05ec387088d02d642c885d077102ae4f286d88137026c009409f8b5e06bc0d580e700f1005600a8c0a809f013c5fa4093899a038c091404b80920edc492847c8073302c536804a805300e401440859f6a0c342a24005800a15c41014079980a13142aa407388ea029400e80bd0d9204ba038c0191d39012e60583f9100620240254061825e1602029cb3505fa014a02dcc09166a2ea402d87c908620814441806080d7269c4d982f280b701c4604400f80b610040a18e2f001d019e5fe88831752043c23440639f6a0c342c240618f9224d4042405d9c5e01aa02bcbf917fa24d4070402980521462027c0df009d014e331867a80a32984021cb190fe62c2a00acbcb06a9004e13180e880230db4303400d980a010c00a801105ba003416281a31816035c31a85e1063a182c342868d047e30245368c010a7e158c00084c503de0d040288b8903a21c2c13a866f13ca0fbc0098655087a2ffc1308045041d014600a801105ba003416281a30c16300429f823f098a09042b280d7079e300a022c12d07f1010e00a801105ba00341968561180900460068c0b002a2ff44418c0118122ea402180111809010e6038b870bd20b541968c050c6216fc30485a30ac2035c262805717ea2ffc1bb81fb02b2058458b80d5180609b41654011808a302c6048a6d17fa00440668c0318020054110904f11062ea43278413069e0ba400684a709fe15e40be80d7098a10fc07785e9203e2e0c5bf8fa107ae3a4c16281a31d7e3f741f780ab02b20a7c7a58e2f0bde15f42a1859102d2077c04981e1073e091c1568f6308c20184029849300c61b942608665060e11d4021902e808b302c6048a6d17fa00440668c0318020054110904f11062ea43278413069e0ba400684a709fe15e40be80d7098a10fc077830d1f420b140d1821b1d7e00c404f89eb00a23f741f7856d1c5e17bc2be902f1e96390c0e585430b2205a4030841703c2124c15686e508c20e8c02283071b721bec73e80d280232ff46058c091802220c1eb8e93002a003416281a31d7e0cb42df8c051fba2fd46dc80d7098a158425f82c1072e0bac0fd82e701263d2c6018f9f08d203541238b890b52017408482d51f6a38bc31881b500ae14dc37985a506d212bc250904f0022124c07c83130aa21b941bd8f55014a0c1c05485450c3a09448178bfd0b523ed4072824b0c1e04147de406397fa3ddc7bc80b5017a0be44e980fd0a45014658f8c0b160a05f43fc812a808f1c6c2f840439f6a0c3406e40218a3a1132008c5bf1b7238bc0da8e7d1d0d00360288c010042004460580c5171230240218bf7002a301406b8047180a131406b8c0b0a1a033416e800d07de0e5c0f783fd0d0a1a34033806302fa140c338857f04e611140ff80730359011e5ff80470e52168c26b813507f6183427840519802005401082dd0022010c1968c050b46035c03d83fb0592183415b812900a21d3a010c011181603145c48c09008614345fe82d5019a301419680d7077a3002008cc050022300400a80f705ba010c03c8377181214345fb8c0b06ea0d942b18bff163e011c2dd82ba8023300400a80f705ba010c03c8c0b065a301406b84c506ea158c01085f300220fec31280ff0b9103de60580c51812010c2868bf717fa220c0668c05065a035c600839700b903364418ba906b103166018c0917ee302c0558c008043008408882ba815730141f18c0501ae129c29b80470155018673e80cc808700545fb80fb00c2301c6058a6116322e1c3d8843502ae1cb4604810117fa0b7460280d70086300407b824511220cdc27885eb020e2a440be8149018a1942083c0c70532051410040f7980a035c60581350c6205241f780f7008e2ffa021cbf701f601846038c0b181204045fe8015180a035c1968659025209046008c0501ae04941cb8043180504066058b8705aa2ea40ae85e9180a300c19680d702b23002062c2010972031421140f796320adc07b840f020e080207bc0f7056d018660280fb17ee302c00a80d700c22ffc08f8c011812011c278805d17fa04a432c830f048215942d182c903de0146080805080bb302c5ff804714da2e2458f82d517520a341fe85fd06b21bcc3788131178a2f04298805d0c7104c65ff8b1f0885047e0308c0b180630042538bff07c62fdc06b8537008e3022069cc0b17fa220c1eb8e931e963a1c2a88f55014a132c36884e70dba3ea4351861d04a2136c03f800900ee0c1482386750496407c30781d5023d031e34b869d0c750186605806114da3022030c0fb17ee300406b80d3018e2ff460482dd001a302c1f7839707fa0fdc0f7869d008e05f42b18179006e19c40ad827300c2061a063cc0b17120fbc1cb869d018d034e06b80d31805014e06b8bf505ca014c26681e8825727ac4f486630ba104a611f865881f706dc0dd80fb17fe301406b81ef07de300206ec4c701b903ee0dd81b717ee))) (q (q (ReplayFast.packedGroup 6 0xd8c1fc8bf71016202440182c51802131401f8b89003a02ac01385fd0dd2198c122826f000212a44ad81530c1619c40ec8441089e028c134869f0aca060c017802d00de08d40e48231020500fe2628c0b0d2e000c5fb82c5065a0fe44058a6d166a300c253801f01021b0c1568c0707ca042c2bc80310036061a018cc0702d20a8403a81e0805730145ff84ab01ae18a4600402997fe2fdc023816e804f302c34b832d01561b9c4f1870a803b302c6038b1700ca29844b3899f133a02ac027401b97ee00d425382c501ae054c1fa880b005200cc011810d02ce020c32d40158d96034435f825c8017300c6038365002900160068bf9000a002c5fe87bd11c6302c4418c01007e0b1460280d700362fd46048b3508d229b45d487410916114c405809300aa048200dcc0b000a002c0338c08801730146008005181600345fc80951806002c14e801b100e2f2c01583f91811006e00280b70176302c6028c01012a300c005830b1f3e00345fc855f017e064c01f82c501ae3afc3a9830f0362202c0d581ef0de602d47a58027003a3ed47ee85a306e21d242b18db901ce30248178b350f7e1c1453683f91b52036480f805b17822f14024801a804f035c5fa842106e2075a00ecc0b180a035c600803f0ea60b1418781ab03de00345fc880b000a168c1b88c090ac62cd45d38a6d0135002e6058c05180202546018b89000a064c01f82c501ae2ffc255803b06ca002c02c82588037390405680110dca12fc21283a31d2a01ac02e80a5003a01c2005c50b071e0e2460381f307ca1ebc395400598163014600800506ee08dc60180d7077a002c5e587391811002e6058c05180200141bb823718062e2406b83bd007e135c04f82c5061e2ff416a8c08800b302c0068bf9000a2ff4441800b100e24ac070400b804e302c60280d71802056460189e3001a2fe44f2812d1c8200145fe83d71d26002c75f801b072e3d2c12386311f3e16947ee8fb5013200c424986e5074601040138c0b180a035c60081591806278c0068bf913ca04b40028bfd1106015a020cbf51b7604e40568e7d0a6a197c05280a918122cd438280450f920bcc80f8bc1178a2c4c1f9804b0a8a1874074860f1f7a03442738da9013900c673e81f8804f301460084c5000a2ff460580d705d6300c5c482d51811006e0028bfd0b52300c60280d71802129c1f18536802b171400d40059816300460280d7001a2fe40028015077a0d9c6044015981600140648c0317961ce46044005802a3ed404c80c91f3e300c0628f4b1816300401f82c5180a035c0068e4117f23afc0d886350ea6202c0d581ef000a0ef41b885651fba14dc210856300fa12bc2508bf51b720ae40738527181240bc73e80f5015a01041708b3507f21c14132833f1b52373c5e08bc5180e407c37283a1001e009a002cc05002a00fc31a81ab0ea607bc0068bf91016035c0d88ebf1f6a302c04c80c918062e247cf80c51e9630041628e411fba01e429b83710aca12bc25084210ac6063403e8bf51b720ae40738527181240bc0298e7d01ea02b402082e1166a0fe416a870501de38bc132833f1b52373c5e08e95180e407c3728005004f0c4c1d180a500d60d0c2a98490802b302c6008c0501ae00c4013888b002a3022013cc05007e18d43a981ab03de300401f8c0501ae009c35083710841009e60280d71802302c04c80c918062e2404880b9001a2fe4018846f004e036c06f901f007e39042d4808b018a3d2c75f824703623f740848e9507a63e7c5fa8db90c8e02b400886e50746302459a867b1c5e36a40fe820301ba04540e280a501aa1a8c7b183f30c3a053c07b405d9c82022c1238c0b17f2004c00886e50746025c035867b00ba029206fc03f180a18d40d580990192300c3a980d718162e246008031162e259c08c81ef0a6d03266008095180903166008c0501ae0e5a05acc050956035c6008365093902666008c0501ae0e5c5ff4097966a3d8c818866508ea01ae3a280ea807f2fdc6008c09007e0a3460284c501ae00345fc8c0b00d6301406b839680d72ffc1758c0301c62e2404b82d500a60dcc1de403f980a30045fe8095180600345fc8c09166a13145fb87f301ae302c5c48099007e30046028c0917ee0254601802b07d900fe02983f90cf627943988bc1178a0ddc2ff840702aa0d2405a806b007d02666028c0101ae0e5c5ff4095898a035c175403f97ee2c7c01f4091804e0472027c4f7072a0612012cbfd17ea009402780df07d101867da8545013215dc3558fbd044e0182043c5630dbd006e01d84b3180e031404a801b010e024409e810c818b301c193809504b205a40f2822b00ea066c2f1402597ea03240128bf480e3050432f80131c822fe41d080708033031400c868f0abe1c0a038c071082a1b12060c0c10abe1b1206dc571089212ea060cdb9036a036c5fa408987b20f5404480c080d301a41b6404180820db2031c063048601da027c2df009d03b6817807681d70fcc07640e398162e242fe82d481bf0d042b140d986662fe2021cb3514b2010a055c0ab1815034608a81c480c3018412e407f980e40741a280778cea036403f80df024d002604c861d0c1e0344075807f001201dc071902f0a7503de276860f01d30344075807f047203a403b40ed8a8a136c30e807f0cea037c07640ef9816) (ReplayFast.packedGroup 5 0x131400f801b0dd6107c20d81870b0e063a007cf9f0b2a36a4324803d03fa013400a80a91f7a032c121807700220932005cc05000a1a5c196800d17f230240038c01098a0024605800317ee0b141fc880b005629b459a8c03094e02040a9800b002e006c01a803300460dc41a0831f0a3214740468296801700345fc8c05000a0cb434b86851816302459a8a6d000e000c01c836307f2202c0048c01180613142538081055a3d8c72080d717ee00740478ebf0d1a0b14361800b1e96091c80f81530af2007c113830d1f423ed4717802b038200841428187005e05a40f0902f045608b404480c309820bd433783c10e8a03c409d80871cfa373c6d48e951b720ce4007839b01ca0134068808500c5008660184a700de00840ed401d9cfa07e2004cc05000a1a5c196800d17f2302459a80d7180e00743618c0306ee02c46004007805630140028bff007e123403d802d07f60104602800518163024536803f0c620cb405983e318061c2c12280f31d7e2e247cf83fb17fe02bc60083cb1ec6130401680371f6a05f45d08ba90ce23f74015807b091a12ac7a6800d17f22cd434686850d2e035c3f980430eba044c58e8177203e028400482c51046208401d85af0d76182c2a6850b0a36144c16980bd078e0f143a6800705160a52020cbf70b8a16bc35d85210ded00fe6028bff01ae0fbc600402b980a00146058c0914da00345fc8b350d1a1a1434b832d1c8200ac3188fdd02fa02cc5d48fb51d2a0f8c6018f9f01560a3c079870b1d7e091401f800307f2007402282090cc62fdc717880b0952407c15682c50a86182c7b18a9905be40bc8208da917ea36e40098069003100fe602802b07f60fdc600802d007e00ac6008c05005a00dc0028c0b17fe02bc7b183cb09823d346048a6d0c620cb405983e318061c2c12280f31d7e3e7c1fd83f71f6a05f45d48fdd091a00345fc8b350d2e1fcc021875d02ee407c0508009058a207c2d7803b0c1607ec133847d00aa060434f80ce807f2fdc16285af00d9006619c8019018210943728319084e013405483f300ee18742a2801188f60de42b9400998020f2c7b18c0b1c8238b42a183e700221b94332847501520fcc00482850296197a004c58104ba3ef400480cb0aee18742c880ec805b30140028c0b17fe02bc7b18c01079613047a68c0914da18c419680b307c6300c385824501e63afc7cf83fb07ee3ed40be8ba91fba00345fc8b350d2e3904603901d00a22fdc71782c50b5e182c16f8db9015a1bec00886e50cca01cc054806107e6187403f902e805730140028c0b181229b40068bf9166a1a343428697065a035c01580030072)) (q (ReplayFast.packedGroup 3 0x3024536800d17f22cd434686850d2e0cb47208007000600e41b183f917ee38bc7da8ebf1016200c162854300120074000863107c63f740be8c031f3e2ea405580271d2a01141048663048a12a480f82ad0c163d8c54c82df205e41046d48bf51b72004c00c4001801a2fe47208c05181200146058697065a001c1fc800317ee00740048e2f0a860b14401880910160d8c75f80391f6a29b459a868d0d0a3004262800b1712033405580270bfa3a5402282090cc6091413780010952407c156851f0c1619c47b181d908822a6458d82df05a6096c0128655205e41046dc8ea90e1e02b402f84250dca109c0078bf702a6) (q (ReplayFast.packedGroup 2 0xd8c1fc8bf710160b140b1811b1802131409d843f08a20ab40a9837506e2006c0c3816900620784115822d01860bd422b8083014e044423582da800f0014196800117fa30146058c0914da2ea41c18c07019a300c253888301a6193c0068bf9166a035c5ff8327085600a406386cd087d000660280051816) (ReplayFast.packedGroup 1 0x17f62fcc0068bf9180a035c002832d0d2e1a143468c0b18122cd4536800117fa220c0668ba91806193c1c180d3094e301c00380030072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004004000000000001000000000040040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004004000000000001000000000040040008000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004004000000000001000000000040040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 114, 156, 206, 218, 235] 0x80004004000000000001000000000040040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
