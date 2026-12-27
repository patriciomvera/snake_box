import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23bc7586f)) (.fork (leaf 0x13222443885) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x121892)) (leaf 0x1111b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x9a11406805)) (.fork (leaf 0x15a2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf85e925a)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13e2644b893) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12789e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb4561234)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10ce12266)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x11518d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xd7da834e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1021fc3c877)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x103e00260)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b826)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbed7623a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x117e2826c)) (leaf 0x1e23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 11 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 2 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x15626c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd2d9e244)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1ca2b452885) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xfcdf23e2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x14585a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1298a2)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba56d2d8)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x1358ba)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23dc74879)) (.fork (leaf 0x13225449885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c2364688c9)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x108609264)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x7c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf3de03be)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc4d82302)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x11ee36270)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1e23bc768e9)) (.fork (leaf 0x15226444809) (leaf 0x128649276))) (.fork (.fork (leaf 0x18220420821) (leaf 0x122894)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x15e23c1780f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21e434849) (leaf 0xfadee3da)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13225c43817) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe55c3250)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x11b886)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x134838)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b23244c889)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x106605262)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x60040)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf15db3b4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc1d7c23c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11b62f26e)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fa3e47a875)) (.fork (leaf 0x19a2744888d) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xd4da2342)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1005f925e)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x13a26c4981b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12a8a4)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xbc571238)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x114e2226a)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x13a2644a815) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdf5b736c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb155b2b4)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x10a60d418)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf5de43c6)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x120890)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x12163b272)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 19 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x19226444885) (leaf 0x126645274))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xce595242)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a29451885) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf95eb3d4)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xb5d642c6)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x10de14266)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x340580a012223044010) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd9dac248)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x15229444885)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x105603262)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x54028)) (.fork (leaf 0x1ba2744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d93b0)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1378be)) (leaf 0x3d03e0748e61c832054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 1 5 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 18 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x19a2744688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca12422805) (leaf 0xd3da0246)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x19231c24847)) (.fork (leaf 0x15229c51827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfe5f525e)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea5cd252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbb56f238)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x113e2026a)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23a46c879)) (.fork (leaf 0x16a25449885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde5b524c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x119802)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x10960b414)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf4de23c2)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758730c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x11fe38270)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1e23bc688b1)) (.fork (leaf 0x15623c4688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd1d9c244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2a452885) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfbdf03de)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16e25c49887) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xe6dc6250)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb85692d0)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x110e1a268)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdc5b124a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4588a9)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x107607262)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x6604c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x12c828)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc3d8023c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x11d633270)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 2 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2344280d) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2bb))) (.fork (.fork (leaf 0x10616d) (leaf 0x101dfc260)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1762744d81b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xed5d3254)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb355f2bc)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x1338b6)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5209404805)) (.fork (leaf 0x1c62cc558a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf75e725a)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcad8e240)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x12363f272)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15224444885) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xcd593242)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x11e21c07807)) (.fork (leaf 0x15229451885) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf8dea25a)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x110a1f)) (.fork (leaf 0x16e2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb4d622c2)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10d613266)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1161f5)) (.fork (leaf 0x12223c46889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3ec3e87b)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1318b2)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x4c018)) (.fork (leaf 0x11719b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xefdd8256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbfd7823a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x118e2a26c)) (leaf 0x1e23a454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 1 3 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(filled h 11 (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 4 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a23445885) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1021fc2083f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12f8ae)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x13e2744d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe95cb252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11c888)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x11361f26a)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23d474879)) (.fork (leaf 0x13a25449885) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4688cd)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x108e0a412)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x7f07e)) (.fork (leaf 0x17e27c4d88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf45e13c0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6585308)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x11f637270)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23bc748d1)) (.fork (leaf 0x11e23445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a624c29813)) (.fork (leaf 0x16a2a452885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfb5ef3dc)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16e2644b817) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe5dc4386)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb7d68236)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x10fe18268)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xdbdb024a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba3344e88d)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x106e06262)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc3)) (.fork (leaf 0x1ba2744681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc2d7e23c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x11c63126e)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f23d45a875)) (.fork (leaf 0x19a27446885) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x105145) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ce2a453827) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xecdd2254)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x11562326a)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2644a885) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdfdb836e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb255d2b8)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e41a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2a04c02803)) (.fork (leaf 0x1c62ac538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x12263d272)) (leaf 0x1e23b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 17 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15226448889) (leaf 0x13b846))) (.fork (.fork (leaf 0x18210418821) (leaf 0xcf597242)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfa5ed25c)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16e2644b887) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xb6d662ca)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10e615266)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a626c4a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x15a29446885)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x105e04262)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5b036)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf0dda3b2)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11e80c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11a62d26e)) (leaf 0x1161e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 18 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 30 3 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x19a24446885) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xd45a1340)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x158900))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xff5f725e)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x13a26c4988b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xeb5cf252)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbbd70238)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16a2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdedb636a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb0559232)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x109e0c416)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c629c528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf55e33c4)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xc8589310)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x14621441803) (leaf 0x139842)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 10 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 3 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 0 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d244)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x620b414825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xfc5f13e0)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1b22644b895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xe7dc8250)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb956b2d4)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x111e1c268)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x17e2ec5b8b3)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x132834)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x73)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf35df258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc458123c)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x11de34466)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 2 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 19 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 5 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(prev h 31 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3d45a875)) (.fork (leaf 0x15a2744680d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd75a7248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf21d434865)) (.fork (leaf 0x1101a7) (leaf 0x2bf))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x102dfe260)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x17627c4d81b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xee5d5254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11d88a)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x116e2626c)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744a885) (leaf 0x13be704de))) (.fork (.fork (leaf 0x107151) (leaf 0xe0dba372)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11a884)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10c611266)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x11221404805)) (.fork (leaf 0x1c62cc51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf7de825a)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xcbd90240)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x13a8c4)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 7 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15226444887) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xccd92242)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6a0940a805)) (.fork (leaf 0x16a2a4528a3) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf85e93d0)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x13225c49887) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb45612c0)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10ce12422)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1141f5)) (.fork (leaf 0x11718d) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xd85a9248)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1021fc3e87b)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x131832)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x42004)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12b8a6)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbf57723a)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x11862926c)) (leaf 0x1e23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 20 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 1 2 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1962ac4788b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a29442825) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12f82e)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1458da))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe8dca252)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11c808)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x112e1e26a)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4688c9)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x108e0a264)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x7e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf45e1258)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc5d84306)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x11ee3646a)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 16 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(filled h 61 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(prev h 31 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1e23bc768d1)) (.fork (leaf 0x19226444809) (leaf 0x128649490))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd0599244)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2a452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xfb5ef25c)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe5dc4250)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb7567236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10f617268)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a626c4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xdb5af35c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d232454889)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x106605408)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x43)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc257d23c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11be3026e)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 9 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 2 1 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 5 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a27446885) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xd55a3344)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2a453827) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x130830)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xec5d1254)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x114e22442)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2644a885) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb1d5c2b6)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x10ae0e264)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1201c02803)) (.fork (leaf 0x1c629451883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12d82a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xc958b240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x121e3c272)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13222442809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10210418821) (leaf 0xced96242)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xba1340e80d)) (.fork (leaf 0x16a29451885) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12e82c)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x13e2644b817) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xb65652c8)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10de14426)) (leaf 0x1d638c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a625c4a893) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xd214424845) (leaf 0x12581a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13a25446885)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x105603404)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x5a034)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x119e2c26e)) (leaf 0x1131e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 1 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(inc h 30 2 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x15a24446885) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xd45a1246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf21a42c849)) (.fork (leaf 0x16e2bc548a7) (leaf 0x158880))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfedf625e)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3ec778df)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeadce252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbb56f2dc)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x113e2043e)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a2644a885) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x119882)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x109e0c264)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf55e3258)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x12621441803) (leaf 0x11fe3846e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 3 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1e23b4748d1)) (.fork (leaf 0x19623c4688b) (leaf 0x12964b494))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1c628c31823)) (.fork (leaf 0x16a2b452885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xfc5f125c)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe75c7250)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb8d6a2d2)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x11161b268)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x112a23)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdc5b1360)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4588ad)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x10760740c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x78070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10815f) (leaf 0x12c8a8)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3d802fe)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x11de34270)) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 2 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 55 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1d638c35863)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x2bd))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1025fd260)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeddd4254)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x11d80a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11662526c)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a2744a885) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xe0dba24c)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11a804)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10be10266)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x9211404805)) (.fork (leaf 0x1c62ac51883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf75e73cc)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcb58f240)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x13a844)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 20 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15226444885) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xcdd94242)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd212414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf8dea3d2)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1181fb)) (.fork (leaf 0x13225c49817) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xb55632c4)) (leaf 0x1121ab)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10d613424)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a22444788d) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xb212423845) (leaf 0xd95ab248)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13225444885)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x104e02262)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4e01c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf05d9256)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc057923a)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13783e)) (leaf 0x1f23a4648a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 1 4 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x15a2744688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x123896)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xa213424845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfddf425e)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe9dcc252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbad6e238)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x11361f43c)) (leaf 0x1f23c4748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b46e8cd)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x106a0b) (leaf 0x10960b264)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf4de2258)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc6d8630a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x11621441803) (leaf 0x11f63746c)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13623c4688b) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1ae2644b817) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe65c5250)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb8569236)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x110619268)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xdbdb035e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1622b4548a5)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x106e0640a)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x64048)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf25dd3b8)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc357f2fc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1388c0)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 15 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 18 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2b446885) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd65a5246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e29c51827) (leaf 0x2b9))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x1015fb260)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xecdd23a2)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x115623444)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13225442815) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b924c)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x133836)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x10a20c02803)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf6de625a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xca58d240)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x122e3e272)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 17 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x114a27)) (.fork (leaf 0x1922a44c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18220420831) (leaf 0x122814)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2a452885) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xfadee25c)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ae2644b887) (leaf 0x143856))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1288a0)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x11b806)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x10e615428)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1a625449883) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdadae24a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x19a31446885)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x105e04406)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x13a26c4681d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e88c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11ae2e26e)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13422805) (leaf 0xd4da2246)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16e2a453887) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xffdf825e)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12a824)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x114621440)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdf5b724c)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xb0d5a2b2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x10a60d264)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf5de4258)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x120810)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x120e3a272)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x19623c45883) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd259d338)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x15229c14827)) (.fork (leaf 0x16a2b452825) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfcdf225c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x129822)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb9d6c2d6)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13583a)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3dc5f8b7)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1328b4)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf3de0258)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4581300)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x11e635270)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce12423807) (leaf 0xd7da8248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1021f43c875)) (.fork (leaf 0x15229c52889) (leaf 0x63e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x1035ff260)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x17626c4981b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeedd63aa)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe57523a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11762726c)) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12781e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xb3d60234)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611420)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x3a05406805)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x150870))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf7de83ce)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x121812)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x124641274)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(finish h)⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 4 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 20 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230a77ccef11df22ab2778ca9f1d962a8277ccef9151e2a7277ccdf71df22a326fbca7f1d862a0277ccef91de63bdc53d8a7d14ca299c6fb8a19146a351452e8eed949624645264d459476291a6fbca6714ca283c48b8a109def3bcc77b8a1e9de73bcc7748a089de73bcc6a489f89de73bbc77989e89df33bac77c4eef9dd63bbc4eb4eeb9dd63afc4e14eeb9dd63af477389ad135e268c4d28995130225ec47e897c9df33be47778ef31dee3ba46a48a631476291c5308a4d1496275c4f489f91412287c51a8a191436283c5088a0713ee279c4ea89cd139e024426388c69def3bdc7748a0a9def3bdc6a489fa9def3bcc77b89ea9de73bbc77989da9ddf3bbc75f89c49ddf3bac77789b29dd73af477589969d7b263c75e89909df33be451d8a489df33be47798ef71dd2352475f8eeb146e28e45128a271bee27144ed89eb13f6282c50e8a1f142228244fc89e913ae270c6a28997135a269424d88c49a8b263c6a289909bef3bbc77589b1136626944cb8df713213be677c8ee91a923bdc7798ebf1dde3bac7738a211446283c50589fb13d627644ed89cd138a26c44d989a31332005c4bd89809de73afc77989c69d7f26ec75f89bc9df33ba477c8a0c9dd327fc7648a009df3352477c89fc9a9327bc76089f09df33bdc77c89ec9def3bdc77989dd13be27344e389bb1a9226f277ccef91dee278277ccef91dd2272a77ccef91dda26e277ccef91de2268277ccef91dea263277ccd3d1a7625e277bcee91de62722774ceed1dd226da776cef11dda267a778cef51de2262a77acd3b1a7225da779cee91dde26d2774ceed1dd22672776cef11dda2622778cd391a6e25d2777cee91dd6266a774ceed1dd2261a776cd371a6a25ca775cee91dce2612774cd351a6625c2773cd331a6225ba772cd0711ba341276cced917f13b8e76c8bf69dc33b645fa4edf9db22fca76eced917e13b6e5f78ed991a62fb276bc0091276002a76ac0091272002a769c009126e002a768c005126a001a767c0051266001a766c0051262001a765c0091236002a764c005122a001a763c0011226000a762c0011222000a761c001121e000a760c001121a000a75fc0011212000a75ec001120a000a75dc8df11aa23c275cc8dd11a623ba75bc8d511be23b275ac8d311ba23aa759c7db00153ac63ec800a9d5f1f5c0054ead8faa002a755c7d300153aa63e8800a9d4f1f3c0054ea58f46002a751c7a100153a863cf800a9d3f1e740054e9d8f36002a74dc79900153a663cb800a9d2f1e4c0054e958f22002a749c78f00153a463c6800a9d1f002c3c580089d1b002c3c480089d17002c3c380089d13002c3c280089d0f002c3c180089d0b002c3c080089d071cfc0034e818e7a001a73fc73b000d39f639c80069cf71cdc0034e798e26001a73bc711000d39d638780069ce71c340034e718e16001a737c709000d39b638380069cd71c140034e698e06001a733c701000d399637f80069cc71bf40034e61800e1bec0024e5f800e1be40024e5d800e1bdc0024e5b800e1bd40024e59800e1bcc0024e57800e1bc40024e558dbe000a729c6dd0005394636d80029c9f1b640014e4d8dae000a725c5c9000539262e380029c8f17140014e458b86000a721c5c1000539062df80029c7f16f40014e3d8b76000a71dc4fd001538e627d800a9c6f13e40054e3589ee002a719c4f5001538c6279800a9c5f13c40054e2d89de002a715c4ed001538a627480029c4f139c0014e2589ca000a711c45b000d388622c80069c3f115c0034e1d88aa001a70dc453000d386622880069c2f113c0034e15889a001a709c44b000d384622380029c1f11140014e0d8846000a705c4210005382620f80029c0f10740014e058836000a701c4190005380620b80029bff10540014dfd87fe000a6fdc3fd000537e61fd80029bef0fe40014df5864e00226f9c325001137c619180089bdf0c840044ded863e00226f5c31d001137a618d80089bcf0c640044de5862e00226f1c3150011378618180089bbf0c040044ddd85fe00226edc2fd0011376617d80089baf0be40044dd585ee00226e9c2f30011374617880089b9f0bbc0044dcd85da00226e5c2eb0011372617480089b8f0b9c0044dc580120b940054dc380120b8c0054dc180120b840054dbf80120b7c0054dbd80120b740054dbb857a00126dcc2bb000936de15c80049b6b0adc0024db3856a00126d8c2b3000936be15880049b5b0abc0024dab854e00126d4c2a50009369e15180049b4b0a840024da3853e00126d0c29d0009367e14d80049b3b0a640024d9b852e00126ccc2930009365e14880049b2b0a3c0024d93851a00126c8c28b0009363e14480049b1b001414380069b17001414280069b13001414180069b0f001414080069b0b001413f80069b0709dc0004d8184ea00026bfc161000135f60af80009af705740004d79819a00226bbc0cb001135d606480089ae7031c0044d71818a00226b7c0c3001135b606080089ad702fc0044d69817a00226b3c0bb0011359605980009ac702c40004d6180be00126afc05d0009357602d80049ab701640024d5980ae00126abc0550009355602980049aa701440024d51809e00026a7c03f0001353601e80009a9700ec0004d49807200026a3c02b0001351601480009a87009c0004d41804a) (ReplayFast.packedGroup 6 0x364c6d78d551d69430e46690bd0bde061446750c18552238285fd08720c63e3a85ec1c1119942ee33b866f119a233c0c281c0a1730e0449e837ca16f1f143de90b586fa2382859c8cd1aae354c0e050b18a1a16b2857c5e30bd242b60ee88ce9f9f3f3c47150ab9dea011c82b88d8a1531b9c46c50a7919203b407888c3214b101c2ad50a38baa1a8a7b9c3471ee62382850c22104d5427e6b78eb8a13b23940f883591f0d426e38f87151d6d426646384dd1296136a84bcde91d71425605288c6a12723342f186850c7542460f881e503e623944678871117d423e1ee88db0fe2238a846c24f11ad422e46384dd12aa1382844c3dd0425421e40187fd1d7542161a283470c1d420e25384b311d142060f58216a0ff231c8118eb7095e13727dbc5271f6d41f6213842f11d141ee4718345077941e621d90778ff616b283ac8d10baa1a6a839c8e3068a0efa838c5d311b541be35383f0a0db238c1ec838d20d70efc49783bca0d33bfc0cb851f0c31419e1ec906583d60852831c80710023aea830c8cd119e178c7dc85770cc5416606d9058a0bf07dc0f5902520bb178c467505b824e232282cc0dd01c2230c23d860ea0af1fcc2ea85ac9f7323347dc863aa0ab238c160902ca0a706fc4665051919214ac2e68562a09f230c480904aa09b0f04471504b803a230a7f2c75f1fc94126463875509ad3cae46c88d70d523caa81fd03f192540f681e8cdaa08f40fc64a5045a07e325a821d03d19b941064638747096e136a81fcc8f1d9e324281eccd71daa336281dc8e3072a0ef281cd0231d6e179c30c4fd78aee3f5a81bc1f1119a07c40f581f7119e178c31c4ff79fee329281acff7194d40ce7fb8ca8a0630674465502f918e135c26d8e6f1c2a3ada816c38b077540ae76982f4a05336ec75a50278bb6207a812c661119d408e233847f1d6d40860e288cca03f1d8c3b088e3059e236280ececd06860a52755c5ad0b6e3aac7eb501b91960d140ce50198dde1bac80bc25711ad405609488c8a02712e404388cea023231c3ab84daa01f1a6c468500d876e238a805c25511ad402612988d6a00f19a4350500591ca366c6ce83d0a0070ef447150018772238a7ffc533022223327feced306660bd27fdc7450e9e3ada7fcc8cb02e23c9a7fbcca11da2328a7fac8c9080e14142b24ff3869a3fc641e88ca9fdf04d44674fed86160bd26f5c3cd1bd60f427f5c17103513fa618987c511913f9e47187531fcb1fec44c4fe38a3e06643074fe18ed63ada7efc74b0eb63ada7eec8c901a603ec7884fdb82d217744644e4591ca22fc45e8e451caa23a273bce79092639dc46681f11fb322f44724fd78ade3aea7eac8cb0bc6185a7e9c04511853f462f186169f9f0d0c1db4fcb9da61fac7e54fcd91ca22e473f88be9bb7376c75c4fcb8d5a1e527e4c7b111b53f1e41088da9f8b384c75b4fc39cee3ada7e0c7651d6d3efe77f851f032e183a7deceb70bce121431c4fbb8e5a23127dccf851f6f14c475d4fb591ca228c3bb88bc9f6721bc45e4fb18f5a1edc75d4faf83ca07ec7914fad8ae215ec75d4fab909e212c466836511c93ea646d87c30dd6207a7d3c40f0ab53e961678757076d3e8e21d88d89f4314742838eba9f3f0d141a68f9d9142238a7cdc5110a023aea7ccc38f110223927cbc1311f2b04d475c4f93919e21e426086609f23231c3ac87530152013446c4f8f87a623927c6ced51d713e2e2b985070b693e260d188ca9f0f0f444724f85919a149c2f2863a9f070c4c1be4f818dd63c1c15488d69eff232c28a8f7d88e6183a7bdc8cd0212070a7bcc69b11a13dde34d88d09eeb096446b4f73906a0d4c4654f719a5e34fa763cec718dd3dbe7638c6c9edb3b1c6354f6b9d8e31a26a2cd4516613da66a28b2e9ecf35145964f659a8a2caa7b1cd4516513d866a28b269df33be455f4ef19de22aaa7afcef115513d767788aa69eb73bc45524f599de22a8a6fbcdf715153d5e6fb8a889eab37dc5434f539bee2a127a8cdf715053bde77b8a789e9f3bdc53b4ef39de6296a7a6cef314b13bbe7778a309e973bbc5174f019e0228527a4cf0114253ba67748a049e8f3ba45014d499a9227d27a2cd4913e53bae77589e49df73bec4e94f439df6274275fcebf13813d0675f89be9d7b3af44ca4f3f9d7a264a773cee713053cf677389809e7734c44b64f3991be220a79bc8df10813cd646a86ca9e67235435b4f3191aa1ad2797c8df0bf93cb646f85fa9e57234c1194f299cd61d0c75b4f27834e232a792c8c3003223cc00d4f238d422342790c02311853c7e2f18f191e3b0d644664f1b919e0e34098818903bd3c662f185ef1e2f070c4664f1591963c3e286860e9c93392471e88db104e1fa43ef8f0e9e2707940e14f11825a2322787c5250a5a3aea786c21511a13c2e46784b710f21972784c5290a6a3aea783c8d70dce1bbc46c8221049d3c16471875711313c0e46d86e70fe6207a77ec87111393b1e6328ec718cd35165918ec516493bde7798a5f1dee3512779ceef1de63bf277bcef31dee28d2777cf011dde285a779ceef1de6286a780ca0f14223bfe77f88c708e2231277fc06b118611dc4624efd946628ec5224eef9dde3ba45034eef9dde35244fb4eef9dd63bbc4f34eeb9df63bac4ea4efb939a273c77acef5087a231a77ac0490872)) (q (ReplayFast.packedGroup 6 0x1dfa912c8cb210e47cc911c5e50c3148867588ebaa43f1794309521d8f6a421a90cc8e5071a233a787cf0f1195485e38c8ffaa363232c2f391b0a3f70e9c1d088e1055a479c464894506f60e0418888db23f6225c3be8777242e207a8fdc8e1055a0e9c1d0837b11b60c441c091e7119225148fd87f12431432e86583c91181486e1e388e523d2459a90cc8db105245bc3bd9217a40647ba8fdc8e1055a0e9c1d0837b11b60c44185830723ce23244a291fb119e0e341c988e51d723b2c84387e9114a3a5c41c88cb02f244ac06c88c30ba6482c46251fb91c20ab41d383a111b6479c46485d323f5485670c9024a41f386c70e9024a42323342fa84850c7147ee47082ad074e0e841bd88db0622479c8fd9211103e1dec90752138a1e10cc2d652118fe2236a900d20111b1483e46483a907561dfc90488c30a1e482c462520da03635ac7c4520ba14a2322904c6e711b2011c8fe520780c63ad2902c5e30c31480e1e388e5219647a445e51fb91c20e9c1d082ad23ce0dec18891fb11894806137824b04d947fe6ad8eb4a3fb1b9c874822111b147ee46388c90e321c848fc84dd21323bfc250846d1186406c2ad80f7119547e625784b71d6d47de2f1861aa3eb421c8b751f38a2e140c84351ed82f247b28f8c0ed118547be2f085db042d384646288c71192137426b8e011c4a38444748403094637f42ae51ed81aa44aa8f5c3f5118547a60f986911199479e470830f06f547962ec88daa3c7144c2869030a3c31d4c89e51df84b609844734fd59192232c7ea856310723eda8eec4250b6216b42908faca3b7230c00c88f5003d3d3e203840b1192036c7a751d99256475e7d488d6a3ab15bc2da4ef7918a128c38e87251ded3d3e0b381249def386c75b4f3d81063ad2773cfb70c7537de51d8a429df33be4778cef11bee2a3c54d4ebd9d7a3b9c79d896b12d23cf44bd88f712f937de6fb8ef71e9a29345258f4f14ca246453351d391b62cd42ec8b32a3a3474446791d311a22f240f68bc6a3a347444728bc90d162f1a8e9cbc9221e2f1a8e8cbc9221a2f1a8e6cc851d9a321a8e7d1cf11b247344718753195947368e688c719560b4c65651cfa39a231c65682d119554736656901f1955472e6678ed319a1472667088db1fd2337a8e3cce71dae33a28cad195119e471c4718d1b1f3234628e3cd191a3646548e2c87b119d465668d90d91a31470e68491c311c246544718ff31a15470e6848d0b232a20c447151979a1e34448cb91a3a19623928cbd197234623828e0c171034546fe0bc819e9c0f381c47451bd88c23ada8d5cf73235546ee6da8eb4a373043408188e6a36f2fec3548bfca36b14342ad51b3a23a416a8d8c4630c2946be31c88cca35b233c25f85ed204946ae44a83b6a333233c3349198a3533b4475b51a787060d648b351a58bd2061446651a39a1e0d6c68851a18a1a18628cfc619119546766938d28a3370d641c151998bc6409282cc0db20b2232a8cbcd0f1f5634428cacd091ee6342a8c9c5e322414646470835f06fd463e41e83b11f3946360ef88cea31703f407c88e6a31308fc4735187919e07e40c281dea30b03fc0878eb8a30744fc8c0c959105145fe1988eb8a2fb232c0ce8f2706a245ee0ba8eb4a2f3236c3de9160a2d345a44725177944a1254513517580de0a528b9cac10a662b0a8b8c52f11d145be46d8fe922c145b6474852f080615928b5c3f1118545a6424915ea2cf2394865915ea2cb1ef446451639146238a77dc25111f63dd27f4c7bf1fd2238275fcebf1df5458641388daa28f231c0229146a2bf22fc472515d919605c487e515b9196036c895515997f61ac45fe5157981a303c11c824311cd438e87188daa2ab05c47935143a28644ea8a9cd9f21794546467817b00f207828a7c8c7212a02a40369124a29b12142498eb6a2970e6c75a5149808e451e0339094a28b23044724fdb82da3f6c468514391b2253c369514191ca22ec4af88c0a27f208c46d513d913a238a89dc6d111b144e645d88e4a26f4254885c0671185443e887910aa26b0d341a29133913e238a898c66f0cee233c0b888cca25f17642ea8216a25b18ec466512b834a232a894c76d0efd449e464840f0f8e156a892c07900fe3ad2891c7f30dce208a890c8cd0cd218ea88fc8cf03b6357c0ef511d821203ec75c511b8b6216b47588fa0a2331fc43fa91178776238a88ac171030a1862889c8cb02e20692888c6c10d8a23a2887c1fb0ce2233a886c1f703fa2344885c6791199442602680a4a20f1c6c3918eb6a20b1cd4399837ca2071fc444c5101810a404c75a50ff9ce21dfa87ec0db1e4d43ee080810711cd43e60ee88cea1ef11a42f68610a197432c42b88cca1eb20a44ad8820a1e71fd42e9881ea1e3231c02380a6a1df23340c281c2a1db236c843882110461e9c875c7e31d7543a637386ef21cf09ac46c50e59186007c8058d731bc23ae2871c82712c6208a870cf0f11953e463ab8f90a1bf045475c50dd89c2231a86dc7f5066a42a440f505da0ba233286cd0d7073a239286bc8731102238c1cb88cea1a3434447150d586860dea869c8e310da43463ef88a0a19f09b446c50c9a19223ec7904d53918635bc6bb90211aa6006a866c86b11c1432e7d5836311c143264618d551aba006a863c0ad118d431625188c49b27) (q (ReplayFast.packedGroup 6 0x474a93dcb111e8b3d1457b527995f63d167a28adca07b2b847a2cf451589410e5648f459e8a2aca7adcf45156d3d7e54c8f5e9ebb2a5c7ae51c9a3923d6a7acca931eb53d167a28f58a3933d1454a4f5794ea3d5a93aca731ead3d565388f549ea729bc7aa51c7a38e3d4a7a8ca6b1ea53d167a28f50a38f29b47a2cf45149d37de7a28a529ddf3bbc6fb4f4b9e9637da7a2cf45147949ce5208f459e8a28a275fcf4514593af675e8ebea5534aa475f4f719a563dc28e1cd2d1ee13cfe4b48f3e9dcb25ac79f5197a32e3b948e15277a4ee49ca8e5d1cb238d49de93b9274a397472c8e45277a4ee410a8e5d1cb207949de6669276a397332c8e5527da4fa49e293fd27f24f547368e691cea4fb49f4819527fa4fe40d28e6d1cd1fed49f693e8c9ea4ff49fc64e51cda39a326a93ed27d208949fe93f9046a39b473481f527d990649f293fcc8124fd473663f91cc9db72f6476d5285a50a49ba943d28725014a269449282a5374a6c94b529da53a474294ad29517464a6294fcb7b253d35166a292709ed33da49484f679ece4a4a7b2cf6525493d8e7b192a6a3a7474c5868f609eb32a447ac4f5194d23d42775ceeb1e013d167a28f489dd73bac7744f459e8a3d1a775ceeb1a913d167a289e31e86269c7a04f3f9e7e3cec4bf51c5a1b247129bec72b11ad4dee41893799ee6238a9bbc6a3261d4b0618392c0a34f469c4705235a46a231a6a9cd691aa53ed67da88e2a07340e446552bfa57e238a8b2d16511b549ae93588c8a2eb3b348ba5137887644da923c46d248d4dd623688c4a6e7470446551e1a3c2238a813d02711b543de87b88caa14f036c85350ab808a42aa87ed0fd1195448e89188daa177443c85d5089a11223427f6ced31fd94dc634d88d09f073e0c4704fd19fa2232a9b7cefd11c53c1e3758f06a6db3fa43e4536b9dea10fa865c37b11c1435e86b90caa6d3068c46550f5a1ea236a85cd0b911c1419e83388d0a09f413c7904deb9bd623929b3ced1057d4d960f088cea6c7076c4675361879a23929afc665119d4d7634f88d09d8b3b142e5535b9052236a9acc69d11a13b0e76184eaa6af197446753558cbe233a9a9c27111b14d4612888d6a69f0dec470534d917223929a5c8b711c94d2626e88c6a68f007c46153458036230a9a1c12b11914d0609288c8a67f18d4466533d8cc6233a99dc61311954ce631988cca66f18f446653358c762332999c63711994cc630b88caa65f1854465532d89b2231a995c89911c54ca67688740a64f3b5c3ee53259d9613fa991cec908b94c8676a87a4a63f3b0c05a531d879e239298dc1d9119d4c667698794a62f0fcc46153159136238a989c1a111954c4610c88d0a61f085c468530d8ac62322985c38511c14c261bf88e0a60f0e0c470530584262342981c21511a14c061df88e2a5ff157446452fd8aca232297dc55b11914be62af88c8a5ef136c46352f589ae231a979c4df118d4bc61fb88c2a5df02a446352ed8c22232a975c60f11954ba62b088c8a5cf02ac46352e584de2362971cecd05294b8613988d8a5bf029c46352dd8042230a96dc01911854b6641288da9d833b0422452b59d624ad296bc8c70eae137296ac1770bee2332969c8cf1c6638d433152d188162312967c7b121994b3636788d89f3343647cc88cea597238c4178898a593236c2e9921d21ea1fb484352c78f721ebc75d521d91b6207c90e8822a58b07940f892c3919e21c447252c1919a0c2c1b8909f03854afe0f281f1119e3bf447252bd9012202c47452bb91b61bac3e0881ea57323841ed92b786b2495a95acea3245d468e4648fb70ac53eae7d591a2a567135c86e8e631cfa48da958c8cb08da3c52957ced506094ab62bb87e70b714aae2f190c29d7b3af44d552a99d7a26a28e9d1d3166d4a9e8e98b38a54b474c59d52a397222e52950cb91172d4a7e5c88b92a53b2ee45de529b97722efa94ccbb9177547468e88bcca52f47445e75295a3a22f2a8e6d1cd1911473e8e78caea397472c66951c9a392338a8e3d1c719d54a4e8e98b3ca523474c59f528f97222e62946cb9117354a2e5c88b9ca5132ee45e0528797722f0a942cbb917894a0e8e88bd0a50347445e9527fa39a322a93ed1cd191949ee8e78cb0a4f3473c6595277a396335293ad1c919c949ce8e38ceca4e3474c5a0526fa3a22f528cad1951a393bc67788abca387470c6865197a32e344a77ccef915ad3e9e7d388c8a4db15fc2b98ebaa4d70c24084812aa4d303440728eb89f570d6c7d588e0a4cf1cb4470526586760cf475c526387ca0f844745261a24a077292fc8db0fe2175440f525da2ca236a92dc8cb00da3e2292cc8e51ce239cc45e52578702238292ac72911893fa67f488daa4a723242ae8e2b0ab545963f891e5103d409e3de90269fb7236c7ed816722ca207a928c8c90f7a493e2ed855aa49b212486651fba3f62312925c81f11b547ee39691faa49316b42d88e2d244144de4638ef5086e44da923c8cb1dfe11ac8f8819ca47b3bfc91e52458e9a4532921c40711854906206840311d148fe46288c90aba18ac251523d8c1203dc0ce523b9d463aea789cf13119948e61ae8386a46f388475b52358efe48ce26b84db1d02408a918c1e5042d48be7198ebaa45b232c2f384630c3148ae7db8564a45320e430752278eca) (ReplayFast.packedGroup 6 0x44f2a16ce19285950be7408eb6a2e314ac8b8542d9c2646ba890c52b0a5e420a9ddc8cd119e4eec2f192b5224150ae7b08cc718ee3d0a877cf1921de233aa14c8c7224a4b9aa13c66f2262233c0fd8f169acb087c8154d439e2642f46a18d6511cd509610e92e29df73bec46b53fba5f6494c9fd5423918e10cc23592f4a84323948869360a177430c85d910d11c9507e57a926d15e546ce47c80e923655076968840720b5506e1068f76a833231c8fc90dc9fa711b42398fd3118d505e4d192d1134950565a191a51689504e67c906319ed4866336867d243150464618401218a37ec9f9540f9586042c560540d81b6038406e92eb08e6230aa05c8cf026206049b25189846e46227e0c7691f81437e03a80711d693ffe7ff90dea8134bd491e85aca80f236402590a0a7a716d48ea93d2a80b29340408a4aa807303c1208c0ca80342f46ef9020a143428446c53ff9ace437a9fece2f1c5a4cf29fdce97210d4fe62848521210d4f6e9ed91609f87386c7e153f788024fca9face35267d414e88e9052a7e7230c8f5894f25e14fc642491aea7df3edc97f53eda29a21348d753eb82e63c9a9f4ceff00ce45aa9f3c173225546f623a91bca7cb421c9ad53e391921f047d353e186be42d29efc7e11d7541de21b9076a0df41bc46153dd9d7617ac2b7933c9fef3aec8438ff6a78b1fec4524eeb9dfe019c9754ff7908e457a837c40920dd4e1671b85b4a70310dc82b4dab9b5640828e4ccf9101a33da75ecf5b1d7a3d4c7ae8ab923923d6457190431ec64e047af8abb159e2ba47788f5715aa2bac6a28b0520664e147fb8b01239e2d5c5a98eeb16de2dac5b39299251a4a3c950929323a24a5c94e938725223b7476f8c09180e301460e8c19182a30cc6178c2b1e92312c62393c4a7b725947e353d9845e40aa9ebd087227d4f568439138a3734ad4896518ba31646e475c53d38aee3aea9ddc8cf1f324f0c9dd53d182ce086a6d9cdb31d694f3e2418eb6a79b30f43618c3aa78f307c60d938b278d4f2e24888e8a7931e9c42390cca78f30cc6178c49188a4f167808f6118f231dc9c68f43198e49da9e1c6690cee48629dcd3b911914f061c48393277f239433788cea77b19ec3359218a777178c99e53b9a23a4d0a9dbcfab24ad4ed61c688e5210e457a9d9c03111854b4601992d111854ec603080691d694ebe156872f11c14eb621888e8a757232428c920aa75330a462153a7985230fa94fcc0118213d167a28c169db7300460b5283a5063b6a94ad2951db54a865b192a0a08b411494f53a596c64a7a93dd27b1691474e8e98b489dd749ec5a7503da07a2be27a0cadf15f1410e56f8afea4e32ad45634f59956a2b328e3d1c71eb13d467a88f58a54b4a947a2cf4524e24a0e9419047a08e41168228ff79fee49ee93d9279a4f240f681e8f5b9eb6410a91ad0ff2469354e6ba8d529eb73d6c8e4d1c9238f37dc8e35231a4622342881d10311c53af675e8f40a5534aa47754f4ba5523d2a777d2a91ddd4e8e9548f40a54b4aa49524f45a5523d12938d2a924e14a0e9549282a08f4aa48235045a55241127fbd2a91fed49ee954927aa4f34aa493c503da55240f2821d2a920853d6e9548f5aa3934aa48e451c7a552471a75fd2a91d7d49ce95492729bef4aa46fb53a18d2e221a9cfc6970d994e7634b86baa7371dd435c53998eea11029cbc80f0f954e5642d8600a72722142ff5391910a16129c7c33f04f93bce1b382349ddf3bbc7794f419dde29527a5cf4b1e813afe75f8a50a4e749cc5284eeb9dd629427a0ceeb14ad37de7758df6a32b4654691519799fa465a7a3ccfd1e8d49de93b8cf4a4fb49f47a0538da4fa32fa774cee9197d3b1e6278ec69e93313c7a4538b989a3d229c4cc23186d4e1e6108c36a50b308c61c4ed99db2302a949d29318154a2e9459284a5334a2c94c5281a5024a629c2cb5b16e54e0e5ac8b72a4eb2d645ba4d459612351281acb0920693be677c8af09eaf3be45774f4d9e9a3d5a779cef324e94e067a692749d7f3afc51f4eeb9dd628fa939ceeb24e54dfe6928d289e7f25ec79f4f3b92fa3cfa772c97b1dc935264be8ee4a397472c679527fa4fe35227a0d27f19813d0e93f8cbaa39b473465c4d49a39a32f2775ceeb14553bbe7758eee9d7f3bac75f51959a2e46528cbcd03232d3d1e6809196a4ef332493b527d98fa49f2774cc7b24f93b1e6318ec69e9331847634f6f98be3dba780cc5d1edd3db662d8f6c9ec331647b64f6b98ae3daa953cc551ed54a969528c129e8b3d1460152a59e8a2ffa76ccbeb1db14a4e5f48ed89dc72f9c771529197ca3b8a770cbe31dc13b765f08ee09dbf2f7c76f5271a4e23b7276dcbdb1db93d167a28edaa4e33d145ee5285976e4a1294ccbb525094a1e5d99286a3a32ec49435289975e4a2294bcbad25114a6e5d5929aa53b2ea494d5283a5064a7294acba525393d167a29294a5073d145d3528b971e4a2a940cb8d25154a365c5928ca4df2e24946528f970e4a3a81fcb85251d4a865c192a0a5472e049505047a08e4a8a94fcb7d25453d167a2929ea08f2dfc7a2cf4516c141165b28f459e8a2d1a7fbcf451695351658f8d44a06b2c846a24f69963a3da2819cb1b1ed13d9e58c8f66a39f2c5c7b34f65962a3d927b1cb131ec949ee93d8f62a3a72c3c7b14f459e8a)))) (q (q (ReplayFast.packedGroup 6 0x51e47cd959aab93143c97d55c7868a4032ae2d343120e3c42ae1c083097e3ad4ae0cecf1ff556fe33786a2ab7b24ac98355bb82e63ae2adcc8e31f320b3488b55b78fc248ec9ed55b5944a437c51355b391c63e6498055b19f6e3fd2ad2d5a511b156be1548eb4ab5b143c88591e2ab572fec1158bfcab4f3edcad355a991924c3497f94510a2656a2930d261119d56a646180472b25569ea4e8f16ab4b011c85055a3839a0f0aad0c8e3059a4032acfd12526c5567633486a2ab3738cc2db55999e82474aacbc067206147c6026840723e2564e20788d7080e564aacacd592179564e46180672b231044203958f9186088496d53eb81aa4faaac6d0cf124e4b92ac5c2cb1d69561e462958711b655d4ac587f111c60d1480682cd0fe62362ac5c72d11c13fde7fb88e4ab13200c8af5587918a423c39688e0ab0b293425f8a4aab07204c89c5581a6aa388499e557f9c3e388c812557d87d23adaabdd2d50bc63c9aabbd577119d55e6026815aaaef3f5c99e55758fea236aab9c0d127d53aae3fb8eab0a1251e290dcf99243555c61b4818b1e2d55be06a8f26a3d344348f4556da412235aab5c35f1e2d4c4e06c8173262555a62d789570b61559e2f6932eaacb10cc28d85acaac714842849506aa030c34a8055618dce557e3bf88ab2305557695d85d311b5556e1ed88e4aab325843bf555782f2036479354df9192537c9865555a5ea385497b55538a0a421aaa8d2f525ee3854740909aaa9f4ad4986554d918e10cc23d92f4aa9749947c75549a27e22ac3bf55478ca24bb2aa1cfc11026550aaa2c30727c1550e7399144a7cf03549f35541860e0d5485a5521983e30cc7a4948f198654829c6cddd2611548660d9521185e30f461d8c4b04ca3c0475c8c7928064e32a9fc85f266954f63bd934d1f56218c85a50239196408c81c8e6525d552ae96281e5295554866619520aa7704d48c65539a11a54de1119318aa4b0ccca925535981e24a4606553397f608c45fe553191a20f6ca97c1f1260554b60f29302a9f3232ca7c88c8a857140c8cf538d982a4e346159277188e50aaa95cfc1228154a67d59308aa370d7ca8d5527949a12e45255447a53a2bf4a2392a2aa3f2d345b35447a88e2d9aa37c3571d69548e65a8cb725a70b5c16a8eb4a9b72324818934f0a26536aa55d4ab25a642447528ebaa9fb523ca7e8cc3183e30cc7a4952328de30f4a8f8c3aaa4b0c2c1a480ef1ac9548e66194fd2a43523c9e3551f84ca3ae2a8ec4992671460e8c188daaa370c1c9845519987a24b461d55178ede1dfa8c0c8db1d1e1ff48c0921caa2b3f043bf551391ca3aec843885322bd5446a6e88e4aa1f3b941f58f3eaa1b232c0719030aa171ff48b3550997f61aac5fe550791b63aec84387a926b554169a8892720113bf677e88e2aa0730f461d826704ba239aa80c3091d7153fe46580db206153f663986ef18e153ee4369140a7bb4f74467522ba4562322a7cd1a3233e1794a7954f78ef24512a7ac361217953ce3d587b51d7553c65618f09158153be3b7877ea1273a8484954eda10e21448a254eb981e08f460654e9a966449497754e79d9e4492a72cef50eb25342a71c5d311b553867db88cca9bf254c97e54dd9dfa238aa6dcfe925f553663bc9140a9af0d2ca1254d59dca0fb479f54d3a24a5322a68c4d52129533e6f78eb8a99b425448c80aea997431c84a8d5f29655326863890b25cd531e1838eb8a98b141428c94c39d76421c3d59160a983232497e92fb0f6a3edaa5fd2fd12b24be2a5ed125263552ee8439160a97305ec7c454b78ede3b0a884c7590ea61d5c88488d8a96b4aec46b54b385860b2475a54b190ee21b4a2b54af83d62392a56d2c503e65192a55d2d3247552a647194a12655529e28b85031d75529661e82651875528e0778eb8a93312eca4c54a18fe2236aa4fcde120b552767848ed71ffd526ea4580470a36230aa4cd1010962525e7678eb6a907039c07194830b5952564678e8d1daa160c09f9268a927010402188e6a923238c4388f9ca91f32d43b88cb6a91b42841108de79bce4b82a45cef502a616b2a44d30d256a16d2a43cf9b2619521647192c51f395206a4092f6a90710cc46154818b2e4d5aa3fcfd70be64cf2a3ecfc11fb151ee88090aca8f31f943fb8ebaa3d347a4472546d8a7251b2a3bcc3d04c630eaa3ac3e9264951ce232847d1d6d51c65619185158151be60d8c2f18963c0463c938d24ee331c7a18c771ec231146238c3d187630ac1318c151d6a303c1228c0c9f873a047e1546d8a6e3aeaa35c8ab22c55166a2c88e2a8d312c425d91011d9a1c5c75b546782ee05c49ab546582ee05c48125463a57a1a1c8af546199f2499467b545f865a3ae2a2ec47b1185516e4638eb723f2119486e5459a58a44caa2bc8e503d6233a979c43525e551568fc88cf1d6e05c425890aca8a712ec2588eb6a8a32324986894925fd513e467817902624632a26c8db0dc61dfc72a935aa8971f7c3f48fb6a893088c8f55439894a50e2a23cf631699511698889252609510e7a39194a883504c7a34f95919e232c895918d01aa03bc7ca4f2f919e232c0be8f2ea87f12a425a88e8a87b2fec1118bfca8772bd409b8af2a87312b4474543791b6177c376924aa86b088402592daa86723342fc93331c26386c9a454318efa) (ReplayFast.packedGroup 6 0x555eaab88caaabb423caae53e7a7ce232aa6bc2ab29ad47b68f688caaa8355044704e77a3d239daae2d5c51191522e8f2948aa993532446353dba7b6236aa6ad4d511855ad68d2918cad670d8475a56b18ffa468aa5fd4bf11915abe1af8eb8ad5b0e4c98056ab8bd64bb29efc7eb27bd5aa6373921d0fd61f8484394f327b55a9e79d800f1a915a964389024ad47303c35f8c0ca53f30ac616929f184d39ce73990ccad4320bc9bd92569a9f353c473569fad3e23427f0c7671fc15a7e2ed8f76a36f54cc8db88d89fe34dec1d391c51f394dee9bd8ff0ad3b2344334935ca81b23240b3940d26815a6e468867726b95a667f388d89f8b2d0c96a8b44a9a7534c4635053a0a6233273cce791f8a4cda97cd2f911915a5e8029124ad2b06cc9a1529f984a54d494f56759d7659d47179336ab2b23348a693329abf357caca56939dea01342d6521598ee49f29f8c8e30ff61d2489e53f5919a21249fa93f09c2b385490a569180f63cf2b47ced524d95a367b7927d18ee5a2e7b08f6d2a323102779cef306715a2607180e701b641dc4614e2b9c5638cc2da5687a29a4cda7c6c13b1f195a162d689210b714fc69f888ccad073b2475a5681919e21c499e567f9186235c7ba93510446102c8b54f7d8a363df28a4d149118d59f646180e3008e00c4110806725b557d647095f5269d59ee46d86eb24953be69bd8ef89ab3356475a56799d3a3a4475d567795c62b9456c940f24e159d674b8e2b1d7539e699a8e79266d59ce4718757227959c60b39304acbf597c463566f8e5a2312b36cef5009a011c2d68521118559ae47182c5207559a64639095218e0b2c89256679dae3ae26ced34f1b3a4c1a917c8c9081e48bca6f56659f5606d499956638e5223127f9cff3105e4c1ab30c757118d597e3ab92f4a2eb08b48ba565d949a292ca939101119d3e36a0f963d1f19566694e929b17424e94b239598acb729348098a4aa39733148e58cfaac03230c79d80131a913d767ae9600acb304fc9b1547fa8fe233ab2bc4cf26a95956465850d21de4cc2b23caf50af22bca93ecc7924fa3d0cb23565388de3adab28cea51f354be697f895725f151fea3f8ebaac9f1fc446d4f3391ae23641118f32ac9b232c0719596ac974b449a0543d82e63c5aa99d533287a230ab24c0651d6949fe93e927f2c8f331c93b56459f5646bab21cac328da2b02b20c8e510e251f2b1fc8cb0a3611ec9765639919658e475d541596862d14a0a85ef119d58f657a8af32c7715e409f88ceac733e84b1bc5eb266158d6466933712be4ccab19d1e9258a079473b88cf29ba483c7fd56319ff644f2b17c6eb11b558b619a900cac5721bc47251118a5614bc8888fb6a9cf539c75b534b919a178c99b4e519ca24d2ab14cfff1581589e7e091449c834b14987522fa5f616d43dc87af1d6648ba71ece3d1c8216d2afcd13d265652c441c95f8ac4b1bac46d51a9890e46a2b11c1e504353e4e46785e31f2558861ab90b4ac3f4dec1a2932aac3b0d6485e561b9dfe144c3049030ac2719a43379612a1bf4ae447251a9892e46a486f56198dde236ab0bceff08da3e22b0ad50d1185584e47292b911995846467960f8cd219bcb06c8cd2c170d64472517f865645fab04ceff0a26581e3048f26ac0b23340b98f271ace3c5ab01d2f52bee4372a2dcfdf25ed376e6b78ddaa8e74104463947328b61d4497a4f5fa14a23226a2c8e511c60e247c78de326013af6471838906524132a0bc5d511b554864388fd8ab97232c0769596ab9f573cae59520a78f572cae793c6a9fb572cae794fcab9b5734ae794172b963af293fd5cf24fd4a96ae694172549411eae69417208d49e6a0b95cd24f13d6eae694171eb53d5e7ab8d44a06b3d5c81a52a9a82e4aa27a5d4171e953afea0b8ebea4e7505c9394df7a82e37da7acd5cd1eb1471ea0b91c69ddf3bbc7af53a3a82e4e8a7a2d5cd282e3d1293ed5cf24f949c6ae69270a4ef572c93b51cbab96472a774d5cf1dd13d0eae78f42a39b573c8e6503da82e573481e5045ab9a505c8225283a82e5734941527ba82e573493d5601ab9a2ae2affd5cd15753bc67788ad4ab2f565c46555fd806a4beaad6d5ad0a1a232aafdcd6d25b957e68f48fb729562332afbce1b1cfa3adaafac2ad26f94dee9bd834d11c157ce46d87bd1e0557c646d87f1297557be7db8f091e2557b6aba83352bd747942da4f739ee622347cc9002abd311b499755e7918e47e49a455c7ab8e238aaf2c6e711b5578e2ba856b11d1578602382cd2129577e39688c4abbb21c4ad94ddb9bde376aaedc8cb068a44aaaecc7f92631575e467935512ba4d5aaeacda72011353661e86c718753c969a28f251a9a239aabdd57b0bc6232a9d3c0cf01be3ae27b5d2a71ed654649d355d39ad23ae2ad7c8e123ce0aacad755d19dfe3bd426892de9e9b1d34776c87922793be677f860d29fd4b560be92d5119d3d5e7788f5715b62b6477c8ac1123e2b0a777d4171dde299c5328eed1e995466628951918a5573e64c95cf275e235aae7c72b1931572e678957519dd3bc677895cdab9a230cae588c9156203ac55755cd9562148c55755cb955e144c5585417918a26944d194170822232277ccad31df13d369d18f4caa132b0c29b8ac0a87b50f4a8488d6a9a33bd4a6855c99192101cae4559b8fca)) (q (ReplayFast.packedGroup 6 0x30746198f4911923d645718afd1ec62d345b3928f252e3b746038c19185e312c780927d18ee3d846238c2b182a301476f929d1eaf4a8c9508b7723a6503c9388f40aa0b541446b5795a2c25e5484350359de240d47ab9647119d3d5e77890351eae50ec5854ef19dde3bc45678fc5119a57fca078ad89f8b3bbc7788acf2bfe45cc56d5415a82a3f1446551b7a36e235ca99915911b140d65829034afbb1474bedc83325d54b3e470882d259d5f669a08fdd2a015f5e433872b24ad5f561ed9161115a2392777ca8f1ddd5f4e7a58f531eaa2994a0292a8afa3232c2868fd0aa3f5e4c465941516ba2bf47b38b5116d640fc94b8edd180e4f1c6028edf253a3d049518f652a3d5f3e46287191d6d5f3629f9634ab571c6475b5159a2b256ac461538fa71e09eabe5cd5d1d695f2646585e32bd150d6a1a88c2af8f53cc98657c591ae088418391891df6402413c802d11cd5f0eb0c8efaaf83232c23692eaaf7f4dec4179300ad4b233c34196a4af7b238c3f297b8af772234ad957b991c621dc89e568791c623348f495f928ae5a1a911c8cb0a06488abdbccb51fc232dabdac08125bd5ece26088ceaf63473c7b391cb961650ec57e5535983e30cc61a8c252a6a30628e6cf43239a331c8e557af86ae3e1a9ced39d088558b6b1688e2af5b0cd4ad057ab8ffe4c9abd4c72911895e9e7568ebaa8af21e443794569f4f23243e085d30a1a3e9abd2c30f11ae1ca446257a3890a441abc0ceff2f015e860369206af3f1fbc925579da58a21c48e2954baa96239290ac8cb02e2456a7b6cc4518823dbc7b69214af370e7c0f15799919e232c895971f24b64494934839f21595c9e463875f2e4d5e5ea2188da9c7338e471885b4af2b16b471685b0af2731ccb0c8c70a64304fc8c64e4f9c9e4c82bc8d1e9258a3f62bc7d30d1c6a467abc6d305043617448f486a2af173eac42490b4af133eac7ec57878ba616b2bbac30f2ee9594697d965125f15e16bae81a8af074dec1a2932aa3af479418791d6af0311b4818577f86523ae2bbec0d91d715deeaba888f2b6555be0bc956eaeeb5dd446d552191ca1a0ca9057798bb61a8abbbc8c92682236c18797758dd6235a873cfab1fd221849834de79bce439abb9d771129a4f4abb8c5b10b5a3a5c7eb5749918e4bd4ba4908a9d534cac7549132ae7b1454234973caedf238c89989671f395db620988c4aed747942ea9304aed330547b08c3118895d9e1c69300aecb3fa4432934eaec719bc851552daa5a23429bcc5d50d454dee9bd9378aec3238cb278f04a88f233c5cf9647288d5d7e46387552e4d353e46c90e7219e09e46a7575d868a238439688c4aeb7229c8b057599f320e348124f2584f23c92babc46d1189563e77a843327674eccac757558582445aba9c391222d5d4639688c4ae9f4794987574d8e5a2382ba5ceb11d5a4cf2ba4c75b23f15d1e4668f17223a3ffc9865745918635dcba1cf2111f64d12ba0c43b11b1376e8c690ad1bb636941ea4d59aaea1fbc88b4da59b6a36946ac541ba3ca506ab9fc8c9223a5712b9ec5ed0c355cee351935d23ca086ab9cc1fb221a233434888e49efb3df4465570dae1a400ab9bc8c900625b4a755c047009a230c77a8eab2cda3f5c2d85735ad7a14347935711ae224612b99c46d118959eeb3d88d6a8bb3bd4026804b118e5174b2f57318e5a2312b97d26927715cb63a9913ca5870d640b892c2ae5700c446b5729881611cc862572788764bd2b92c8e1061e42d2b91cda322495c8647187f11f39510e472937f2392510ab8fc8cb02e24dccb8ed25b240d5c6e46c8de91bea56329d6c42927595c66b3888d0ae2f1fb42da56bba5d642149bd88e2a03f407cb5d88c69b67368c6d957158e9a579ab87d70f11c95c4e246848920f95b7eb6f8eb4ae233b5ca36570faaee200c8b356df82fe5b7ab86c3c7260d5c2e1ee907511b55c267ef92f4ae033bd4b8050578876415ab83d67d11b15c1670590dcae07392c4745701a03e028c97a56ffa6ca37cc85656fda31a36ec9b254278cee2334470835f26123764a1356fba3223ae2b7ccc272a6a3092b7bd0d726115bd68e2913cadb75b6c46756f3a4965bc674c913eaddf235cb76c36105524c22b75d49d297d58ce471914d2c662332b74c8e30e8a21bc89e56e7919e3a2c43b9576adcb570c7c856e3aaea1fc4ad056e1918e453ca5982c900c6534ab6fc065035140a68c6902926c95b764718f73125e56cab6dc8710cde4092b6cc35711c95b5e2ed88daadab2324204840b11ae5b4e1879340ada306a4b24c06f2c915b3e46492fb23ca176c98256cd9f863f629dfc38b072a4efab65d43f28723adab64d49903ca4d92a97c3d92a5d5796af28fdaad8f564446b56c5866a2362b61c7f311b55b06463901f2bcd57e6afc88e29de33bc457655ff9de22baa777ceef2bfd5afe0c2817125d95af629188c301ee147c46556bb8eb20b4c47155b78fd656daa4ace8b292953a6a7488c6a95747a4a5554c5a98a236ab54d6a911b559d674b9674ac0b58144654e419c822342ae1c07b2b85520e06d9482aaa31ddcaa8549ba3ca526aa13c677284d46ce8d988c8a823504446256b9a7ae236a959d2b3118d5ade90288caa0cb41944684f4d9e9a238aab9d57311955786af088c6abd357a446553eba7d6232a989d3131195) (q (ReplayFast.packedGroup 6 0x3f2660f92852ed135669bd975123ca3564915c7290e62479c46b4d59894246d26cac8e108c611e4a8a88e523ca23346ca83591fd21ca439884a111ae5c9497d850d11915ffeba8846308f21b9cbff87ef0efe43fc75b8e7f11495ffebff8ed708e6118c23c846d14ce3564468930f26064794373922b02ce2c2c7e4964319fe3fa4a8a88e51b8a36fca308d2111c63dc48ce8a3b17ae238468a8d95232a2ddc7a38dc72006445c83d83431bd2378c98e8f8f1f56368c38c849d1d6e3b4475a911f0bc658e474f93329b8f2384b1e8fe911c645dc23184790dce5454bdb8cc308da299c23982c50596371c39487310e32309c85a934f1d6e368cbae93cd1d6a2d74b0093c69b8f238c16582c52c7a3b5c8bb88e508da299c2398f87263a371c1ab8ded0c123e8475a8c3b16ba1ea4b008c27278d3f2698186e719fe3fa4a8a88e51b8a36fca308d2111c63dc48ce8a3b17ae14743da87b31f922b6c61388e11a2a36548ca8b771e8e547c801911720f60d0c6f48de31fa24c747c788cf2e464d8aa8fd0351dde3bc4a0a8a8f236e58f4582903316aa45dc7a58f531eba2b445738b01239e2d445b8927524de4a2c94988e111c65edc66182cd011a0b141658c5114964aa47a88f5915c62bf47b18b4d16da40fc943929118124e246e387310e3242d49a78eb71b465d749e68eb51fa258045d08f5b2a3d371e47188e51f0e4c741ab8de31bde3ad4980911f2eba3f42915c8c90f6a53cc28184a124553566231847926062344373951511ca5ffc6e28dbf28c23b5c69088e322ee3dc48ce97b7198628ec98791e5016e02e45eb846d14ce11cc4618eff1ab22c2c3f9963d1b8e4c747c78fe11f56368cba887310e32128424e88e11a2a3adc8ca8ed1279a576439483592c86235c6138b77236a479c018830f19fe5d741a18f4716ba3ad4b0093c7222e37a488f97d10bc65fecb1c93330a7240529e3d0351de23bbcbc98a8f236e50547a58f531eba2b445658ae91602473c5a88b6b207e37dc7a8927115ca2bf47b18b4d16ce4a8c9448edd180e2c148198b5516e249d4937928b25264a1c9488c0927120b340468c5114964f1c81e8c0523a63b7c9d2929aa36b46d446455d991c2479428e95d90d4a1abc46b92fb23ce00c4187975d068642347e88d81119e0b6489282db2ffa4e3a6e3cdc51b7e479493292d89ab347940b388c91ab2145c25092fa9ab3232476b850d23455ffebff8d591b8e3ae29f1d0031b9a445a6e3c8e30e5a23841a093011b8e1cc49a74d599dde2a3c69088e308da299c9818a3b22ee3d2c7a98f5d15a23dc423184790dce54548ce97b719864c3c5eb847311863bfc7658d59059a023416282cb013a314452592a91ea23d64574872d11c234548ca93e31fd236545bb972b282633fc7a3980501a65b7c6a692551b81353646180d302425f447908d79215960167789035282a46dc7f48b071d96232456c8fa70a1a45cc3d594f315c6309cc029271283e353458190431e823da47b38f6516aa2d445a6927516e22db4937903f25164a1c949929118124e24b6f8fd11742547ab6fd75d1b3a5b7ab95cfe9118614743da87b3300a23246e0c8d700623c846b9cd7320294f8e3f98ecb08c611e4373951511ca479423988c31dfe4f8c6e080d325b242fc1ab8eb500221ca4b958f209b83232428684a125f54f8e3f988c30a3a576435286af11ae60149f1803125b5601606c8d691fa24d8a6acc8e326065ffc98790031ab2445a9f1c8c911863a1c28b931929824f8c35788d7006a4b6a6acd75d1ab23b2c8f2847308f2118c77f980502aa37047e8851d1de53cae77a92de9b2b238447283590e6242d2779c6e722461dfc83190871fc24c726e0cdc111863bcc6ba8d7926c6022c6ca4ef39b82230c856918d011635dc6cad3451e4223ec1348d95066e3bcc7955805ad7a374c7e88eb9300735a46b5918cb0030f7493357ff8dce231423184792a2a231447297510e521cc4aa088d6affb0b3487857fbad7a038c99857f991c647143f88f9cafef14842848eba9fcb3f944715769af26307c60d8c3518923c04763927d278e31dcb7c9768afeb44746d557f391ae309ca018f6ca49f493c46457f19f9a3adab8ed71d1f115fbe8879358a1d71fb48754dab9b563c5abf6ccc3291e5a32b14d62915855fae60a97e998565a36bc9968c9ed723440b39310a7534ea47b557e7919a2394a90868324223f02bf2ceef151e50548db9793159e2b9c58091cf16a22dac81f8f4b1ea63d745658ae315fa3d8c5a68b6725464a2476e8c07119e2e84a02929d25523b7c7a88c0524e2306c7a08c2f23a6312c9d28ec7252a3b6c615968d988e5a32bf1c8cf02f65f7abf0d3d310ee3e6abefc8cf00f242b28b6d16d1191456677a84372dc22362a99d1772b6a2332bd0d40329d649a4bd090309edb3bbc81a8ef1282a46dcbc98b0520662d545b7927525324a4c56d8ad115ce2c048e78b5116d64a348e8929118124e247ac8ae315fa3d8c5a68b67251e4a5c76e8c07183e30cc4648f57253a3b7c6028c1b185e312c7638fc5182a54646158f6c9eaf50547ab55ff8fe259ca773cee711993cf66fb92a91e7e2934525965d1aba3cf44634fc59dde3bc481a9793236e50549c18b0520662d545b7929925264e1c56d8ad115ce2c048e78b5116d64a348e892911812) (ReplayFast.packedGroup 6 0x410c7b1941316ce4a8c94e8edf2e56306cbb48c35187a30ecc14825d252a3cec9d2927923a535666ac88dab077233cc1d9260b0573d0476f91d32e564e9460d929530555efebdf9330b083522c84a583fa5be0d6484e8da5217960e6c1c88ccb07b0d8415490b4b077060c75a58398e621274bc591aeb06b435476f8c192e5630bc60a8c4b30693bee46b82a91df642d2a67d4cf119d60de398872d216935d69b18d75215960d661597eca37346e48af5831919e23941c68f87263a0d54c185833983660a2acfc35506ae3e5cacf583186ae533ac17d4131ec63d94585943b1e81609e4679125304d60b6bb48f46b05730d4c144f3b9186352479d800d001e239ac14cedb186246dcb46cc4b2d194fb646693ed1d6d5a36763968c9d4b3a948d75827a4c235d49b157b394966074bd994969ae335bc6b8918ca69746bc752934ab04b40fc9478b7916ce45cca09927120863d8ac11d29730433b7486a581f905e23841ac8ff2b03b2934b488a4a9f932b6c4648afd1ec6504c5b3928f1eae4a5c94e8edd1dbe4354b958fc8b00f3b7cc03581b91c61d4c995580d95ea2bcc09e980cb0333d8ca095817947660569548f50ac6f140cb1b576f91c621c4bb74f8d95ea3e345795813944a125c513581186b242d2c07cedf2e55603609c88e6b01700c488388d6aefb03d4bbe58098556089c9715807ae565da2b53d51f15ce3604819972316de49bc7a58f531eba2b2c5718b03239e57645b5903f250e4a44adb8afd1ec6504c5b392a325123b7486a8c1f186640d494592932712230c9548f5124e2566476f972b183630bc6258ec72d1a30ac60a8edb22ae5a9c9414ef3919e4694930505da58a07ac82e538baa3e2b9c6c090332e463d2c7a98f5d15962b8c58191cf2bb22dc493a926f25164a4c61388d7119e2e84a0291d125524a447a895b724e24e24821938b1ec6504c5b6903f252e3b7486a8c1f2ed230ccb958c491dbe3c0494e979325463f445b48f6123a631147a08c2f15e6306409e91569b835ecc5254d4d9e82474aba1d74311855b7e43795aaa88f23344379446b00b3fa49255383919246d428687b50f564f4a93ec8cd229a21648d7558991ca55dc4289588a53f3edc2b34f2980624d02a23ceb7229a511a886c7290e62127446b97251f5640da88dc4bd1d8535666ac847908c6446c472910d26ba1b9c23c8463285e1c64794542f83e223349e3877f21fe50bc82f544790aa46ba858c5d321615056a0a9446a36f46dc94f4f5d951e3d72bc9d79324f95666a0a9598ab9f5e4cae755cd951e46dcbc995cca54b505454791b72549411ea0a8a8f208d49e654792789eb72a3c7ad51c7951e471a7a8ca8f1ea13b668db8ed89e8b50545478f449db746dc76d4ee9af263ba281eca8f20794116547941520894a0ea0a8a8f25054a4e8db9292a4f72a3ca0a927aa3a750548e95035a06a50549c15275a82a40d493a5413a82a2d32b95d1b718094e3ebc98c749de33bc45824eef9dde2b426c0cef1160d5766a0a8b50ae4750545aa50d5a36e301aadbd1b718113f46bc98c76a0575e4c63c551f9dde2b3ab4ec6e50f824b6295bd37b068a4cc2b96ccff2885365601890149ab3356439688e09fa7303c35e8c0c9ab335647e98d94afd330bc60a8c4b2fd13f4e83a8fd30fe63bd4373972d07ba44bc74c57c781a603a475c57d1a6f60d14be85655919a232428696550b6a47547ff85772f8d356677f846d1ab24b7c3738d9508f2118c88d88e52e5a0e347cc88cf256e250c2f1969d2a3e1fcc897959d261e40ac8eb8e991fa21c647944fd1919e1b9c87f97510e623adc9a784c126f60d149ab85911fa140ae3f988c90a1a16d42bb84a12981547e6ca846308f2446c472972d071a233c95b969d1286547c0b3930f27864de2a8fcd9508c611e477f846d1ab2446c472972d071a233c95b969d128623248f7838925be36ec373847311865d44a8f87290e6212841aa835711ae40ac75c80d72b6e43247f490d51d694ade231847922362394466835920ea0f6ca8f4ded855637b2af1c403081a1434af185b4aa3f1b9cba887290e62128446b90b52e4a3fa446491ef2b6d5cb647187532e5935666ca846308f2407c373951511ca5cb41c688cf074a250c6ac88cd2d3a5d4489787312a3d35666ac8d94ab6f492c92995b725fd5cb647191c50fde44f2aded5bd24ad356680f847908c6356488d972d0e5a1cc447283a5256d5ece52694052f6540ae1a0830b04520cc4079902aa9cf238c77e886f29ce233a8ccc3d911c943264618d5d219137b6113901ca2371b9c88d9514ae5b238c373972d0ea64f1a88dc7191e513a6689f8e9924955bc68f296f122c93a6674c911a9b2b118c6ca87191e5136566ca90751bda1b9c23c84632ffe1dfc87f9515278e3f8475b872d0e6223947c3931d1da23a04470835506ae0d644669199225e5674a67951fa69e3fa478154cf86820d0c8928eb5215a4d8c0c394ce9bdb1b9c23c84632e5a4f1e3bf90ff279b39fc75b4efb9b4e3bea6d1d60f1f2e233a6e3d7a5269d356623c84630dce1dfc87f95151d6e1cb44728e7f11c20f5cb96c8e30fde5cb26cacd951ab2118c38c8f289ab3234423c84630dce5d44a8a955b11c15ffe1ee872d11c136562318d950e323ca26cac6e7261e5d444708d952ffe4dec6ac87312ec9))))) (q (q (q (ReplayFast.packedGroup 6 0x174cade8d9d1b4e3fa480c80352369575609d94e78272539abdac47308c611e46ac984530a6230c46c82cd11b660c47d388d71192174c28697b5119e575447290092412485ca8a500991b20cd42509382abab6114c2984731ab2230c46c82cd11b660c47d388c90a1a174cbda88cf11ae0f74aea937b2eba0e9c1d897d12c6e4824466918324960d643da90bea6530cd4afd8ed527a55756c2298531dfe11cc6ac88c311b2011c16688db30623e9c464850d0ba65ed446788d707ba56f41aa95fb23f60f0aafdc8c3044223241978329066a3ae49c180352bf65642bdaceff08e6230c6ac88d9059a235c6f68221119211b402390f107ba11e423197b5224a3b3c1548eb71ff65754bd78fc110de545425088a5265258648fe92fb25fa20e497083350f5638ac3648ebaaf5f23941c697aeabab3f846d0877f0942586497d8fe91ee960c6239846d1ab26114c2988c311b2011c16688db07ba60c4aea90092aea1fb43f196e32232571c9bd96391daa3574be38df1219e088492a88d69abb230c0238eff2766495446b50099dfe11cc231847908da3564c2298531186236402382cd21e2236c1ee912f30a21cc492a8719306e4d3c46b8eb7068608840188ed125ba40246ae8ebd9b4e3ad2aead5d5061e495446b55d5919e3bfc46188d9059a43c41ee873124aa60dc9a788d70686088401895d5224960c677f847308c611e42368d59308a614c46188d9008e0b3487888db07ba44bc3f8985130623af4b10937b074e357c2f197fb2766495446b5621b08a614c46d83dd225e1fc4c288731269d60c646188d9059a0f743989255242e4d3c46b95150762482275ec8cf00fe0f744728ebd068660c48928d9b2c413af61ee8731269d357e47288cd06b2604484e8d8f1abd430e46188d9059a3e9c46b8ded044223242e9850d11ca0f7402390c32fa23af4806962d20060cbc9c185b523aa36ec01a95910aee4b74a798d6d1aba4c3496c8eb91d6a14cc9328355060e08ec95750c3918623641668ded1192174c28688e507ba23341ac930f2b7a4decbae8341256e17bc8618da5213a37ac1d197472caa569485b814f049a50d26bfc8d711ca0f7416688cf00fa0e348369125222e44649f192b705520d5c19483350b6a46947c7918d027635fca73d7c51d71614ec22847908c6614c1ed908f11ca5ba438c8eb6b0a7614c47184731186356446c804708da11e42318eff11b61fc4a7388c91f4e14342e988d70442615487895ab26164dec306883925c65f844458ffb2b863b3c89295d70aee15bca798fd4afc323242e988e30fe244f49e397bd23fa53047ea95910f56055cbf0530b91c61fc490b932aab57236446b82211192143447188cf2b564dec41c92e3224a3b3c9859630ab57238c99587452f9d615623988c31ab2236446d94e71f4e235c11088c90ba61434c2a88e30fe2614c023847908c63bfc80f808d227a4cac8e2937b10724c2ca5995ab2f7a1284a6055aba15a4d8c6b095aaa6173b3c985962b1d6d56ae46485d311865d0c96e8147006a16d475994c0a9cf611447188db0fe2614c23988c31ab22364023846d08f2118c77f912f30a2539c87895ab11ca5fe4ace930f02ce3fcc90b94a8ab575ba4ad557f9919e01fc03c985108e6230c6ac88d9008e118c77f88e52ff24dec398934eaff3233cc2888e311865fe499587451ff6602c7678eb5045a363c96d83552d7a0374bfd97c70b6a17a499054e791c61fc480f932b26f61cc49a7585591b6614c23988c31ab22364023846d08f2118c77f98551f4e235c84a88c3044223242e9850d11c61fc4023901f059244f499594e726f620e447294c9261652cc8928d5d119e4b74bde803529814c2e767835705523adc98588751fd2468ac2ac4731186356446c804708da3bfcc2a90949fe747943f888d911863bfc30388391fe64f4c1aa96f12c321bac46b82212766379cbe35855b08a238c46d87f130a611cc4618d5911b2011c236847908c63bfc80f82c929ce086c8eb98552605539e89e94e7218d61568f288e505925324ace88cf224a0d5cc1b5853b08a11e4231985307b6423c47296e90e323ada971c2ab25c5614ec2988e308f2118c46d8fa70fe2235cc2a96e90e323adac2ac8e3119a23941ac95bd26f6485c9954d5fa00a36d2c0fc5d12b7d614ec22847908c6614c1ed908f11ca5ba438c8eb6a9db23942b794ed1fad614ec29984511c611cc4618d5911b211b423c84631dfe4c3ca5088db23ae607cb7487191d6d5a5e8fe88d6b03f233447188e506b2607cc088d8f26565fe480f909d200a36d48785853b08a11cc4618d5911b2011c236847908c63bfcc29821107b6423cb4b585391c6233446188db0baa1fc49bc985130a6583cc1b4db59b6a357c75a585391c61fc4c29569791ca4254a64901f0592539c89e58538baa6144467985321e25a5cb7487191d6d5a5e47188e506b2607cc088d8f2ff25a5ac29c8e3203e0b0c1649103227a4dec8e28d9d30756146bba98049b1f4c1c6c790b4b09f235c11682ab21195cb6b9688daa003400449f9116b05b314c46c8dc5294a5184c16584da5126082c25ca252352289ac24c32d06664ee2c23d12521e161164688f770baa236ac21c72911ad3cee81a93a31ea63d747778ae71b0240ccb918b6f25324a4c60f928525523d447ac8ae324e2) (ReplayFast.packedGroup 6 0x2e8437386eb280a4dcc46c8c5311ae309c9d188cd16ee3d4c8bb92811eba4a4c7778ae71b0240ccb918b6f24de474494895b72712588451d8ed10e5a4aa468a8f5128863d645718b032f6257645b5903f252e3b7486a8c1f18663d246dd97cb21e5357e4718d5f11923e4c46288cb2ede038c4618461242d5dbe73c8bd711a2238cb2790cf11b60f6c472949117422b6cbb08a67119e50149d18f531eba3bbc5738d811dfe23247c988c51abe5dbc46597b5203e1d4c46c92e714764aa47a88f5915c62c0c7b497232f6257645b88b5f16d64a348e892912b6e40d494c92930172082c05b8c531cd6470ca478cc319fe347c8188f271ff20dd41bc834916ee4d0c68a903f2316510c94b8edd21aa307c94297692e563b7c94e92a316ce504ca1488c32bf643c470b81d31a922bcc7ad8afd1e823d92a14c461242d4b9e46588d11dfe4b9c8a488c3237a3b3ca14834b20624da4b5e81cb30824c426afc8e32c9e4caab10c71923795a6e45491aea19f238439688c4aba3407cae8584184166102b1cd67d11ad5dbe51398131c263fea73ccf9311963bfc73c976f07ba0f5c49f88db11ca4da489885d526b15dbebb7963911ca39e47c988c91dfe236c47185d50fe2433c351536191c6232c43894dd1f3e53949b09030a19f19bc867576fac72239473c8f931196232477f8ef92ede42ecb4d88cca19f233c465910f0cee44c44668f2726d25af407295711fe216d4990911c9abb1c648de56399cf20f6c83a88daa23304e409e9157306943ce467940525523d445d08b5f27463d4c7ae8eef15ce3604819972316de49bc8e892912b6e2c0c8e795d916d640fc94b8edd21aa307c619903525024a4c942948f1986232cbf292712c7a5e84c1a55d591b2314ca819768a0132b0cb888ac0a31730f461d94a504ce09748c557cbac7a51c26f0d3a31ea63d747778ae71606473caec8b6b207e523c66192a92fca3d44b1e8eb924e2378460698349b772e849c48adb11925f947e494a528e1385612f9366a26b49c4c1a56db8f523f1abb7c8e311963bfc06d915d29fe3be479388cf06965dbc96a913110e22364b6d91351c2a0134265901f1cd639f475b92df1d9e5a429c1cf531eb95956a3b9768ab733d2cadc5361ad7a16b26d2d2d522625a0285dc8e304224424ac3932aa187238c3f7981ab01708748744e7991c21cb4462505fa21e08249ac5687b03a4aa27c9d35d1189527ec0a9270aa770e4ca9d500b9192416c48e9014a85f222c45895589ddb238c3a28eeca7db407c3a990952d262362b86c8e52bbf3f04aef5835a0863d8ca098b6725464a24acc8edd30695d6609d8eb8a6533f047fd9558afa338547fd55df91ca44e49a6886f10aa3ada6accfc12ab14f163a993c4af6f44c48d29330aa47548c76497b69a9b3d4494a92711a9a4e92adccf531eaa299ca9392a8ab073114886cf611fa161167a89270a6bb4d7439688e0a6bb11cc9ae88db308a47a423c8463221a23947e0958311c60f74adc8d590e323adc73d8fd91f5623242e98731094242dc8da4d599192239423c84632a2a128439885d3236a3fa440a953cab7323947e088c32b721cc439692550e32235c75b97251cf65e22ac1c463221a560c90b935d08e6118c23c8d5911b6239446c88c324aa235cc2283dd059a011c7e091e92a2a577c8fe871907623adcade886f2f11560e231847926ba236c886984523d2485c4728fc12a2a1c6475b96e910de560aafdc8c3242e56e67e095152ab25dd439888d72bc300c4783510d9dfe11b46ac88d908e6230c9ae88db308a47a423c846307b607ac0f888cf119a178c88688e3059a5784bfe81ff2b7255d4afd92550ba61434be888d720064ca418797592e1a13049f655fb865211cc461847908c62324afd942f2c321bacbba88d704425cdc018900b293e5f1a886d35d308a07c446681eb1dfe11b46ac88d908e6230c8f4847908c64434bfe8f930e323ada886d35d308a236c23c8463221a07ac46781f1119a178c3f896870e8a5f3a886d35d07b6236cc2284631192485c3f892cb22195a1eb43913cab7307c446681eb119e238c1ee82cd2b723f3ca4b905eabf723240f588cf03e223342f18eff08da11cc46195e103fe0f748f4847908c60ca419795fb20be130473c980b230a3c4482d83092f8d57ee4648473118611e42318f731cf65fec73c980b230a3c42a4bc4c1292e5a429aed84511a2443c9ae5845aea26112b5ad6b5119d5ed6471874510de458ac18c167261d614e6bf9330b08b61146ac88d930a60f7446d9831119214342e997b50fc65b8c95b84a11aff232497d92fd1c6a53cabdaceff08e6230cc298d5911b20b342369845008e43c446d98311f4e235c6f688c90ba614341ee97b51afe4ca49bd975d06825f4495b9637119a57ec9049183243a430c92588e526f21ed41ac90bb20c636949b055fb919a0ca419a95fb06be5952994c8c3059a37b411088c9008e4034b1690032bf64ca49c18dbb060e1ed401a924b25ba3e04be54d7faf6a60c42368eff08e6230cc298d5911b20b34c228047212a43c446d8fa711ae37b446485d30a1a02e405b83dd119e35fc03e9125055240241a092b7234a57541d19209243a38d425094beabab233c88b918d06520cd4aea85b4a013088446483dd059a40346ce90091fd243ca804c2a91192)) (q (ReplayFast.packedGroup 6 0x4e8c7a98f5d1dde2b9c58091cf2bb22dac81f92971dba435460f8c3325523d447ac8ae315fa3d8ca098b6725464a7476f972b183630bc6258f6f206a4a0476c93891e925354a8492a4b08f10942d954ad8cee1a8a7afc8c90f7a3d7aae1d5c329593af6a7b90f49b8b3714464573f80ce038c8aa4dc59b8a5cfa75fca3b1d7d45268a488d8ae7f0344b9f5351a7a6233c0f281712b494f2e5128a2709164f2aad2c5b527a656929c2c817270a421aa14d4292b6d4ece4618047276553ee43695d1a2821de489e539ba7362112ab8c8d11eee175446d553981a205e47935519a922233a763ce1f296d3d267a48ec72a323122b2ac8d918a65952b04d5812afe163497857d191c6214c42a94791ff65372a21cfab2c815fd6466918d24c237a4bfa57e786522362c2ac8cf222a16d4ad2d26d231939be46d86eb0f66492ac20cf0311b1530e2da88db23aa15dca6151cda9e64582972d1df25c94e3e3a986e72a914a9e46d908721c55a2e76d91b71862311c620968b254e3f449c791cc9b3f2334bcc8361217a367c98456ab9f425aaab6dc8db0dd65b6aafdd10f1d6a4efc93053698b6225342da53cf891e4f3a8c5c82f25d535b628491d49c0f3b9479f83e31c0d4e2ea81938a9cf3236c73c85d31ada23348c5936911b60f7447183db2bf6231473c98411cde5694c2a97b50e3246f2ad2ce79118a4d74465918b2bf64da41ed83dd11c6236c6b688cd308239bc77f88c301da572c793985506ee0dd496a92bb1c2e235c39097b5119a236c9ae88cb229a58d42938fb7243a5aa4a7988d90a225692737d35d11964dec7378ef92c36572c461894708c253047e0886d0ffa4502c20cd6d3082462c9b483dd07b657ec4628e792aba423cbf397b528861c648de5443918a1c84a214d6b91b614447cd85010f5657c2a21d18b26d223149ae88cb1dfe57ec73c83dd07b661046b6955d211e5f9caf788cf1186555c4668e171742309c46b8b0b1a3e236c67f91c31a2a510c4718d6b06d20ddc1ba83492fa23c9cb04953901c653042a495709c2f236c471886d0ffa4604a6c92e6afa32334bda914d1186501446d935d16be232c96a97d12c6a2f5c293921d1e0e00c456c8e172f9d35ae9ae88cb1dfe3e246b597d117ad5f9e61388d71616233468f88db19fe470c68a944311c64d744658eff26f639bcb0d90311f125f9c0bd95d117425f445eb8d6b08c2485c23088d729f65454187811f2c321b9c46c96210e623b44846930926a2087475e4d6ba80a4d744658eff1f124b548188d6b2c36233446d8b5f1186593407a8ad91c2e53ec80f84d30ea63fec46c8ecf29ae611a70bc8cd22e6547c5738d8120665c8c5b7903516ee49bc94591d11db24a44adb9389274645dc22f84851c2e299cb1a8d491ea6149c9398f5d2d523d4456588d918a649c4571904316065ec47b195d928262dac5b3903f25464a5c94e90f2afa344c435154fb89423f04a8a92fb29822054a7d55d1a9ba0754ae885acafcf233447188cf10e25f9c34194dd10aa5f426b6c8db1cf2174c6b655ab869649826b6d84123164da446d83dd11c60f6cafd88c526ba232c77f8d6d2b564c2caeb88c301da3fe4bf088ceabaf1c6473388e308c246f490b97b510365452bf0d18b2bf657bc9b4530b9fd24d744658eff26f639bc7c495cb02e2230c467846110e23f043989217261254547d58815228956ae6b6918b26d257ec462935d11963bfc85390311ff24decaf788ceb0ab462c462935d2b0e232aaf7c3dd211e52426b6d18b26d2236c1ee95fb118a4d744658e791dfe55748478d6d26f60da41bb837529225214bda88cf1ff205c4a9c87b52bde55c44618719237955c6b5e80e309424bf2af7c17106920da49bd88db07ba238c1ed95ef293a21b43fe918125ce5364ab85539ad7a235c46d935d11963c0c8b0924b11b21ff4b0c95a5128e57242b3811f2a7257baad2c8c32cfa3c1c01a92fa9adb4d744658eff2c363e240b888cf29ba47543be921cb0831cb44625369918a1cb447055fba316231447283db0e5a2382c15d29d3055534680f94d0a8534744948518b9cf2234446d85db1eed39ae436913c9a9b4aa46a652e790da1f7c8b1576fa38a0e847ce559ba5f64bf474f959aa47717447a24ea780fa04cc9b2527f919603bc1a790309c1b383447453a9a4b23ada929d6a911b155beab788caa8a34584a2892fb24a63ab475185191d7538667cb8eb907324632709ce131c324cca7a2c8e327da4caa7b7cf011ede546462252a5a0564a947a28c2d188e5a2c9d48fd1271e49fa97fd24b1f8e494c97f8ea70fd248ea7c9c77d249539e673c88d11f260f74b3788e0a1e73b7c76e972b21aa573a867cf532b724e8c51398132bee2932bd9d5852f655a1e5cf951f15ce3604467964716023da4b918b6f24de474494895b72b723d745658ae315fa3d9caec8b6b207e4a5c76e90d5183e30cc81a928125264e24a478cc3282a3b7cb958c1b305230bc94a8c4b274a3b1cbf691d318563d0460a927129d65a1c7a84f6b919223440b38f6b035657126afc87111493e4e7c988c911c623146af937b2c9a230c23092171dfe23247c98e79219e2344471964f118a232c6af937b2c9a230c2358a6708c240c40728ef9161639bc46d91c307b62394a478cc319fe347c5eb8b5f206a2b6ca6e9515119e) (q (ReplayFast.packedGroup 6 0x3fcc470966d29d20da4c2e957107ba238c7f388d9211e4cac80f976f07b62394af788cf119a521446d8e792d7e16d4b4995a5231a3dec09f813b10063ae489f8dd11b9a43a2b1ccff311c259b4a74836930ba55c41ee88e31d363f9c46c908f2ede0f6c47295ef119e2334a428171069246347898f8b223a4a9c9909638acdb6174ab88ff311c20f744718e9b1fce2364847932b203e5dbc1ed88e52bde233c466948511b639e4769851d1cde5c5cb3696bf11ae4634b8d813b2ad553a67f9957111c2423c1ed88e530a22334c2e95ef07ba52144678e9b11c65dbc995901f1fce2364a748f051cf24c7c46b96ed23be5af4286851b2766230c47f806100d26184b9b51df9fe623844669571211e614473c83db11ca617474d83dd11c657bca42976f2656407c7f388d929d24baa98fc8db1b631bac95390e32496141c9c292eca9d3233c0b8918d1f16424446b90fb9cde4a9a848c8cf02e22384b7694d724c155ae466911d2ad63ae274dd5711fe623841ed88e530ba57bc46683dd211e233ca42985111c6232c6cf97f902e20da41a488c31e264474990c8cf2ede4c849b4585d919a55c47f988e1211e614446d83db11ca0f74471937b30ba3a347458e851daa200c95395f129e644fc89188d71d36586446c96ed212253dc4678d9f21f65af428d93b3118623fc0308031044201a49d8973729664054892820b02ca05bc970810729d236c498f91dea1f743ecab88ff311c20f7484783db11ca238cc28937b119a236cc2e88031d0a3a34af88e9b212244fca7b8d9f2dd220ec46792a711ae5bb489188d92c323b544628e790b6a44548cf969330be53a438c87310ef63adc98490d71c3a498410e9729211953a646788d7118600c4110984f224a4984b7f90d92f8e59cc8ed94e8b0bf43ec5ae88c52ae23fcc47083dd211e0f6c47288e330a24dec46688db30ba200c7428e8d2be23a6c848913f29ee367cb74883b3026448c46c8e8b2cf2303c9538c2711ae53cc1088bd730bd43ee5bc95711fe623841ee83db211e236c472985d100644fc74288e31d1a57c474d94f717422c2c466940f2a3e3a2ca798adb15ce3604819972324ea4a04462985126f642446cf96e91076604c467940527464a9c46b96ed2246314c46c9679181e309c76a948f2386345468f972d1986182cb3e85ad2aca456453380b7041602e41088f5314762f5c7ae92a925262b2c7a8938715c649c45819043239e3d8caec941316e22db4937903f23a24a5c9488edd2b6e435460e8c19186630bc7a48c4b1ede5e4c7e88f61188a30f461d94a504ce097493490fb2b8961769bd88cd2ae23fcc470908f30a2236c1ed88e507ba238c73c985d10725dc446793271f5a381489190e311b2235cb7696f72d7a143428d8fa12766230c43688ff00c201a4b9b967330c3082ca7456f79fe62384ab8908f21c6235cb76913f119e07941ee83db11ca39e42da911530aa49b486c9365227a44943bc82ab2ded38163fe8fa1270a467a7d6d5711fe6238484788cd30ba0f74471883907b62394bb888cf03ca05c4305860526a216b42da90d924da478489e936511b202043be95711fe6238446d83db11ca0f74471908f118a39e489f90871c721ca490b88d7264659f4240848308563eb2993d571119e07947f988e107ba238c46d83db11ca423c73c924b1e0657c437588d90a0e3e2c46b85b5222a5bb471b9365233e01e489294b329af01b4a6b577191c620e446d88712ee65dc47eb93d32ce647842868fa10a0e1ff499392a72be244fc702936d0dda4dac9cc87cca63f06bc98f585f96f22c2c466940f2a3e2b6c5738d8120665c8c93a8ba125024a4c9c38b6f24de474494895b7183a30cc7a49571119e50147f988e1211e61448e18d1507b60f7468f972d11b62394471820b14765f4c9548f5d15962b8c58191cf2bb22dac81f983524e23d4453395ff2aca026c04791c511864ecc9b1813f236553de47288e310e253dca6e585da6f62334ab88ff311c2423cc2883db11ca0f74b2688c330b6233c0f28d9eb0b75374bb9877d1d22492a6cfc8cb119a238446781711b3e0d7c7bd5859806a3c1a7d6d3f91f5a4af2c2bc4971d6d52a604496fe9fe71cb446253f5a29a4fd475d57f980ce038c8aa549f96165054acc9405293d5fae60f8c331e9251847a38c1b305a30bc75c8c4b28065faac15d03525024a4c585951f15ce3604819972316de49bc8e892912b6e4e8c7a98f5d15962b8c58191cf2bb22dac81f92971dba435460f9285283e57c457e94d51ec63afca098f5116ce49c4951982aac574494b7f5631a24a5bfc75c4fd5a1b244cabf0cecd302728945139813090e3ada6f0cba1206a4a049498b0b119e50149d18f531eba3bbc5738d8120665c8c5b7926f23a24a44adb8acb15c62c0c8e795d916d640fc94b8edd21aa307c9428c331e92330c6f097e51da6507ac23d4771f893eb67d698469f8b2d7c77890332e462dbc9378ba123a24a44adb88cf280a4e8c7a98f5d1dde4aa47a88f5915d22c048e795d916d640fc94b8edd21aa307c619903525163b644658adb1f8a2b8cbd08dbf1b754c2e21285750b5d4a968bb88cf280a2e845af85092b9259349528adb253f101c94f50f39c5623349b491dd1c6e4ccc244848d257949ce08e8adaa54b3bc4819972316de49bc8e892912b6e) (ReplayFast.packedGroup 6 0x347cb9688db19862c2ca6c8e8d1d164a9caf894f3184e3a7460798171ed95366c2e8ff311c2232cae8834920120ddc5af88c52ae20f741ed88e5295a2f5c74d95ef211e61448e18d151a3e5cb446d94d9270a4d4446b8c272bc22ddc4618a3b1616507c7828a67119e50149d18f531eba2b2c8bb92a91ea249c45728afd1ec6504c5d090351dde2ba46c090332e462dbc94c8b01239e57645b5928d23a23b6481f92971dc656dc9c488db0dce314c46c88e5291e330c4718edd21aa307c619929f22c25f9456d8e1729e63b2ca6a95cf207a5cac8e98edf16d24a8494e529f91b620543fe929f15b660aa9a8c8cb2ae23fcc4708e9b07ba423c9a888e2aae7232c4678171184e235c5af8ba12c563f247b6957328ee53ac9035351aede4d42c27c8d90ea63e06aa49132a70b55c47f988e107b6239474d83dd211e232c46d913f270a492ab15cc2711ae2e8446797f31eda3ae4a75962aa9b31ca446257999196233c47081e52f314b9e973886d29b15746ab88ff311c257441ee908f1d361df499555d1aae23fcc47083dd211e3a6c1ed88e52c9a230c46588db227e492c9fc9385a10e200c471976f1f3a4e147159351114e22b4896513595ea2bccb1e813b1d7251c4a019134af3305c4b7697989d3755c47f988e107ba423c1ed88e52dd22314c2e88e31d3620ec8a6883930a2236c99396bd0c06143428d850711864a9c84388d7227e448cae880312e6e586446c91c510da21c47c0984f202a080475d92610a7206ccb1a5327aae23fcc47083dd211e0f6c47296e9118a238c41d914d1072236c9938e8d1006214c95395f1227e448cae894f711ae3a7c46c91c51c0a48b438c8eb69c0b233c9bd88e10c0a58d40f296ed21225f8ca595327aae23fcc470908f0b6a0f741ed88e52dd22314471883b229a20e49bd88db1cf249b47eb88cf264e44fc9259087256a38149c28e392c6a4d440f2817121b24d9489e80812646485a993d5711fe6238446d83db11ca0f74471908f264e179484394faa64f55c47f988e1211e16d47eb83db11ca0f7447193272dee5744b1a886d1c563aea993d5711fe6238446d83db11ca205495a93272c693a6eab88ff311c20f7484783db11ca5ba49bd985d30a2236c47188c51cf2232cb2688c31d3635b47428e971d2239bc41b91dd0b5a41dc8b0924b086610ac46c961930b6233c7ba9159040a55c44678ff311c2423c92588cb30ba61441ee979524b6498486c877d22795e56ab88ff311c20f7484783db11ca5ba4462914d24964b54398877d261244f47d597d5235d3dd68a688c31d9e3dd475b83df1c3e4af4b36c68f296d616ec2d88e49adb3a6c5bb95711fe62384847937b11965934461936916be40d446283db11ca6174a568bd722ee470c68a83dd1a3e5cb446d88e3161635b439488cf1742309ca029281252659b4b5e894d0a124fe4ad6912b2f2a44fc56d92d514761bb437197d31eba3bbc5738d8120665c8c5b7926f23a24a44adb93892ba221b4b218ebb2cf22b2c4298e9f181e2b8c8968c1d16061a343478c33239e3d24aec8b6b207e60d49388e07238d59b646295711fe623841ed88e530ba52b45eb8e9b16ee2d7c81a908f07ba238c46d937b2c9a230c6b68ba125024a4c467940527461ca461391772386345468f972d161616b42198a671ea63d74777966d1d1a3a2caf896792c8653cc6078acb15b64e1c5748ae31b022c0c81991cf2e4657645b78b6b24de40fc8e892912b6e30746198f49306a49c47a88a3b255159b6ab88ff311c24dec465964d1186423c2d6843314ce0f74471907718a6236477a88c507b62394c2e8729184e235c46d8d6d119e3a6c5bb9369295a2f5c8bb9851291e470c68a8d1f2e5a330c585941f2cda47a410296e11b120aa49848fab1b4e541451d8fc5023e44ac96a91b910da3b9ab36ce9b2ae23fcc470937b2c9a6174847985107b623941ee88e32cda43cc8a894fba9f63aea8a8d5711fe62384847985130ba4dec465964d1d3659b4b0c83db07ba238c46d88c31ada4da4936915120ee236473c88c50e52235c4678e2b1c7238dcb478f7591ae238415493091b4e54147ba92d1289143cea0f95711fe623841ed908f07ba238c46d88c31ada233c2d6843314ce10ac46288e50e52309c46b8b771196470c68a8d1f2e5a330c58588150ffa421c8799159042228ec5eb92a4acdb55c47f988e107b6423c1ee88e311b6230c6b688cb26d249b48a888cf0b5a41dc46c842b118a239439488d726f644fc9259087256a4e14879968fa966535c892968f26c543ce47082a926123eac879568f919e55c47f988e107ba423c1ed88e52dd2231486c913d1cd24534b1a4d6da6d2239443886831ada15dca894e9baae23fcc470937b11965934461985d211e614446d83db11ca0f744718e9b119e0794889937302e25af4b44806300da16b446c8ef52d1e3a4473791612496235c40696192dda5c7cbcc9261296636dc1af919102124abc12392e0ad1f55c49bd88c51fe623841ee83db211e6144c2e88cb2c9a230c74d88cf02e207949b4872911ae5bb4b8f97992d1e5bf274dd36911ca236c47188710d0635b42bb95131d0a616ac2ed5711fe62384847985111b60f6c47283dd11c639e4c2e8e9b1f3a21b4b3694e906ee58e498f88d71ef6146c7d088c3100600c4783913e9ef7)))) (q (q (ReplayFast.packedGroup 6 0x411e5af8ef120665c8c5b79035280a4e8c7a98f5d1dde2b9c58091cf2bb22dac946928b25264aa47a88f5915c62bf47b1941316ce4a3c94392912b6e4e247ab92891dba4354465940f22264dcc82380d101ca018c94d980f29f95c7e9bd964d11962394a4788e3119e2e7cb23887129ba1a0cb3991e1203e39a453388d918a6535cbd993a31ea63d747e48f511d7e5354772957f2fa35f44b204fc996be3bc4819972316de2b6c7778ae71602473caec8b6b251a474494895b7206a4a6494988cb1eb23db45718fc92f435294a3b97a0aba32384187937b1196238c4668b79281e5bb4ae881e502e2444c9b9971f2622367c06880e500fe025c04c88712ad64784b8d979aaba3232c5af8bd711c6233c4388eed29ba59cc8f0901f1cd2299c46c94d7302628ecb434e9b8e522312c2ed5711fe6238446d83db11ca0f74847985d1d3657449958e890a3a141c843877d227d3a26ab88ff311c20f7484788c511c64cac73c861b0bce485aae8d5711fe6238484788cb2ba239bc46b8e890a423a4cb3e98409d1355c47f988e1211e574473788d711960f741ed88e51d365ed4c2e88db118a39e474486e711b259f4c0b87b5080e4c64359914d2189605e46595711fe6238484795d11cde235c46d8e890dce2364b3e8c530dc61bb46138ed31d0e2d7c81a88c507ba0f6c472985d295a2f5c74d8f0514ce57bc467940527463d4c7ae8eef17425ed48bb9851291e470c68a8d1f2e5a330c5858adb15ce3604819972316de4a64949957315ea2bccb1e856d027615f4a388eb91596500c57193871606473caec8b6b251a474494895b7183a30cc7a4981706d20ddcaf08a3b25523d4493890431ec6504c5b3928f252e60d476e8b7721aa07940b8911d2b9e30640e3972b185e125476f8c4b1ede4a74bc992a11fa2474c7b09279188a3b9479f8c3d07c60fac79a88e9273e1a3ca5b84c50102130ac0bd5711fe6238484795d11cde309c46283dd07b62394c2e94ad17ae3a6caf78ba116be40d45858f0514ce233ca0293a31ea63d747778adb15ce3604819972316de4a6494988d71986470c68a8d1f2e5a523c8bb8ed311b63a2437388d918a655ccb1e8af515e604ec75c9403270e51c45658ae31606473caec8b6b251a474494895b7183a30cc7a4985114764aa47a8927120863d8ca098b67251e60d45bb8731232155ce4658f0514ce233ca0293a31ea63d745d088e12ae60d2cc0b97f2aae728ecab94e899d3655c47f988e107b623941ee88e3211e3e043a988d92ae23fcc47083dd11c6231484783db11ca3a6c7c0875318a6407cc2e94ad17ae57bc5d08b5f206a2c2c7828a67119e50149d18f531eba3bbcae88e89243a2b6c5738d8120665c8c5b792992526236c89f880d1cde309c46b8ed3119645dcc28948f2386345468f972d1986535c51d92a91ea23d645718b03239e57645b5928d23a24a44adb9389308e0da4bf98af515e658f409d94711d7249c4a019043183a3d8c61994131e922d9c9479297306a3b745bb90d503ca05c4bfc911d2b9e306495781c72e5630bc6d48edf18963dbc94e979325423f448e98f6124f2311479f947723fd5fce5af8eef15b62b9c6c090332e462dbc7ac8ae31606473caec8b6b251a474494895b7206a4a649498c2711ae232cbf98f6d1f9253aca5294771d723ad40319538b08f2314ab88ff311c20f7447183db11ca6174a568bd71d3657bc5d08b5f206a2c2c8478f0514ce233ca0293a31ea63d7477795d11d12487456d8ae71b0240ccb918b6f25324a4c7378c2722ee614446588d71f02407c51d92a91ea23d645718b03239e57645b5928d23a24a44adb93890ea6314c769948f2386345468f972d198655cc57a8af32c7a04eca388eb924e2500c8218c1d1ec630cca098f4916ce4a3cc1a8b7703ca5dbc848557397422d7c7828a67119e50149d18f531eba3bbc56d8ae71b0240ccb918b6f25523d447ac8ae31606473caec8b6b251a474494895b7206a4a649498c2711ae55cc7e48b77308d55ce5d08b5f1e0a299c467940527463d4c7ae8eef15b62b9c6c090332e462dbc58091cf2bb22dac94691d1252256dc81a92992526309c46b88cb11c26144471940f03ca05c45658ae3302a0d2c51d92a91ea258ac7b6957329d6314cc1387531fa9605646b8b5f119e50149d18f531eba2e84bcc8a3b302a5fcaae8cb5f11962314ab88ff311c20f7447183db11ca6174a568bd7211e3a6c7828a672bde233ca0293a31ea63d745d0917730a2523c8e18d151a3e5cb446d8cc3161657441bb83491f1a536471888d7184e613caf088c30a124fe428795f125ce3aec74e8c0f1eda3d4451d92a8a5cf239497388e2b09f236c471913f27f259f4c274e31a9b255c47f988e107ba0f6c472985d295a2f5c74d95ef17422d7c585908f1e0a299c467940527463d4c7ae8eef119657441a4900915962ba46c090332e462dbc7c68b01239e57645b5928d23a24a44adb903525324a4ca4791c31a2a347cb968cc32aba4a9c56d85091c622b8c4618d4915fa5fe475f8f6316ee3d44a09903f24e22d9c94b8f4125463b748e9929d21aa4e9476f8c1f2a6a4a54b95928530655366ab88ff311c20f6c4728e9b2bde233c46595d106923e345af88c507ba238cc2e94ad17ae423c7828a67280a4e8c7a98f5d174245dca4791c31a2a) (q (ReplayFast.packedGroup 6 0x236c3759562aff323644678a6711962d7c461967d2c9a5fe4612834916ee28ec6dd539b96be2c2cc2e90f50b162bd477890332e462dbcb5e90352ae2232c7f988e111b617545eb85d315b647941ed88e5291e470c68a83dd1a3e5cb466188e3211e23149bd8e972c9a44ac81888c314764b549cd88d7184e0c3cae295d12e3e45dc0d98f572fa62ddc5d08f5d250249bc8e88eef25264a4457395b716024e248e795d916d640fc94b8edd21aa307c61997f714ce4e2cbf291e110da590abfbc5d523ca238caff809b10da4c44bfb946d23d2214c896539b8e52231287aca3b1fe62384ab8985d23ca236c2e988cb21ea235ca698b0b118a0f748478cc3238634541ed8d1f2e5a2394a4785d5273657bc7828a671d360d2c1a49799201245dc6138bd717422d7c81a8adb119e50149d18f531eba3bbc5738d8120665c8c5b7929925264aa46e28f5116ee3d649378ae323a22c0c94891cf2b6e57649c48b6b207e4a5c76e90d5183e30cc7a4913529de36ec5618ac101fe3db2a69c0e32e6d3db6ab88ff311c20f74471875311b61b9c46b8cc30baa2f5c1ed88e5291e2c2c6138ba10ba62d7c8e18d151a3e5cb453388cf280a4e8c7a98f5d1eda53ac46583490696479484788c51cf2230c21b86ad22d64b34b6a81950316534c102962a9b772e8456d88cf280a4e8c7a98f5d1dde2b9c6c090332e462dbc9548f511eb22b8c58191cf2bb22dac94691d1252256dc81f92971dba435460f8c33206a4a6494988d918a636ea6e2c8c5161655c47f988e107ba423c66191c31a2a0f6c68f972d11ca523cc2e91e511b6174c2ea939b2bde3c1453388cb1d360d2c1a490f52f3245dc46b837506ee0da44678bd711c639e4a0794852ff205c46e294ef26222bd4579963d016e02e42c6813d02723ae488e976f1fce46240e3926111b201ccb3f8279301940268bb8bd7119e40247c68a3b29df309c5d08b5f15b6233ca0293a31ea63d747778ae71b0240ccb918b6f1602473caec8b6b251a474494895b715962b8c57e8f6328262d9c94792971dba435460f8c33206a4a64949938911ae232c95497e51ea22ddca4281711b8a58aabccc8d7119e50149d18f531eba232c5af8bd7119a52140b88dc52ad628ecb1e96ff2c5601fc7a895b5255143d639488c49d3755c47f988e107ba423c9cd8f0507b62394af788db30ba470c68a8d1f2e5a330c4628b0b1d36235c613830f21ea5e647698fe7118a55c47f988e107ba423c1ed88e52bde0c3c87a917711b661742ea8bd717422d7c81a8b0b0ba62b6c7828a67119e50149d18f531eba3bbc5738d8120665c8c5b792992526232ca4791c31a2a347cb968cc311c623646298a3b25523d447ac8fc915c62bd4579963d160604eca388eb9239e5dbc99592712806576480f9043270e2dac7b1928d282647445b39291251e56dc60e8c331e9260d45bb948521215e668bb88e111ae0c3c2e98a670baa2f5c8f2948f2f322ddc7f3938b984e235c53388cf280a4e8c7a98f5d1742232c5eb8adb11b2314c51d92a91ea23f2457a8af31f1a15fc09c80e52c864d048958037005e072498880b7271543d646694851b3d3a6e39488c4a73755c47f988e111b661742eb83db11ca0f74471908f118a39e49bd964d11864e6c3738753086e3a6c74a8e9122d64c5c36a90f508023824a7792bc9d3739e446295711fe6238484783dd11c60f6c47288db30ba173c2eb937b2c9a4e6c37393f714ce28ec74d53f7918610dc3a984e32a2e16bc3bf8e0b0e421db47e088e91c3e4fda74dd5711fe6238446d985d0baa2f5c58583dd07b6423c8e18d151a3e5cb48f285d315b63a6c46b8c27118a2394ae8917719865c7c7ab8ba116be40d4be98f5d1dde2b9c6c090332e462dbc94c9293280a4aa49cd86e726f6523c7a88f5915c62c0c8e795d916d64a348e892912b6e4e24bcc8b77207e4a5c76e90d5183e30cc7a4981511b617545eb85d315b62bd4579941f0afe200cb21935b24e23a746079834b02b45dc5af85d517ae174c56d948f11c65f94b21886d23c15e6647088d7061e5e64c0a8ed5283d4e6e51d8b0b2ae23fcc47083dd07b6423c46d91c31a2a347cb96985d23ca17542e98adb1d36235c61388c511ca57448bb8cc317ae5c7c7ab830f26f6593446188e31cf24e6c7428ed31d2a20dc6f08a670eae10cc27196e9262e387c38c8eb69bc35f4c7ae94052552314c46c8ba12c9a230c5af8adb23ca523c6618b0b1ea23f2457a8af32c7a163409d8eb928e245aca0e810916ee37829cdd1772fa63d74a0292a918a623645d088e111ae0c3c61388cb26f6593446185d517ae173c2e991e5291e238c5858f3327363f247a891c714ce53547728f3f2bfe1d5c21984e307d60f9c8e2886d0b5e45ac0408ebb283a5b5476a88530a725254bcc92690b0e04fc9ca93631e5e47a4896539b9186479457a8f8d0b1a0394b6a916a9e674dec7368f3327363cda7abc8cb26f659344618bd711ca238cb23887129ba1a0cb3991e1203e39a453388d918a6535c51d8f5729aa3b9479f83eb2fa13d5e5af8ef120665c8c5b79035280a4e8c7a98f5d1dde2b9c58091cf2bb22dac946928b25264aa47a88f5915c62bf47b1941316ce4a3c94392912b6e4e247ab92891dba435460f8c331e92232ca478cc31eb6411c5bb98352b323b7cb9597a12ed1) (ReplayFast.packedGroup 6 0x59de46488cb02e23e2403388c3080e52fc31890c4a0ef55c47f988e111b6617446485d3211e0f6c47283dd29ba47543be921c9e673a5479950cfaae23fcc47088db30ba23242e9908f0b5a3bd42da88cd11964decaae8c2711ae2b648e18d1507b60f7468f972d11ca238c4628b0b1476433c88981e502e23e2403388c30866101c83b8a6711b259dc770982504165b84b768dab1fd20c2c97493ff2dfe04fc049918d1bca37c4900582591964dec46681711f120794b749311304a0224c0990ad1cd2436489e4ee191c22324aae88d711b6174c10896e12b923fa4b76582596f223345af8bd7262202dc05c808922325bfc9b28ac3158258a42bf8ed31e1159de46d85d329ba47543be921ca19f5ba45bc88cd16be232c46d85d311c62c2c4678b9f2c8e21c4a6e94c31de259cc8f0901f1cd23b4c8198a6711b2314ca6b9813219e5c8cbd98f5d16de4aa4777926f1ea22b9c8e88f592cee2c04a0a91cf2bb22dacc1292971dc63b84adb90d52d0e607c5eb568796f240d45cf9281119e591c77890332e462dbc93791d11db24e24466948f19865a1c76f96292e565294bb4585daae23fcc47088db07b623941ee88e3211e61748f285d321ea5f647ce886d21225af428d851d0a0e230cb9b88d70dd6541a848d5711fe623841ee88e321ea5f64847932b118a39e451d90910c36179c90b5091aae23fcc47088db30ba17545eb83db11ca5f64af78b0b0ba62b6c1ee908f1e0a299c46788c511c643d4b74932b0e9e604c7f388d9203e5dbc8f291c31a2a347cb968e79119a2de4a0794852d7e4c44856918d016e02e4045872911ae4464187971b16ba42441a4819927715f667f988e121ea236cc2e85d323ca2314bec96bd0a36230cb9b872911ad5f667f988e12fb2235c18790f52ae20f7447188391076423c1ed88e52dd2236cc2e85d323ca231473c95b9229a4314968905b26824644936922d0e323ada936c60501ca5c44b1a5191918a3fcc9bd81bd0e624c22adccb0b2ae23fcc47088db30ba174c56d8a3b118a0f7484783db11ca238c87a96e91076604cadc88cf2fa63d747778ae71b0240ccb91927517425f6446b830f184e20e49bd85d517ae175c2e791e5291e470c68a8d1f2e5a330c73c88cd16f2503cb7681e525022b2c988929315c602dc05c8b03239e57645b8926f23a24a44adb938923222d745b5903f252e3b7486a8c1f18663d2488c8a672bfe026c04f808f014247146ba936324da10ec37385af27ee04fc8d99736a4db235c18788d918a65c6c93685af0866563c8d988c2a4db233c61388d724da04e409e8ed522ae3ae460c821f185e4b8c6258f6f30765e4ca3b9582a2332e8446797d31eba3bbc5738d8120665c8c93a92812526309c5658ae31606473caec8b7124de474494895b727122dac81f92971dba435460f8c331e92501495488d7291e330c7a897e524e22bd488c8af2a32361748f295711fe6238446d97d911ae0f7447185d70b9e174c1ed88e5211e39e4a6988c3232223643738753086e504489d877f0b5e1dbc3b68e0ca3233fcc470957130ba479446d85d32fb2235ca6988c32b72233c466817121ea18140f2937b061e5bb41ee88e3107220ec84783db11ca5ba446287190e623adc98491911d9252cc84894d721b2449489e96ff26ca1ddc93490d72b8a200c843810b24da51d2adccff311c25f6446b830f118a55c41ee908f07b6239447194dd2b724dec398877726123eaca9055b99616591c77890332e4655c47f988e111b661742e98adb118a0f7484783db11ca238c87a96e91076604c51d95b91eba3bbc5738b01239e57645b8927510e2478462988d92ce6299ca6e97d911ae0c3c613883926f617545eb91e5291e470c68a8d1f2e5a330c4668b79281e5bb49378acb25162b8c9498afd1ec6504c5b6903f250e4a44adb93891e7a50140f292a926223d4405b80b924e23d048e98b6925464a2476e90d5183e30cc7a4930b16ba60d4a4f8c0f181a500c76f82432e56575460d98292ed2040494194a52b8a416cbe38249118653547728f3f2612421c1f58fab2c4d4c2eab88ff311c20f6c472908f07ba238c87a887123c22364a6e97d911ae0c3c41c937b11b661742eb85cf118a39e4302967d26161cc43bb921726123eac8a28fd91012421c344864b0c8e498c47493251bfa4c8a79ecb0b2c8e3bc4819972315b6604c51d95b91eba3bbc5738b01239e57645b8927524de4a2c9498c27281e2b2c5718afd1ec6504c5b6903f250e4a44adb9389203e523c6618b9f252e3b7486a8c1f18663cf45ae94151dbe5cac60d9829252a4e948e98f4124e23d449549585242d3cf66138ef120665c8c56d95b91eba3bbc5738b01239e57645b8926f281e2b2c5718afd1ec6504c5b6903f250e4a44adb92971dba435460f8c3324ea4a2c949938911ae523c66194d329ae5ecc79e8f5124e23d048e98b6925464a7476f972b183660a4bb4929528ee411475a8ee51e7e018c0ba801503520394ae757d98e5223127eecfdd2fb254048d950f5aae23fcc47088db30ba17545eb85d307b62394a4791c31a2a0f7468f972d1986238c84788c51616232c87a858b2dd22bd49cd8f052bde4cac7ce8fe714ce233c5d0901f0e9e21b446c8c53280a604c9d18f531eba5fe4ab188d7184e535c51d92a91ea23f241a497f2aac7))) (q (ReplayFast.packedGroup 6 0x5a547a98fe926123eac1af8eb91dae5314a7991eb07ca0fa41f08e6d1f824af48a24f53ac1223841ed88e507ba492c3be94dc9cdb236c3769183243a22d41f48d41a42e1dfab4ad609211e2382b04c72d11893ece4728485229a3f047d9515ba5aa06b4773502b8ba65722780cf0120554a4694895b6a7eb21bc43693f49fe73fcc46888db0baa3ddab46cc2b2d193fce7f9957111964dec46480db02ce44ac8ad83db211e239446d93e92c121674c2896951a814fa62ea94acac1339e4ab888cb1192036c7f9816726f6572c895903122b60f741ed908f118a230cb6a960911ca5ba46a085a127d239b48a690c49a83232cab8937b1192036c7f990312b9644ac8ad908f07ba0f6c47296e917ae2ddc0b388c510ce236c66188e325aa01b456d8b5f30a24d0c9a08d411ea64c448f496a50392072c7c8913d0e521cc4aa488d726121b9c7d588d9225a5494abc832d23095a964719571119e5a94b7294dc9ea7470c68f8d152e5a2394a4788db147623148bb8f4b26f640d4ab880b70172022404d8a4b14ce4aa47a98f511eba3d647778ae915c636045818f692e462dbc937928b25261c6439487310e423adc61393091f5654844678ba128765ec48e88afd2bb24a445b595b7207e4e2494b8edd21aa307c619950f1eb63d047b2941316ce4a8c94e8edf2e56306cc149295274a49ec5619509020a57548918f031d22421aa87d50f1185548647288e329ba1ddca90560991ca238c464937b222606cc46795c526861a0c4388eed11ae6144b04909aa2b7231439688e09fe755c47f9859d1eee55c49bd88cb11922334ae588c31fe6142474b859d0b52165406d903100da456c6ab9113119e059c79183dd07b6238c47288db254e57c44388da530a253749fc88d710ca47847b59343203e44fcb7688d9016e02e404b8101020e586475a984925c93c8e462872d11c13fce7f98f2311a2175446d4f23aae23fcc2d085a30b1e47949bd88cb11922334ae588c301b6456c96a9113119e231473c8f2307ba0f6cb6a88e311ca4bc443894dd26ae387c90b4f23918a1cb44704ff39fe63ddc47288c507b61cb44704ff3919255c446580db26f6233488988cf1fe623443378f229fe755c49bd88cb119223348ad80db118a059c7f9985d2ea261449a181b10e624c22c2ec8e10e5a23127f9c8c5211e1cb447055719cf255c44628ff311c20f741ed908f11c6239446d985d119255742e988d7219e57bc467932711b24c842868e890b6a5dbc9958f9d2d26186c97588cd203e21b496291a51afe38dcb5a94d7080e564ca79813f24c2230c07a83612e8d4c86ab88ff311c20f6c47290cf2bde0f748478f0514ce236cc2e88c90ba6238c9908e171ad659dc46295711fe623841ee908f07b6239446d985d1192174c867932711b24c8470b88e31ad6530420388c3008e557446b82211196019c01a92dd295a2f5c8b9917716be314caf788cf280a2e847828a67184e2b64a4791c31a2a347cb968cc316160ddc1ba834b1e0e44fc925921d1f02200c3da901f283e43c489294eb1476485cae683ef1a914c8646595711fe623841ed88e5219e57bc467985d119223340b893210a1e442cb9a5321aae23fcc47083db11ca433caf788cf119623340b8908f07ba521446d985d26420da41a496f6a64f236c47186e70ea63e02b7bc8cf1192174c47185b52ede3e748c6886d027e15cca799746a64355c47f988e107b6239486795ef119e232c466817124b63e2403388c32ae23fcc470908f07ba433c466948507b62394af7985d1192557446b88db0ba6238cbb79321231a498496096eca19f6174464937b2b5a4decab88ff311c2236cc2e88c90ba60f6c47283dd11c6423c86788392dee23349938fe92d6245bab7bd5711fe62384847985d11920f6c47283dd11b6174ca6188cf0b6a557446b8e79222a0794b7b8e8d1f1638ac71b985526ca4c348cf90d91fd2478489e96ed11b2407ca6b9124adef55c47f988e1211e617446483db11ca0f7447188db0ba6530caf890871fd21eacb7b5677918a55c47f988e107ba238c1ed88e511b6617446485d3295a2f5c5af8b0b15b245cca8f8ae71b0240ccb918b6f206a2e8494c92932aba309c467940527463d4c7ae8acb15c62c0c8e795d916d64a348e892912b6e4e248bb88d7291e470c68a8d1f2e5a330c73c8a3b2cee4aa45bb8f51207e49c494b8edd21aa307c6198f492fca60d457a8af32c7a500c09d857f0ae63ae4a798ed32be1433e46295711fe623841ee83db11ca236cc2e88c90ba6433ca568bd716be2c2c56c91732a3e2b9c6c090332e462dbc81a907717424a6494988cf211e16b48bb88cb26f65574613948f2386345468f972d198639e451d97d31eba2b2c5718b03239e57645b5928d23a24a44adb93892cee2ddc81f92971dba435460f8c332cda019c461920b08663a443d58a67283e5f92b36cb5f2ae2232c8678ff311c2236cc2e88c90ba6423c2da85ad20ee28ec73c88c526f6233cb3b8b772cda0f741ed88e511c63e24a7292d5227a21b4a60849f07b62394b1a854922c25f5445391aeacdb380c46295711fe623841ee88e307b6239446d985d1192174ca568bd722e645dcaae8ad92386345468f972d211e2c2c05b80b9040a446453395ff0eae023c26791c510da55249b194c10dc615b492097132cd9) (q (ReplayFast.packedGroup 6 0x5fa646b8c2729d65fa2b70c8cb01b601b41a590309fe7236c7f985d52dc23ddac0dc7190e423ada7f7d1f111b146a68628721235155e63da851925f55baeb5e80ed214e230c3da84072dd55b8646296e11fe655e446595871fde0f6c472981b11b25ed410795711cf242ec46696d723e2232406d942726b142eeb708ff32af2232cac38fef07b62394c0d88d92f6a236c10495711cf242ec031806d24d647c42ed92bb2b7e5b5c862872111ae233c8d4952502e2500485e8f9706c240a285dd5791fe65b84ab890bb11953fbe39688e0aaf30f74462872d11c13fceb7088d11fe60f74bb088d12af223941ed88c50e5a2382abcd57911a25b844658fef07ba238cac397b52306233499588c52ae239e43a78753229a23648f890c4a30723447f783dd1196561cb70932b23065b844688fef07ba238c465957927ce561cbda88c52ae239e480f91090e9e1d4c8a3806d11b2230c8f890c5229a46a43be88d107ba232cac391e52ae2059c100921d1fea14a481081712e5d52763da949ca3075b844688fef07ba232cabc93e72b0e521498853e791a20f7447188db118a5b8446595711cf24f9c46687f12f6a5b5c8f888d90dce1d4c8c1946b0efd5b5e46290c50e4245329f3c8d107ba5b849f3932b2dae5b8446883dd27ce5ed410588e3118a55c44658e790e9e1d4c46c91f1218a453487c56d791a24f9cb6b83dd11b6231446595711cf25af407688c3080e4314a5f863130915b5e46883dd2dc24cacab888cb01b65b8446883dd2f6a082c47188c51cf21d3c3a988d923e243148a690f8a7cf423c4684fefae9a2312abcd5791fde23449f396e12f6a231446588c92ae2059c06d8e792dae2334a13914d0e52431446b92d12da5509e39088c4a6b32314464914d0e52431446b96d52cf95b5e47196e124d623643a9932aa7cf499c4624ff3aea223827f7c8c511a20f7439688e0aaf355e447187f111b555e646288d107ba5d32b97d6e12922233a87cc8cd11c62344b7088cb2922521446793111ff205c4044976f21f16126465957111a2233447196e1028e5244a4288cf02e25dbc8c65519afc254ca935d571119623240b383dd11c6236c3f880db2dc249aca8c837506926124b97957929223fbaa8cd6e122265462a9acc332a6a309ab04c8d9009a5c6cabc56e1adc258244708ff327ce23941ed96d7201d4f9eb7088c51fe61cc49f385db11b54f9eb7093e726b2238cb04937b2ae2232c3518f7720be44c433794271f2a561c8e29672a6b35b84b0488e107ae0f74472935911895b86462957126f6232cb0488e111a2572c4618ff3080e4f9c1ee88e30eae0f6c4728e79218a1c84b70809b012a561c9b79263119a5ba48a65263919e23444658171257e444c9b2814126215b86462960911c22344ab8937b2b96230c7f9840707b60f7447187211cf2431446d94ff20625b84b5e88cd297e18ac93156e1a7ce582447083dd11c64dec46583db11ca236c7c48171119e21c4aff53e7918a4f9c7f996e111b6176c9b856efa18a18ac97e525b9fd2614492753599fe65824470937b2ae2232c46d85db26b219dc898866f119a233c8898f8924b6429c03187291fd25bbcafd56e1a7ce3fccb0488e126f655c446583db07ba572c46d88e511c6230c2ed95872dc25af42829553298a44ac90e886d22621dec89c56e19fe655c49bd88cb27ce572c46184072c1223841ee88e32b0e236c2ed83db11ca39e4b7086e71cda4fcab70d57126f64f9c4658ff32c1223841ed88e507ba238c46d85db2b7e233c39488d72b96230c20382112b0e082473c88d91e660134b7091eb1d9e0aa473687210ef655f440a93fb061e52b46cf53e7918a236c7f985d32ae24decb0488e111a2572c4618ff3080e4f9c1ee88e307b6239446d8e7922d65af4aa99113119a4314390914d10de1d948a0516baae24decb0488e111a2572c4618ff3080e0f7447183db11ca236c73c916b0fde1b9c73693f2a2d73fccb0488e111a21ca4ab8937b2b96230c20383dd11c60f6c47288db1cf23ccc8b591eb1bfe1cc439087192886350473686ed0ef655f46fd8e6910de3adc2408ec69cd31df489e4e6d8e4248741f48e6c9a83423c4705443ac12238446887190e421cc47f9957126f6572c46183dd11c60f6c47294431a821df43bd957d115a44f2abec8e511b645848b793091f564514436886f2afa53ca6fdc8c31fe6101c46d8e79257a37ec8624d41a306487445a83e91a81510eac388caa7cf4f9c46d85d31fe5554e74b95529cdb485ca8a53e7918a4f9c467957126f6582447088d12b96230c1ee88e307b6239446d8ff31cf2101c73687ef2d521b9c282924b27e63fa41f494429cdb232cb0488d10e524f9c79995871cda55c47f9960911c223441ed83dd11b64decae588c3080e1eac7488e68a8871cc43909443261139b6468960911c20f74465958707b639b44724e6991c62394467887126f639e4a6e95ad1fae55dc73491eb2b0238ec9eacfc127a9498e3178fb29cdb492c467877d29b94f9e46288cf2c12238446883db11ca1a24343957126f6572c46183dd11c6236c7f98e79080e4f9c3f796a90dce14148c193f3101239b493153e791a2233cb0488e111962364ab88ff30e52235ca928f3326f6572c461840707b6239434188cd27ce1a241ee88e310e2236c73c87310e42) (ReplayFast.packedGroup 6 0x3c5c6ec9306a803231446691a9275e1ca4a00902111ae35bc75c830b06924d3a6bdcd7b118a36a639688e09bb73fa4c1b4d7b9196233cb9788cd02e23e249bd8f272d7a232446d88e31af61fc46ed4d43919e23340b888c92dd65fbc78b4ddba3ca3de4106923aafdf0794bf74d7b9196233cb9788cd02e23e241a58f271ba64decb5e91e51192236c4718ff311a22314a9681e50172574c78b90bd1af61fc4782949d080e103c46188d7006a376c86c9163203e1d4c46c822121e201f48928d43055236a413c90169bb7238c3f888cd119e079485e91e524c242b48c68ddb0552022c04688e5216e5d1c993971aa93b232497d949d297d5cbe462972f0e5a2382aecceb52bb256f485b937b28a2458ab97d1e52e5e238c46588c51dfe232403388c3080e431424984851ff6236c7f987f12056143ca6094eb22c64ebcbb254eb90ea5b5ab97c8c52e5e1cb4470572fae5e23129d5c8e52b3e42dcaa59160ae5f4794b978f76a0672394183836b22de3ae41cc954aa2935fac8ca51d98cee239446494c125f6494476b87c11d72235c9d79540ab3f567c467572fae5e23248f288db11c6232cac391d9081a45247f4925d0dce1b8c46c95a923e214fcbbc85ad2bd619d47019170a29323248ec840711865cbc10691e51fe645249bd95cb20664ebc9a7514991960834ac388db229248ea8ecc8cb2e5e0834ac388c911b64764818937b22924eaa7fac72d2169452647191031e0a143c80f87532292230a9d5c20d247623228ecd72f041a232446d8ff32d7a5b3c8ec93af2ec94766b5e88cb041a561c91dcf0524755cbe46491e511b6232c46788e32e5e3c9c8188179069247647f487f12576497446b86e7060e236475c95a91dae3edc9d588c3008e564c28892faa3b33fcc46588cf2e5e40c41a5834926f63c9c0bc92d502f63fe446491e511b6238c9d78729306e235c8ec8407093e230cb32803528961524783924aa3b33fccc1b8fab0e52235c390872d275e23248f288db23b255041ab8eb91d6a3b5c76894c12b2a14c47cd51d9a3ca236c47187f111ca23244718e171ad65302b97c8c923ca236c46588cf11c63fccb5e972f1fd2372c3f892fb24164aec92e91d91186235cb0c86e72aae00d418388d91d72011c1108de7202e3fd4786808d2dfe05ec0c594b31b4e1cb4ade4ff5a3ca236c46588e32e5e3fa43f888c92d7a4aec6138bd717422d7c81a8ad922e6547c8538b0b24e22dbc94c92931b96233c90588c32aae235c1838eb92c7a2c048e78b6b251a4744948938911a2497437388d9008e0884b0c8cc325f600d48ec901719fe45dc68f8ff31ee207940f581ff16ee23943968ff5291e3454a758da72f2e3074ade8c3326f628ecbf28f0514cd5cbeb5e91e511b63fcc465972f069203d44618f5f275e4d3aa85c1eb2e7252c4a8588e4ae5f5af45eb88d1119245dc8b991e515b2236c46588cf1a3e238c7f993af0e5a1ca4c1b934f1a2a235c7d5937b03160d2cb978f0d2ba602e405b8b77147651ac20388c32aae03b458587f11e0a299c87c954106ae58c287ccff31ee22d7c47291192e5951ae9d796bd1192233c47194c11dae1f7c70b954106ae3ae48928d6926c9575ebda95d72dad5cbe39488d70e424ebc46491e511c607940f597391f66561c99f8fb50a4e52c4a6094f3080e230c01a8f0724953fd647187f11196588c86380af1e0a41e49bd88d91f1205eca595623919601fc0e5912506965c72a54c8cf119605c47f981e52952588a98bced12bb23ad28a9c8cd11c20d848a990b49c47045c78bc8cd2ba63c5a8aac8cb119e05c4ae99154a013230c6138adb291e232c7f98cc3119e48c45bb8bd722ee238c5af92d521fa3c9c58596bd2c9e5d84bda8a671d6e588488c90091c4651c4b1e8dbb086e1ab498b548791923edca4353e78d1e1a3492055d3919e0d841af91252dfe574c9b2582d9196233c7f98171307a49827aed2d3263957667d5835711ca19dc7d9537d88c25b5a9d7d3af26f95c8e9698ec91fc156de46580ef069240c2819c8c911c64dec416886523c64c3429385311f6e51e42da93ed1d6644f28dfc8cb01aa46fa7b4d37b1fd221949835277822a3c5a774cee924ed36066c08f689de33bc481952719b0240ca777ceef15d13d667778ae6aa3f547c5734f519ea23d628e3d1c724e13b8e77195b69ed33da4b915033a0665c8a7b3cf672bb1473e8e795d89eab3d547ae4f459e8a231aa28d45111914fb63ab93ec9b7f36fcc164e179c2e2392b9dd73b26054bfe97f88daab37566c4644e199c32233a6b5c9571ad53bee77d88e0a4fb397493e5651aca22322b8ed71d119555e6abc88c8a3071cb4462502ba0562322902d2051195534ea6988c8aa7354e44655155a2aa232a814c72d11895bb6b7688e0a4d74554465583db07a2382c08d81111c158deb1b88cab06360c446857d7a6f65f5abfed7fd118d45662199158af2307c4bc857ddafba232ab5dd6bb11955ca6b9488c4aecf0f64bb3552faa5e2342b73ce872dcd5b5620396d4abfb00c4afe518faaea463a7f1d37b1fc5535e16494d69d4f3a9c4675001a002238aaffd5ff11c556f6ade88e0a19335548645765a6f65d92b6ed37b2db946ae80f91aa9e6f4dec79b50bb85aa1dfab45cf012d153b062168ec0ac972324394872111ae4534187964b2189)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53264658d7b11a23fcc46790651ee2347c9828d152e5a3c340f488e502de54b45bb8b0b118a45dc47188db0fe22f5c56d8b5f2ec25ed453394c92276588c07181171d9e230c56091bd14765b5c2049118adb34ebcc1b8da72a09458eba888e311b21d4c46d86e7119e232c6bd88d1118a54e43f88fe91fe61dfc9d787212bea5d941a4834b22c647149e38ec92db223940f592d3227e499498e56d9a64e236273fcfe91af6236c4718ff311961ef42ac88e11cfe5b6477f806d00c65b5c86288c50e424c5cc1b56d991b6238c3f88f771196233c6bd88db0f7a2384a9c8e7f0f82235c2ac8fe91fe62314b6c88d92cfa535c91d8207275e57d4c1b97650692575c472954106ae3ae4892839926c6567c09f9368a47735ec46d87bd11c2154c7f993af2eca48eab6cc8e30ea6232c46d87bd11c23fa47f9961f2be939fe6bd88cb11b61ef447085591fd2238c7f987f11cfe3bfc03680632dae23149d798371da25d9475a97b52db139fe46888cf1af6236c3de88e11cfe236446587c111ae59f466194d7118a45dca9c8bd70f561ed4a0f8c271a2a15648b98fe9280a4e8c5d08d1f1fe63dc45af8a3b25523d545658eef160236045b793af0e4257d4c1b976506924554aeb8b7711ca46740f595412a46465475c8cff07324eac6dfd03525324a4c5859213239e299c5b59845251a2b948e88afd252260649c48b67251e4a5cc1092a3253a603c6df4e7f9af6232c46d87bd11c2231446885590a9a3fa44718ff30dce1d4c3bf93af0e4257d4c1b976506920d2c7d591631cfe4f1c8aa8e132dad455646781e522a944ee79381cb29913b062028ec09c13382489d4dd3aa9645e26bdcd7b2ea223826bdcd7b118937667f487bd269d35ee6bd88c911b6232c4678ff31bb223340b892310bb65fbc6e98eff00ce01b4461872d080e46a4a004dd3919e236c4648ff3119635ec6ec88cd2462176cbf7817111c63fe47c496bd1ba64dec1a58f171a86359ca4e8f79080e103c3f8923b2206230c46b8ff1215616d486180b9016e407c93090ad231a2364154807d2e36539a6ecc8cb1fe6232446d88e30fe237642ed95a51dfe019c03680630e52230c9d7872d0e42235c20390c52dae3b443a295d8ab4b2324ad284071186103491388db1bb2176c6bd88e30fe23fccaab90312b965af49f493770b5a16d433986751c0649043718f39275e5d9492f4f399c06238c88197211e0a430c3a291c51d664dac79c93a10885555e7f992271196233c46495a5080e230caab840f11ae236c6ec88e30fe20d241a5937b0bb64fa48818f0511ca40cc861901f11b243c489282a906ae3fd2ad2c8db1bb23fccad2937b20625af492793af2ec9569646588cf2b4a05e46ec88c91af63fcc913966311ae236c2ed88e327d2440c4729377275e1cb43be94db2a820d2475c91d91dae1404a79925eab4b37644648ff3244e232c46788db0bb6238c3f88f271f125af46e9924f24b653043d587b51dae5694ab780ed1d72230cb1088e506aa60dab10d7b52c4156967f895a4a44f236c4648dd9221e5de29f7d4f327dd37666bd88cb1192238c46d87f1119e3fcc468930f03d65ce44728dd91dfe019c46193af0e42101c86296d7090a1d14bda92272e1a5d9440c93fa9bb3232446d85d31bb1588620396209bb3232c6ec92d511a2233c6bd8ff3261e07ac47297392462232447188db0fe258a4b97840723e2230c46c95cb0dce1d4c9bd91630efe127cb4d572f91a235ec7f9930f0e5a5cbc9bd90d8ae5f233c47188db0fe25cbc0f588e51192238c70b8d6aac532f5c5d08ff3119e35ec9188b7716be2b6446491732a3e50149d1917711a228ec9548f5515962b8c5818d8116de49bc8e89291206a4a04949930f1bb207245798afd1ece2dac81f92973042307c94288e311b607ac3968d1511ca523c66187f11a3e3dc4585981916ce4a8c94e980f183630d4b14903126f63c1453398451e82474c9d2929530525cb2b14cff31196233c6bd923111924c3c6ec92d52e721cb40c590d9081e235cade8fab093e46ba86cd3af29b5376646488e311b61fc42e98dd8ac435884b6b4dd99196233c7c4937b1e4e5af44688ff31af64c3c46488db2e5e101c46180ed11923fcc46788db1af6234498793051e4e5af47c4937b2e5e103c0f592310e5a345451d80b701722ddc5eb917722e62b6468f8b0b1e0a299c87c572f83d6232470b94c09af723146d488c9119635ec46280671186101c0368eff119e5cbc466817123ca3fcc6ec973123525fbca00d0bd06c24494b7f940126c9376646d88e30fe2232c467972f119a238c46d8d7b11a207947f9952d11922314033918302e20224b7f90ad26ca3764889834926f64364661809b14ce2f5c031806d23ca347c8b187450ea61d3cc0996291f2e4aec1af88d7060e60dab14cba116f22d7c56c88cf280a4e8c9c18f5911922334b148acb15c62c0c6c08b6f24de4744948903525024a4c51d92a9308a410c7b38b6b207e4a5cc108c1f250a345446288c3080e232c0b88ff31ee22c2c287981916ce4a8c94e980f1b663c4c7ff8ddb25d136ce60f8c1b186a314c46c835906be0d846d988e526fe3ae475a8cb5239246546bb813b2caa51dc79f8af5232e3124941968a9bb3232c03688cf119a05c47f981951ad237646e593af269d376646695d31d72) (ReplayFast.packedGroup 6 0x232447184072b924bf47db8e9126561d3c9bed37d2f9d573e47295cf2e5935ee843886d22bd58f657e90432c7a51c4c22552d91b6238c3f888c52a5a1cb4470552daa5a232c6bd88cf22ee2334b9f88c311b6238ca9c85d5119601b4031872911ae388c46788cd2e7e230c0b897ef2952444c1a49731305a49aaa54c8cb119a233c0b880d101ca55aca5490749c47232c46788cd2e7e230c0b891e52fde388c889834924d61cb4c16c30f1196233446781711fe660f4c1691251d6a0e7ca05956aa4d7233c7f89369231a04ec935553991962334467817111c654e49b9915d26f60d2483a8ff10baa52148c6936924d704fcab5552d9af645dca96872d11c154b67f988cb119e233491891e511a254b40f2973f118605c4c28926b1dfe01b404496ff1c46444c1a4911d204246a496884072029388e46688cf02e20394711526b919a233c46881e51fe6232c918817126e649ac1a4834b1c4545de46288db11c61fc48bb88db0baa1cb44708ff31af64ebc39488d7061e4d3c8b188db26f6440c3be924aa2ef232c39688e11fe635ec9d7872911ae0c3c9a7834926f65c947d58d150e321c848bb916311b6233c68f88e311a22f5c3f897b523ca48c4982930f16ee02e405b973903d628ec7d98fb5267e2394a2b8547291e3adca69942d11864314b258f4f283a5af4b888f051f96299cbe557b59196238c46788db1af623443f8872d1fe623849d7872911ae0c3c9a7937b2e4a3eac38c87212f6a036cc1881672e7207940f58fb31f6a46bca2b92d51d6e43f4a168067218a490cb2557b5919e50149d1917714764aa47aa88cb11c6236c6bd88d10fe22f5c39688e11fe64ebc39488d7061e4d3c1a5834926f65c946138d150e42458c5d08d1f1ee22d7c5858f0514ce3d44777927116de3c0c46c967d2f6a07acc08954106ae548c9878b771986497467f91610efa44cc8e288af304e467475c91952c7a518458091731b7d5ed66bd88cb0e52235c8b1872d11c23fcc9d7830f269e4dec78188d92cfa314c46d88e3119e23443f88f0516160d2cb9287190e4245dc47297b5229a3adc8de8ec9218a4b4420396d92a0a4494a598eb51bba4fe4982930f26b2507405b81e7032a49a46a392df04be0e7ca498d8326cd4fe6472948f1af6232c46b967d11c6236c46887f117ae23847f993af061e4d3c1a4937b1a2a347c7b8925d22c25cb4b0c880327f2423466182232ae64c64a0f5163918a458c46d85d51fe63fa4933937b1cfd499e4688ff31196233c8b191e5260a28ec98781eb11ca02e40f497392462236c40b881d1af6155c7f48d1f11c63dc493397b5275e1cb439487210e3239fcbc58d1511ae5c348a68349069646bca16972d29a6592c0ca9008a2c723148b1937b1fd23fcc73fc72d2be9458e46292671eee458c7f488cf1cfe52b447281eb11961ca40368eff1af6236c4718ff322065c848618745238a2364b6b92d10e5a57d4b6c818f24c139fe8b18fe910d2233c73f81eb119635ec7f996592dc243f4adb817b306e567c1ab914aacb3233c73f81eb119635eca9c88e311b61fc47f997212186471446c87292bea60dc46b834906960d5c1aa967d224a3ae4b2c93689cff52b44725163a2c6238439688c4a2c7232c47188cf11b635ec46887f11fd23fcc8b18eff00ce230c4628e7f30623d3c0f596d711ca4ebcbb297b49cff3fa47f98e7f26f62194afa4e7fa2c639fc7f4983910d2232c4688ff3119e419404481eb2ec2299c58588c522ee28ec031806d11c6236c68f8f711a2a43e48ce9195306e51841ab914b1ae943e646781eb119623140368ff32bea60dc0c7835707924982c1cc86922c660e404488cb118a019c4618eff11c6236c6bd87f111ca5ed4b6b840925a239fc7f48ff321f24c9c46c93af2bea60dca82818f032a0d246ee96ff26ca427c80a50f991a260e405c88cb22c6231403388c31dfe238c46788db1af61fc447297b52dae1024a478e7f2ec2299c51d8fe903ca2ddc87c58399196458c462806711863bfc47188db0fe22394bda96d7081239fc7f4886911a2233c6bd8ff31e1a4c140b7952d16ee2394a47976114ce28ec46288db21f3345446888cf03d2239458591771196238c3f88bd715b6347c7f9932721f25f2c5618ac11da60d24a36950b260d5f2e6618ff31ee25cb45858adb16be309cbe551639196238c46788db1af623443f88e7f1fd23fcc462916301b64574a7f90fd3062059c9bd92d52e7207ac9a088e525a25ed4c1c96d6a2c73fa47f9916326f62194afa516390d239fcbb08a6714762c2c8b188cf1af623148bb953911c6236c7f48d1f1fe63dc468a94c91c2a46748ca94619196233c46881eb19fe330c5eb8ff316be4ebc39487212bea60dcc088c2706920d2c1aa835716ee518475c9523224a3d1cb1e839926c636ecbf18def0dce1d4c75a90bb2639385647188cf11b61fc4bda8ff311961c8438c95f5306e3adc1a4834b06aa0d5c1e483cb1d92385475c54c991a239fcbb08a67299228ec05b80b9161635ec462917711c6236c3f88fe91a3e23949938ff31ee23454b9688e5291e330c46588d117ae2b6c5af87292bea60dc6138349069645545bb97cba1f25f2c6dd4e15a24a52cc70a8eb4a993458c73f8fe910d2232c6bd8ff311c6233c46d87f129924deca868d9d2062230c8ac96bd0b59)) (q (ReplayFast.packedGroup 6 0x19c4619369118a2384c288ff329ca4dec73f54e5919623149b091e511c6561c47098512a5a3bb48f48ff31f3a4caca42864f0e9e45348d78fab306d5a269b08ff31196234498291e511c6561c47098512a5a5c64786968926f6521446294e511995a268f288cb1fe63e248188d9d2d7a520cb44948b29962362a72c8e31dda47a47ce932b290a3c147f3901f0e9e539446c9095229a16c4755864f1d4a4cda9b0c8c526c21cb4470536191924d8446d85db26e254b44648ec3119a4d8446d97211ba63fccb3188d72e6256f2b90c5db06b256fc4724dd39196561c465952d1d8623349b088db1ba65c84471937b21862364026834b069223242ed8ff31f3e3fc4bc192c5203e1d5c46291f12cc65bac46b92c3119a4b1443893eaae43238c9bd835911ca21c4b904dd3a6f64d844648ec311b6176c471952d119a3fcc3f89721290a52447f8887711ca0d6435186450b6a144428094f3217e4582b8ecf8f100e45827d4d5bd260e3ea446b536191962344ac393609b1b232c6c681752e3956d69d18f4b149a292c04195b4a6c34d8446255c3973e4a72ac2ca4d2b0a190cb20536191a23b0c46688e31fe64d8498795c31ba6460c9d7877724ae572e7d597909abb35748624dd39d8623340f888e529ba54b2ae1c8d11fe63b0c4669361261e4deca4256eb919a2324076818b2dd6230c81091a908c2485a9b0c8d126c2236c8f28ec3119a23247f98153029e570c0ff8dd32b96230cae493af1bb1374ea9688e32576235c46588cd1fe64decbc1834906963e7c7f894911e0a3f9c80f88e511b20d648f893eb25873bfc0c791a921794fae46688e506b2427446593eb1e4e4b7c9618dd31b6a45bcc1e55c391962344a9688e31fe63c349628f9f227a40c48958f9100da570a9b0d1e51196234476188cd119254b47f98b0b26c207fcc1f8ff92b5a565c8958fb111853fe66618a3b17ae2d7ca9696471de22dbc81a8ec316f249bc945929311c6232c4668ad91192347c7f9937b2f060d2c7f894911e0a3f9c3a7984b11ca299c46c97b31e960d64a91938325523d647a88b0115c6473c57e8b6b303240fc5b3928725464a449449821183e4a147fc8eff031e025c85e959323513fe646688e506b23dc48ce88cb06922de45af8ff92c0a50546e9980f19fe4aec68a88d7184e4522c1fd52d11c647944658ec3119a23247f996bd23aa16d4a458577307e236c95d94f311ae5724986925d22c23c0c4619619256a2364033931301ea08847c492c31f3a44f4416901f2b7a379cb5752c3a5865e727d8c8e30b6a15dc8ea88c92b92101c9638fb125fa235cade8e9f25864f4c7488f9cb07f238c466937b2f060d2c0ca818b1fe25244782901f307e23929b0d52d11c63bb446588d11fe63c34a9892c511ca44f49b0874f1dfe019cb1992429d873b0c46485d311b53b0ea968ec30cd21a8a761c8e31d861fc446d4ec3919223444658ff31d864c14462930f23d202e4a9688e32f9e429c8ad88c300ce572c793957b2b6e5e0c0d687450e9e4534394877d266e352c29381f5243a23928add52d1dda4df2853d7cf119223444658ff31d86231498791e92a5a238cb5e90a701aa03bc07688c3080e456c97e90e726fa398472c87452c824cac7b48e9106aa599c7db537d918a101c9be84752dad5f3e46488c52a5a3bb4be796512b2e40c44618eff080e5b5ab28d7cf2a5a238c77688c911a2232c7f98ec3118a4c3c8f4937b2f063e7ca428fe70e9e21dc46c914d26fa230c03380472af6564c8d796511f56446a9bec8c5080e4df2be7d52d1dda232446888cb1fe63b0c462930f23d25af48ea85b50aea15ac2bb97cf1186019c98c8f8925aa06b446d94f32982103420788d724961b8c8b68489235e3eac39695bca633230c47185b50aee15d48ea85ad1dda23248f4937b2f063e7c78294851fce1d3c917864f11b2453446b8221266e3edc46d94f329824c642068f31273a4daa761c8cb11a2561c46288c911a23b0c95d88db02c605ac8bb952d11c65f14acb903111863bfc20390c5092612147fd97bca7df4fbc46457bd919256b4bde94c0af8b238c465978306921d143a9874f11b245348f88d4b1dfe43126a5c8cb0ea623648f8804d0e9e1d143ab901f11ae3c9c88492df016e4df446194352e864ebc110802d1af2352cbe2945f1a9d3b0e8bb88c52a5a3bb44648ec32b2e56b446185b50aee5f3a761c8c92a5a238c77688cb2f061d3c8a68ec31dfe019c921d24321893b0ea9688e31dda232cbc1874f229a4dec7f388d91f3e21dc4648ff31e4e55ec76185111f6e56a4b32911b9fd260da761c8e326f63f9c46c8f9f10ee2324a4595932982236a8bbc8c5119623244718ff322ee429c07688db1186101c8ad93af1bb1456e07688c32f061d143a7937ca2ef2324b5e88cb11a254b44718ff31dda522c2d691d50b6a380c2b585772f9e230c03380d901ea236c95d94f32982235c92e8f0322c250dc01a86e311b245b4a6b822109121a0496e91771f1235848ad81ff1d86407c3ab877922364b7a761c8e3227a53748e2865511ca3b0c9328f5ca2b7232c7c492d511c63fcc78694e522b606b4995892b2a7e4edc8d75177af063e7c3bc86551d85456e46588d11f124b544718ff31e1a53948f481ad265654fc9838fab22b646bc41b914caa7f20b47db953eaf9f) (q (ReplayFast.packedGroup 6 0x66446c863f070e5094a8288cf1b4e4492bc6d2eb2e32186c96a88c32cfa038c46c81a9210a3f9a9c9c8c52e324e4c464850d275e53743f885d526ba3e9c83a92eb0c36235cbc692d529164fb4c209095299a3c143ab84e3210a56b42198dd90352373c46191b501b2492ca5a9858b0835c649ae92eb11923bac0cd88c31bb242929f6c7f10baa3fcc9f68dd930814e4e9c988c4a7db407c1669102a7274ebca6e87f10baa5c64a0b907526f2443c10d93930a3a141c28d88c327da4f443ab88a52c16235caf0967b227d582e3f897190dd6438cb3dd6f1287b3ab47d053d18baa41d49bc910f27a250f4a0b909525de01a4b3d960f306d59ee46791250e52235caf096b911ca0d5cc1b543dae323bd402390a91d314fb63f88ff30e5a4d3a9c9d71920ea4de4887821b0fe2505c9ae94dd0baa4bac30d948b25aa3cb49c993ed212a587ca4181a8a7275c649ae92eb033639fa796c7f11fe639fa910ce37244138a671488cf234a187c70e86931e5a4e4c34a54dd918a5c642ea87f1105e5374a1e967b2c1620e49bd97b31d635c649bc935d119214342ea8fe922de496c9868f0311b247c48cf978f0c3a421c86f88ccacf74decb3d543d8baa3dda908cffd1f2d537639888c4ac17582cb8c94dd0a1a2324417937b0fe21754b3dd1e72eca59eab05c73111895376a6e97190fe217542da882f26f6582c46b91e7242250f4758916f2f6548467159765261950f646494f3287a4c32b05d7190dd66014bd954dd8e6223128c9d193119950f641c92b522c14e0628d93809f7b3ef446657eb92a24312bd9d37b105e4d3ac03d81111c948068d288cead273ab489f4df19c3a3adaad6d32b114a3e641e152738bc64cba7f9d01f07664caaad8c8c92b624fba6e5d48511a1429685288c8a67f5e2c99f4dd7a69e375c92b559bab3616b2917d22f11ad483647292a711ad470e462848508c24312a5ec8cf06be0d847cb94bcab9f573c8e1572dae5a470a8ced19d23854e6639988d6ab175934ac590029b032c046c0536195963bbab26c2c525f30e2c80152c79ac25d0aac2c40f2b0a14442808fb7258e4be2ac2d2fb23aa4b1ab8cd7192b0a174c46d5585919656147f4964d26c2019c46195c911894d86ac2971911964d849cc88e1068a40c49068dcb1fe652d67f4957524d20c1ca5a5269a4d23ae27f9c8cb26c24e6447083451fe649cc9d79256a4e75c649398ff311964d849cc88e1068a40341e195852062372c90695ad1bae3ae46f88fe911b63c0ca5287f111b2235cb499200a94b236c3f892baa4d30ca4c205273a6c256147f482cd1e062362a4fd0db11b54dce0ba96b2a51347ec46b558591964d849cc88e1068a3fcc9d7934e9b1b103c3e092faac9b4e64470964d061e235c39488c4ac9b232c9b0939911c20d147f995f4ae3323144659361273223841a288c91fe648aab71d6e30fe6236291cd23902ea0d7c75a82ab070d48e61549238a38347044655783811a0e948565831887654b2786c17124c14e6639688c4a6d716d42d68eb11c06160c9b593990b113dc6aba87f120194b86a27954a9b6f36dc97051b7aaea593c88b502d858a40b29e7c8c5279e10046ae5361a6c21cb44624edb9db646daa96c5ad0b623a4c7eb5361a6c2238c3f888daa6c34d844625417a82e61429b0d3612a5a3fcc915552d918a4dec470952d1fe63dc4a4888e526c23c34466835911b61754c289836a1e3019c8784f0d9ee254b433486a30baa236a7b8d75111c63dc43f888da9ee33fcc9b088c524563dc47f9952d26c2234478688cd306207c4472937b29213dc6471964f11c63c3446688e1118a232c9b08ff31ee239047cf922a9ee354b44718eed17ae2d7c58596471de22dbc81a8f0d16f249bc945929326c22334a078d1511c2330c51d88c51196347c7f98f7123ca475cbc187570ea61d3c53388d918a6604c7a5938315963bbc58091cf16d640fc94392912e3259349838d9d11863eac1ac835f1b1a4da4472972d2b0a523c954984515ca2bf4c0c8b6725464a24c108c1f250a4dcc0368eb52caa603ca0a949f24e6444a9b9cb0b16f223345af88cb20624dcc9349415294a601ab8ccbd71e1a2de45af8b0b2a5a591c7788b6f24de238c4658ff326c2234446688e123ae5e0c3ab8a672e3228ec4628eed0e9e604c7a59383281e2b2c7778b01239e2dac81f928725221d4c0ff91e5206a4a2c9498d151986347c7b8937b06920d2c7cf94912f6623948ce92a92a460d648ca984515ca2bf4c0c8b6725464a24c108c1f250a5fac07d943caf072384bc194dd2c164c1a786c8e31e1a1fc446d4f0d91c2234446288cb26c254b44718ff31e1a60c48f493af0e5248ac46b97832e4a485c7d581b924213c3646293611fe63c349bd922a9e1b2384786952d1fe64d844718f9d1c822314776932b2c8a0c3c39488d6ac8b23447f9930f23d22314471874f229a54b490b98370bea5912bf5ccff11b23fcc465979d21c6235c613967d2fd64da4c0786592b853c369b088e123ae3fcca9694911fce2364472932b1f3a23147868359306d3c369b091d723ca2314a9688e31dda1d3c8a68ff311961ca490b983711ae17d47d5967d235e19149b45719acde2344465936111c6561c7f99719260a479478688e130a25a2446294e5119a4b147cf8e7ea9cb232c9b0958723ca) (ReplayFast.packedGroup 6 0x4d749bc9763265e443c46791a52fe956febbc95bf21b62332929c33524a5610e7db9634ab7f5c6446297790bb656fc467935d2156235cb54984329ba238c0f297df2d32238447190032b7a59ac16596b2ad53236cbbc96a90cee4de2b54c8e12d522324462971926ba537447188cd286e4decbae83410e52235c18793791fc63df49e088c3223a3652a1bd6a9119248ac46256a9aef25aa486dc5d129595aa6b8c94dd11c623149ae969911b623344709719118a42ac46b95bd06be5de4a6e88e30bb656fc46783932d5255d49d790cb1bb20c2c8b790db286e3ae48f988030ffa3b2c92d8ebb26f2100cb8b90b12432380c95e577991b62384bbc88c9205a55d4a0b984311ca5c64a6e88e3118a4d747df9779119242149159273119e07ac47083432eba4dec99785e924c20d5cc1b502db0862394b8c94dd11c623149ae8fbf2ef22324842922b24e6233c0f588e1068640b480097230e524ebcbd7931d11ae5504a6750859f7e537447193c326f15de6462971926ba5374471969930862394b8c88c51f7e5de446781eb29ba238c2ed908511c24d7480182cb2e465ebcac591252fc642bc8d057798cd25de27dfc8db1f7e232447288e1119a0d64c2181f1118a5c649ae94dd11c6371cbd28f8f1bc648ac9bd975d06824474877932eaf4b233447083a32f4a466a6e3cfbf1192610c47088cd11ca07c4462971926ba53744718dc706865e3484e972320015e361a0975d26f60e241c6911d119e3c7c9974fbfae32537447188c526ba238446688e506b242ac46b96992b795c8e79687212e4552f64678361224a52f2a66c8e1058a3cb439487211f82235c764830f307a3ad2796d01f059a42a43bf5843a0ea236ab54c8e1118a5374ad093af0e52236486588d72f4a0c2c18388c91d72176c76596a89b8f23849d78dc6afe323942f285e7210e5fc27bcd37b2eba4baa939d37b2eba49cabf0d2d121893706bae932eab6b28ec46293a32b6a3d2c6e097e09b470d7c6d1541b80d237b2b4cd37b2eba4382bf7c8cd2fde5d1a842d3c30d455d666f69124afbf233c0c197dead3b5a7446d54dda9ba236ab1dd63b2eb15236a6e88daa6634634b5a818d266156467d585ed0bc63c74b2050f1a03e1d4c3ab90f111b1497e370877ea1571ca44625369830e078a9c9d60f1f1d52f6467835f297a3e5c9c950d1918a00c49cc5685ae32178cb42932ea85717aca1556db90065b6ab49c7df2d264342908d13f115a59ca874c5e711994f3e70e92169cff39fc4624ffd843e3ff26cbc5e50a16467aa18c5e72d2d46063ef918110da50c29c7c7ef271e4782758c6030c3a4c32960c53f26654fa64a09308ad2f5af406d919ea85f0c3c46b53d591ca17ac2f693d4b083140cbc75685ae324d7446255119fd2586492557ebafd623129f6c8c901ba5cda82fc38d07854f269e488e0a41b47141c68f9ca9bb5374470872d11893ebe77a81590b5953763f885d52e3253747d796bd0a3a141c286851b118641d410783db2e6e48327d7cfaf20be2334a6e85d507b6239433b86a29f5f17547bb505fa0be5374ab887f11f5e4fb410883db07ba4424a8853ed8baa3dda7d7d05f29ba39e4ab887f10baa5c6446791151f5e4fb410883db07ba4424472913d22065bd48c6968502960524c2090950d4610cca1795492d2e230ac20c8cf29ba55c4b8c8e79222a17547d787f127da084482f91092dea463409a83dd22064decc208079259644f41ed88e5118a1ca49f4938f11ae236496096ed29654fb62ea8f76a0bf537473c95710fe21754b8c88c520ea4de482f821107b6239433793e9119e233488a98410e5a0254a6e8e792e3223142ea905f20ea0f6c47293e9119a4de433788cf222a1fc4ab8821130824ebc04980912e164fb49bd88391d62365c984919f06c2453a6cbd7190baa1fc4a6e88c520ea4de4b8583db11ca4fa446693ed10724dec33788cf2ae2417c1088e79222a610403f80931aaa0244758930906c23ad46cb93cf2dea44f48c69549029643a29e7d7190fe25374ab888c50baa41d49bc970b07b623949f488cd27da4dec41c8eb1107619bc467905f042239e488a984100fe3554b748753279e2362758d0750baa614475853cfae324de433788cf0cfa1754984836106be4ec475a88c31b2e4f3c90896b526d238dc2f885b91f8210ac21292bd21ad4da684396b90ef2435a908c147242161067c896f521594fb6b8c8e7907b6239433788cf222a417cbb78f9d25d642b4bea819b00da1ca48928fe92dda235a9c9c92326c55bd61d096f4abbf421caef54dd8baa5c64a6e88c52726232428693ed275e61029f6d7190baa23149ae94dd27262324286861b1f4e235c87087f1275e4fb49b48407118642ac92f95911fd20c1c18580d924963c0c75c9619291a23629b4c8c9118a1fc48da90c51bb21c649b4525fa1c200d478395910332376492f55918a1a186c96a81a92b224214b4c5393ae324e4c462941b0fe2505c7bc96bd0a1a146c9a088c30062610a7bcd7190baa4e4c3f89417118a4d747bc937928365374975861b1e5a4ebc92a88d7299a3efcbc6938129065b527dfd7191f7e3bac795d6d511854e0646b971926ba186c97594170baa5e347a793811e5616b2a66c8c52e62431438c95f526d338747fd961ea703235c2ea971925a23d3cb6a938126d2)))) (q (q (ReplayFast.packedGroup 6 0x3e82921d35d2d515c1e46688cf118a23243969719118a4d742f188e124aa48ac46b937b265e0d1428d8fe72e0d58ce7428e8b2c85468660d91a0ad5f5d0c6bc81a89bcf1544b69531382ce4222b69d6d31191452646786832d01424e46d9719275e1bac46b90931f622382854c2cd2151581628697189f63143428d88c911860c3caf04f459ff23d129c7d38f11c546068c088e2aaff119cabf56dbadb6236aacbcde3201d3fe64718757265560fe25088c4a4fb5374463875709b95616ac288c8a34b17948d25239860e48e27d4d1e51f5154f69d7953caaff396cabf5693ad26236a8d4d1a9118959a6b3488c6a7df4fbca604d5d9aba23128f5d1eb11914e4e3379392a85750ac4654d979b2e232a915c72d24555936b2688e29b1b36344644fdd9fba232272bce5724f956766f1959c9c835374720521fa43e232a9b8d37111c5525e25f9496acbb59744684fafaaea3ebabddd37b2f755d9ebb388e2a937526cb8c52d7a9ba4b5ab2fd4dd2cbd36d6bbc88d0a1271cb44624e2dae32233c2f188e31f7623841ed88e50d065a0443887fd1c5a3e7441c9512a00f401c4684ea39d46424a9f5d7190c16224c41c937b1f7623849d797651fdf236c7dd93af269e231491588c90ba645bcbcf92fb1fde522290fd35d243d530e28687b52985564e01888c308d62312a68d1e90cde4c3a89bcef5203e5c6489b94d111b2065cac988c4a5871cb446256eb919e3e2c7d096bf231938be9758e2f265d430e39688c49af7149c6bd8fb69ba7232497d961b247d47ee8fd83c2ae431cb44624ec3a9e6532a9b8c7df10ea44f2752d1db1d693aae464851523d5532e46485d30a1a468a9aec46d26b9539646396898eae4bd2ae1c30706163e5abe0c8cb2f824bac9aed35d118d59163ef87e91d753c3678688ccacf71b9c3a99858ac17188c86253d1918a1c848628ecf1d6e5b5c24388cd02e253d2bacc8c902ce4fb2bfed7fd059a5d6299dd75d267559a6b3480692762449416292eeb0b31c84a8a55b1ab7a495c39588d6a4bf1db492f545991a24c14a2c9310a3d7101ca5f51298dc644a2799c8d7184e573a9f9d3f31e6647aaabcc8c9080e55e4ad854b5918a5b5c38c96529b9f5b5c8c188cd06b256f2ad6d1f911b1501e46c8335280d5516aa288e0a4ef23341af9276a70323440f8930ea13b4dec9e68f7ca3374b447f48559268139ae47194791cd63aea6f1c5d511b55e9680f82cd2a995c26463843b2e1149367408e831fb15ebebd78a4ca7eb4dd497552cf918e41f497a53c9a03e59848065169a79a232ac00c80922e1516646d9459127e4decbb088c6a8b351649bd892511ca47a447088493002238c8b492c5118a4f24967872527e96006c0088c4a2d3249447288e123d245a47ce881124995166466937b118e51641ee88c50e5a2382a2cc8e30eae51626e3d75d16b95a3660e8c1518665a328d0cc31185e5be460a57e3ad6a4bb286dd0ff2bcd5bee46393490ea2533a6d7cdaf26c5540647095012df55e7e46d86e72f3d47e616083c2a41f407c7cc889120055b26b6488cea5f3238c1ec92f8aeff0cbcbbf557f919e55fc90791f921b55986a6e9660ab170b1c75a54cf918e3adc3a395e69a9b4b54895565388be594a813c8db0bb6409c7299178ad8f103cb635419aef2231c462941908be516ea2d88c6aa7754ec467565d8ba2403abf4cf4b27063d6458091cf16d640fc94b982115962b8c57e981916ce4a8c94e980f18363bc45b7926f23a24a4481a92992526307c94295351e925fa4c14965d1a99531e18594c6ae2b3964b8a5705a0fa5c14474545ba3f2516aaa0d64920615ebea4c8a4aae0b5c142dc57239fd245bc729924aa4e7219c99555f7899257dc8625085918a5de44639423086611ac20390dd218a57de7318e752bed50264818f889f7f4f3489881a8ac0f5af477f9606a8f751ec467544d91921eaca798f9b1c564bf29e6c34511c65374463937b0eae440c46d5433ae4a235a899c145161553c64638e5b1cbe117caf35643ac8653c4466940f119149163ae9244aab710cc23590dca727443c9c95535983e54d2a46c8e511c6523446287312ab54b5eb2f8e0125ad556e464925b080e230c201840d0bb6238c46386a30cea19cc3ab955b226650cc9bd93cd261a512c7db944d249620e447488cb084e23242038fbf11854f3646387570bb65af43f8944d11d24f34286907d2812232a9e6c8c70eae491ca1b8e012cbd50ce4718757220544ce20388c3081e235c01a88c711c61d5c7f494f30a925d9485b8f0722663eac1ac90ff0efe50cc39093cc9f7f231cb0f8e11282f491ca0452299196145c914555b9192176ca56525b9192176c701925aa95b1a6ca56955aa05b23143988dd8a7df2324281851727dd380e46485010a224fba92dc8c90bb653027f9d37b1fe550debc09348af0f1fc4bc356b38cde1a8a746ce851d163a34a894ec58b9e3b128d2c8cd1d9617ac46791a507260794ab54f1f8bc623340f88f1ea1b717b499157f591b61fb473750759f563f62bbcd4dd11c65de483a83dd2e622382bb1c4350eaa4b3283ad07511b5533645a8fc6ab7f101c01a88c2aef323143969778ad534decbae932eaef3236cbbc96a90cee4de2b54c8e129ba238c46296a92ef256fc464922b06860d04bae937b119a533488b88c52e32) (ReplayFast.packedGroup 6 0x531e81488e0a207440c6d488c4a207598488187f1114a3e64a6e88c723ca1a8cb1b820f0406531c2da85b9028a05540a7843b11b2614cb0f88c5078650dc1638649119e4d8c3909498b0a75f0446254c7acc21fc4452933b2c6e479475994c730a660fc97554c7a67658dc107820d23ca59843f8961f29ba231c3518645119e232446294c7204e3a4c96b842722d25e1a749ceb329ba1a8c72196610fe2232474992f50b324904a2696cea04f5c8c8139249a75e4d3a749d4dd118e1a8c32288cf1c8659844648eff22d24d7422f846f2f0e47049e3842f119a1b8c8b654c7918e389433a9349119a05c4b0b537591964d74975533bacde4cea9fad3f5119548862da913f2de6488299dd33b2ef2231a99dc8e12c6e4cec9e696bb26ea232a99dc20f24562312835d06b11c558deb1b966f11c158deb1b96bd041e4cec2d288e3118a531c77f935d2035531ebbc957511c6437497a901f2356571c9978e211cfa5de446388c50ea21c6475b533ba75e236cb1b933b041e080c8f294c72ef2231c46288db11c65af4351924b227e5bcc7f48e931c96492421d88d925fe1434283935d1f422324b5c90631dae239498e96112d52508485a90bf10c20e34bc693baa843239446488c526ba0d54b0783c5284238a4bf09014ac2358441c352ff91c6232caed93cd22620e1c4729611ac1e41b446754c791c65af437588d71f621b9c35188cb2bb6236489893cd11ca41b4467959d2c1e23341c38d4502e6531aa10c8e3119e35c483683411d714c76472931d28420e34b085637ac6e593c97f851d11b6141c9d798050dd63ec446b5805a75e083c8f29805227e5bc4bd98ebb1d5a598445257039ca65c0a97fd1e5041e58dc97f88cb279a232491588c4a5ff5af4286850f1196230c9e6923d206244ac96a88c521561a8c46b913111ca5c84ade8fab06b20d5c96096491da2127c6e7563791c21cb4462533b82ce4794107933b2c6e231439688e0ac6f58dc46790ab11ae238c97f97311c22232ab98c3452e6256f297fd60f0d45384628688c8ac6f233cb1b966129ba231c46d88c9118a1a8c336866b22d24bd49a48e111c023f1c97f92411caa1dfa708d4dd0d4619ac3718e10a2d34d748b49246ac6f537446388db11921eac9d797651bb21d5c9e688cb2c6e529cb22887711494cee0b388c911b65af410791e5267653744639587218640b4466925b0a064ebca468ea929e552369d794dd118e1d5cb5e88cd24b6236ca469161265649cc8f9937b21bd52363f888daa4b7232c9e69112a05b537446388db119240b42a7925b275e3aa6bb287571d5140b6a6e88c711b640b4a4686770d4540b646d87df22c23ab481650499d5a44f2816c7572279430e81488e0ab0f561c86188e0ab0f4cec0b388c92b0e232c1a2961b0b4e597aac3c1670a1a232299dc16711925af48f288e32676561c472850d1196576c89886a2ab0f238c99d81671192561c19a88d9205a14544659719068a586c4638433209140b64719587066a23640a881432aea0e3499d81671192236cb5e820f04064794816900320f61b9c1a188cb0a2e140cb5c949f257644fc2a088d7217e418c7d5835706aa0d6498e917f23264da48dd9362a05b238c46d83af11c640b4a4f5369a1924da2ac3c8e3071a4cec0b388c9041e41cc28688caa58f355c963533ba0522382849c8db11921ef4a4491789b6b07c40f593eaaec75d8c46c53eba7d6238c6da909307ba5d444705093aea24fac46688cf2e32178c84988e3118a4d7499d958724562322ac3d719119a233c2f188c526ba424c47093eb11c64cec85588d72b7a3eac30d95872d5e4ebc24f934f11b646bcb7185d30d025c8caf156af918a4ebc91597651192236c2e992faab0f5c6446688cf0bc623149ae90930c36561cb5792db2ea223849d797650b424bea96dd7512d5e232446688cf118a101c461971926ba42ac46b95bf0bc6424c8cf80ed2b0e3bd403392db044e3c849f588e326762384ade81a91f563584b2688e50d06127c8d7564dac9a51bab57c8cd119e5c642f1909327d6238c462935d267648aaac3d3eb11c6424cb8c88cd119e178cac38eff1b6a231499d96af00ce230c30d93af2ea223841ee922b2eca40ac46d56afae32233446785e32126561c77f919ea6774dec99d4eed8d062392ac3d3eb11c6424cb8c88cd119e178c46297072486561c77696af11b60b3446c901f11925c64b7190a90ba64b342dc92ad1d2a15bc76156af91c65c644648eed118a42ac46b92050bc6490cb83900d2aea4ebcba888e12eca4d3c46d8307205642c48bf815902ae5aba7c9c7bd293d3bb6b85975111c1561eac3975111c1561eb8c88cd119e36d446285e327d6238c92183dd24554526bbd933c9f473bd405790c7059a3e8aa0dc2cb28355eb6bd688e2a7d7424cb8c88cd119e178ca6e88d11f76238446d93eb1cf20f741ed88e510e245243418e8d2b0e20e47eb5587a9ba234497695871f394fae46d8fbb11c2424cb8c88cd119e178c462935d240a5c1c9bd883910764ebc91596a12eca23249f58fab0fe23bb4aca96d71f6e150c7c997b8a00f47940b392bb11915c1e9ae861aa40b4d749025093ae32143484952c1a5824312849c8cf119a5c6446d90932e0e55c42ce85a9200e5bcc89f8fa11c5a1ff48cc574b919a233c2f1974b1d46)) (q (ReplayFast.packedGroup 6 0x20bc47083dd07b6239474996e90c0a3d9c92a88d7040a55c49bd8171275e4bfca8d96f51dfa46348568f97011203bc7f54f67918a236c466914d2302610ab05d60b25f951f6a3e88e4b0135c6490090af24c202240469808a397473c8e58f669d1f53747479719105e4dec46d925511ae56f47d5959123ca4d349875591ae3220bc9bd925511ae56f47d58e8f119a238441c8e93118a4d74ac893af24565d94464923f1d62127c9608fef233d56467479719105e4dec92a88d72b7a3eacac891af2e32231441788e126f64ebc915849f2eca46d2ac8ce8f119a5c6446288db105e4dec92a88d72b7a4fac470883910763a4cac885e50bce577c1ab8fb9238a0e3490b913c9f735c649008e8f11b620bc9bd925511ae56f47d58fb9269a233447090af24c2022404682ab284a5d94bcf88d8abbf577c472534d919a5c64a6e88d1118a20e441d91e91b6a3ecc8d787192fe13ee646d9719105e4deca6e88d124aa235cade8fab1d1e4fac41c8e93260647a46da950b11ca3ee4843913f0ef64d327dcc8d1260647a4ade8fab119a5c642f28fb9119259c4715912c9d1f5c6441794dd11a24dec47093af25722394bb288391d263a3cbc893e5a7ca236abc8d71929ba234441793af2d423eac9bd92b911ca5ecc41c8e930ef65e4498788db23ca47d2747d71929ba234441788e1275e5a847d597652f6620e49bd8e9311b63a3c373877b2eea2364bc888c923de140c8b788c526ba4c34a448e3524313a3e747971929ba234441788e1275e5a847d5937b25722394bb2883910763a4c46d925d24964d6c9878e411c7e20248f481e52f2252ac46293fd119e1dbc7e0922b2b0223242c09241297d54a647288db210e54a297fc75311b201343bb877d0eae222c80f93af29ba5c6441788e11e26239441c937b1d264bfc98788db2a52495473c908711ae3b2ca8d931d2e363ae4925832d1fd2582428393092dda41a48cf92df284a0634b4891252ba615bc9ab531d8666549410f919f2d7a3fb2ae5d7190be2485c462571b8ea62364026901f275e4deca6e8fbb25fe4c3c92a8e792e36235a97fd4dd11a2079497f571b91b2546c75c832d2e36056c2e996971191546ea8d88e0aa534d6c8a28fe92a514bfea6e88d12e3247a497f8205275e1ddcae596a0ad731c6446252ff91ca233c43897191f2246b490b88c4a89b5dd49ad4f1391a20f6c6da930eaa032324470911d275e5404067818126860dc47895857890e615a90cd19f23e2486497d4e938fe2236aa4cc8d11bc63ddab81c8cb2226240c8e0555baab6231a75ec8cf2e32231cbc095e6ab2f565c46851c791a207ac1ec930eb06b3d9cb238afc9dc7559c75b4f559dea012c86e88c32daa57daab3d5671195513ea27917e9bef0f7439688e0a4ef233493b835f261a1ef4ade52f3a5e6231a76cd11322564b5499a4f1d91c60e341eb9300a5e71d5497952aba556178c78e551fa06a4a04a8f927116de49bc8e88ed9270e3d2c6fb8f5515962b8c58191cf16d640fc94b8ee3183a30cc7a49835308a471ca028a64acd318bc3158fd8ae7758b446c5615a6ba5c644638eff08d658527edc8cb26ba1852927c50123a95faeb5e97eb218a379c46b542fa75e1c5c38d9811285e2382af2c16503ea4c3abd1d7a321893efe2f18d4caefb5df4b65d6cb04355df696288a4af4f4794b7897a7227d531e4688167261d462e8c588caa82f231ca0b92f49bcf4b446f34dc1a6f6370299dcdb526055b2eb1b93029c931c643ab8e65275e4decbb2922b11924bec986840d08063924b658e5591b61b8c72a8fc6a4334ebc6ec52018bde48029dacf9927694ef646788cd02e25fbea9d97eeac6f58dc46d5179a75e5eca881c39523f15d561c89754ac6f58dc881937b22f24f349ba88c4a2f3238439688c4a207440c470872d1189440e88188e3041e45e4aba930123ca5b8c35193bd24323dc480f933b119258dc1069437298e231495ac8cb26ba100c8cf9349259e190489488cf2ece2392a1bc6a31192231484296631186235c9df872d2b7945e68f286a322f25de44635179841e45e48148fa911c250dc88188e326762324b1b92b5277e421446153bfa78623341af83612c1e233c1c688e527824efcb24977d1f7d4ad6835930111b2055482b560d8cea19f4b0652518dc620ac72ace550efd50de99d9637286e494495a983f2fb94ad68f2933b2c6e2324a1b87bd261a49446fc91792206238c10792b51c1e579446c906b249e231c35184271c8e486447486e31fb65ceaaf2d33b11921ef4b1b91e52bca1b9cb9dd4891055493ebd69092a86f45e499d88c9041e50dc9d78dd8a86f4cec4649437210a230aa1bd43723ca4cecb1b930d249e37e410791791f523eac47088cb2916440c47188c904060834462840d26ba5cec8cf8e470c3a583c46688cf06b20d84b3488e50cfa5de4472975f11b25b74b82912910123af2a1bd637286d45e6b1b937b22f24dd44625179a79a36a446252b5a6762324b1b91e50b724ad48bc5437a6ea2312b30d3af1bb1531e46496cf275e3762881c20d2c6e4cec88194c729ba231c8f286a32cc21fc4107943725ea49f496b842f1c4a5c0ac29c6731c8e19ec466930d30a62392b81d37b2c6e083c8f293af10ce5d949a7924f261a45bc6fc970324b950de9d7983f2eca5b3ac29c3591ed1) (q (ReplayFast.packedGroup 6 0x3c3c73c8cc323ca3a4c95d8c2711ae3eec68a88e115b2058c0b5943117ae55e468f932b1ff2407c3a787450ea644247c88a67302623646298091280e5b2c1ed88e52e5a523c43888cf244a23345bc976f218a615c753914f032253d2753cf4b27065c645ae932f24023a9abb7d4dd11a2451c46d8fbb11c23a4ca18957926561d4c46c94072d960f6c47281671192231478791e523e25dbc9148e2f2975489673c94dd11a2451c46d8fbb11c23a4ca18957926561d4c46c94072d960f6c472886d2e32059c46488c51e1e47949125407ae325374468914702ce23244628f0f1cf2236c8f28e931b6a4b14a5888e5119a48969f7922523e248a2abcc8c51cf2451c8f28e9329ba23440b388c911b64aec46b8fbb11c20f74448933b26064b14a5888e5119a55e4aaf88c32c321b9c85494069e1f5c649ae88c49cf3451c7499431114a39e43be925c9cf33a4ca6e88d1228e236ca1888a50ea623647dd88e11f3a0f740b388c92e3223149ae976f218a4ebc90b8dd91c3a3702bb7d1f10a9e4dd2b5dd35d2d75451e8a394dd11a25dbc8f494311d265c6473c8f0f211223347209231114a5ae446791ad2e7a43c446150899cf22314a18971921121434b835089ae32231484485e72d721c84b6f4f0fae32231473c935d28623c3ab5cd4311d262294b5c8ffa9cf323148a394311d2639e47a788cd1c82485c4524f4f9e9e53744688fbb11c25dbc92a88d72eb2230c464830f2e3223149ae91e91e5650c4997940d2e5218a4a138fb29e9f53744688fbb11c25dbc92a88d72eb2230c464830f2e3223149ae91471d26036c7a795c5200e2334b6b8e7f28ae3e7a73cd4dd11a23eec470976f24aa235cbac88c311920c3c462914728625c6473c8e8f01b6571480391c31199401e4708e931c8206dc7cf95bc9d1f232418788c528624dd4b5e95c5236223340db98369cf32324968940ca28f5dbca6e88d1040a451abb7d08929ba23447dd88e128623a4c987976f07ba4cac7ce96e90ea621c492a88d911a223149878e7911c2235c74794d7200e5af49e891f11bce23229e8c8cf27a25b5c786500791b2535c462900711920c3cb3e8f4f119e3bccb8c5007919e2314b8c91f11de74f44779861a9d1f23149ba97191d1e146c4614e8fad7a235c47097190a1a5cda795d4dd1f763c4c4705089a9ba3eec4708f1311c9451ea6e94311d263eec470914721121d3c9955147a9ba2344a188e932e324c14a2293111cf223948f48fbb11c2422446d8f9d2dd2231496288cd229a451c97591b11c5e1474aef5147a9ba3a4ca1893051f76238484488c52e324cac884901f1ff239e48a381971e564312a18d431119a53744689719105e238474783db1d260f74803913d2ae23fac464816710724dec9d7877d0eee54a4ae592fea86353744689719105e238474783db11ca3a4c1ee95711fd623240b396e91cf220eca1888c4a00f3a3cab894dd11a23fac46481671d265c6441788e107b623941ee96e91cf220ec46290072863232438c964b28623ada803d4dd11a25c6441788e11d1e0f6c4728871119e55c48e288c51fd623240b3937b119a0794988872911ae0c3c80392e326c604d4a8080df2b8a06c49d79308a5c75374468937b2e3220bc74788e107b623941ee8feb238a21c4ab888c902ce233c46681e52622231446d872911ae401c18796ed1cf20224046912525c6087446c938f0b3a4452803c8cd11c2232418796ed119e0794ab88167215a46349308089011a04d497182252a013faeb8c882f11c253744688e8f11b60f6c47295711cf220e49bd8e931fd64794100900702ce235c98e91c5111621b443888c5119e557c37388d9244a2334bef860b23e2535ca92817125fa52f4ad357dfa3ca236cb8c97df210e47cc40a978eafbf5f7c46d86e711b2526c46791e52e3245bc8b096ed0f5652cca53919f222a5ad4930814330154896b8c88db27de47c4912922323994c76b8c883b10723a3c73c94dd11a220bc47083db11b64c74466952b07ba3a4c47296e91ecd54ae47286050bce4894a95531dae3220ec41c94dd11a220bc4708e8f07b6236c98e949d16f218145ae920107ba3a4cb398a6711ca478462988d92ae23fac105913d1f22059c56c9007184e235c0b1816b04025ba468a8d1f2e5a523c6618bd7118a28ecada981327063a9c2f692169d4f3d6481a88cf17423a9ca02943b00ee4a048ab92a91602360494993871ea22dbc571926f15fa472c8e88b6b252240fc60e9297186660847a48c19185e312cb468f01301e3ba494e8cc725463d0c5b3910d305e3114c2295031586044c560549d8bce179431095dea63b53744689719105e238474783db11ca3a4c1ee91e111b255c47f5820b227a442480388d702ce08048f296e911b639e49bd88c5263a52748cf91a923e25b5aa4ec50d2e3146a6b8c88c5233e47c40c8806d235252748104febae322314a6e88d1105e238474795711fd64c4474983db11ca0f74b7488db107220ec38c91811d6e3bf47b392ff258a44f27f5d71910763a3c74994dd11a220bc47083db11ca0f74b7488c50e323adc46d91811fd639e441c8efd0a1a467a77ec8db0be2421ca7985d322c13faeb8c94dd11a23a3c749882f11c20f6c47283dd2dd255c441c883b0c0a3d9c7f588cf25fe3bf27f5d719107620e474794dd11a2) (ReplayFast.packedGroup 6 0x5216a6e937d11923eec47088d11f3e3c4c47291472ae24c3cb8c935d28623a4ca4296e9119a48ac7f1964a9f3f5c64a6e88d111b647949ae91472ae250c47498f9f1fe63fc49818db511ca5f04bae8f79076238bc7be851d11864a9c84388d7241244fabe0cff11d263e7c7f997c127d6538ca1897191e0a4cac7f388d929364bbc84a8d5500fe066c6cc8eb5236257027f8d71929c64794a188e931fe24cac90b877d0bce5bc4b498fa12e0d3fc6a6e88d103fe3a4c9be88c91f3e3fc47dd88e123ae5c64a71935d228e55c4a18975d1ef2490c1a191b11f3a38bc7be851d240249844618ecf1ff6229439497a72c323bea7cfd37d1192451cab8922aaf833a4c9be88c91f7623848eb94e3228e55c4be08f9f24555f06749937d11923eec47088db23ae5c64a71935d228e55c4a1897c1265e14749d78721302252727cfd71926ba4df44648fe31f7623848a395711d263e7cb0f8e7b0e9e4534862983725a206f480a54e3a6fa23247dd88e1228e55c474988cd23ae538c9d79810a9c73a4c9be88c929ba23447dd88e111b623348eb94e323ca5c649ae91472ae250c4472967d2de244fc3fe8fa129ae47149628871119e5afc91591532b55535e9be88c91f7623848a395711d263e7c915567d91ca3a4c9be88c91f76238446d88cd23ae538cb8c91472ae21bac37388d711b259f4c1e94d70a364c1cbc48f9f24555e26b8c935d2862471443892612d7e233a983d4dd11a23eec47091472ae250c474991e9258a3e7c45293070ef25e22a71c8cd26fa232446d91e51f7623848a3957128623a4c8eb94e311b24f143a986e7275e5524c0354e39d264df44648fbb11c2236c8eb8b5d119a4794b8c935d228e55c4a18949b29c636146c382c91b1e0d644728ecd2b5e235c7378db09d9b23349be88c91f762384a6e88d11d26236c8eb91472ae2363c1ac88e51d9a503c5bc816f23ca345456d971926ba2c2ca188bd71fe20d0c6cc8d1f1e0a5214a4896e921a64254b968a67302602dc51d91191cde1bacb6d96eb2a0d538e749949b29ba234446d88cd23ca3eec8a3957128625c64a7191e91b6a4b140ff8dcb03ca239445293c5059a233c3a78757212a4bbc6aa91ad292e3fec7e0947d26aa3b3ca768fab1d6a5fd47d48db911ae463cac654e3a6fa23248a395712456451cab8937d11923eec4708e9311b6475c8f2971926ba50c47f894e311ca5904b78913f0ffa3e84976920122a649846af85ed242d5906749937d11923eec47088db23ae23348a395710dd6235cc1e983711b61bac46b88e51d263fc47dd88e12e324d748a394311f560db47d892ed2bd648049308d5f0e9e5902a71ce9326fa23248a395711f7623848eb88cd06b260da7ced35d0bc64cba9bed37d1f7623829bed37d29ba2344a189719228e14349ba935d0c3655c474988a50e9e1d147ce930329c616b489b90c51cee37c27ced1472e324d74a18850d26ea4df49e288d91d2622943ab87450e9e3e7c7ce8fbb0c3655c492a88d72b7a3eac6e790e9279e230c77597fd11b6233c2e996410b694f3e3a28407279e3572874cecf06c243a475b56418bda18fcb204dcfa28e55c4b8c935d286214349ba937d1f763a4c7cf94dd11a2495446b95bd114a1d1430d8db51b9e0d641ab8407119a4fac46185e3241a60229bed37d228e5c642868e9327a247942d6943126ea4d7430d90b924ba537446881ff119e3eec470920122b2230c77590f11e8a3e8c0d49125023a506c917537da9ba2344b8c850d28624d7430d90b9119e49740f288cd0bce515c76787211d6d4f46a6e88d128625c64286935d0c3642e4467925d03ca23342f3945727a23b3c3908eb6a7a34f44b8c91470a1a50c4a6e88d126ea4d7430d90b924ba233c0f288cd28ae55c47dd88e1260a4df44618eeb2dae10346da88e50bca179c8e292011d2643c40d480f501c64ebc9a78dd71fd258ec82888db2636174cb3d808f26d645ba9e8d1472e32143474985b50ba6236a878ce932c3e0d2c89290f0a17353748a395711d2621c4329864f11ca4facaf59380a4bb236ca6e91472e321434749957128623eec470930f2bd63acc9ae861b26ea4714b5a91e51f1653cc467813b2156235c900925d22c25e7c46c94d724c20aa485c88e510de421c9e88ed3080e56fcb1d88c3060e3c1a85cc8e1115e0d5c85c954aa28f3a4ca6e88d12e32451c8f2816711b623247dd88e12576235c73c91c51e1e2314abc820b03fe473447293c711b23c948f894d72a4a4fbc884959f0e8a587c7d453ef918a1c84862887710f24fbc6e79857119a064cb0e4f25a28e3a4c9e388d92936473447294dd11a255e40ff820b016e5c640b388c9118a3c3c73c91c523ca236c95d88d71f7623840b1816b28624cbc9ba8e2f1efe5af4792865310ee4aac78f93eb29e6529c0dd971c9e4b236446182212e324804b5a90ad028602240468f2521414f1e8e688e5228e5374468957903fe082c0b388c9118a3c3c73c91c511b63eec47091e528623a4c3a9979f0dce4ebc9958dd9216e1c849e3961f06820d0cab3959ea39b451ca6e88d12af207fc4628f0f1cf247148f28e9302ce232446d92bb11ae3eec47094312e3221bc4368871239a442446c87532ac1473646d93751c5e47cc8e65109918a47c4a6b93d0aaf35c64a6e88d1228e059c46488c51476))))) (q (q (q (ReplayFast.packedGroup 6 0x5e0c75c8de920013c568d288c9118a0f7491591e524ab4694b8c88c526ba3de4b5e851b11865cdc92a88d6a34b5c64462935d234a4dec1a28f14a34b42ac46b83dd234a5d44ade51a5a34a4fac1ee95c8a34b3eac1ee91a521525684b718de51f325c644628f9d26ba451c1af96832f5a0cbc75c85d31d964874371877b24be57247ec90c5119e1a24af1568387ba3e74b4150b7a16e494ab41c8d90dce4ebc6ec85d3249542a6b8c90ab11ae23148a3900320d6407c16590a92d063cb439688d930b258d4ade51a5a156235c1ee88e52ea256f41ac95c927d556861ee90ab11ae0e349f583592ea256f2b71d0ab11ae0f748a396e3260256848d288e506b20e349f556e3ae32231428683452d754696ba895bc9f3b0f747ce91a5068a5b8a7cec3dd26f65b8a8d2d1a511ca36d4aba88c507ba451cb8c87f32dc623641a082cd222e0e341c488cf27d60d647ce8fdb21de4474464850d26e946961ee91a51fd22314c1b9719118a54dc46795752b42451c1ee956d222e469440890d70eca1da47e385ed0e423ada7e3d719118a4d74b54553787ba46947f488c5306e23141ee95752a6e451cab69117072a469440890d70eca1da47e38eb51d921c8475b4fc7a28e0f74aba956d222e469440890d70eca56841b68fe92e3223149ae8da706c22334b6b87f311b2495446b95052b7f4b44adf88c8aadb0b343f988d8ad07407c162968330b14696aba95a12e3223149ae91a51ef21434b8c51a59192451c1ee95750fe6236416691172b420d04b8c88c526ba256c3f696a9234a43ac8438f792e32146c46196db2ada3f1aad0c3dd2a6e23148a39719201a568480f82c521523cb439688d930b24ebc91592571d92232475a963586c258d29efc3dd2d964f7c46681e521da5de499d88e51e5a0b3446c90a9260a47948f497190fe635f4b3891231e065bcc46487fd11561ed49ee4d7d87ba4f7c46690ed059a23645bc97792676231479682cb058a54cc66190a9260a2f5c51d8b0b2d96079446796470fe607bc472948f1afa47948f491471a425c648918f032de63a643fe88ab1fd2530cc188ef5086e4f744648adb14ce230c3d987b102de503c46b8c271a2a60f4b96981d1d6a4ec4b5390c716ba038c86453dfa1da0f74bbc933b11ca231479687690eca0b3446c90a9260a4794b6591e92e324d743f991231e065bcc3fe88b31f424f7c0f281b9119e3da48fb53df8e423ef2876c3dd2ef24cec98291e52d9647a446291472e324ebc87688c927be403488b95c726f60d047cc931324865a148d288cf2cae1bacbc58fe924963a34875578b918a5c6492185e71f322394bc58fd90e463f02b2bc8e511ae0c3cbc593b52e324d7428e8f78a627451c1ee93df222e3e6480683412ef243b44649313260a4ebcb6591e523d24cec4629719119a0794b2b88d7061e5a44b12921f2a5a5af428d8507118600c480a81b7223a3e0c76b8ff6ad2323949ae96912fba5c9290fd77911ca4c148f297192c4a458440187fd27b95a4647287ed0fc64f744019166acaf451c88b8f992a6e2394b8c86eb2cae492c3f687e32db64f72b2bc8cf2e323fa43dd87a90f6642d49ee8fd706c21f8c2d893552cae3bd4b4853dfaef243b4464931307ba4c149d7933b11ca4794b6588c52e3255d49ef88d70dd6492c7f487bb2eca1ea43d9934f068a487c87d5691ad224bba90fc507243e23340f293d3119d4f7e87688c907ba231491590ed11920f74bbc933b2d964f7c0f288cd118a5c64aba91e926ba490c2f2953d0a3a3de2a9ec30f11ca5de498291e5210e54f489f53df87ba5de499d90ed11924f7c1a093eb061e239498291e5118a5c64a96851b118600c4bf3552da6ba3de2b12c8c52e324d7428e8f78a7bf43b446493af07ba231439691e6a1db4ebc1ee97792676239498291e52d9647a446291472e3243b446793df2aea589446b952d1f320e8c6ec924b0dce581446c97ad2436200c3fe93dd2d9e048409191e710664232b67c8e50dc63764b8c96cb2d9e578c3b792030e5a495a9efc3dd2e3223149ae9147201a14347bc50ed918a0f748a390ed201a571c9ef50ed87ba54b41d195c8ac4b58943e0924aa5bb088496e552d918a0f748a3900320f64f7ab2bc7a91fae595ca9657e791925af4283851d202a421c88e91232fcd54de8a382cb1f9d42de765917ea4370f748b0921b216d4236b0c86e7102a4234a9b88d8afbb0d149bd8f791c5e5f747d890ecab935b8c2e99719118a4ebc3968729245637649a792571bae235cae491b50616230cadf941b2cd63c0c46c566b9186451cb3595a10652011c1108eb9249640646d38eb52762004496e525f8ba64ebc915849f1bb246d29efc8cb26ba14347bc4f7fa6f63dfa857c1eb071a42bab1ac7650ed21b9c462935d119a396c2f38485218a58d42a185490a4e14c49ef882b116a22cc7de551791b21b9c462935d119a1d54a8b985924be39842f384852dae58d4201840d0a56149c298917128724eb49ef8e0926454fd68a393f5118d451e46291472ae24df446494852455537619483c2a90b5214a6e937d11923eec47088d11f3e3c4c47291472ae24c3cb8c935d28623a4cbae96b9114a3904a2b88cd2dae3f8c7bc8e2f25a2466c28e977727c95ae6a428891290a4df44648fbb11c23e7cb8c935d2d723de46e08e1d2fd5) (ReplayFast.packedGroup 6 0x1ca446b510fa21e378c351510faef2378c88793af26f2238c9ae88db0fe23eec4178e6511c21ca438c927d2ce6235c8e28e831d6e3884a1e919f1c925154a5688cca87b236c7d896f3287a44fa7ddd77926f2238c46d87f11ff14de69bc970b0e5a23829bcd3791f7623829bcc8db26ba4de4464969f0bb65d3435191e91f4e1434b4c88d7286e415c97594891ed256f49868eb12fb643bc84987e31e1152269bc88db1192176cb4f974d0a1a4d7482b92eb29121a8cc2996992c1a451c97588c911b64ebc4338dd9269e4bec201840d210a55d48d592b4a10b5de48a397232e09522646d87f12911415ebbc943724024de446488db2d3e5d34286905711b242144618fa711ae4d74b4c85db0d4647a47f68fe32c1e58349df88cf231a41ac3f892d72cbe16d421790271c8658ec8b692769fc74de4464935d11b65a647d388d70e5a56f27f6c221065e03d47f65437aef24de446488db2d3e5d34286905711b242144618fa711ae4d74b4c85db0d46186c8cf9437291241ac9df95bd1066424aa44c8c90a1a45e441c8fe9291245baa1bc8c90bb655d43f8943726014de69bc935d1fc648aa9bcd1472ef2565c46d937923d2378c807935d245637047bc909d2d325fac28e88c32e6e187c46b88cd1c5e169497a90dd203e57dc7ee93c1236d38be6e0861f119a4f349bd8e2f11b6438c9538e4b20c62394714978d272543469a090d124914e669d7838724ae0c3c9cc4fddadaa4b447ee88c2a0e7219c9a7500fa3ca58dc80751fba3f640329e1d3c30e5a23129e1d7792e9a4f0c839953b275e2324b1b88e107ba4fb48f388c31fc63de42198de72c0554ee9ae88c4a0e741cc46b4da988765de2839c72911894f0ebbc88cb278641cc34c91e92e9a232406d9637118a36a446b953b2da63bfc73391691df211acac9927f1e4e50d473990cd22622364a0c8fab11ca4f6cbff88cf071a4b82a9dd7790866230ca69872d11c15b4eba688cb2c6e232406d8da911ae2314b0192d12da61cb447053c3aef25d3446480db2c6e3fa48cd93411b52235cac98031118610ccb01d147218a39d4b018e6325e941ce85188daa7c3232c89593012b664b540e6933cae9b378cba6549fa03e3e644489116ad774ebc9bd8fab10ba495a8c1d14725ea169c975574d8d461a64ba6918311c15d36ba696bb11960f74a4f93e120e64f0c46693af2a754f86b5d88cb23d20f749e6949f27c23fa4b318dd724ae584ca9d88cf119a4f0c33b8f9511ca05ec1ab91f92f3e23628fcc3c323f2562ab31d3e11256598c46b553b91964f341ee91e91bae584c46781712a7647b2ba6c72d11895aeeb5d974d11895aeebbc96bb11b651749d788cd07ba5fbc46c850d293e4f847f48fa51caa372495c925711ca583433d95c311ae1baca669558ab873fa4187930d25f637e4ae19147259d570e9ae88c49b93527c1ee8dc9119e5174466850d23d24f847f483730e4e235c18595c3277a461c47288672f6d461e467838d230e5efa6e4d6bb275e3eecb0956bb8a1a5d74b5d88c4a8bb0f7428691e927c24f0c334867711ca51746e4836b256e3e3c9008f1b1baa3862a2ec67711ca19a446793c307ba5fbc46c850d23d2527c9f0963726020f0c8fc82c728ba598c46b95c31256056c88f93311d6a0d5cb5057efa7c23fa47815235aef2451c3aa86e72469527e9f08fe911b6176ca4f53e1a7c2238439688c4a7c3236cbbc93e122d22312bdbc8cf0cee5edcbf753e1a28e5de42ed86a323d20f749d793e111ca5acc19a8f93293e236485a934f2eca422cb078357279a0d0c1d1932f11964804a3d56b387ba4ebcb5990e1269d5ace8a3977927c223942ed86a307ba58dcb59960f06aa0dbc46793c92ece1c9c97a88d70b4e462c6b280ed0866230a6b2d7791dea10ec0ad88d91aca3e5ab59c3dd275e5aca9f0c3dd275e4f84b59d699070d4f868a39779275e0f742ed86a30cee23349f096b3119e47a41b090e1269e4f2439392f52692235c2d39469216e44c49b28da32a4a5d0285bc86725d543869bd93cd21c14f867c993e1216d47b68f694a32bb5402e2f18f88a3db232c9e691ec9e232324788900b06124e9a81cd7791cbe398481c4da98e5223128d2d14714c95de68a388c6a67f4ebc24f933ea28f451cbbc88d09d831ba4760514791b623148a388e3234a36a29efc031025d5f6e28b97da9f3b0794b655433a75e1ca4a1951d58a0e47528d2d1a515b623247ce93df017202dcbbc8bd72e3223149ae8a3b07ba451c6908f15275e5d4491587290e4234541a083431b8e235c18797252f062334c08983d24aa612c47281ff02ce5cb4b54920122323de42f5851d1f624f5a88ccb0b119a503c5bc88d72e32233c88c92612ba64494533839326ca027c04d956b2aca5d12bc1c3dd234a2324462922b0e425c649ae97830bc6179c4678d711f320e344728fc122821ff44018fa11ef135c6bc188c507ba4694464922b0e52235c1a2937b1ae200c47be88c2af0723141ee91a5119248acb8c935d2d5135c69d783dd234a23249ef9751118a1ca446b97251f560c3c915937b0e321c8478a8f9d2e32178c2f38eb71ae25af4bc191e91b6a23947e097f11f9a3f648468e7b2a915e0eb8c920106860d048a396b52f064984c01900106ba425a6b8d71924020d048a39341202a07fc6b88ddf2d6a)) (q (ReplayFast.packedGroup 6 0x451cb934fddaf025de2bafd1472ebd5d86bb09778ae675cccbbc5749a28e5d22b80d7012ef14bd68a392f4ae275c4cbbc56c1a28e5b02b2dd65b2ef158feb1f9778a847451ca115673ace65de2b0bd6172ef151ce8a39472abcf451caf355e9abd25de26f9d14725e9549ea939778abef520cbbc5481a28e5202811d0232ef155468a39550aaab451caaa543fa87e5de2a2ad4552ef15b568a39422a2434484bbc5439a8725de293cd1a524f13d6e8d28f5aa567451c9594f059e0a5de2958d2b12ef1484e9099778a48f491cbbc5101a2025de284cd147213141fe8a3907ea107420cbbc507da0fa5de283cd0792ef141068a39040a023451c8085013a0265de2817d147205d3d562179778a74f109cbbc5001a28e4d22785cf0b2ef13f7e7ef9778a65b451c99653a988765de287bc7512ef1466e3a39778a5a31d54bbc57eb8e9a5de2984c75f2ef14b2e3ab9778a42b10ccbbc569789a25de2bd9c4672ef1584e23597789b2f12acbbc556b89665de2b2fc4a72ef1439625d9778a7bf1334bbc4ffd896e5de2b06c4af2ef143768a390dca5ef451c97b5689a28e4bd2a2cc4a52ef13e967d29778a5d723148a690c4a9ff5de438c9652a7875de49e188e329fe4dec7fc87f111b553feaa196151189550eaa1816729fe4c4480788c4a9ff236c8f490a3228e5de4a7f88cf03d62394975954311b64f0c471875702ce516446287292d1258343f896732ef2235c1878ef52d8a10cc2d088d9118655247fe93df00620884b0c90e4a5d7550ca7f88cf11b64f0c47181672d7a037406d88c311964bac41d88392cbe55ac8f481eb11c640e46cb95deaad74c44b6583db2072365c47286772bbd597ebbc80db1196033c06f96bd2a8653fc46793c311c61d5c0b388cd03ca4c44b2f91152c1a55aa975c0db2d7a4baaaa1d1472ef24f0c471875725ea550c06e96131185550e8a397792786238c3ab93492a86388446d87f11ff259cc9bd8e831a9a20ec75b8719118935366a688caaa875de49e188e311b6550c10287f11ff24dec91588c4ac1b04d4b0680dd01b6230caa688caac1b3bd40ad96c52c19550eaa1977902ce53fc467930f07b62394bd993c311c61d5c46d96970fe23fe4b3996f52dd24dec462872911ae0c3c90a92cb1076451cbbc93c311c61ca446b830f2f661d5c9a494ff119e059c9d7871926123adca298fab1c3642b47de97eb222948564659215119a5b5c968919b268215542a59161114e3b62aa1d7b32146236abd9d3c311c6236c3f89779228e47a49e188e30eae236c0b396732f664c3c46283db0e52239446b88b1061e1dfc9d795e12846230abd9d597118953febbc94ff1196236c9e188e30eae5ecc47283db0fe2587c91588c4af675de446d93c311c621c4aff54ffaef2236c9e188e30eae53fc41d97b311ca21c49b791472ef223949a495e721b612bcaa157b3a78653fcbbc914707b6238c41d875721b65dd49d797b2a9ff5de49e188e311b61fc47fc57a3918a103cbd15715aef2451c4718e5d2e29583619688d8aeaf5aec8d753c3918a4f0c6d4d61526ba0d1446553c3aef24f0c3aa9147278636a497a53df861e4f7a9e1d3c307ba531c8f481672eae232cb06834501b6576c96a973b228e4bd4a7f859926795d5e1ee975724562312babd1472ef2236419a88c52eae4f0c1ee94c723d2059c9bd834521ee407c9d490010e8e1d449d38f55118610ccb6a95f721b93d56bbc8335203e4ea48008341068a4dec462975702ce012c0ad8f97119e5f2446691472ef20cd44628f551ef2056c2d3850d1be643747ee95f6a7531d5cbbc50f7868a4dec8c153a79f325af406e93a711860e241c988cf21ee4ea2b9dd73b2ef15d5ebab83dd24562312b9dd01f0eae1d54b9d5757aef25d5c4618345119611ec82c88cf230a451cbbc843325e955368a3954ca0b35de4bab88c326f6059c82c9779068a232c23d8dc31b7a4d0c88e88cd0bc637029a1c34506124d0c7bf88c4aeaf0d1446583091b8636f41ee816701ba5d5c46795a31e22233488e835f025e00c4462910511ad3c462f18dc0ab475de41a2973311955d5e1a288cb2eae4d744625757868a46149bd9182ad8b10ecbbc54ffaef2232c1a280db29fe44ac77f81c91ba63bd40ad843b2d8946169e183dd298e407c8c288d9066a5d5c465834501b6568c8955757aef20f749e194c703ca47a40b397571e221d4499f4f118e8e5de299fd1c7267e2392babd7572ef146163aa9778a67f2334462914d0612370c6de90c525a24cfc2a591851e215836bbc960d1f324f0c1ee94c702ce232c1a280db241e53fc8958d571ba63bd421d88d9118a0cd40ad91f903923b3c75e4dd3a28e4bd2b06c7211189584e2199778a79b4f0c98754adaef21fcc21d85aca21f380c97d5233a28e48ccbbc500ba5aa402aacbd597201f4ebc807910f1196236c2ed86a3295a1cb439488e111ae4f348f39257269e584c6ec8fab2c1a233c6e992fb214a4c34250840d0806230c7239703119a149c29890eb2109374e46596bd2c3644ac88992d5119a4b0424f8dd2a95b236c2ed9779228e232c9d7872d11c24f341ee94ad2c26238c46688cf0eae5c0ca1188c2a01f403c39688e0a01f232488788cb279a403c471970b2455403e8a39779221e232c464900f0eae378cb2794832846614446193410062) (q (ReplayFast.packedGroup 6 0x190caf556cbad96233a727c8051c9e4b62b65d06d2ebe2362961d2c311c21cb446252c3a586219ca1c83dd2d9647a48519305258622349bd977d25961fc4b378fa91f56614446490611d1a20dc8338e9703d623948b38fd928fa2024405876f2aaa23347aa93a720fa45c4a8e547f919644ac7c4814f1206484c4614e97acde1fc4961943907ba5b2c8f490a3260a6144464977d111a4dec7d4906120ce3a3441b8fab119e4094b06947d28724b0c44683dd2d9647a4b3787f121464c14c2888c92efa4dec7d4906120ce40944678e8d1d2e3a4446692cb078e0d5ca3f85ad029e055480d8f032bb623646ab91f8a8ff23247aa925122424c32833c8cb26f64e5c6a688c3029e484a746d77d258650e444683dd2d964dec8f490a3260a1fc47d4985111924184465966f1d1a419c467947f1d165b9c9cb8d4d1186053cbb9547fa8720f74b6591e921465df4961937b111a614498287f11f5223248308e8d20ce3eac466966f28fe3edc3d5930d2d7a35348964e8d91925b2c8f490a3260a1fc47d48fab119a59bc47291671d1a1ff46bd947f11923e6c46588cd1db2521c773814f102a4882830cfab23d2233441c90611f0a07aca859512b0a350e41ee92c326f61fc4b379851275e4d3a961d2cb0fe259bc96188a52d9652c481488e12c3e232c9fa8fa12de61bac46b93af2879587e81488e10fe24b0cb6591e921464c14bbe92cb2cde587c7d48fab28ae5af4afb814f0b5a48544618903118a232496587f1114a52c48f488cd29825c8c96a90651f115c8e24f91aea8af1fc496190292d9647a4851930525962384b0f8fa9114a515c8e2977d119a50e4b379723225606a477f88c50e525b54a7288d72e4e5b5c4618ef511b200d41108065268e41944648ddf30a235ca832c8cd118a4b2c3f888a528ae1434b8385e730355c8e46287f125865b2c8f490a32e46239483288cf2052238498292cb2c3e3ea41ab835525aa22948e2977d287259bc39496d51fba539446b97271186400477a92c71b2a236411086551da647e419495ed1d7214446bc88c900624d1ab91d2d50fe24b0c81496cb23d2428c98292cb11c2587c7d48fab114a52c4bbe88cd2cde4ebc9a78fe930a245bcb9188c9101635ac97d983f2d122314b8991ae9bbf238446498511b3a47e4194832f1d72377c80a803111ae1ca4462500fa42a230abbed2cb2efa4dec46292cb2daa230c80794392a5e3e744659703272e233ca78872d287222349bd88e107ba5b2cad891e91f565c3c41b947caefb1fc4961977c9f3b50e49bd888d105e20ec41c88e107ba56c47ce96cb06b2233c8f493d52e1d50e646292cb0fe250e495f8f0526f657fcb6a88c324225c0c46796cb10e223941ed872d11c1484696596d5201e2f5c3948c2724222de43f89439257e57fc8e28f051a3e59bc417883b10724d744708d15200254c4741931111ca5cb4c09936f10da1c644678ba12c863adca2a94531c3e2d749b18d49028a44cc7c58ebb2be23a74a798c0f15b628eca8f5211a5961fc4a1c92bf2bfe4714782937b2cde484447096cb07b62394b74936f118a233c39496d511ae5524a7f88c320025c0c41d87191d6e515481c93af1f61484639688c4a8735c84466966f11c250e48f496cb2fab57fc3f88f0525965f541ed8fe911ca5ba44569211118a438cb6a88d729fe230c9d78e651e0e00d497554398fe23c1473294389b2b238496596d511862334ade96cb1f5652c46ca912ca87357fc46292cb2daa230c39488d711c223343f88f0526f659bcaef95bd2d963eaca589457229a50e4b3a9397267236567db946d119257dcc288d94aceb57fc46288cd28ae453446590372ce94e5e9bd8605272d50e696596d511864dec41c88cb272e46baaefd5ff118a4b2cb6a88c30e52235c47088cd0fe23c141ed88e52dd244a4aa4914d29fe1bb480095df1d22458440588a7275e1c6475b8e2128724ce429788c930a25782aefc8e107b6231496596d511861fc4782937b2cea577c79b93979a9a4b54a044f378fe23c1447095df1e6e210c9cb83db2bfe239496588cd2dd22314394914d22525524a7f86ed29ca40049d388cd288e46bc99b945910a6229c8b8936d22c1577e1ed96750fe22394b7488cd2bfe3c1496595df0c1a2314a2387292d124004894954d229a516446b8f55274e230c8d7933710a645c473597591c5559d6aff88e510da1fc4b7488cd1e0a232c462935d229a577c8cf91af10a659d2aefc5e50bce577ab37d1e51bc6174c4ad88c92cde5dac961937b262251148f488c52c2a1ca496594e511ae5b542cd88c32e4223841ee94d3257e232c466883b107240e48cf85e52bbd59bebb588e307ba59bc47054178e5a2312961d2c311c20f747825147a28e505aa72d14729c95c168a397052ef139267249778a693451c9a45763aec65de2b84d1472e11545ea8b9778aab7451caad52f3a28e4bcaa5ad4b52ef149169229778af5f5ebcbbc4ff99ff25de2a29d4532ef1594eb299778a9e3451ca785781af025de2b7dd1472df555feabf9778a8b7451ca2d50dba28e436aa3dd47b2ef1533e8a394cea34b5de48d297e8ad935b24bbc5211a4225de2a41d4832ef158f68d2963cb08b4694c224f51a34a3d429c1d1a527053cee8d28f3aabff57fcbbc4f4d9e9a5de27f2cfe52ef15f26be49778ae4f) (ReplayFast.packedGroup 6 0x23949af902510e25b749ae88c4adbb238c86e90012dba1644907975d25d952be2bb94aead6f178c73191e92d6e3e849a588c51cae12149ae96faad6f59cc9ae88c4ace7178cb3996b6a95f47a4333935f10fa52ba731d597261d46d65af970b16b94a7647193a926124bda97ed2fd253a46d282ed70b225e166c82e9706ae0b179428397069ce34d744728fd91ca239c4b8287731c4e3ef473190009ba7483c9ef9354aabf4a7497e4deb9bd63ae2aaec7f3216159ceb85861aa9bf35846ab904eadf3256c2d7546da8da042c46653899d064002942d28527125be460e4ff99ff2593c47154c1918a103ca5a4e039c06530283dd00f21b9604ec0988c4a3c73bfc8f192470b59516e9d4945aa36f0b041ca91b6ab37565c4685073a75e41ca808d2cb25ea40447fe94feacbb5974acd88e11fd241ec1ee8345275e4d3a83dd57520f6484c461965d2b36238494e8fe911c6537cb3992cb275e4d3c9f4955d11ca236c46b955f20763c1aa6fd57526f63fe283dd07b11b255d4acd965d253a055c19a832d0666537c9bd8ff8a9bf23849e194df11ae238c7f48dd31ff24854afc88c3225640ec11092b31af23ae49d7938d2a09374e47193c31ff24b2cafc8dd31dfe40c283dd5752cba566c470907b253a4ea42dc85ad02ae055446d87ab0f6a3f5c4678fe5066a0f749e68345238e48c487391e911ca545c76c4fe5a752238c7f2937b118a491ca72559b8f7a236a81dc03500624bf294ec545253a238481d959b28f22394a0f88cd11c63a7c2a085490a9a4b2c7bb908f11b644f4995936f0f6a21b49bd88cf1cd635fc71985b9242a230cb8188c52e1658caacdd03b11c6566c3f888daab3740ec94e88e11ff24ebcbb2541fa83e2312a3cc3db1eed507e94e88e12076507c74f88e30a4e51e42a4959b2f0243149229001275e5d9498a8e832dad5e061ed88e52dd252d2acdd29d11c240eca0f8e9f11c6149ca3c85492b360f6c47296e92969566e2a0854520763a7c471852728f215242a6959b2f02530446d5781a6ba232cb0988c301da5e049bd94b511c621d4bf59314ab374a74470959b275e5d92acdc54d0a8a15042a4903b11c6566cb4b8e9f0a4e51e4995541fa0f62342b19d35d233d49e69bd8345256140ee94e88e120764dec1a292b1118940ee94e88e12b2e23441ee8fe9275e4d3aa5cceb52c9252e26d7c8cf072a36bc81d529d8f7a236a9a4c5e326925c1a902d2051195420684088d0a567230c0259346b083610446453e991c24fa49a74dc1996e32d416a948f11c945f6b24917c9ef33de46e085a525653d6e56d8f5ab033553446150438c9a43729c8d3910b053d6e7ad8b0b208660645b392a3253a603c60d9829252a4e948e98f4124f258cca0f5597ab2e2312728ce531ca13f3e1638fceaa9f553c8b050798a1a41e283dd597118947163f89212ac6f4794b1b8f769f333e648e288e2ae1723149a4d3490e5a2382b6ec8e326f65b7490788d927525a229a4c60d269240043be860d269240046f192cb11c65c2c8d59575203e41ec7cc877711b64dec9d788672eca495c9259203225d4d266f1970b26924b2c80f907b11c6236c9ef860b1c8e46acaba85ad216223248978f992d960c3c46b955124065f5ab65d70b26f6219cafa53499cca4d226dbc8d9058236da9a4c60d2ebe23649a4970b1bc65b749bd96891eaa4e9c30593af2d765d9446d88c524561c6446495e70ba65b2c97d8e55261a37e495e915ea6935c2c6f186050c1620ec9a4888d2b3a233c95f974f23d207acb5d96ccae9f182cb85974ea57f233c6f181e52e9f2314acb974f1c9156769a488931bc6223441d882f2e16391c306860b26f6579cace88cd257e53449d792b924b1567641d860d2bce58349a4888d2b3a2394341885528f95676ace93491126378c41c882f2e16391c305937b1cea4e040f8835923ca57aca508f690aee468a73ad59d10761834af393491126378cb858e470c0a182cb5d8e75235e40dc32190a2a57f23949d792b8a6934d24acb88c4a6931834b44970b1bc6182c9a492bf1c922312a50d30f2942475cafa52bfa3ca167c95f930eabf35c2c305930d1fd245e29a4d3492c9e44f29a4c8cd107220ecb858e471bc6182c9bd88891d0623148a693492bf248ac46455f9abf23edc9878eb32bd54d26b8586052d764ccab85cde30c1a1814b8583db211e238c46d88e5107620e496596f52bfe5ba49a4954d10da230c96182050416231438c872928aa3adc46b88cd1c36610ca694e478c1a391cb8588e3105e4b2ca4c93489c8f18349bd973b2692219ca4c4de391a2378c7bb5499a932391c30696892a9a230c07693a911b24decaa188e32c5a0b0416397a911ae56f41b093732da1550e723860d2d1216843058e491189391e30696890b423ddc2d5970b11c644f495f883b2dea3a0ca2a87191189526630688cd2932391cb4485a12a865c2c47188db10765f54aef55438c1618344668e472a9a231446180ed2d124ea446c85a11dea5264aa188c926f6497c72a96ef1fd25b1c8bc8d9d2c92238c160962ca4bf236c46488c50c0a4dec92f97569c8f391c96588e29c8f4decb85973a9c4b0f7439688e0a57b239440492bd1c4a389c7ec4e0fa75e495a72ace011caa4bec9868e0f1bf238967128e4711d15b36b6691aea14757ac98754d1a9a2)))) (q (q (ReplayFast.packedGroup 6 0x40043b28e832282421c46d5037918a4d7481b88e325964f0cb8a94f130355986b1f88e107b60d64ade53c3ac7e40dcb7d88e107b6238c96588d7119e5d8428693c311b6143441c85d30fe259848bc85b5061e553a9e1d63f03d6236cb1f88e12786238cbb0883907b647bc707966106b24c3482494e0a06f231446b90370e5a238281bd63f07b2505cade8fab06b2233481b8f1d06164ebc9f45037ac7e23149ae81eb206e233c24984850e42533a78ed63f282e0f64ade8359119a0d5c1aa8fab118a4d7478e85e32ce64b04242872128c53c76acb963f07b223149ae88cf071a3c748e3905f259653948f290011c9241e428688d923f20b1ca3d90af02f6467a724c8cf118a3e5c2d396b51c925c1a722d59717ad58feacb88d0b0335ccca8c88c4a0931f7c8249160a51f2b6c464903f251e2ddc5b3940f308a60baaf0d3af0efa5784c0c555b91964854aad963f0a361934b7c56adad5a238aabfce5f2afd4a1e9439290adf35be42db4e0b8b4a5a22713c50d2e0d420ea1188c2a65b4b54326932ca8c7124ca67556bacbe55ac47294632105443e46485d3221d42be2f188cf220242ba7eccfd91c4e382c7225399a6ba4bd2af9c5d32be53f5e7eb90eb0b61410e2cc9042ae93238c43895feadbb5b74b2993a92e9150be46d96db21d643ea752c2c12e023a92a6fd4df06b223149ae850d11920f640f8851d0a0e50bc9cc975d1dc64acc1c691e511b642fc82788691ef24582827d43311913b8e462835927324decb9988cf28664d743928ee2a9bf231439688e0a16742cca6f904f1ab642f2af3d35d2bcd356672c8e61233635626d0c03111915beeb7d88e2ae675ccc7fe8da1233639ec4625733ae66238439688c4aedb5db401a88d69cf74d748005733919e5ccc73d81e5211e565c9875637ac6e238a73dd59711a158de3f8913cae675ccc847963711a1423e1ee908eae6747944678da11cb23984b998e7b11c60e34472919b2a9a230cacd834111b6545437588d7275e0c2c7d890cb1e0e21a4afe559b91b63684acd88cf2e6639ec471838d11ca466c72c8e611f82556446b8e5d118a4d7480094530e5a378c1c981e52a2a4ebcaa28fb11d720604a0593651f9f58ecaf54de3919e5ccc73d88e30726566c1c688e523ca378c46c95751f9e60dc6d088c90a1a466caa688c3119e07946f188d91da2396446297a926ba1cb497a927911ae400477a9115044256f4b64836106be3ad475c80111aa635a4ba193472c9200d4b05919eb06f39647308fc12336236ca8a97751026435cc1b88c4a7b303a49ec4e7b919e39ecb99959b265257fc46d5329871a239472c8e5d1cc24ca494457339cf6236cb9997eb0fe2229446d97330fe257e49bd91d720e557e66d08e7b11b65cccbf587f12bf2566c46781e523ca378c46c8e591cc22324286948b2bd24dec41c913d2a9a230cad894a51f560d641b0835f11ae23941108fc12a2a4514b0c9073210e20541858ecb24d23ae48fc93531bea447aaf4c7f111495cce4718de311b2566c835834526f6466c46781e5119e3684b9981852bd22312b99d0ad21ca5ccc8004e7b9b4239ec741900126ba23128e0d703201e470477f96889b433684b2788c29b43368447197eb242a4d2c46796891dfe4a747fc508f87b6423cb7488e4ac9f3684b2788cf2e064dec7fc564f9b42238cb278f4ca6973ff46d088e32fd64bda7a6cf4d1b433684465959711a2378c46c8ed107ba0d149a588cf1ffa236c6d4887f1fc24b54a3394650ade47a48978f8720f6230c6f6817529023ad26f6c06f21f60b1c6f688d6a9034d2c4678e591cba3984a408eff299d5206465959711a236841ee8361068a520446b954b2b795206465959711a236841ee934b119e36a443f83451f124b5483d8ffd28ce15bc46d912f21f541ee4678ffd2aea41eca404da9a696233c6d088cb068a3b447c388c31b5259247c4917b11964d2c4678da11f0e230c7688da92c92378c46c82c7045a4ebc80e4da9a336239446288cb2696233c6d0959711a20f740f88f8711860d647fe83451cb2397499695e702e63f7407a8da92572366c91a8dea9b53232c9a588cf1b42565c46888e507ba07c47c388c3118a0d1472e8e592bce3f7407a8da9247a3ff4996817325aa236c89783591da2449c46b92391d720e246a28879200941ee80f97eb2b8d4d2e6d088cb068a4d2c8e088c31dfe485483d8e7d2d1141ee4658da1068a444c83d91c09b43231439688e0a65b232c7c4912b1dfe240c807932c9fc3232c7c4907b2255552e39688c49f0f3ff4aad88c4a0f73bfc481907aa00b3ff472c8e61200a3e1caa58fe11b42466c84c94810e4e1dfc8b797c3118548d69d78dd69bc7378c91a872d118948d691a88e51fbe236a91ad23511964fc447083452e12581c9d48e591cba39841ac95bd28b6231446b88cf2c265c0c83752b3ab2e07949875235a75248d446d5709a7e20f6446d8fdf11c9581e9d49607119648d446d56079cba398472c945b119e05c4b039708ac27584c9ae9703118557e641788a4adf720bcbb0529da6f647029f8d3f11d064a7272bce591cba579a8bed17d11953f7e72e8e611fbe39643739514a697232c1a297029f432b8c5728ad9281e6112b6ece5d1cc23964a2d535f87ba2382b5bc34511c152be2f18e6323d252bcb5b81f103ca) (q (ReplayFast.packedGroup 6 0x537ea6f963ea0bb4174b1f54afa95e58fa712ce252c7d565eacb91c6a5674accb1f4f33a9be58fa961d2c32c7d4206acb9080abbf577cb1f5439a87258faaf2d63f2b2e57926fbcdf72c7d531eacb94c6a82f505c79952f9a5f258fa722ce452349573ea0b95ceb01f3914c07572da82e5cb279dce451e755e76bce963eaa5f565ca9751e9a3d258fa962d2c52c7d4656a0b9194a52b391494a5231ab2e48c2897d12f2c7d41b6836963eabc307acb1f5505841658fa8cdc1e52c7d5466102963ea86707c4b1f530fab2e4c3abf1c3d92c7d47560b3963eabe757cc9af555f9192557c97d4f8b9f16475428397e2a9bb0e4ca6e51b591b658fc8da88c526be50cca8c93af11ae4bcc91596b711964d74baf88d923365b5446180312a0a369caf0937b1cf6426c3bf8e8130363b248d88e211d6a233497691b703ca39c4897851d0a0e4f5c472519ba36a546446b88c514764d7c80f90f725964b448cd98131a4223647a5908f2006445c9f1937b1b8e426cb5b8335065251c481a97af16164d8456592a9256249c4c228adb16de2b94b1e8b03239660bc5b58b67251a4a3c9459287250a505c72292b115b64bcc66193af30363b248d888cd16f260f4c0892a31d6a5cb4c269599301e3702847d19b118a46d49af83952456606ca19937b21365adc7648eb52eca46c446655198e522312c2cd8592336606ab2dd37b2d6e4ac27a5d3a31e96596ca8c51b58e5a2312a65c35f11c15d961b088e09cbf0d54470507386ae23829f2c2ab11c150beb1f83db11c1421e18688e09ce30d644705111861623826cbc30711c14bce18788e0a1370d0c4705383868223829afd35f2c7d434686888c89d4b0b1c752547fa3ca51fa76cced9119552e6a5c88caabe757cc46d54338e5a50ca97ed2fd119145d61639174a5274b2c4525349a692481272ace5511954a2e722928b25254a66722929925254a06722928125253d2e7a59382a7474e8c9c152879c8a4a1aa14ce4528516136722984cb0473914c1155bfab7e2312aaed3a92ab935666ac909a9d832364760976322864bcc74a8d972221436e375871f21b55d26ba488e49cab4d7472a4eb1919223142e992fd08061034b85935d1caa14344668eb11ce14b26b1f88db2f4a238496488e307ba4dec84388d7285e1bac4ad93e51fd241ca843ce65210d4f2eb1f8e45274e3d548f285d30b9e16342d092b311922b6c9e58af516162e7ca0791a4a10f58fc46d90872f4a238496488e307ba4dec72f9733119a4ebc9a7976523ce532c46487e32369397e72f8eb70e322312964d63f1cbe5e94470883b2592423c75b871911894bf628692fca5935e94470937b11b6421c3f892c90ba623249d7934f2eca5132964c8db0fe2421c9bd916f20e557c646d85d329e657c272fd63f2f4a238472f92c907ba4b2c47152c9af4a23849bd92c91192236c9d7934f2eca479c46b97b312b65dd49f252c9a75e397c46d85d3210e5e94470937b24ae5d94af888db0ba6407c964877922c2435caba904caf67236c87d96db21d5397e72f97b3200239848178e212e16231472a88c911b6421c39488d72f4a238418788db2e16467c2cd8e0b2bc244fa72ac50d233d46d62e9916eaf4b1cb4462578581b205ccbc25701a0023a0cb85919f1c42606c4624f71aebe2364b85937b2bfe3dc480f9701058224bc16397a520025a248da8e552cc21fb44ad87e3119a53e49d791e69ee357fc7b8937b1bf223247ec957521953f669bd970b233e37e446485d30b6a38dc3be921c9bf34ebc8f34f71ac7e4dec47083dd1ee24004b448e55a75e3d549bd95bd1f562384bb291e71192174c2da930d25f639546fc8fd8acc358fc47083dd2f76230c110937b2b7a3eacb99966106c20d7c0f28eb5220244bc7648183213643fca3d93652dfe41fc75c963b1d9600446a98d692e2e4ed49a3862d207541fe470907f206e232287fc8e50cae192c87f85b51026457a8dace45282e58fc9bd8cc32d1248547aa8b0b2b7a3eac8da88e12002233c5cf95272c8e3ff4b069673274623345bc9383303259841b088e51d6a426c89496012ad63afc7a88fa11dde2c0cc1a941516d6603c81f929730423bc4b968d210fe220eca68947c9de339148d091b5206a4a049498b0b1de22dbc93791d125224a14613937b2cc22394a478f5b2d1a20fcb518eb69eb739145858ef116de49bc8e892912a6a4e8c9c18ebf1f4240d494c9293250a5984472948f147640dc7ad5075ab7a598483a55e78e32579aa0bd4171a295be639688c4a01f403cb7c4dc19b8259528bac35122e95aae46587e32d5643aa83fc341061a4f6287fd0ff0efe39943b2907ea1975ea481b4fa19ea23e8281bc8c5206e1cb44705037a06e235c86588db2c7e488ca0b83dd2b7a3eac462922b2c7e239446688c526ba1c8438c91fb203e4e648008e011f8645149268fbca28b407c89493e69f872394462935d218a52d47e18e83228a59a48f994bea19758fc81b922307ba505c47288c526ba4ebc91590cb11b63fa42e996d7203e4b2c3be95c730824b22b6bd73330364d7480096d71c425c2c7135223918a238c96597612e16488cb6bd73326ba4004c0d8e210a1a467a911c8e311ca5d8441d970b118a4d7446687192446606cb6b9023229a179cbe65223918a4d7447288e32ec25c2c91188392596) (ReplayFast.packedGroup 6 0x3a849e996bd0a1a3534b819576a2c357849d488d9065e0ca446d90032aea493c6fb88cd1b9a53cc8b096bd0a1a3e6c8958ed52b754586aba924b22c2394caf093a911b20cbc9d394ff2006484c4618df7119a5ccc6e685b50ad6389cb81932d24623f84b2f92411dee4ebc92b4fe19fc240940b9979c9c4f5c2c713864d1cf548c6af095752426230c6e6900124625026a04912aa463578480195750b6a15ac9d3924b22c2394cb2f9241275223646fb88cd2e6605ccbbf8ef7299553fe6fb88cd2e6653fabcecf9920d65e748b04df79b9a37dc39692312f56397a918d0032bc248c446c88db0ba655d477385b50aee1cb490988c31bee37343418faf11ca520c7ee4e5f9b9a400caf088db1dce4d242e995750b6a397ca3f9335235e126cb0a955e9cbf4b543268fe09f5f400caf0923111b2236c2e995751dce16d42bb8faf26921cb490988c31bee0cbc194892f1b9a47a434186431cc623947f09001290640c472f88d72b0a048cafa4e5f91860884ade8e5f20e63ae4b248d7925f24d1c922976d2189520e6e6957529060364ac2977f11ae397cade533591b6578480195750ba63b9c2da857728fe46bc99a9483093e380a99ad0032bc2236c2e995751dce16d46fb8dcd266a19549079000a66b578480195752462236446d85d3242637343968ee7269244ac7d78df7065e0ca499a8ffd2f46235c4618221275e375c75c94b51af25db49a35335a002409492281d720d53b9e396947f1bee400c6e696bd0a1a3534bd58ee70a5619fc99a4ee79b9a578491888d911b6174c6fb872d2c365eac288947f200655d49278ee71d1615dc75097131fad5eae7d593af24ad5c4e28696bd1a9a236c2e997132f561ffc72692d9275e3762b89d71325813a867cc887720d53b9eaf0850d0e5a3734b5e8d4d2c361444a3f90032aea236c2e9924f1bee53cc7cd8fb71dce3a849998e4f2e253a8675091609dcf144428696bd1a9a55a497e8ee71f564ebc92b52fd8c864372a3fd23111b2236c6fb8dcd20065784a3f95750ba6484c46192fd01b25dfc2da85772906561446b872d2fc54bf691888d9200651fc6e693492e6637dc7ee912b02e65dfcbd188d70e5a5f8aa3fd733246223646fb8dcd2d7a1434b0d912b02e65dfcbd188d70e5a5f8a918c8db2aea3734af085d32426230c9d492d1228d578619a88d920061c64b6e57e3a99656f2801d0032fc6578447288cf11b646d4aba85d324622334a3f970b0a1a4bf471397052162179c90e965d0dc64144a5bd3a727ce103420192412e2652dca1f981aa8ff233caf988d92f4a5f8c9af8dcd28fe5af489581792efe4ebc6eb547f919e57cc46c88db0ba65e94bf1935f236a3734aaf84071186471cbbf93af1bad48c646797a52fc64d7c6e69575246205c4a3f88cf2fc605c4bd2935f2462466caf988d9065e0ca446d85d31b9a55d428690ab2bd6484cbb294cb11863ae4b1d97852dfa5922bf1d7a526be578447288cf11b646d46e6957511965f8caae85d3256239542868fa725fa236485885b511ae100c4978329065e4e9c71b8f7325923a1c7428e9124964c3471e8eb10c4e3ffcade853b299614f4b1d93909d6323343128eb0afc7233c19a95f311b1400e80188ceabc35e9446795e12fc64c3c8408e5f119e57841c688db1b9a55d48f28f972be62364836832f2efe47144618fcf238e5c2cc014fcf919e232c72a850d1f9e5ad27cbd1e5210239c44668e5f20e63e5c46795e1071a236c8da8dcd2aea0cd4712944f029a050c0a8917f11b2407c4659363231a46fcb4e92b11b2635e446b97431d561b9c7605081afc637348554f97afc637347cb90abab7a42ac46b4f97afc6233c6e695751cbe3e5c46590812be62364bbf817928fd513e46795e1071a513a7cbce71119a397c83988cf2bc20e34bf18f972e164204a279803919e57841c688db2aea55742868e2711b2600caf54f97919e57841c688db2aea4ac42868f972aba174c72a88d90b6a600eb5a813b2efd3e5e46795e1071a5f8c46d91b51b9a55d419a83311c4a45fc7cb88d9203e0ed4c018d75223e46346d78d931af23ad46c886e7268a5d8c8a18eab1d2a3abc7db534591864d148258ef52eda4bdc87294b49b9b37349bd92b10e5a5ada6e6c721076234841d18dcd075a371c9bd957511922b6c8da88db19fe233c5cf952727463d6498488d918a60cd41948b0b28e2591cb7c927115962c0484d96b716de2b8c8e788cb2f922dac9ae88cd16f24a3481f984b223a5054a149823301e5b146618f3311ca4674af294332a5e39c478c9523232a4c3c8978f8b1aa2414c9768d630a3a28ec79d94409e67330c46491b5173e2b6c46797c916f2233488e984b119651c4a478f330bda3c646ac972d14763912799d48f198623248da8b9f119e5f245bc8adb2a4e4e8c7ac8b01239e2dac81f9823183649c45b7928d285254d481a9299250a2334465935d28e24bb4799972d30524a549d291d31e82611451d92a8ad8b4dec98488d9066a5be4b5b88c9236a233caad88da9e3350cc7388f18a6135be49d496b72732232a801c3352be62362712d17f237e0cd446c8e2520064c24b629688a37f3bfc9ae91beabe757cc3f988daabe746d446495f32f4a58fcb5b88db0ba6236c373924b275e37628e3c17901b244aab1fc8c511964ea49ccd2d12731))) (q (ReplayFast.packedGroup 6 0x5b6ca0b5533918600c4b6d88d6aeab4bccb6d88d6a23b46d45cf8b792746475458588cd281e2b2c5719415301e4d7c838911d2eaa54cc5bc93a31eb236045b7926f28522c048e78b6b207e608ca9a91a1189640d494092851e925fb476d9295274a474c7a0984514764aa2900d201119a415473894331e32045c08d811922a642cc75a541781a6045c78c9416a847353493a9349119a5ccc72b935f20e2403480f94f130354e0e9af90712706403480f94231186421c464907f081e557a83fd38320fd421e84393d8a4eb47a46a688db1cae46ac28688c923aa2c2c57a952727462b6c7ac8b01239e36045b891b5173e49d494c95cf11b21ca4b5ecb0b0a1a23248da8b9f0a36230c46d8adb0a0e1474b5e935d26be549c9d1907111ae309c01892f3202a0884c1e8ec91b1658046d08ea51d7e37cc7eb900d1ea243dc6e393832f922b8ca678b6b119a2de4a0a8fd3251a40fc07d911d301e4e1ca149823222d60f69af9071307a40349808dad2b5d60f6461822125e600c49af907121364e0cbe488cd307a447475297531d69573e9d487f30b61445e46188d70062309c690935f20e20884baf8ea518a6445c1c495ce9caf35349ae92cb29e2395cc0d4da1a42a230c77a96bd0a1a36848ed4d4d9a9a5af48d591e9029e16dcacb935f11965adc2da977b242a230c4818f8925aa4d5cb068ffd30353536acb88cb2d6e35347858f9926ae3ff4b06981a9e17232cb5b935f1a9a565c83883c32602407c78594f13035565e9af88cb2d6e47a483891b52be6232446c95971fba44ac6a6911302f6075c46697ab23f20f0c9808ecf1b3a407cb608fe91be6400472c8f550cb6192ca60912d11ae4484ade90731ca24592acbc8cb2d6e47a49af91ab20e25af40a785b50b6e485446189031f12075c98087f111b547a69af91ab20e24c3c8f4959711965adc81896bd2292374c80596d5119a230ca19890311ca3e24aee92d5267945264659071039e07447c483c31206407cb6a88c2a0175af48d590711ba65b5446180ed120616d48059148a063565c46596b726be4c3c8f490711fba40c48958d4d27c2073c6ab933d2e4e5a047cc88d911ca47e483995b0ab2f4d7c98791e92356565c8d388c325662334be494af2692483c32d96bd0a1a5d2cbbd916f21a14ace8d59597234e4d749af930f23d241c4b999433256623946ac90fb2f7617b4c0d57bba6be4cf4bdd95dd2d6e4bb287dd35f261e50cc47288c32d7a143428385a51e5243ec46b4d59a6be4c3ca1988e52356565c8d388c326ba16dc86e96bd0a1a58347948d5911ad469e90a851b0b6d565e9ae935f261e47a48d590712b2e4decb5b97c9119a50cc95988db11ca469cac0933d26aa17ac8c193df2afe146c2dc90eb100651cc428915eaaff4ac4b9988c911860374794910711ad460e9ae91829e5323249798f28ab2f41c49af930f23d24d74acb88e5234e483c46692b32afe5cccc0d4dd3a03e374c80688970b71483e2f19349267a14348da88c8ab2f4d7498791e92866565c46685e326924cf42d3920f1be5469e9af97bb2bba469cb5b901f1be6169caa39000af934decb5b97c8ab034d7c9bd96b72f92232c46692b32afd4b169ae92472d6e232a8d3cf9910e2445a8d5d1ab0e5a4d7a8d5d1e523564dec838930f234e4b14b7c96b6a58b3e6446597c926ba23349629117203e37cc800859b2a8d469e8f2930f23d246ac6e3937b234e232c95897c911925be44668b79236a426ca19958111ca236c4ad8cc330b23564949948f0dc6206469091392e5a1da43bc923314764f2a8d3d1ab2df25ada8d5c8db23564794396935f261e47a483885d3119246d4b0a91a72f923efc99e8f99293e5774ad98df311ca5c9c82e95ad21b53efe8058fbf2d7a036c481900ea34f174c46491b523ca1cb49af930f23d241c4466943311ca5774ac088cd30b2356440c88d725e6469a8d5d1e50e5a4d7c98791e920e25eec8d596d511865024465935d1be6166c90288cd28664acc472933d0bd64b2441f95e6a81347a4b859397267a073ca045071a0e237dc4648dcd2455436e46596152daa436c46188d72a1a0194ad750718e5a4d7a6fbcdf72f4a4d7a6fbcdf711b641c4465900326ba50acaba92d111b20cd4194832f2f4a4ac472a850d2402178c2f685b5119a15dc32794f31ee250cc73897469ee323946ac8f7111ad4b4683888cb20064d7496894f11cae606a6fbc5d311b541c68388df7119a57848018dcd2aea45848f494ff1cc655a49d488d90e5a493caf596bd0a1a44ac0b9977f275e375a927d5e1200637dc46695751b9a4584a7f956927522364909872d1186493c77f97852efe5f8c39488d6a49f55d46e690032bc237dc466916129fe55a446d924f0aee53cc32193a90e5a3bd48f48e632426230c800924b2c322364aba92bb1f524b2c46b94cb2eca41ac110977f1b6e5924bc25569aad2478c97e54ff8e5a4d7a8b0d1610e5a4d7a8b0d5e1200655d49278df7119a37348b0920f29fe4ea446c88db1d0e53cc925872d2c5e1de483a88d6a9ff407ca7f95e1200655d490988c31bee23346e695690b5a15dcb5e850d0a223e6c8958d4d2e063b540b9977f11b62364b6e97271d9e562497c917ca2c35784aba9213118637348a395e1200655d46fb88cd1b9a4ea446c91611d0f484c4618e871d16) (q (ReplayFast.packedGroup 6 0x4b2cbd2942f11ca4e24464886f118a1c6492392371cf544a647196f9118957fe46d95ff2df22312965d2cb11c65be446257a9918a5ea49d788d6adf75bec8945247a48e395273dce7b22513e9e7d39128a713236c9c487f111c65be4462538991b64e2496196f911894b0e894924711c65d84b7d95ff118a4b0c965883910765d24a178f9926ba1ca4a8c95052002553447297eb11ae230c964886d0e3200c497985071d6e514c7108e1f26c639542b9905b28da4c929c4c8c5275e1ca446b51299196491e923872d1189491e4629247275e1ca446b5247a48e44a446696f911c64e24bb088db26f65c2c3f892132e92230cb8188cea48f44a446696f911c64b2cbb0937b2e16491c738900111ca1ca446b93af2e66466c9b796f5119e05c47ca90ad1b2e546c80980852dda4f9475a519badf2238c3f888daae675be447192cb2e66466c46794f1303539c689488cd285e39c4ad85129adf21ca446b93af2e921ca446b93af2df2238c96588db285e239489497612e164dec9c488cf28721fc490985d32c6e5ba4461914710da52d4b8193a71ad64f9c2da95df1cb620dca5b85692be150e6467872911ae4ebcb7c88e32596236ca1788e522525d84b85937b271250e492394e5200238049f991eb2e0616642d096372abe21b49f395df1cb620dca5b8fb710163b129f9d6f92ec2238c9bd92470b4e53928f5c8d7275e5be447188c3080e4b2c80088db285e2394bb091eb27e6512c70f96e9303550e646296f911c650e4a1788db11ca4b2c89488c521065be4bb0970b11b6238c9c487f12279420eb7c88e32596038c841513d918a5be447192cb26de233cb74913d2ec24decb0a94e52002380488988cd296a152c2ac855527ce5d6c76c5439918a4ebc39488d6ae9350bcba488daa71323149c4872911ad4e26b7c88e325964e2446d88c928725b54a8288c32e42038c01892f326814e269d7872911ad4ebeb7c93af26f65d82bf5c8e32fd64e2489e53af8e5a5be447192cb0e421c649d794f11d6e21e4aff88daa75f236c4678719275e479c46496f911c64b2c6ec96890942584cb2988cd26e2443ab44d3af2df2479cb44976111c6232496595ff0a1a5c02b44d3af2df2238c96591e711921c8480096891c025d84b5d8dd9119e232c8e088cd2daa1fc4aff85d31eaa230c9288e83272e606caca945922e15be69d796f9119e46d4464965b2f4a4d7c9a78fe911b6174c96288c30a1e482a962d6f9119e4b14af988d920e25e949af965b236a232439488d72196375c9a7911111b6403416382c10ba656f44658221238e5c0ca5c8eb9119a369c76b96ad1c061fc4adf9511202d40368da88c90ba6232caf988d9201a53748e28eb9238e230a962d2c52cb75e94b7c88cf236a596c46452c5adf2233c8da88c92f4a4d7c39488d72be6236446d85d3258a41c4b9d90cb2daa4bd446595bd118616ac2d396b71b4e0884aaf8d9d218256fc7f4901924955ade9af91b511925adc86591032a814b16bd292c4a427174c90956f9adf2556aaa0c0ed2a81556e46d955b26be410477a93a920e223647d294f11da248ac46485d3242a230c8d5856f0aee1644a798eff2002193472a8e2722ea597c75a96491ac23e22b2fd22b119246ac9af955b20e241049d488d91f4a3bfc80086550c86597c2e985910ade15dca79930d1eaa4e9c7d593af24ad3eae7d590732eca23948af980111993bfe91588c9235615bc2bb94f320821644aad935f1dea4ea483888d91f4a53c476885d3242a230c77f935d2c2e232c99691751ac23ad476796532e6623346c692fb11ae126cade8fab20e63bb48d74ed19da2606a6b0c8c31ac2363497d88d72eda4b728bad17527ca1ca446b5041a45623249af955b20e24104baf935d2ca6232c76792472c2e586c8d5856f0aee236c2e9978729e6478ca56930d201a43ac46c853105820b1c8bd88ccaebf556c838975f1be63e9446c522ba6be48acaadd6f92d6e232c9ae937b2356556c976859127324dec95888c92df246acb5b88cb26ba556c97685912ff647942b790431b8e549c9d18adb1eb2591c6c08b6f2f922334a078acb15c62c0cc1a943311ca46d45cf903516f24a0446c92a720225af2953c51d0b264a9aaadd37b2df246ac32696b7119617b4be488cd208650cc472973326ba236caad90dd2002230c77a901f23fa441c46b57fba6f65be48d590432f922334a1988e52e665adc465935d11b6556c46197fb0bda193486e90011dea407c8fe910711ad5fee9bd96f92d6e410c95888db1192556c46191ab0ade5f24466943311ca232c9ae92ed2ff614742c585931e524a9c46b5043adf25adc465935d26f646ac2ca904325d94ac69bd92b10e5a5ada8fed07123fa6162a19d6b726f64ac49bd96b726be50cc46494c711b6556c8d5930f2f92232c9ae909b20e25d7c46c920129be4bb2900d2010c9e1fc494951aba35649d46a688d927525b0c2dc4d4d9a9a49d49a488cd16f2395c690935d23d24d7c8d5952727462bd4838938328464dec6e3909b2d6e4ac497688db11922b6c8da91d5281e2c2c8d385b52b9e2b2cb558c5315c65054c07920111ca5cb4a99911d1a4241c49af909b1192480447291b5173e2de46e3952727462b6c7ac8d8116de49bca1491d516162c048e78b6b207e608c81a9281250a230c4669755202a) (ReplayFast.packedGroup 1 0x5bec46d88c527123e9ab7dc8d72df639949d788c49ccb39949af9760adf75becb7c88c49ccb3994bd495ff2252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000202000000110020010000000000010001000000001100000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000202000000110020010000000000010001000000001100000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000202000000110020010000000000010001000000001100000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 56, 60, 96, 112, 160, 173, 184, 188, 217, 225, 256] 0x10000000202000000110020010000000000010001000000001100000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ false
    have hv : Q7.OrbitH7.ext p d 108 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
