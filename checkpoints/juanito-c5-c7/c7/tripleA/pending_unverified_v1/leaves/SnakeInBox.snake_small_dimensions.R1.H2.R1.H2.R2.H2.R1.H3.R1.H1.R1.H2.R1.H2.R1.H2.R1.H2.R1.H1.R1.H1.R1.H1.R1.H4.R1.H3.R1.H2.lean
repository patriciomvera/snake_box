import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1288a0)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x144858)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x110e1a268)) (leaf 0x1b635c69853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfa5ed25c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x17aeee2a4)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x12964b276)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2644a885) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xf0dda256)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x15e6b5294)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d633270)) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444885) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x105e04262)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x63e)) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x133e6027c)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 21 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 31 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(finish h)⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xeadce252)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1478de)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11662526c)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021fc3c841) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xff5f725e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x188f0a2ac)) (leaf 0xf21dc1c837))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12de544a6)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xf55e33c4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x16c6d129c)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12363f272)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a62cc4a893) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1338b6)) (leaf 0x19a3144684d)) (.fork (leaf 0x1fa2043e87b) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x13b66f280)) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1822844e821) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 16 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 29 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 19 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xe7dc8250)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x14ce9228a)) (leaf 0x2023f47a87d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x113e2026a)) (leaf 0x1ba35469895)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xfc5f13e0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x181efc2a8)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12be50278)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xf35df258)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1656c3298)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11fe38270)) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a27446885) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x10960b264)) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x136e6627e)) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 44 6 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 19 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(inc h 25 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xeddd4254)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x1576a7290)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x119e2c26e)) (leaf 0x1c236464899)) (.fork (leaf 0x18a29444885) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x102dfe260)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x18ff1862e)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x130e5a27a)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13a26c4981b) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf7de825a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1736df2a0)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x126645274)) (leaf 0x1ea394718a5)) (.fork (leaf 0x16a2644a893) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x10de14266)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x141e7c284)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe65c5250)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x149e8c288)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1358ba)) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xfb5ef3dc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12a64d276)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1aa2744a885) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xf1ddc256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x161ebc296)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x11e635468)) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a44c889) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x132834)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x134e6227c)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 15 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 31 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 37 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xec5d1254)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1546a128e)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11862926c)) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f430841) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1308b0)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x18c7112ae)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12fe5827a)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3605009912c25044018) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12d8aa)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xd219424829) (leaf 0x16fed829e)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x124e42274)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a62cc4d893) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x10ce12266)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3685d) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13ee764ea)) (leaf 0x2023e47a879)) (.fork (leaf 0x1c629c528a3) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 17 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xe8dca252)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x14fe9828c)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x114e22442)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021fc3e879) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12f8ae)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x184f022aa)) (leaf 0x820e418829))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x12ce524a2)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x114197) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xf45e13c0)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x168eca29a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12163b272)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15e23c4380f) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x10a60d418)) (leaf 0x1d63346588b)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x2023f47c8f5))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x140850)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 16 2 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 19 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x12b8a6)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x15aeae55a)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11be3026e)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12e23c44887) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1318b2)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x2b9)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13e84c)) (leaf 0x114a27)) (.fork (leaf 0x1b62744d81b) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1776e72a2)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x128649276)) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1348b8)) (leaf 0x1e234464891)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1438d6)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2a452885) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xe5dc4250)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x148e8a288)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x111e1c268)) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xfadee3da)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1538f6)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x129e4c276)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xf15db256)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14b866)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11de34466)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226448889) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x106e06262)) (leaf 0x1ae32463847)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x16a2944a885))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13466127c)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2744d895) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 21 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x12a824)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x153ea028e)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11762726c)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021f43c861) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1005f925e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1578fe)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13d8ca)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf5de43c6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14f86e)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13a8c4)) (leaf 0x1d638c51863)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10c611266)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13be704de)) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c230450899) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 22 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x129822)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x14685c)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xfcdf23e2)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x15587a)) (leaf 0x720dc14827))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x12c6514a0)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2644b817) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xf3de03be)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x14d86a)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x139842)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2344280d) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x109e0c264)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0x2023e4788e9))) (.fork (.fork (.fork (leaf 0x106151) (leaf 0x137e6827e)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1822844f899) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 19 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 2 (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xeedd63aa)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x157ea8290)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11ae2e26e)) (leaf 0x1b23244c859)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x103e00260)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x2b5)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13165b27a)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x151872)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13b846)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a893) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x10e615266)) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x142e7e284)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a29451885) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xe75c7250)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1458da)) (leaf 0x2023f47a8ed))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11361f26a)) (leaf 0x1ba354698c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xfbdf03de)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1548f8)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x13c848)) (leaf 0x1f23c474869)) (.fork (leaf 0x16e2644b893) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xf25dd3b8)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14c868)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x11f637270)) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x108e0a264)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1f43d83b) (leaf 0x2023c4608b1))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x13f84e)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 15 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 18 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 25 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xecdd23a2)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x1488e0)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x13783e)) (leaf 0x1b235464899)) (.fork (leaf 0x3043085109211421841802) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x101dfc260)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x106a0b) (leaf 0x158880)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x13065927a)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17627c4e89b) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf75e725a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1706d95b0)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x125643274)) (leaf 0x1da394718a5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x10d613266)) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021f43a85d) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x142854)) (leaf 0x2023e46c879)) (.fork (leaf 0x1c62cc528a3) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 17 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xe9dcc252)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x150e9a28c)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x115623444)) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3e841) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xfe5f525e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1568fc)) (leaf 0x15a2ac1682b))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x12d6534a4)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225c4a889) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xf4de23c2)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14e86c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12263d272)) (leaf 0x1ce39471863)) (.fork (leaf 0x1a625c4a893) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x10ae0e41a)) (leaf 0x19a32c4584b)) (.fork (leaf 0x104a07) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13a66d280)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744c821) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 19 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf05d9256)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x14a864)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x138840)) (leaf 0x1be36c6989b)) (.fork (leaf 0x15226444887) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x105603262)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x2bd)) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x13365f27c)) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744d895) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf95eb3d4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1528f4)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x128e4a276)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a815) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10fe18268)) (leaf 0x1b635469853)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x145e84286)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2a452825) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(start h 6 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 34 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe55c3250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1448d8)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x11161b268)) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfadee25c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x153876)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12964b494)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x13225442815) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xf0dda3b2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x15eeb6294)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11de34270)) (leaf 0x1c23746d89d)) (.fork (leaf 0x13222442809) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x106605262)) (leaf 0x19e32463847)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x133e604be)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 15 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 18 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xeb5cf252)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x15369f28e)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x116e2626c)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc30841) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xffdf825e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x15787e)) (leaf 0xfe1dc1f837))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x13d84a)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x16ced229c)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a844)) (leaf 0x1d639c71863)) (.fork (leaf 0x1a626c4b893) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x10be10266)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x13be70280)) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1822844c891) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 16 7 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 53 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 26 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xe7dc838e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x14d69328a)) (leaf 0x2023f46e87d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11462126a)) (leaf 0x1ea354698c5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xfcdf225c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x181efc5f6)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x12c651278)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16e2644b817) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xf3de0258)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x165ec4298)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11fe3846e)) (leaf 0x1fa3746685d)) (.fork (leaf 0x19a27446885) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10960b414)) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x2023c4708d1))) (.fork (.fork (.fork (leaf 0x104151) (leaf 0x13766727e)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 1 (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xee5d5254)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x1576a754c)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11a62d26e)) (leaf 0x1f236464899)) (.fork (leaf 0x3105209411822042804) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1035ff260)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x2b3)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x130e5a4b2)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d88b) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf7de83ce)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x173ee02a0)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x126e46274)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13a25449885) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x10de14426)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa1f43685d) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x14267d284)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0xe1dbc24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 20 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe6dc6250)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14585a)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x112e1e26a)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xfbdf025c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x154878)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12a64d498)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xf1ddc3b6)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1626bd296)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11ee36270)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x108609264)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x134e624c2)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 28 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 18 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 25 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xecdd2254)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1546a1540)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x118e2a26c)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e430841) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1015fb260)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x18c711620)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12fe584ae)) (leaf 0x1e23b45686d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf6de625a)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1706d929e)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x124e42482)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021f43a86d) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x13f6774ec)) (leaf 0x1f23d46c879)) (.fork (leaf 0x1c62ac528a3) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 23 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 20 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 33 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe95cb252)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x15069928c)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11562326a)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3e861) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xfddf425e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1857032aa)) (leaf 0xf21a41c829))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12d653278)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b895) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xf4de2258)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1696cb29a)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121e3c272)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x340580a012223044010) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x10ae0e264)) (leaf 0x1d63346584b)) (.fork (leaf 0x10317b) (leaf 0x2023fc7c8f7))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1408d0)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 22 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 52 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xefdd8256)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x15b6af55c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11c63126e)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x12e23c43883) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x104e02262)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x2bb)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13e8cc)) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf8dea3d2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x152874)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x128649490)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2744c895) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x10f617268)) (leaf 0x1ae35469853)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x145683286)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 18 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 24 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 27 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe5dc4386)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14968b288)) (leaf 0x2023f47d87d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x13583a)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xfb5ef25c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x17def42a6)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x129e4c496)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2744a885) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xf15db3b4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14b8e6)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11e635270)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226448889) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x107607262)) (leaf 0x19231c43847)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1b23244c889))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1346614c0)) (leaf 0x1f23d45a875)) (.fork (leaf 0x1ba2744d88d) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 15 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 18 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12a8a4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x153ea053e)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x117e2826c)) (leaf 0x1b235c64899)) (.fork (leaf 0x1021f43c841) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x130830)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x18bf102ae)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12f65727a)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12d82a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14f8ee)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x124641274)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a626c49883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x10c611420)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1fa1f43d875) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13e6754e8)) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844c821) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 33 2 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 26 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1298a2)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1468dc)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x114e2226a)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12f82e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1558fa)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x12ce52278)) (leaf 0x1d638c658ab)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xf45e1258)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14d8ea)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120e3a272)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10a60d264)) (leaf 0x1b63346584b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x2023fc788ef))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13866927e)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1422744c891) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 35 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 32 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x12b826)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x157ea854e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11b62f26e)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x131832)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x2b7)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13165b4b4)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1762744d81b) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xf85e93d0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x176ee62a2)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13b8c6)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a2644a885) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10e615428)) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x143856)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 20 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xe75c738c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x14c69128a)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x11361f43c)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xfc5f125c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1816fb2a8)) (leaf 0x10218420821))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x13c8c8)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13225c49817) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x12c8a8)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14c8e8)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11f63746c)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x108e0a412)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x2023fc608bf))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13f8ce)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 15 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 28 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 21 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(prev h 25 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xed5d3254)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xc217428821) (leaf 0x156ea6290)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1378be)) (leaf 0x1f23646a899)) (.fork (leaf 0x113183) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1025fd260)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x18ff182b0)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1306594b0)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1762744d893) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf75e73cc)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x150870)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x125e44274)) (leaf 0x1ea394718c5)) (.fork (leaf 0x13a2644a893) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10d613424)) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d43685d) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x1428d4)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 20 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xea5cd252)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x14785e)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x13683c)) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc3c861) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xfedf625e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1887092ac)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12de54278)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b889) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf55e3258)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14e8ec)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x122e3e272)) (leaf 0x1d639471863)) (.fork (leaf 0x1a626c4a893) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x133836)) (leaf 0x1a23346288d)) (.fork (leaf 0x1021f43d86d) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x13ae6e280)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1c23045089d) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xf05d93b0)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14a8e4)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1388c0)) (leaf 0x1b634c6589b)) (.fork (leaf 0x15226444885) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x105603404)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2bf)) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x13365f4bc)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d88d) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12e8ac)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x17a6ed2a4)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x128e4a492)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a885) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x110619268)) (leaf 0x1aa34c49853)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x146685286)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ca2a452885) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 18 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 24 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(start h 7 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30560a0863e982718f4608c3f708b9303e31e816d02ce18fc320844708c5303604686390c760d241bc83a09817195c32a82fb044e0c42604c1610281301e203840b177530161a0863695fb08d457e823697ff19240c781cd035d2b160908110978f27345e389ce978b225c5e2889897f32fd43e88bf915892fd65f88bf517fd2fe65fa8bf90f512fc66018bf10f112fd65f88bf50f19300e3c087831803300431d837d0c7130060298637070618e25ffc7a50f5e1eda5f8cbf117d61de25f8cbf115921da25f8cbed17e21d625f6cbfd17da1d1a5fec73f0e822fce01e863b06aa00e431b4bfb96722fec4114b39902a2f2c40b4bfb97f62fe45fa881110021ebc59c87b90f4e1ea43cc878b0f060e6c31c4b3997862fec5f68bf115922fd45f588110f5e204c3fd8bf70fce1f3c59c87470eb22fcc3b487790f192fde40087ff0fae1a343ec4bf397da2fc45648beb10021ffc3e787d10f7a1efc3db87a516721d1c3ac87690ef21e243c0878300e20ef431d4b398f7e1ef440087ff0e7e1d0403983bf0c752fee5e18bfb0ff92f0e3f78bc30fe12fee5fd8bf517f21fac3f687d70fb22ce43c587a9158a1f3c5f7c7bd0d161efa562c7af0f712ce63ec87d70f021a243c14bf997ea2fe43c84bf597ea2fac3bd4bf597ea2b243b54bf597e22fd43ad4bfb97da2fea5f8cbed17e21d225f6cbed177e1cd25f6cbed177a2fa438f87210e2e1c6438486f50dde19b43784bfb97f62fc45fa8bf917d62b243ea87af0f721f4c3df87bd0e921d6c3b5877b0f221ea43c5878d0f021e0c3bc87690eb21d1c39f874100ea0f0c31d4bf997f22fac3be4bf997f22b243b64bf997ea2fe43ae4bf597e22fd43a64bf197e22efc39b4bf197da2fc43924bed977a2fb43854bbd8e062ef43824bfb97f61ebc3dd4bfb97f62fd45fc8beb15922efc5f687ab0f5a1e5c3cc8b390e6e1d343ae876d0efa1e3c3c887830ef61dac3ad87490e6a2b14385871f0e320e7431c4ac58e062b143824b3997e22fb439187250e321c2c59c870497f72fec5f58ac917f22fd45df8bf117da2fa43c987950f021df43b6875d0e961d3439f87370e461c9438b870d002a1bbc37a4bf5977e2fd439c4bbf8e5a2efc3974bfb97d62fec3bf4beb8ee22f243b94bfb95922fec3b74ac98ec22f043b14bfb97f22fec3af4bf997f22fd43a787510e7e1ce43968ac90e5d2fee5fd8bf90ea52fee5fd8beb0e792fee5fd8bef0e552fee5fd8bf30e292fee5fd8bf70e012fee55f8abd0dd92fe65f58bf50e752fae5f78beb0e512fbe5f98bef0e252fce5fb8bf30dfd2fde55e8abb0dd52fd65f58bf10e4d2fae5f78beb0e212fbe5f98bef0df92fce55d8ab90dd12fc65f58bed0e1d2fae5f78beb0df52fbe55c8ab70dcd2fb65f58be90df12fae55b8ab50dc92fa655a8ab30dc52f965f28a7897cf29dc5f2c64f14e92f665ec896097c72f644af4be197b225725efcbd912b52f765ec895897b7255c5ecc64512a92f5e00486bb00152f5600486b900152f4e00486b700152f4600286b5000d2f3e00286b3000d2f3600286b1000d2f2e004869100152f260028687000d2f1e000868300052f16000868100052f0e000867f00052f06000867d00052efe000867900052ef6000867500052eee32886470cc52ee632786450cc12ede32386510cbd2ed6322864f0cb92ece2cb800a976316540054baf8b26002a5d6c59100152eae2bd800a975315e40054ba78aee002a5d2c57300152e8e2b8800a974315bc0054b9f8ada002a5cec56b00152e6e2b4800a9733159c0054b97801615940044b958016158c0044b93801615840044b918016157c0044b8f801615740044b8d8a82001a5c5c53f000d2e2629e8006970f14ec0034b858a72001a5c1c537000d2e06292800696ff148c0034b7d8a42001a5bdc51f000d2de628e800696ef146c0034b758a32001a5b9c517000d2dc6289800696df14440034b6d8a1e001a5b5c50d000d2da6285800696cf14240034b658a0e001a5b1c0070a0a00125b0c0070a0600125afc0070a0200125aec00709fe00125adc00709fa00125acc00709f600125abc4ed00052d561f7800a96a70fb40054b5187d6002a5a7c3e900152d361b5800696970da40034b4986ce001a5a3c365000d2d161b1800696870d840034b4186be001a59fc35d000d2cf6001835900012cee19d800296730ce40014b3784fa002259ac27b00112cce13c8008966309dc0044b2f84ea0022596c27300112cae1388008965309bc0044b2784ba0022592c25b00112c8e12c80089643095c0044b1f84aa002258ec25300112c6e12880089633093c0044b17849a002258ac24900112c4e1238008962309140044b0f84860022586c24100112c2e004823f00152c26004823d00152c1e0ff8004960b07f40024b0383f60012580c1f900092bfe0f4800495fb079c0024afb83c6001257cc1e100092bde0ef800495eb00140ee800695e700140ed800695e300140ec800695df00140eb800695db072c0004aeb83920002574c11f00012b9e08e800095cb026c0044ae381320022570c09700112b7e04a800895bb021c0004adb810a000256cc04d00092b5e025800495ab01240024ad3808e0012568c04500092b3e0218004959b01040024acb807e0012564c02f00012b1e0168000958b00840004ac3803e) (ReplayFast.packedGroup 6 0x2c0c5da4de7992217546384de5817e02dc32c4de392c612cc4b24de192ea25dc26384c30cb5377e6ba80de9bbb190c04981869bb70dc42314dd988f218fa6ebc61505e937560c386429b8f190424a8dc69ba71134095863e9ba32a0c1518a849b1b18ec325807f01022fcc3378d8c9b9f119c31e4dcd954a2aa26e5c14b05420b0a6e4c06500d631d26e3c44719b1340e681863c9b8b024c1f086429b872a0c6488a849b8329ec6308a7c9b7f05743204dbd874a18e26d8c643065636c26ddc0b3015e19626dcc1a30cb136de6ba80e49957118c2328c010d8a32aa6dac0b501822ee269fc1cf1a7d36ce1438bb89b6305340c14d95864a36526d7c79707261e626d6c3090cad36ae0a686529b53046433d81169b4f20dc20788389b03360408b4d8f8076363a6d2c66f00fd368e32584e70da213926d0c203040e2ed26cfc3330c6d36760f986529b3706c43358c629b33163413686529b2f2efc5fe4d9583e608d26c9c963098225926c8c97512ee06840d386589b1f192c5f980331b1b13a425886369b1718ec3208d79010205640af82d3159e2ed26c4c38d07222eda6c3c65505f20c2411b4d69874618e26b7cd6f1ad136161ec863a9b07192c0e28673038d360633881149aff110c21f818a9afb085410c8bb49af711ec31f4d0187f2340260fcc1f041a02026bcc06300ce2ed26bbc64102b22b640ae4d75817602c45dc4d738b4a16ac6b8c2f90ca935be0ba84990c8131ce1d08c73069a19226b6c3d9041a34a26b5c17102ee190c6b4c49d0c7d359e321832302da06126b2c5270a5a2eda6b1c5350a660af2667c06d199e2ed26a5cd4b0bbe18fa6b0c63f025605026afc59b177535760e0864a9823304431e4d5b95be03bc60b86409ab30f4c31d4d578c720d246aac5330741354e1ec863b0066083403d4d519a0a18fa6a7cd4f05ae195a6a7c5f50bfe195416a86409a9b070c3254d499a9219ac60e4d4b99220aa43294d498c6e2b3456b80189a8f020c31d4d45875618e26a1c63f1a7a114c09586409a8334746868c789a7f13d43254d3d827e18fa69dc2bd0ca534e6223844d1a6f056c3204d358b461932652cca50ca92b160518ac49a67083417a4c61853631843294d318c960734697c18f038134b631d83cf0d860f32695c11102322b7c5968bb89a5301ec31d4d278c7e111c250847a9a4b06bc3244d238c760f3c36483d29a430c9c0c14d1f85160be268ec5b10b5a2eea68dc29b08b9346609e863e9a2f059c0c54cd78c76335c5db83af079d32562048c949a2b18dc1a98d1389620cca688c2fd0d5e0bea687c31d02ce0622686c5b50b5e2eea685c65504020b2c18d82fa9a1318fc0bb8cfe9a0f05c40b38cd91a0b111c3204d038146029c31b8d01870e1172637c63f18de11ea67fc13b0c7d33f6310865299f70bfc32a4cf399e627ea678ccf1149133e667989fc99ef33cc4ff4cf599e2292a679c9f7179e27e2678ca4517aa291a677c16d0c7e05b40b381710c82111c23c4cbf997e283a676ccbf142133ae65f8a1299d3287c1108a2099cf125424b84990c7e195c150813a99cb04840734ce382ce061a670c3b1199e32d45e78bb499bf2f4c1254cdd8c62193266dc6310c993366246864099af0dd41c58bb699ab050c31f4cd38aae155432a82110c9533465e6829903c9333e1db806f0c8133362e085c719970bd432a4cc9859a0be2663c1b30c913316315865299870bec32a4cc185ee195265fca0b17a2283265ec5cd0c7931de2148c76997705b40c64cb996562cd408b4b2f861a2cbc1884cb7814e117265ac5450a9a2eda659c09f0162039a658c63d0b82118a657c4470c82059c60c4cad98020dfc1bc8cab80f632a60198636994f1b6c2f74afb8caa2bec652c29905e9327e5e9859f193d328e0b3861b0cad32865908bb8993f12fc2ba4c9d811e0f7431d4b3f967e2eda64dcb7b176d326631f852f0a52325e5db844b071a11e2637cc6f192b10345dd4c93866a18da648c5dd0bae18fc1558656991f0834104863b06ae192a646c40307e62eea645c20b046d32260568110990f0b3c2ff8656990b045c641c0ef01ee2ee2640c6410bf231fe1dd848c98fb00ec3254c7b8c720e341b883a698f30c4c32b4c77885603cc5dd8bd5177131d60f881ed176931ce31c8027005618dc1bf83a098e30c4432b4c6f8c7e1024224847a98db18f41fc8c6b86fe1172634c63118cf02343214c658ca61b542f74c63836a1922630c5c70c79317e5588ac098bb2abc5604bc7978e275a62dcbc713a931665e389d298af2f1c4e84bc5978a229262acbc51145314e5e288a098a32f1444f4c4f978a2272626cbc511352fee5fd883496732ce44104c4b9672207a624cb391039311e59c881a988b2ce440c4bc397861fea621cbc30ff131065e187f6987f2f0c3fa4c3d97861fca5fccbf90fd130ee5fc87e697eb2fd43e64c3997ea1f2a5f8cbf10f4530de5f887a09807300c3c34c3598061e125f5cbeb0eed30ce5f5877495932b243b34c3195921d925f6cbed0ead2ff65fe8744985f2ff43a14bbf977e1cca616cbbf0e612ef65de870898572ef43834be997d21bda614cbe90de9309e55986e0984b191c1964c238c9e0b62610c6450335307e1f38638983b007431b4c1b888e305c150863e9833190416680ef025e057260bc44708a6)) (q (ReplayFast.packedGroup 6 0x37da71dc885186330c44354deb90de30c661888509c732154618cc311075370641f8c31986220a2623cc311059312e4058c4a989320246244e319c62311a622c805188d30c66188c449c6330c44034c438fca310a61fc7e3188531063f08c409b87370c61f4c3d8fba30fa618cc311879370e3ef8c3198621f025e1cc310f892fc65f88bc2986f30dc5e14c318f6230c43cd4d9798621e7a5decbbd1b2d31765568c5c98571b746154e2f8dbe30aa5f2cbe51c5d2f9e5f38dc297cb2f947184be797ce370271ece3d1c7137be6f78dea9c7b38f471d4def9bde37b271ece3d19e937be6f78cf09c7b28ec71e4def947237ba721ce431c7d39167228e409be737cc6f84e439c8633aa722ce4519d937ce6f98cbe9c87390c5044e459c8a281a6f9cdf31409390e7218cf69c8b391467c4df39be633ca721c9eb1c8539164f48e449be7279c6f94bdb92822f6a725ce4b1c6939367268e469c9f393c7244e619cc23972731ce631be9396e72d890b1cbd39964718e64978b2f1471b4c5598aa395a629cc531cb131466288e6a989f313c7364df79bee22046264c459006311261ec7db18792fb65f68c02986330c461a4bed97da2faa618cc3118652fb65f68ac8986330c43aa8c2f0e3630b2615cc2b184e1bca6a7cd4f1bd13bce0fa8e1d0c913bc6630865498bf2aac62f8aa7154a2a8c62e86c1155932ae655863c9aa70f9c6a94d6d87ce35b260fcc1f0c7531ce6398638981b024c6064eef86f218f2776c3790c7134ce69986549a03340431e4d219a42190a68bcd170c85343e6878642965f2cbc32b4eeb82be1902774c1590c813b9e09c863e9dcb12443204ee38956190a770c4890c813b7e24586409dbb06c43244edb8576194a76cc6190cad3b5e1e7863a9dab006431b4ed388ea18fa768c48f0c813b3e230863c9d9b11f431f4ecb88f618fa764c4770c7d3b1e232863c9d8b118c31e4ec3879618ea760cbc906d93afe5ea857c9d7b13343244ebb861e195a75cc1570c813ade18a86569d6b13a43254eb389d6192a758cbd30ae93abe30b86549d5b06143214eab8316190a754c2c50ca53a9e15f86529d4b0b0c3294ca7994e194a751c5ef0ca53a860c186429d3f06243214e9d85fa195274dc3cd0c753a661e4863a9d2f0f4431d4e95866e18da749c07f0c753a461d086389d1f0ea431c4e8d88be18f2745c45d0c793a26040863a9d0f07143254e85838e192a741c07d0c753a061d386389cff16fc3264bc197820d6a73ec4d10c9139ee26586489cf3133c3244e77899219225d4cbaf175131de07e8c769ceb0d0c31c4e7389c6192a643cd4f190e1902738cbcd0a29352e0b0816d0c8217cc32b4e0d8ca60c841508e2297532ea47064c919922352a5a5c3c91ab22d945c38b4a982718f41bc8c129cdf111c6a14bbd977a1c726fbcdf7115539b66fb88ac9cd737dc4574e6991f223f2733c8f911fd399647c88fa9cc7247c4914e61923e249272fc91f124137d66fa89329cbb37d449a4e5b9bea24c26f9cdf313e137c66f88a189bdf37bc5204ded9bda29426f5cdeb14b137066e08a7e9b87370c5434dd19ba22a6272ccdf71161395e6fb88b29cab23e44804e5391f2240a728c8f91209393e48f89269c9b247c4944e4b923e24aa724cdf5126d391e6fa89389c8b37cc4f94e439be627d2720cdf1143538fe6f88a1c9c7b37bc5214e3b9bda294a71ccdeb14b538de6fb88b49c6b37d449d4e339ba22a6a59ccb39106538c66e08a809c5f370c5444bfb97f62132648c2a31922194a716c28f05222ee2715c03b05160442714cd7902b5389e1fc83f70c6e00cc6444e2587f218da711c2c10ca5388620283f51775387e20284031b0218da6cccd990c99387629a86389c17382c314864c968718f42328b4308b9386e2a38d889c330d1419e865a9c2f175432b4e15828e18fa709cbf300760f22708cd010c793026604863e9c1f0a941634b4b96962eda706cb551775382e17082e70ca607dc61d4e0987f20fdc1fe86370066044a703c3b519b1381622484609c07195c16686409bb718f42258dda9c032d0c66c4dff968a2d1c66c4dfd888e119a6fdc3af076a2eda698c64b006e34c268ec3fb07e234726fcc16f094a18fa61dc653029a09ac15d4bf9829a18f42e0865298530b2c1884be98ca60aec1608d99054216fc36b865697ef119c31e4bbf8c6e005c332801a98cf18b46334bfd8c720e841d585290a5e2d145db4bc38f5e1ed25fdcbfb16732ce45e18bf118062fac5648bed17fa2efc5de871d0e322fdc31b80290e2d2fde5e18bf118062fac5648bed17fa2efc5de871d0e3218e41a1871697872f0c5fa87af0f692f0e5e1880f188620345fb87e2977b2ef45f48c270dbe1b7461486ef0cce1bc25e1cbc317f230e43df87bd18761f5c34587d89bef229c09288a89beb37d43208df70c8624bc0b4892c9beb37d432b892f094624b26fbc92f1ade24b26fac92f1ad624b26f9c9ed179a27ba6f8cdf10c76285c1078a149be3285c6698a149bdf28f45e98a3e9bdb293c3268d99149937ae52a8bd714ad37466e886411bd6195454b8c87152937ae54a8a971ba237a62fd86409ba32a5c6a78a949b8329ec6e08655197a29f26e1ca83150a370c6a5cd4b0cad370e6e18dd10ca5375e6308dd695f318ec03f807b0d0a08d411b8afd15f2) (q (ReplayFast.packedGroup 6 0x32945654b3b9676031c6ba8f010c7d2cee16486270cad3c06320820d190e371c2238dc90c4e18c478086569cfb0b34313865695fb18dc20283f507b218ec01d864b07ca0c945f9820d07ce0f546ca823515fa192477981f118ea372427884b1068236f46bc8bc915a22b5c6e38e7d1cee324c5bf8b3b072e15fc1cc8efd17763bdc6c784d91849370e56e805f1b852bee32986310c9937960328dc718f936ee6dd8de5177131f656c8ad11dcd2b3e2ec8ea29e0f19046438e031e0d3c462ac8bb695971afc5654f138c9a3c4c31386569e270b2c1ec83e507ce3c4c788864d064a18ec1068acf0c9231f471880510c6e12c4325828b0c5a2bea63ec63b009e2b3431b8e93096231f2567c3d907ca0f9c788864d0c7608343188ace9e330534090818c9e23194c318864c9957087411186589e2b269426b89a2985f261c4c18c2f1e292b2e6be82389e0b13545db4d05828e32ea789c3e507b218ec10683e71e263414192864d1e0a3bcc11c8acb0c4e195a565cb01064a0a3431d820d059a0c0c18486410c5a2bec6658e3118c22b2c6558e6f088e052c31f4f059e0a19346828f131e22189c32b4f1187ca0c9414683d90c7608341f382cb159e1924788862d0b762bec73b8e310682013c31b4f1798ee3c1a567c2cd0c8230040f9826b1e02111c5674f058c621932682c6530c62193277ec0330076192c31b85991c413c4e60083e507b218ec10683e71e263bcc77e8325047217b43268d050d36189c32b82cd06120c0c3208e2318c20a647628d7d159639ba682c63b041a193460086270cae0b345678d051e013bf632986310c993c564cd8997136226b471b8c279cbe27844ef8c27180628c47354f1387ca0f6431d820d07ce3c4c32983251e2a3664135864d0c923c4473b83410c4e18dc32b804f00a23bf2788cf110c753c567898f150c9a2b3c3138656959f194c31f814b064a0b2c16482a11aea34ec5678c749e2b0f941f383d90c763c4c25386531802029c1068c870c9a3c54313865705960b343208dc7088e3b44780843103da07cc63a8dc91c562fb43248bc91d26192c31b84f11d8a2fcc1a08d8d1cfa39cc7828b8b16fe2db45db4f158ca60c94600863b041a321c313862d0cae0b343208dc7088e3c046e48e931d8a042c6308cca9e03194c192823906063c047624e03892a126c7014f138c621932788cd3f09e231f457c4acf959e2b2c68c4f0f82162be2786c657092e1902785c43902213c263208f07888e3b42782cc011b793c0e6ba814b01c93c066308ea89dff038c34d80e69dfb0b2c7184efb859a195a73ac0291cea18da77ccb4d176d2fb60278051176938c66be8dc398ea08e2623c991135538e64c889a697b725a44bc4bdf92d225fa72dce5b17bd33de67b8bda9c7f396c5ed4e67919a399a732c8cd1cc938ee71d88bc9bef37dc45e4dc19b8221b2720c85310d937c66e088729c6b214c4394c31905620f2622c82b108530f661e8c449cbb39746188e3519ef33dc6f88e411c7e38ee71d8deb9bd637066e08e38995732ac31d4dc19b82311c6e18e30983f0f6460f4dc39786370a5decbbd17d930de5de8c3697e32ef45f84de9977a37a272ecbbd1cb930c65de8c309c6b2ef471a4cf7977a33da6f8cbbd1be139065de8e409c7f2ef471f4e3b977a38ea6f5cbbd1bd538e65de8e389b832ef46e04c47977a311a718cbbd1c61370e5de8dc29b2f2ef46cb4bc3977a2f0a77bc5b9065d3bd6156819c97eb0b7416d4bf197e22fd26f4cbf10f8d30de61b8de89b2f365c3e14bed97da1f0a6f4cbed0f912f0e5f68bc29c6738cc5504e6d9cda2a825f2ca6d17c930d65358be49c7b38f45314e6b9cd6298a721ce431869396672c8c34984f390c5144c2d9cb228a25e3c9b7178d395e4db8e56985f26d472b4ac99316267a619c989133d392e4c589a097b32f644b94e499c9225ca728ce511c9533ce7288cf2997f32fc6794beb918e236a61fc8c711b92f1643e8bc499e321f46784bfb97f62192621cbfb10c530e661c8c4297eb2fd461f4d979b2e1eca5f6cbed0f6531365518aa898571bc46154e2f8de238ba6f7cdef14c139167228c4c986b39145154c039c8a28926f9cdf3144531366f98a2697db2fb43ce4bf197da2fc26cbcbed1b2d38ce5498e329cdb2a447194dd1951e37425f2ca7317c92f9e5388be69c7b28dc71e4e6b946a38f2721c9e51c8539664f18e42978f272c5e34e5793922f1a62dc9c718b538de4e28c5a98b3270c62c4e5f9382316262bc9bf18ad37d64de8c569cbb39744bd4c31986225aa72ecc3112cd2f664a98bd89c9325445ec4be3929e2f8a723c94d17c52f864a58be097bf25245ef4bdd928e2f7a71ace3517b92f6e4a18bdc986330c45ed4e3598622512725c91d1c9533ce48d8e4a9c9b24647264cf9922e3932727c9151c9d398e4898e4e9cc324447304cf799ee398a72dc90d1cc530c66188e5a99ef30c44874e5191ee394265fc8f51ca1394e4798e5299db23c47294e5591de3952675c8ed1ca9399e4758e669cd323a47334df19be239a2732c8e51cd130c66188e649be3239c618cc31119539064678c31986222ea71fcc31117d2f164498bc499e322545e24c559122315267ac88f18a9314e4468c529bdb222c6294c5191123142627c88718a138ee71d8c4e9bef220c6274c319862) (ReplayFast.packedGroup 6 0x2f0a6f8cf1b1eca37c2622cf6518892fc65f88c4a9bd33c6c6f44e599f4a3962721cfa51c8538f65b58e3c98633d946184e6b96d639aa6f7cb6b1bdd30b67d28c2c98073e946014df39f4a37ca6e0cf1b1eca370267bcf1b1eca33da71dcf1b1eca38ea7e5cf65105d3f267b2883096732ce44254fc7968a2e1c5db4c6198c218246438cc29a4f37e46938ecd19b22e046fd4fc586f23b127e1c63b1bf63b5a7e0c03715893efe0e68d3f1ced3ef60b68fbb8c3a195a7dcc4f30c993ede165830099432cc46504c8987ee32227dac63906ee0cfc7484fb38c7a18e422383791d893ec65f9835702213ebe6c48bb70bb633ba7d6c195096619227d5c639014618f46dd86369f53269426d89a29e0b3c146d14fa7813a02945dc4c39895a39c25f7c63d0c7619547628e8b088e3c2c3208e99059a334c6b84bfb9bea315c71ccf691c71310e59c8c43109e2fec41b869710712fc678d8bf10fb21f5c5f78c389ed326e47b489ba9f4b28047798a0296d7193452f8b4d14b92ce659c8f65904a029c4134bfb90922fea61ccde918713cc67988f650c912dbe5b78b6b1b3d3e8e1a48e909f43039433b80e69edb35847b686409f3f1aac7524f9d8f2e371c3cc4f9b8caa321c74e4f9992c606544b24e299c5219027cbc05500b22ed27cac4ad1ced35366a686a51d0d2d3614685a70ca92d265a48b4d19b13e4e6c48dbc9bf335ac6fc4f91854e30527c7c4511d893d761338f5c9f1b0a0c07b811499272d246494f8b84ce09846424f898c760d441c38e989f0f2da45bc8dfa9f0b12147464c6f888e31ba5fac25f17e93e0e14e8d3a9f03178c7654f7f9b72366a7bec63b06a63d1c74c4f7b81ee36fa79bcd271e6d3de64bb86a712e93dde4b1819912c93dd60b08e9e9ee70fc46e74f718f7e0edc3de4f6f918223427b6c86918ee219a7b5cd991db53da64d286ad13453d9e31b803702213d964b184b912c93d8e2c284b71d613d8676e86a5198d3d7e4d289a3037e06e432c4f5d84c22ee27adc4ad1ce53d6658b8b3117713ce62fb85f11e713d5e1fd83f117753d4e4688f529c5b2f2c7164f5187723d427aaccd30aa618ec105864a9ea739a47308bdc984f2f7c4cc89b31c6e2f6c4ca89af184d3d4666783b11e9f2f3c5db4f4d896a39c27a5cccf1a6d325664a85d91d9537e66fc86569e87104c7a14f499b3203927a3c37307122eda5a3cb4716f22eda64dc8391b6a20da5c4cb8919353d1650f8a21042e086c5da4f4388222eea7a0c5510c9534b66968e9b0c6e2fcc5624f3f94ce38b45324f3d8c762edc6fd83731ab13cee73a80e69e73195c79bc1670c813cd61dc83b1176d3cce61a8e6c9e63258c0c889649ac321a407c8866982f305c6b08640995b32b41bc863a9e5f18fc6c48bb708aa3b3259dc0a5013a35d459d80de9b37366c3244f2d86ee3a62795cbf300ee3c7431d8cd31d313ca61a58e909e4f19241a883570c6e192c5ffc02717fd3c966b586569bbf19a40548dde9e4739d419f80de9e4318ec2a28b891d2d3c7e31d8dfb1ab13c761bc837f195218ea78dc7171cea1c62612c8b71ba622e26c7c9a5134639f4269865a9def299c6868a649dfb20e405e88369e03037434a80e29deb029c0518e8b06fe18da6dcc19f1b7136ee1bf83411d2137267408dc780ba015c5da4de581861962697c64b006e34ba565c7bf00d21ef273ec9a509ba268a575c977034a25d2697cd2f0c952bee57d863c96a32d4c5a88ed099372d1464d4f139aea33fa566c5d51bb136966488eca984736242ed8dd89e172fcc7854cdd8c920d042588e7695f70f941ec863b041a0f9c57d82df19ba193461186371b4a00cc5838d6d159a014471886270cad308e61183e50c9a2bec66e82e305be3c4c1ec863b041a0f9c1bf8aeb047239f434d8e230c4e0c0c32b4e7d9cfa189c32b4c238c62193266eccdd0ca52bae1ec863b041a0f9c0f9864906822bac6b68e93160e2b3463a4afb8c9a2bec1928f1307b218ec10683e7195a346c3168cca97eb0a9c69d4cd18b322eea610ca1f1e222882575cbf3007600cc5754d139a2618da575cd9f0962192a57dc3d90c7608343298afb199a3c4c1f38cad1d15370e653865695f72bec3294d138682344a788c55b1e212cee13482631771354e53385b714c9327e2e18583193d2bf66ca86489e270f641f383e51e2618ec1068afd064a0fe431b8d53009e369458380511c62195c313864c95fb194c318864c9e273c4c57e864d052e0a1c1ec863b041a0c943168cca9cfb08e41818ea895fb194c318864c958f08e4354823695f70c6c3118656983f13c43254da587b218ec10683e71b4a307a789cf1315f610046a9863695f719341f28afb064a0f6431d820d07ce3c4c7448d29158e2c1c0538c871aa632b401d80310c6e192c57e8d3f1cfa32e459d8dc30c7e052c6ba8f0301ce36641358e750c9212c473b8ef304722bac61081d119a2074c5fa8c2315960c241818de49b8734fc1068b07064a370c6438dc71b92019411c8aeb1b763bfc6108cd11c62189c32b4c218c9618dc26081a91842074477a81d496770b3431386569cfb0f6431d83e707ca08346568b07021639f459d8f011dfa189c32b4efd8c7e052c1f2832507b218ec10683e7054218b46528e3115b22b4468c4f01864a08346438dc71b920194313862d0cae)))) (q (q (ReplayFast.packedGroup 6 0x43160468dd4a18719540a686530c521932860c14d0ca618e429982cd0cae329c2c4864ca17f37e424a8dd4a17b18247cd4f9396b22d7c7c950bb8c82111c6fd8cd8a17302341068caca16f30ac0098e2ea16b0eec3204f4f86fe18dc1c2837906e230040198cad1e9e351a859cc53216335844384f79930e266c4ce898d1ef226027c9c6391aca3e4a699cb4d197a183469950af9aca421c5db50ad80ce35f45da8dd1853e31c262fcff518be2f9c6e88a9e9e9f01946408f4f1b413ffe6478ffea1570e346b24f638b9210147b14ff389723fca854c63b0aa23532853c9db1f9a2762852c64318963b8a851cfed1819428664885d51a7542661359098a13f09fc5dc5099a132193284ec4c11b3d426e1a99044979318fc2ed8b5f16b22f2284cc4f70c91420e31d8e992106348a84bce9916da2f12586cb1b02222c34695509592fa397c4cc89ac9de30b3474e4ce19a463a640368ce09eeb3dd43214f3782da3cda65eccbd1de1424e31d85491a993ebe0b68faf0c7d42463208657206a0b346508c78a11f0de431c508d8a5218e2845c6210c992eb614082d11ae1385e0b081671c2e18fa5d7cbaf175a3b42844c6411ea23ae2843ccb51871335631f8cd50d463462842c16d1dc52ec65d88ee4a10715346fd4ed5983a19ac76a4fff99a608348094aff99a615446b84b0396062bfc7ff50819aea3e8283fc1071d7141f618d8219047141ee318864c9ad705d46b5863f094a195a83cc63f1b9234f2635cc6b0c79418e8318cc295fb009c8244d3f9a7e13cc2788afca0ef05f40928f259dc61b3c792507586f218e2839cc9d02fe3b8a838c31f0cad41be7008648a0db0e1461c4d4d86ae3a62799c65304d634ea626c657189a354c7994b2d8c962cb459b8d4ca0d707cc32483490c713b6632b86d71db13d567458d1b197a1952669ccd31eaa18ea834c5471f85419e1c9863ea0cb18e46c48e80a0c70c147525061996a3a6282ecbf320b9417e01b864aa0bb334c03c8e98a0b7320c08c505999a6415e647820d1d3141465a685a920a2192a82ac98f1ef2263256ccad91a79414e8298654a0a3414432a5053851641461048ccaa09f195463086af1f3541366fc8e9e9c0f19042fc8e06a0970d041a18649209309ac06e5047898218da64ecc9d0c713c3616582d31e1934ce32a83291a654116145864a969b2d3432650438c76334c7e14be58c7214a41c88e809eff08b47bf4def9bde2f9259ccb3910c13f2659c885e97e32fc47e4504182563a327aacf550426195264ec3e7193a190a804cba3201140fe313864c96972d2c31d50339bfa18f280dd01b0c75404e809863a99770c8465d4b758c62190a7e2cfc50c793c2e0538f0a993f101464f50318c6e0ddc8184dc587162d0e2e28e70a06f40dc3298b5b16b2029c31c863d0b8a2d0a81bc64b206e37145ba90331de640f60f9903b9f561922813cdd31b7d40de81b90270c8604846904b7596b62d6405380a304d618dc3248f4716ea18e2819d037204e190c193864b0a9a18f41c59039014618dc25e90331ce140e62e885c51db540de0a686429eff19240448091045e3dfa81ac64102ce0b346df503396d2340a818c33f0c6e0d4c6cf502f8dae39fa816c2d11d3940ae317864ca0532c6c5dc4cd18b3e3342813c0a70caa18f41c585cb1d15402e4c989952016263a812c6531516170454e8e6ca047125c59f4b758682345273cce7916ea39da637cc6f0c7d408631c83791aca3e8a80fc6cd1dc5407613581f31db5406e1c3901986a63a6280bc0a30c6d378e7bb8de30c9540566dd8648a0270f641bc8e98a02318b4326500f9a562c44088500d8c760f6c74c4ecd82423bd406e4e2d9c5a343259fc6571ad631c2789cf130c7d3ff67fe8b3f1d99402e4c68f7917b540265dd8b4f16a63b32700cebd0da239ea5a1cb430c792d065a08e0096873a2c5a18385176d401e6ba80e8a00b316c72189df2007397c62c8f691351400634e843a979336247694f1184363c42566cacd0c7d3c4610b8f1117922ed2635c40118d52ffe5ff86489fff2b445da4b4f97462d3c5dd4ffd9d962e047664ffb82423a82590cb25164231e27fccfa50c993fde65e85c11d49333e3df87bd1ee2333c3204ff59bde29a27e5c637185600447174c4998923f2a7f9c1990c6d3fa6434842510cd390e4f08e4318063fa27f8c37b176d3fbe2d2864c9fdb14cc31c4feb9cea0372798c63d08020e1c7454f779eee3cc431b4fe9946239aa7a1c8391e8620da612c8b71172309422986409fcf360c7438e8517e6367c25c86369fcb0a9c7524dbd8c7235a43658dbc9fc718a43264fe194622f945178dee95ab2b5460a4fdf92ee13144ba4fdd8c7e111c7664fdb83e630ea60fc28b183e19327e7cfcf1a8d32ee0a48cba9fb3194c0f6829f1a753f5e3298fd58c6219327e9c6270cad3f461d783b51ac93f3e1038d789f9b34fc3264c4b892a125c31f82a10cad36ce1408db2978b3a647e38d589cbb32d474d4ca195be32826d1c64b09e2368c7398b8b095a2eda78dc2fb0ca933ee32a82c9050233ea613c6551c06330a6ddcdbb0c713e9669f84f304692dae5b58fa5184d30be5b58fa5185d39167d28e449ecb3d9478d8e5c9bd73c6c7b28dea9887310c5e24cf1988633c25decf1b177930de78d8c369b2f3c6c6cb4bc39e36) (q (ReplayFast.packedGroup 6 0x368471f4b7d986236867008e6499df3dc45de4e5f9cbe319a78ecc3d1861409e813864097b705340908eaa9ba3195c1668dd097f73a9457b8d3a9fc73f8c3264cc199821af46b84def9afa08ea5eec86901e6219a714c64b0512065c6ae50d1a1a21932568c64115a238a27a9cf5315d12b460948bb49fc3300c6f98fe097c32c947524deb9dd22b8c69b50b3a16a216c60a8c37188231fc420885710ee315456a88d719da42cc7ec88d519d639347238b071be237ac6288de511a239a47278be115a2261c4cd8e6117ba2ba44c18997136638dc6948cf11ca239245648e571bee399471f90a717be402c4d78e5f18ce300c5188def145e37cc63e8bfb17b630944bb8975034e3c725aac20d19912b3631f8447159930ae5da8d7d03d608ea717c6371c5e30ac006800f0cb13ff65ef899920163f764d98fdca16f42dc31b4c238c7e308c5db4fdd978e40125f3c6cf1dc53fd67fa8be69b7f2b7c5708dbe9beb37d463e4bab9bb22eac7ee4f399cc6364e5f08ad09bc319244c68de1132e364a621ce651c7e429e8538bdf20aa26646214f1d90d2219c0808f1c989f313c6f24cad9cc639845f08bdd15a232b2640c14b1bbd3c5e32084951e2d3b965de8c3c9a8f1e5c1ca87989e9f0a840a58d3a9edf2f745744d69976e35946b44bc1868e2f0278ec0ff0cb132b65748e4295972b2c3de4e019c8237da572ced515ca046276aced50c6d3f6e7ed86529e67194c0f98f329ad319246b48b7f1c01400e5ef8999201626b480189a918ce37d46018c7d146237cc51790b89e03009c78050b994de37ba868d0d1217243440468cad21a23c747b786570caa059c320816d0c7e111c6fc808d06fe18dc1bc838506e230040198f4f1a8e341c7728c810c063ce45db8ffd1b122f3c5aa8cef1b422ddc5d58b7d15ae2eec76380a7174a2e6c6a48c1d1cea3af27b7c61d0ca9434678e86431ade434410686cd1dc6327465650d18c8618b432a4f1d9e3a194c868820d18d232b2868cf1d0ca618a432a4f1d9e3a43426f1cde31edd402e6f1900a98ff31fc62450a79bc6429c5b54c25984a31fc6f18f649bd731fc6f54df198fe37c261ecc7f18792f666f18bd897b7378c5ed4e59a14e39625efcde317bd30b68538c2c9b8331fc6e04cf7984a31fc67b4e499bc6392271dcc7f184a38ea6fbcc251bed33c66788c2517d530fe6128cf1187d379661288c095d3378c4b64c7da14e277259ccb3910f12fc65f88846982b2ce443d4fd9984a230a56acc2511892b466f1896e960f378c4b84c67a14e277a694d0a713c142d65f88844a1a343441bc8c01216a08346948c9d011a190c3668ee31c0618fc0a58c669d0713c42c78e7e98cf30041bc90b5041a34a4046864321a21b34313865718d2319c6008379041a34a40468643193a0b343208ee31c0618fc85282c91d062c1c643837f0c6e0e141b880a315a232f414b8ad51fb235d45e78c17176e3b1c1dd84311dc12b461928ad09fb318fc1648325052e0b8c56a8d7502263f6460a8ae31eb92b466658e23050e31d45688f12a16b19543168c670c860cac0a68e9e9fc729bc6264c439366310a56ac63f052e0a647898d7515aa2ed2869cc9d15f63a7a7cfcf9f1c45434686890d30c8602347f186991ba92b2e3df8acb21692ca614e825f1d51337e14b826503260a1c0558cde9a9318dc56b8d48a1a7434c3188652a1a743441bc8c0121a6189c31686cd0caa083485c8d71198630bc14c82b318f22ca478e865718e2087c6be8c7915da08346b68d291d06022c85680610c823b8c24a863f18fa2c845748de51771434e3169095864a1952868d0d121724344106909506f2300486986270c5a1b343188cc30ca60a6478e8657041a35b474190ad0c8242947718c71092a35f45818ad8a1ab2c5c58c8c78a1a7434484a831b0c4e195a868d0950c5a1952856c65700c642b27e7cfcf1a51433e6418640a12b42543218fe386520cac32a8fe30ca54256321808d1d3d30be6618b111ae1390e8538987130626744d88e37178e390c61789df20aa42526afc5a11abd364e4be8c43932640168539004a0a316948284bfb988e2fea802c9af20093f2632080631a6d3d867b0864899e32ce46788fc90c82310c7f4887e9f932ce46b08cf096732fc459c88451f923bf431f4fc997e22ce44228fc91eef369c4274c25984a18f26f1cde30c923ddc6c9864a99e321e467850cd8b863a2a865c4b71b3d43267808cb31eb93a262f58e1d1c45332632a831b19912fc65f88c7f900232743ff4f6fa14e18f461288c910e2314c46188d519d6398c5f0896f185e25b45ee8e611c8239a46288f6e9f333ea46c785b31775364e6c98f990c6d32c6658814d0ca5430631e84471f8932c665890c10c9240ac34c81470c9a18fc31086310cae0b343208fb30c7631a41068dd506122b1a658ccb1029a194a6dcc0f501d636e46414cb199621952861c46d1d0132c6314864c9c2b111c76250c18c72430432081470c7e3ecc31d863d088e053432985330d3238546438cb118020dc41c290c31d46176c5db808d041a42fc63f8e88a18716243264cb1a18219040a3863f0c7a111c7624e15a18219546a786990c7a190432a814d0ca6186c32b8e150c76431c0468df90d3e18fc2238d071e9e32c270ac63d06f23b142238e14a183430486150c78c56) (ReplayFast.packedGroup 6 0x43d432a8325024a083478d86310c4e437432b82a1059a0c0c31f8641047206045f54d6d806643d432a83250c96083431e863921a22bec6b68cc11e36014465e8c5d207e3b1415a8bed1a1a354272cc0d11dcf3b9c3264c11997a3042773cee70c62194a773cee70c9643d432a8325088a083431e863921a2396468d8f1b15f643bc318862721ba195c1508303059a18fc11c8641011a2faa72cce5921ea19541928445041a18f431c90d1014e0fdc1fd83f91c4e18dc1438033023218c4313865715a618fc78b8f1b197a0a6415a8ec5207e111c75b864095a743d432a820d0c7a18e486882a121ba0ad4569808d1975437632a83250c723c6c7118afb21dd396687a8655064a111431e863921a2396465e829921ba346c76286371c4e41fc01982e30c7e111c3208bed207e189c32b8eb7a15a317e6b781671dc5396687a8655064a083431e863921a23c6c57d90ef0c623b6a83fc63d07f60fc41fc8e270c6e18c4686c03321ea19545a68325088a18f431c90d10c4e195c1508bfb1a763a9487781f305c612a43248d0d1d0541f632082cd041a41f46bccd7920fe3a4a856c63d215a34e26faca6f145a19244c78aeb132e25f44d689931cbe26a46fa8e45146239647f18c3519d239b46f98c5e9dcf3b9c31f864d1d6e18c43294eb78c9a111487a8655041a18f431c90d1064a053475b8d1b1e36309c57d8ee29d6f18f431c90d1029a43d432a832501921934222820d07ee0fec1fc841f1c4e18dc14380330232189c32b8f171e3632f414c82b91d8a40fc77184691a893c5e64382cd1e2d3b9e0a586530c6219327e4c64102523f22568c6410cae05cc63890ad1afa04a469b4ad3a1ea195414b8299197a193422283250c7a43447458ec521ba029c1fd83f11c4e18dc5a682e30066046481f8ee30c4e11ac59f865715a6085410c845315a12b4e6b786370c9a111432b8d0d1d06192459f8c791afa32840278ad31dcd40fe87a8655041a32746b6804f207d3a0e741864c9a1b195c87a86551a1a350475b8d6f1afa3b8c0278d6ca1eb18b43264fa38c7214c47d150f3859a3c1a837cb7f20dd43c631c8c73004e2b525bec08d02ce3c625f1cb3911ae33b467c8c4510ea37b446a8ceb1cc62f8c6788cbf17b2364c4c38e4b187a215c4388c4f11a239a47308f6f1306390c4ce8ffd1f5238fc7a18b7c976718fc2238b8b176636245d58bba97db18f431c90d121de32745f64c97943e28842ac855b192d2fb6019863d0c724344779906b03da3a441ec8beca01318fc22385cb0bee17e46c48bab20113dce2278f72a1df3bcc8358e90a1db312c7374fd99fb20372875c0a101562ee2764c4151d913be60538dcea1cb052c87250e3a1c618e257ec0a315f932ae50f8cab14413a5674a8b6f1df143a65998d74a1cf412c31b4bed97da3f3e10180671d252fb60198bed1f9d439686b863e992f325c31f50e19b12438483250e39d0243863638d44a1bf32f42e08eda9fb33f6407350dd87f23d52811cc4b2045436e2a5906ca1b3374c3204e158c8617047508dd519461a7c3208e150c7d435e2238ec495b318743264beb892a3b8a7ecc0c7161936e6592900e9da7428476950b999723c0a6f0cedb1632388a73ecd650c913de63248f791cae26344c18e43132e39f44d98de0a03b4074329503f847235f481f865698bf28bc62f4c5d8c621932857cbb706f642ba7f1cfe318b931366268c5c9b9b373462e4acf8b022b3a694cc4718b2300c5188d2921712c4e0888119162636e256ac5330c91317675e8c5c960f21d460a4c6790822fc264ac6550bf23aba735cc471cd52e5631f8b9519293aee5928f231d21383e0f78e0e963b31c458e8eba9a5328bc71c8df2a0172d347f78d7097bf2f7c8054c05980a3a4267ace751d2131561a08e909f3b37a461b87bf0f7a01ac7ce4b2d8c962cb4141811498fb39d40704c579b32162c76d4e6b98b239ac5188e451c7337d471c8c569c7b32447cf4e599cb238f2735ce591cd530b66168e6a98af315c63e4c15982a315259ccb3919e92ba660a8cf497e32fc442e4c4597e2216a85ad0b510b530f661e8c449cb7396c5744c5b98b634a262ccc5918cd2f8e5f18b0698ab315456a4cf599ea2b52629cc531fb137b66f68fd89a4f349c3204cb19d7a32c2670cce10c7543260a590c8a18f3af48634f6586523a72843cb59210d2dae6fe863c9e9f3d3c3294bdb97b6190a744ccbd1d113e4e5b08f9296532ca4329506d8a5a41b27aacf550c793bc618e8ef0975b2eb432a504b867e412a794cc9d1e513cae64e8f2a996f32f465b4b5596aa1952660ccc10ca93d8e2ce8f629f3f3e7c329504f997a413a6ebccd31bad312643480fd10cd320650f8f1114413cbe5c08ed89bcb266c7bc898e98a331446f24bc997923cba71bce371a51391e7238b069fbb264c7ee50c9996643247ae8c809f2318fc6ba8f91177141c61ca8bb69ed32f345e3c7970f32351c1c78bb69b2f1ebc6cb4c7f98fe2c1a72bce57178e3da44d84c319e7e2f2c77b4c7f99f2391a60ecc1d1cc13af675e864c96fb30f45be4c41988231fa772cee518613af631986531d7a195430e90709d7b18cc1928652983b39a46a4c871189e23427bdc2d11ef52b5e06f869301c13b5606f80dd014a35d282dcfa720b52b46320817315a12b4e5698ed49b43))) (q (ReplayFast.packedGroup 6 0x194c75e863f0296190c0b68eaa9f9f3f3c32181210c7e3f3c321816d028e3af47554fcf8c621932579c5c51871372e6e586529faf099c7eb4b418c822d845a090829ea721a44338fe9084e21fc7a94da18c8224246b08da09a5f192c0e68d2e9fe30dbc7f84e318412347a72ece5d0c753dee7bd86409a5f192c1048d2e9f9329bc61a82871e7d2b4632a83251ade126c83e8c26a0d32d6c8344c2f88d2438a5aacb55178939766fd8e5ca0f719541669059198535e67a887bca0fb081410086571afa37445da4ca98a4e0e446de4fc7878a35147488b6516f23f1a831cc9d07be365278ccb331fcd406631d8551203131266248bdd1eb9324e6498d58978313e41a78bc09e0f192c2a88e9896ab18ec2a7837b1d313d2e7a586409e272de45e24f2d8c760d4c796503f8c762d745b0836f1f8542d61c68391215d3d0e7a18efd0c7d386e2a78e1a97d33d3c31f4f79875e0f146b28e8e9ea7313c7a98f789bcb261c6f24e0f84be383a792c6570c42194a5beccdb0c8536e669d80dd01d20fdc6dc4b7b96e62dec7474c1b888e18fc0b68c1aa15b38245db8b831f8538265b98b7b1d013b062288ec0a1e719dc59d90809b6f043408782811b6d374e6488ed89a3709841338d1a99ab32f47624e0587e23812801cf152005336e326863519b537f631b80a301c53b9e07a8d909a373e9c6424cdb99b6346c31e90f50caa18e48688ee715f6083432983251e360b3432686270cad346e31e863921a23b9c68d8dfd0c812bee65e8e8a9a37346c32986310c99346e68d86270c99346e87a86551dce083431e863921a2195c3268d1b0c622bea68dd0f50caa18f48688d1a95f718fc150814b0caa0c946618ccb19f6372c6858e2315f60a1c7ae8ef303e231d46ba8dc9025a3352773cf9d0c993c5e329863f05423c5a7cec6271f3a18c43294f9da1ea19541068f9d050e3b927ced0f50caa195c18d863d1f3a10c421f820d0c7243443188ee71ba643cc78d8e090c8242b45be8f249dcf43d432a831b0c7a3e742008637006610fc0538ee7041a18e4868863f02960a84799864917d242d46608f1b021a0a0465e8f031aea3b1415a8c17207e421285ac655063618fc150814b1e66192431c8afb05920b2c84290b51e253e7632690f50caa083431e863921a23e7431f8ebd0d9a18c431386530cae374c5aa8f1b1c1219048568b7d1ade3b8a5aac6391f3a18fc31886530c4e195c6e990f50caa2d5414086cd1d7a029c106863d1c060b341718ee31e0e0234090814d1e323f6c83183050c923d7471180f31de604646dd8ca89ba72d5475e90f50caa083431e90d1193a0f6457d8f1b197a0a647048ec51ba619025aad0f50caa083431e90d106362d546658e090c81374e6e9907d03da35e2856d0f50caa083432b831b0c820b3478d82990c7a32f486890ad1d89382665e90d69f3b43d432a820d0c7a18e48688f9d1c123af483d86cd0c4e3c6c6178d710ca6195c65e828102960a641508d7515a23b148428c1a9c13189c7044ee58caa0c9414b8cca9c1343d432a8e09050e083432b831b19960a5c31886529c1343d432a8e090c820b343138656a16b438c6e38be9829619541928ca503e20a645a68c1f17d138267ce80a71dce18f431c90d121ea195436686310c4e194c32b814b05420b246ba8e09210a306c76250859ade4212704c6311d7a3ccc32486530d9a32f47448e0918e633947714f9d9dce213c77e8f9d0c720f643ec8c411082215c31890b49ccf1ebc31c8e691cce23846fb8daf1dca3902682c1211a0942d687a865515f60f6464e820d0ca60c946608f1b053242d47e486270cad3f263208325041a05cc7e48e3115e63f3c0838d8aa16b21fc4278efd216a2ba443b8ded11b230fc31e90f50caa083457d8653064a3c6c46488d51ca6394464e8cc10516192c69f89b9050230bc6ba8299197a2d340a58a8d07aa0f8c1ec80a7145a434454e8ec516a6111c22988e119d639345ec86cd0c4e12a432b8dcd127a33a41508cd5183639b47238f3302e626344838ac91cc6364c59e8b9b080a2e9431b80331d262c0c11c8ef3056a31f473b4b3d8c9229bc43f8f6d1dee21c461a8c4f11a239a47308f6f1c863de47d48b3d17763e6472c4d95839a36527cec7af0c7237a47ce8c3715963da272cc57f1cfd3826313865705960b2431886531ade129c7018c4b0c7e3c5e0a58dcb1c46099c77981f11b923c4a773c64d1dce18c43294ee79dce18e478b90f50caa0c9431e90d11a36414a78bc6270cae43d432a83251dce083431e863921a2029c1fb83fb1c56414c01d828b052e044c6b88afb21de3c5c83b863f02963822773cee70c99401659c8c3f197e392446b8ced19f2391c5648de91882319c43a8ded11aa33ac7318d93130e266c72b88411372192c3d786391302265c4d98e37200a30b44c98a3112fa300c7b78e5f1cc226b47348f1511a22f1c6278bbd10e23c7442c4ee79dce18c43294ee7a1ea19541928ee7041a18f431c90d11cb2346c78d8afb01a2437272cd0f50caa3b9c325820d0c7a18e486883fb07e20fe431b8e591ada41dc87790dd197a3b147048cc10206409c223863f0c6203546864e09a1ea195431e90d1197a3b1414b83fb064a0b8c7048b350c62189c32b8f170c7e0a8469d8d5b982e356c81450dd8c7a18e486890ef1dce) (q (ReplayFast.packedGroup 6 0x190c0b3831d1d5544066f68c5310fe3fa443850ff9f1e2eda793c64903e609ac79350fd9e6218da5a3cac7168e351287dcbf3006e356431b904b1f8d3e3e7c7863ca1f30f6481f90d120263b5c5f98cff076a3f6431b8c73004e39f266fccdf0c6d43de3218e931a2d412632586391d0231ec6398391196a03747ec90491f162fcc3248b4d1b463a5a83fc22718e12c6e06e8b1b01cd32ee42b8859109e369c78e4eb78976173c7384b0382923e7a590d0d920f12c7e868863c962f195458b863d197a2c7c32b8321059a2c840a68c1b0c723c5e31e90d108c52c5e32b829d06421954166814d18162fb258fc65706422c7c0a68bec963f053458f808d0c752c7e32a865706420a741668c7104522c7a699c0e11cea34cc7484b1f8c72327432b829d064219541668c79163e2c5c63882c71a7632f47e2863d1752115c81380a71e2e355c7088b030c6d3c5e0908f1695a735dc83e50c599b64312713cef320d636f2694cce9145a34a26a8c6290ca936b605390e31a8a34fc3244cf799220a846324fb3828e3ecc31f4bc397863c747208df71cca33da855d0d11d2242ac6a24c5586ee3152654cca90c712f6605380a317b218da5f6c12103192be632181211d553c3e51690049a1b3a645a58dd71d892d466bb8d7c9b7f35d431f8d6f1c06126c6df8b509a7f39d469f4b7596ea19325f4c6430c4e1b3432b8beb17d1361e66d8d851696425c7404f9d997a3b126c6cb811d0138ae7a18e9e958f3274748505799a6415a86cc45321b12ece7798eda975318f48688e8a9d97175477d4d119a2219525a8cd75177218fc7018b209bd70b346f54d33a1a218f27fdcf871d213d0e0b681671e85322e65e8ece9e8718fc7a186410c7a2e9c31c504d892a41343214ba7a1a22daa5d7c63f0c82111c5d78ba69d933b246a24d8ba1a218e27a1cebd0c9a3d0c6c58c8b21ea3a4c7fd4c8b9b163d0c32a8cdb0c72322c6908652991718f4868863f0c8219346c58cdb0caa413464580a7088e18bc36a86210cae08347fd86991d8a375465e8d33174631842e285e119863b446838b511d9637641848ba917660e446c48ac71cfe42ec1dd8649085a38ac6c650bfa1a23352826d04d0d3242fa7a1c08d1b152e5e41b80b510712e4e5c98b971e85342e4c18d0aa09b12548264d3f883e4122690c121029a3482824c14d2091322e5be864d1916195487a8ebd1d2602347fd4c8b811a083431f86410c9a3af47e6863d088e322c32584f31a7e08dc32986290c723e748688cfd0cae361c66a8d0d1985361e11b8ea11d3e361c1848cc3197a43047874c8b814e322c0908e2a9917193431f86411d7a1b4c66d8fcd191618f42008637006a2be45f6814d1d261a647d98dd5197a33f46d68cc297db3af466d81211d412c6658c86389bff37fc31d4d699ad219227bcc3c11ef12d261ba8b48978311045e04c5d8c4a193275dd0d70c79421e22c908696332c6475d4d699ad218e25d9c48117653de65c38f789c2b385431e4b4996ba2d2283ec32520f936de1438db6a1db35bc8764bc187ae2f02614cc290cad38c671886549e2f2c2478b4f739ee618f2702ce050c7940a6310865297d72fac3214acf959e194a5cacb8f17293d967b286549e9b0e047a650739ade41ca7e3c3c11f8d436e2e590da97cf2f9c32150bd997a42f2778cef10ca934361848d6d8d3237525d3c3fb1eae2e9c6374f77988a3ddc63350dd9bf2125c7554d67993a0f646b34f6999463aaa565c28b0412382e70583009cb32fcc08c50d186f24342749c14d1d2531f612f826519052c0e1158d9aa1a3434431d4e938c52194a7eecf6f1fb92e9675e8ea0a007192c4dc9002a06318dc25e90309e9b14b47a64bf597ea194a67ac63901ba358c67a4cd98c7a0de47b94fe1988e316471c8fe09b23342c7fe8fdd1c7e39946fb8e4110d2219c07d80ed1b213ed664e808d1f6a18ea5d8cbb119b12cf65ad8b590c723fc47484bd9a0662d4e1c3863c985f30bc31f4c3f9cea366421180dc98eb10fc3264c939c8e378a67bce3f19ee3dc44844f478a8a18dc65a8f4719253c1665e8ea2a0c318ec1ab90609b0b18e466d8d84a10f192c2258457210e32d47824d799af21efa6c5ccdb0c8533fe84d8e1d97e60d440884cfb8f7e3cd43de4f1799422c5c0724cef986e3104420885710e238d46b08f1d19de19026a4ce631c9e241c7348d611a913f764c2897d13363f72685c999132e41544be5045a08a35c2578cf0b1d1932066748c810cad3f963298f5d1fca2ee2760ccd3190e182c6614e439c863f8a84fc285213d37fe3208b491f86151c5db4d1b969a1934130826717722f2c6af81211a352d263208b491bfe37ec7604dcb97b63ec27e7c63f1d7a3f3c6e58af1028e190c318864c95e318fc75e8fcf1b962bc4318864c97b70d4c80b4af18c7e3af4321816d02423aaa614c21518513f3e75e863f1f9e194c578863b19b6190c0b68bda95e33f3c3298ebd0c7e052c5788d0b0c8605b47554d0b9a162bd431e8fcf1d7a18fc329814b0542388c32686cd0c5a189c31c837907b2421478b8b2f044a33ea578cd0b15ea2bc431e8fcf0ca609ac3248ebd0c7e052c1508e231c3a048406386430c720de41ec90771b9233fa685cfcf0c7e342c32181211b15342e75e865302960a84711864d0c5a342c63a4d8b9f9e) (ReplayFast.packedGroup 6 0xd5c5724c0199b643d4824864d0c62194c0a682810516192c254825f1f1618f483586270cae04846008d231d322fcc1ab8b0d023231f43208c1b1f3a383431f8ebb20663cdc31c4ea799b60a2c325901b0c793e2e66d90eb0c6e406c31e5049a0920ca47c58653029a3a9c68d8edb197a2bec7ce80a70c9a18e45d086270cad2e8631e812105420a7431f8ba1195e36ca7e9cc0f1fa5401e87880a3028e401a7c5c6310c99412683586530c6219326abd0d11aad2f862c5864c9a3743d477786389d4f05348358d3b0c621932835d0f51de641ac31c8d851dde3a4267ad0f501ba39d483a8afd0c9243c47488cf51de63a9a5d0d0f519b60f643168beea03f190c6c2901e973b1954166831b1d392b4e3208657059a2b4a5a8cb510cad306631c8d8521a241dc60c8f9c9aa3189c31686570caa0b347184fbba1ea190c1ec90d11dc636fc56b814b185e3b1277fceff15ae09847d34b9197e63f62634cc690c922f4c0908b91029a3eec6a88cbd173a2e8431e85c90b9e19541938d1b013a3e9c7ae8be101bd346e32a86410242053431e8b1b19ca19346418bb91aea2b8481a8d1b1a42189c32b4d1b8c7e053432a8d1b2092434431c504999b62fcc64e8d591d322e1c31c8b8f9b12438a68dd0f5193a04847ec811b0516307c32583571ce6151431c8d891dde438a6a8cb91029a19040908c6917a635447d38c8317723394570864d1a36195c5c7861d0caa189c6904d1b8c8240d432a862d0642345a5c7c64d0c3a43d46348b91029a19243208d511f4e33945e98bb9016218fc5c7812101ba346c6cc8c830c7a19548248f8b1c3e046c7988eb10c6e12bc82f5049a1ea336c64e814d024203746cc864d0516307c32584af1d62100c7ec8bf31ce6151431c90ab21a21b1c8244d51a1ea05340908d0316353eee87a8b91029a04846348fbb1aa2340c58d4d518c8231a45c8814d17a63e9c6418bb919ca2b843268d51206a188432b4fbb8b8618f25c8c6490ca6161c32081210c7a170c5c881470c7218fc2998ebd21a23a8c7dd8dc30952430c7624fbb8c7a18e486885330b863274740846d1d892e46329864102423af431c8533194e195c68b86310c9931a6634864b172218e475e863d1f7632f42e490529a4334843214fbba1ea193431e907517a619047dd8121019a190c31686271d8a1954718865721b20f640908643024a41dc7718c191c063e427ddc64d0c7a43dc32a8e3105160b3432b86270c86053475581511c3e3a2a87bc62d21ee3eea5c8d0f50c922e3c5c886410ca6161c5cd8ba30c7a388483a863721e218e464e83d90a66190c0908ebd1b852e6e5cd90f50c7a41d47454b9b8ca6170c31e4c699cea192432084af18d22e6c5a98b7d1b62194c2c38e7709e219326d8c643024236c25bec64302423af45be4d6b9ad618e25bec6431d4218e40a68d6b8a66194a5a9d0f519b639d45a9864302422f4c64e8d6b0c723a4487185330a4e194c0a6868f1d56058431f838d196a41846c38c8302322fcc74c4d878a66194c13080e5164a358a6b5d0f520ea18f25cdc649095e39d45cd8d6b1cee13c43264dc38c8637546d881671b8535ae87a8ba30c8231a432181211cea192431e90750c7214cc2968653029a36c41958c9d1a2e3aac8718d6b02c218fc8558cdb1d8a348c2368b89171a3b643264c698c922f4c3208c691f4e320c6c38b7d19b643d45d186490c7a41d42018ec521b218e46c2852d0a4e348c5a58f3517e63baa5bed0f50c7a41d46c28c729b0f43d46c38b7d20ea18f26c3ccdb21ea18f483a8dcf1d1618e46c290d916d2149c6918d871e6a2fcc1ab8eeb9dd641dc08c4c6999b643d432484af1cea31a45cf8b531e86033431e86391b0a41d4299852d1752149c69190e30ca632f45cc8b9d0b92425c7e38b450caa2fcc1ab8d69064a04445c59053183e3aca7a1d0f51de618f483a8e8b197a3d0c2e48653212a37825a9d0f5014618dc5a98d149e87170c31e4b9f9de62e7c5cd8f431b4a0494069864d09e240bc32b8ebd0c623e0c3294da59e86029c3268da504c218c43294da581ca3af46d24ea78d7a3a9a6d2cb250c9a3bcc3188d3a9e8743d45d180a717a6033406b863d0c72361483a853321c63b143298f03029a18fc2348ee30d9a1932634d0f516fa41d431e4b7d9cea36147484e3d99b61f5a87accdb0c753dee7bd8bb899b7336c32990f50caa38f45be4cdb99b6195c310864c9da73bcc1cf8ed2a0cf371c8334cdb8c9a43d432a8b7d1c7a194c18e8cdb18d23d0a764c107020604147ec4e2ba1b234626b6c02701d13d0e7a18d6d1c5541c65e69070a19b0fec8664e3d811a38f258bcb17190535760d581ad1ab938f666d8d2098db32f46364d95841236527c0c0f71b0132961028ca496db2e9c31e50f98c4a1932862cc831aed2d465a88c709e6f43447fd841507ee0ed41d781f3088e3e741938f371d56431431890f91c1a2db2697c64b051634ba79bcdf902da3cdc7c08e3c96db2db41e08cb51b1241945bb8ec8a1f343440538447092a361487c86311ff638347cf84151b4937165ac8b5d196a053425686530a5637127fdcffb1a8943d687a86430242431a7aad0d11ea9431e87a8643218e194c0468c52a18f43d4321861b218e3d0c32b4c53a1ea190c1958ea11d261932858d0b118a541c61c79070a207))))) (q (q (q (ReplayFast.packedGroup 6 0x9841938f871a42048488186571dfe192c145908f1bae334c57c81610c7e37e464e8547170a2e0c6b88f8b02a2324485085d521fa3ccc7798639014630143244ed3a206195c6908c9d1da543f687a811b022e00dc87e508fa11e43d277fd0f5029a3e1c1938af902c237e409091030cae348464e854d0a8a18e431e90d11da718fc31c8d8904c22c2c58490651a8a39d476984191b6a3bfa5bccf87029a0484881832717122de45c68f8a95e343d466d8c871f0e348464e814d064e048457891030cae405c7cd828b050e192c3038cc3045a3d546a681189eab193464186211bc13e6e19386071f35405e87a8327202e42f4681501799b643d405186371f0e348464e909b1d312bc666d90f51f0e348464e83270242190474c8ed7090a2bc484d90171ea92bc685e8af09eab336c87a8e3d02423e1c6908c9d0c823a6467f88c919e218f476b848710d212147b88de918823d547e18bcf120e24fc0a6832715f20a2c14382810c9a29bc3258c9b06ae2104633887f10ea2c1c6f688d711aa33cc7298e4919f2391c31c87af16d6351c6308bbd0c7e23841798f1d02da33ac54e8201044e08c410288591cc62ed450f8a2d10e2364c7e58c4f1bca261c6e088d11c9637dc7348e651cc2396c71f89831ffa31345468bf721e2107c7534b6b8c720e446d68b6a98c343d46438cc318c2352c860863e9eab181c66d90f5064e321c8228f5518762d645ae8f871a4232747cd8d1119860a1c32590370c9a3df482e90610c7a18e40908f871a4232740a690391a5630e46cc826b0c9213c42568e771cea0d247ec4c3998e603a281cc637064e41145e68f871a42053413090391ce230e47d68649004e2efc7075039864e08b481c4e0f864e0534707820117693df666d864b16b62d647c38d21193a3df2822d0f516b22d74669854f196a41127aaccbd1eaa331c6868636998f3d54663843915f5331e0518f5517e632f461d8e71052e04840a68db90c9630e47d6864904d6009c0748d2b164e07cc6634f5599b63e1c6908c9d1d3136e61458fc09877336c7c38d21193a2d9474c8b5b16ba18e46b286491de60c9c2978c3b0c7a09ac0a68b6902422fcc68686370146009c6dc8f549a1b43d484d90f50242340c70e4b799f0e2be40b0863f1b1218e27c5ced90c992d167c38eaa98a3313c628887f1fd2390283fc2e520fd3c1e66d90f517e600dc78350f1a1ea336c8688cd320ba3cb47ec90f10c6d2ece06e8c7321e22eca7a3d04b1cea432431b4e79a1ea336c31b864906a6406c25884f11cf23d1a7a0ccdb21ea029c78581111d32417401b8f411995382e7058cca9f0f336c7c38b451f1618f45bc86391b0a14a41948d0d0c9a0ca45a2863d0242372c7858b0d0c953e1e87a90491f1618f47c38b791de60484329814d064e2bf461d8637196e2bec67f8ba0968b43d48248f8b0c7a3e1c5bc8ef302422d140a6832715fa361c31b8c3b213632dc57d8ba19a7e2e825a2c6531b0f18c43265059a1ea426c5ed8357212318dc0138fd896f3434431c4f87a1ea18f47768cdb1f0e0ca40908d8516f232f46eb8e991b96192c308905296f343d46c28f87065204846818b792122332c82e905902214246316864c96f336147c386491f16048457d8bef1e162d9478990e29f0f12a487a863d1dda19247c58f8716f2438a7c3d0f519b63e1c32090492122340c145864b1a460a1c7c58649065235ac090863921c614b46c38b451e26320c8308e589f0f336c87a828b0c96348c3248f8b076a0ebc6b28638a123336c87a828b0c96348c3248f8b21223e1c871509199b643d41408f8b1de6192419490910bd635ac65e8edb1eba2da4145864b1a4637ac79a8b7921c537ae320864d0c4e195c0b38deaa12319247c586530a6618e26e5cdcb21e935ae0a68d6a974336147e9ccdb1a8a2de45e28b651d313c4e66d8f12a0d743d46c286391cea3bbc7484f8ba1ea41247c58d0320d6361431c864d02423af431386310cae194c777863d1d023b147e98c7321b22e8467280dd1852099c8488e6f2182419c14c8fce9f1743d466d906b1b0a18e43269049024232f47778e911d0239d47c583270c7a17a430886270cae3f6c8298fcf0c92192c63d83911f5641845c890969f1719343188652a0d719340a686310ca54126254863d209218b43264bef99b63a647858e8aa093336c824832917de194c0a6906b1bc23e2c0908ccb1d3a414c669864b203618dc58b8cdb21ea334c82c8e991b023ec459a90eaa09318c43264bef8c7a36145f786530c6219325f7ccdb21ea2fbc65e8d010c6e412458783291f1604840a682af162e2bec6088f9d1e1632246c08e9920ba184c6b88b350c9a3f4c6ad4bef97de195c313864c97df336c65e83291f160484326862d162e2bec0538bee962f434431c4b0d8c7243443168afb20a52bfe57f90f49d4f336c87a8d23076a2ff27c5c63919b643d47c584a90516192c7778d231f8e1934318865320920d2413586489f17412406590f50c9a0a2c7c58649209218c4329814d0c4e195c31684a90c960a1c090863d1d4e2fcc1ab8b0d02322c5c3208c1b19b643d431c90d106923b147fd8d22962f195c0b38b169d4f336c87a84a91dda3a627c5ccdb0c9a18c432984a920920a2c32582810242097c6d98f8b1d4e18f46008ae5202618e2572d0f517e6) (q (ReplayFast.packedGroup 6 0x426431c8b83029a0c9c57c8df902422ff474c8f2d17e62f6c6e58357211e18dc5788287050236cc695905b01e618f43208ed1088e18fc864826b200e4072864c639193a05343248fd11872366486484ad1cee0d247a350c9a1ea18e47e883b521912ff687a8e27213218e45c18f871a4232740a6832715f2048466985511d821b242a685451986332c59582871f4e18f45fe8649168205845c7863e9683336c3248c9d0c7237e45a08d651dca366466e8637219332748328c73181a432431f4ee5993a3b946068f0297fb336c87a863d17060c9c6698e270aa2332c6618b2b1f4e0a1c2a2854d1f0e348464e8d230c720534090826b203a3b945fe900721cd389e31e90f50c960a2c5c18f871a4232740a6832715f2389c87d8e1315e2433c31f816d0cae187482950cfa1ea04841458e13219e414c2e58beea19f414c7c38af91bf2048486786491596336c6fc906516be37fc651901ca19f336c31c828b21c608241c883011bfe0b440a88fa7023543ee1938cd30c26332a660d0f50516334c3098cc1052e32f431c8b83029a3e1c6908c9d024200dc08d8c830c82430487d863e9c4f192c1458e2719a6184c6608297197a18e45c1814d1f0e0c9c6908c9d0242433c31f8ef521f53a5674a8feb9fd62dec7978e8e9fd72dec5bb8ed8a1f7336c87a828b0c7243ec57d811102363c2c1fb8b351ab23d1c7e34dad9b5a2bea713ccbd0c960a2c7c38d21193a04845f74ee5a1ea18e431f8d89029a3b9476d8ef31c4e3fac7484ee58c7e17b483250998c7a3f345c18f871a4232740a690991dca437c3248c1f09e2184487a864b041218e40908d0319fe18dc01b8e291b0636e408d8b3717722b7c60980e499ff43d431c90d1068233fc7e98dbaa1bf336c87a8ee521320c9c0a681f321be18e48688b831f0e348464e81211a063ee474c8f2719fe337a7dcccdb21ea340c31c90d11f0e348464e81210aa23ee46978d5919fe18da793ccdb21ea3a6467f86371a5e13c47934fb9864e18a469f8fda9dcb336c84c863921a23f345c1814d1f0e0c9c57c8df91a4232740908ee51f7213c4691864903e6329414382811f4e3c9c6698d3f04763c446614d3fa1ea18e48688afb1a7e3f1a793ccdb21ea192474c8f2d17e63c9c31b8d2b1ad93c460a68121064e3e1c57c8d21193a37e47e690991dca3ee42788649194a0b8c184901d0c42195a652ccdb21ea07cc31c90d11b96329474c8cd30a9a2bfc11d8c870612195c7888ed91922188469d4ee58c722e0c19381210c960a2c10490531c623b9465e90cf0c7e2d543248d2f0c6e31b477a8c6b21712d560a68cbd0c960a2c31c90d1170604845aa8637068231b474280a71e323e9a742ce851e052d5687a864b051618e4090814d014636e47428c131e0542667c38d2101223f3431c8b83029a0c9c57c8adb193a0484133826b2132192460f84f10c9608245aa863f02d63f9c7158ca520a638c415782b504762c046e34e858c9643445998cb91b063a1c742863717e63fcc200904b1b3d371e87a8cdb197a18fc325863921a2438c7ce8bef1b8e436487d8d1921d23a1a715c14d064e3e1c57c8fcd04d6192460f84f116aa18fc0b6861d0cad3f9e31f864b04d6192486880a701463e9c062863706823f9c59981b7037a06ec1808659197a0a641578f971c563a325aaccdb21ea192c104826b0c92099c31c90d1170605347c3832715f237e46908c9d0242438c1c890cf1c362d547098f0b1d0e2bec1808af116663e9c7ae811b01e6320c78450cfa1ea43448298cbd196e430486790fc96373bcc7f68e2297072e0c130814d064e2c6c77985ed1db52c6e0a68b830c722c7c1308f871a42327419381210c7a2c6c0518637163240f41634b1b84c22c6c5928c38963709841638c7321de2c6a5c1d0f502423e1c6908c9d197a2e0c31b863d070e2c2c3208eff19b643d474c8d0319fd3e2666d8f88961743d45c18637197a05340908d0321ea18f41c38b0b16122de46ba863f088e3e725bcc26101ca31b431c4b838c7a09845858b091f0e348464e8327024205340518b830c822de467a863f1aea0a9c07480270c7219246b18c389fa33f4487a4cf5888e3e725bcd0f520ea18f25c1c63d1706434431c4b8399b604847c38eff014632f46908c9d17062de4325908f1d312e0e0a68f87064e2be40b0863f0242440c32b8eff014618f465e82611a4232745bc8b831922175467a4b7982420a2c5f74b8399b643d431e814d1f0e0c9c57c812101463bfc1308df91a4232743258b8319ea2c940748e75004e31cc31c8d450c9214b45bc8e9717663ec25c1c14d1f0e04848818b830cad2ece87a810910fe05347c3832715f2054c484814f0f7a2324090863d02c2237c31f91030cae358467f863717660bc454e8b831c7a195c7c38d21193a24fc5848b0b19360984090814d151a3f8c67a8b25164603a407289751cea009c63986391a8a19244c6838d0a5a3e8c6108f0e99eb3e1c6908c9d064e04840a68cf521de34ea5c1c6210c992ece32b90f5024233fc31b864d1f0e348464e832704c204840a68bb30c4243bc6f0508fa1ea2fcc1ab81189dff18f41938eff0c960a2c6eb814d1f0e2be40b08df90242348464e8261211e2e0c769904516ca054487e80a30c723a4431b8e751e460d04593864903e63d825c1d0f5029a) (ReplayFast.packedGroup 6 0x2fa65f486570c4e19325f4cebd0c9a2fa482d8d850c7a418c325900f21a218e2807c65303e63e1c3668ee31ade189c7bc8d23201e19041668dd11a9e2ca478d90c9973a2b4c0778db29a9f0a646a78f9c9b7f19047c386cd1dc635bc3138f79184e2e746698ad3020636fa82dc6550c5a1932807c47f1f963b125c1cd6f1c0612546138b3f0c8208148628d7c9e273c4c077811897d318c43264c2199d2308432b50638c9a3af4318862d0ca619540f982091aa23e1c831864104d62fa27e5c62d0caa3e1c3668ee3092a189c32b8cbd1f9d3d6679a8ee895c72b8c7ac4dfd9dea192a628ccd30412406c3254e359c6a3142579cbfd15e5422686c90889b7f344474e864b050e0a0480d8dbf1bf93d16166831b1e3537be18d8dee985f120c6ac4e019e3a380280fc14b029a407c6c28c2e9f8f3f1c79e50ef9b1643ba735cbbd1e3a39046fb8e651cae38fc5ef8ffd135e39ac7a28fcb1849432e31b8405219536b665a8ec29e2743ac6d981109ef318b43264dd18cae0c9410c8dd09a9f43647a5502fa05e1932643cc871a9e1952837cb81192718e48688e80a0c3195465e904f1d82192c7a48d16a1eb3d1c8048dfb1f5e174c32b4bc38c8236241c885fd217538f671e8bc321e92f665ec90f49ff73fec87a4fb39f6643d262acc5521e937166e290f4997738f465d4cdb99b6418284dd09b21e9387670e90f4967b2cf487a5031a06243d270dce1b21e935e66bc90f499b3336487a5087a10e43d2776ceed21e93cd679a90f4a16b42d487a4ff19fe243d25edcbdb21e940fe66d903e97832f0487a4f2d99b63cb280cccdb203141ee83d90f496932d2487a4e5d99b639727a5cf4b21e933be87a8e3d19dd42b666d90ac99f733ec87a5063a0c643d2733ce3d1ccd2f8e71e8be2a00b38f48024f1d9c7a3c7261ece3d1879310671e8c40a16738f485950c1a18243d2854ccdb215142ee85d90f4a15f42bc87a509399b6424a83ad07521e9420e66d9082a113422487a4ce199b63382806ccdb201940de81b90f4a087336c821501b99b6406a810d02121e936f66de90f4978b336c5e24ccf999e43d27e1ccdb1f853f167e290f49d33336c74c4d039a0643d27b8cf7121e93d467a890f49e7b336c79e4f2199b63c82696ccdb1a593c7e66d8f1e984b38f46124df19c7a37c271dce3d1c75304e60990f49667340c87a4e119c2243d2777ceef21e937ee6fd90f49c27384c87a4d019a0243d2691ccdb1a45335e66d8cd695ff153487a4ed799b63b5a65accb521e93b0e66d8ec29893151487a4c398d9243d27a4c35721e942ae2a190f4a097152487a4cc18a8e43d269fc55121e93bd61a990f49f8f0d4487a509986f643d25fec38b21e9389e1ed90f499530f6487a4f3b8d9643d25ebc37521e93fde1c390f4969f0ecc87a4d27875a43d2597c3c721e93d1e1da90f4a0130ebc87a4d5999b6356274dccdb1d35345e66d8e989d2f336c74b4ef98c7236246a24f8d8c7a43dc86886389f1343d487b8eef0c71381e87a8bf301ee381c0518bdb0c6e18f43258f891f19381e5f9811b211e381a87bc64d1a42195430e865721ea43dc32086391df2430431f8d2102420cac3268655029a18b40b68eaaa0d343d466d865516be41a287bc1211a421954326832b21ed3be6195864d1a421954090814d1df218b468b861d0cad381e141864a9df33be431c4d678c3a195a77cc63d1a4219543208cbd065617042e58fdb0c923be46b3863f21c643d466d86551c360e447e14d67a1ea3be465e832b1a4219542e08fdb0c921934090814d1ace381c8048b6116be149c8108ac71f563d1c597861d0cad2cbe19582a1165e3832804ccdb1a42195477c85cb0c82183c7e14e079f7a19526b3c32b1a421954326862d024205347504b2f8caa08a456c8b2e9df343d469086550c9a04840a68ef91ace187432b4ef9a1ea0cac0a68c9d02420f647568df9197a348432a85c11fb619242e586410c7e111c5d38ef91c0e40246c48d27217637645d5841719222d3c7fb8bd704ce36d479d8ca89e9f3d3c6c28ef318e5348631c8b1f0c9a336c31c8f871a4232740908e271a462ff465e863d21323f1c77a8d3f0c793f1e87a8e2721321b2431c86491f8e029c689c0a31a253f1e66d8f871a4232747138d2317fa18f484c86491f8e0a5c31c814d064e2be40908cc10c6e412c73c90ab1e91330666d90f51c7a1ebc31c8e27213215142a68bc7186e31047c38d21193a348c5fe863d0c923f1c4278c45131a0a6464088c919e20a5c0a6832715f2048466089b9187242ac73a86c701ba312415b8b07151a235c57f8fdfa0ca18fa57fd0f519b638f461b8c41188a21d42a48a2d0aa22a743648f87127e05b477e81611aea04d47f188410c82241c14088e110ae3dc48418cbf15fe33b45de8fdf1c922ccc67c8f1d1866268c64950aba1ea336c2a286c90c7237e4855863f02da05846ba86410502420c57f8c871fd530e666d90f51a4618f43248fc70a8a15343648639029a30e46cc80e71cea42ac31f81610c82420c7e8906f1ef13f1e87a863906923f1a61cc63d029a30e47898daca133336c87a8bfd0c7a0a5c65e8f871a4232747138d23213218e45c1814d02423a647968bf317b6372c1ab86370502403c82d8641218218fc864826b1ad92ff666d90f51f0e348464e8e271a46))) (q (ReplayFast.packedGroup 6 0x1a7c79d864b1e9218fc31e90c10b8a2eac1c8838d1b592eae31e863f218217142238b6d1bf22eac6ec8c8d1c2e43d45d84bf995922dd431e869f17f218fa564cac919aa190c77d81470c7d3bee66a8dd5193a190c5648bf90c7941865f2908296d32da48564bf98c722db4223863921a23ecc0a68cbd17f2194c32a906117ca17146fd90431ab2330c21784931dc2127c77d4cd595923aec318864c9d77194c75d814b0c7d3aee31e863921a2361475d8fcb0c992b2656486551d5618b43264ac995923aac5a28cd515ee32f45d4863895ef31d4771849517ce3f3c32b4cd595923aac31e8c75168a3b8c24a8be70cae10e47e78cd521a218e266acd5908fe3352564cd851d553fb67798fed1db53abe7f78eae9c230e441c69083213239725fdc61d0ca9415630e8cca9fbf1934278857f205d32666fc90d11c2e058464c8fde9c87195c32686210c3a18945468a9d145a390a5c3cb871ab143be877904720aa19326d6cdfb1b5941266ea869f1d41411e82381210caa411c1948ef321de41245fd864b0516414c1048e31197a32c47088ea10c6e30345644bfb97f62bdc32a904706523bcc8778d292092194c83b8b59179a17145fe8af315fe39c46538ea30c9212f47d6902b1922322481b8c0f0c721aa47798dd51bba30a41168f29210630ac866cbf3177d322683b90ef0ca617145fe8ef315fe39c425e86370caa411c194828b20a600dc6448afaa0ef41dc5fd8655208e0ca477990ef1a5241248668167059a3754114822d18e23d146488f04a0ef2fec57b8655208e0ca477990ef1a52412483b8ea3159e18fc0b68ddd176a2cfa567d0ef1de634a475190472092194c2238acf0bb637ec7638f57176237e42388ddd192541de87786530b86411c8248af717f6195419490771c0605b40a38eaa9c073bcc87790472092194c31f8e0320123d1c6c58faf0c71362e6ee8d8b20c9380e87790472092380c6fc8ddd182d380e31f8447176231ba83bd0ef0bc2194a5dad06f1bf52fee87786570ca618843264b3f9bba305e31c8f0da1a2348a866d0ef0ca618843264af795ee195c87786530c421932662ccdb10fd2bde8238655065219048778d2920922bdc65e81671e8a08b40908dd495ef190432a83290ca63bcc6538ea30cae324470b82cd18e208941148cc91e8a37540818af716a141268248cc50ca9411e32190ef0ca618c43264d29a1de194c2c5864ca1df43bc7c68642a0ab18a43294f698c863e240908f690ca52b2669886489c97392c5649055130938066758e5511be234c77e8e00978f2f1c31c4f3f9d2619326c8ca2d177a3c746c88c351e7e2f7485b8e3d184a2f7c6944e5d9e9239727d6cfad208d2bce57f8af2a023190c80886530c6219327b9c63d1ee6433477b50118c86049480886571b0a2f9a808c643202219547868c17167e0a7c14e82a10c7e2fec14c8297176a3614321812520ee3b8c6258e03218a19025fdc29d0c8640446c28643024a41dc5f38ee31896432259fc643167e18c43264b3f824a190c59f8be71dc641dc5fd8aed029618fa576c643202219547018c7118f22bb45738be91d5208946134be98c86404432a84951c0632f45f48fc50c712fa6320863d17d234e48138add01ea048c32c4b3f9b0a190a5fdc6431b0a190c808863d1e1a049483b8be70c9a18c469d8ea517f63bcc0f986390c92434459f8b211f39305e321864d0c4e305c7e78d852022190c092907721aa3b8a60bc643202209ac32480c7019e0abc32686270c6218f409286391b0a434483b8b3f182e3e7286ac6551c06125486a90c895eb334c76b5011a022190a877cd8521dd3c363218f0d20221952786c1250c863c346c28be69e1b080409286431e1a2bd457786571afa2b3483b8ee31ef22c7478d90230ca618c432650238c7a18e48688f9d21b2408c14b8c191ef52b366c286429e1b190c7868d851dc52cf62978b3c9b1318e484c8d89159a3fc277cc6391df214bc7484acd8a5236f264ac6d91d5d330636c8cc119292e9e5d3863c9787127c5e18acc97d32fa43264c67931a30dc6208c6710823dc45de8f1d10b221dc60a910111b233c46768e511c9223546758e4d1c8e2b2471a88d11cd2393c6c98de51cae37c47308f531ede38ec4c18c42a10b12b46fd4be997d218c43294be997d2192431e86270cae42140a68ad11b0a18e48688ebd0c6218b436686551dc6052c34d901f1aee18fc7ce8ef321de2fac7018c731b7d35de34d901f1f3a3aa2568d0850d4218fc3138657053a0acc0a6862d0d9a36147718d6f092a4322842cd85210a18fc31686310d9a3af43138ad0a193195432090c90cad2b4632a8f871dc612543208d6f0cae2fa43248b3f053a2b44864d0c91e892b4632b829d0caa12543208e031ade18f465e82971906409c7e28638967f195431e8f871dc612543208e031ade195c59f8c7915a235dc0778b311eba34ec75286391de643bc65e829721a231cc7dd4ad1892a190432a8d7d05322b42842c62d0caa3e1c36686311d7a189c32b863d17d219241508d851dc6421405c8f9715862b5c7eb82611a12016c31c90e3a1a2438a684c65705421954684814519ce380c5c18641167e0a640948d7c958702e456190751a1211cc8714f978cae0a847c3863d21de3b8c8428e23185232f414c8f970c724344762846b1a85) (q (ReplayFast.packedGroup 6 0x310462286411ac22c1c46b8ced19f2391c43a863d21a22f9467d8bbd187a32ec85888d519d6398c6c98de510e2376c43f8c4f11a239a47308f6f1a1626cc71b89830c9a41e47498a9d1a1e28b45458a6f059a33a47188be31ad62edc7178dcd1cda30d48018ef71b422e4c78e4e2f8c4219326b5cce90c72051c31f90c10c8219347c3812119c6024404489090c7a43446d78e93153a1ebc46f88c9184e2a2c63d844b1ad63b3c324898f1c5e39b48148dcc9c5f29bc326884f186a299c5328ef7052a0a4c5c983f51c5e42ca6edc63d21a2376c66d4ce3a18219046718f24978b051c31f863d0c7243445f287af1b5e30dc620864d1d262a7446f88c91a1e28b40908f87184e41e4545884f197a17142e1905319f6192c4dc8bbd1ef219044848d61178a338c6ea86571fc637e470b8c99192e2d8c6628be2978b05e431e863921a2051c31f8be50b8a343c3268e93197a414c32589b90b86237c464812120f2179c613884f0f5e18e46d78c37188233ec5de90d11ef224243208d61153a28b4545864d18f63a046108cdb196a2f1443f901b17e6381c5ed8be30c6e3f8c78982cd1e8a089c67e8b1c9ef337ec6914d0f8c5e1932816cdb3205942fe0a38dac978719040a38fb30c7e18e42e28bc2a05b40b432a50f79de643446394b4996c22d227face4d1c8d38ce18586571b9a0c1c7198a651fe941e683c8f8d0c8541e6318864ca0e341c483c509d9dae348c669864b0516382a631c6371dba318c73a909c98eb3cfc31f4c27927a3e1c49f4f0d9e1a309c63a8f8d0c85309e78686390c7a43440f9864921de0c6c7798c27197a0ae414b82b5056243dc31f90bf2182436465b86411a1e3e1c7bc8fff20d62eb47dd4d0f8c72430432082cd0c7a4344877831b1de6190c6878c0f206a32741148317194234ca87bcf0d184e0ad415c81f30c9218f487790f71de62dd431c90d106363e1c6c28f4f1f56404406e4b759e1a3e343214c279f9e0c6c786863d184e3e343214c278c723e1c6c28f791ffe309c77150f78c7a3c3431c90d121ee2dd2786c64d0ca63c34329831b0c822eac31f817316ea3f540a38af89757194c18d8bab0c722dd47ea81670c7a43445e88c9d1bba1a646874bab8ca619347798c6519221754166865306362dd47ea816718e208a46f3cd0f0d32338a7dbc31b04023eda671cce30c8543fe87f863c9d973ecc0a381790c8218fc7658de6a01b434480650d7a1ae18f2827cbcd20f143fe29490fe96db3c343264c2f886630ba786cf0d1d7a18c431486210c86195c5648bf902da3a8431c8c9d0c7e3c345648b6d209e2eac21c8e110c95420e79d8ff121053c360908ebd2021420e7a49082a1ff434429790fe97a332f42e0907a9e7f3cfc3258bd1051618f475e864d1e1a190c6a886530c52188432b816d041238c46668cb115f135467868f8d0c853c363268ebd1e1a3cfc3258bd1051618f45ad8b5f1f0e40446a886411b0a3f2c31c90d117523c7c0538bf302212f4632a8bd10c8618b43264bd197a23e343294bd18caa18a43264f0d9e1a2f4469b86431a6a31d48398ebd19a934de31c8bd1193a3c3431e90d120d234dc690865297a334dc5e886491a0a42ac79f864b039a3c3432981f31b2a3af40a482350caa334c2fc8eaf197a38343268bed0cad2f465e88cc11f12052c3294cc1828e2f42682d0ab1e7e192c3218f890ca63654682864c97a33c347a3863d1e7e192c5e88b5b16be18e48688cc10c863e2463a8ca90ca63af45f58ee31e3e3f0c6888d6f189610cc21c8b851dc22bec5d490d91c463a240f89078998334dc7c686529a6f3c3469b86551fde3302855cf0d1e8e18f48558e270c7134de75e86390c7a434479f864b04123e247c3828b199a2ea40a38439170e32745d24f898c8618c43264f0d8c9a3c343218f890c62194a786c6411e1a051c7c3816106522be25c3cb871a2d35fe0a38d7e9c4f43447138ed69e1b3e243298dd90c993e267c4864097db187432a4f899f123cfc32586431a233af46a8864c9a0b18b432a4dd98c5219526d6cf8702c23aaa7c0c2811f01367e5ad8b5f193a367a79dcf471e753ab6321814702423ab279fcf3f0c7a36b46ec86390cae194c18c8d051a22190416690d116b62d7c5f68f0d1ef23cd469b812b025241f47ce8f4497db194c7c686429a2343445af8b63196a3d1c6888f0d193a190c0a48bec9a0b05b40b986430c823d1c7864d579aae18e26eccdd90c86341432681211e7e36b432b8643063a05b464e863d16be2d8c65a8b5b168a18e474990d11a46344479a8641059a34dc09581311f3a302a6ecc6310c9934d675e90109a0b19343188dad0cae3cfc321831d1a0936b632686211b5a190c7c686529a232d6c5af8fc29b5b189c3264d9f8c7243447e14ef58c6e3bd425f83ff1b3d3cfe79f8dad1a22190469a8f8d0ca534d632a85f916be2d8c65a8d351929344632a8d111d261932688cebd1ed219526d6c6550c5a1932786cca91e193cfe32186550c5a193264acc950ca9397642c8efd1e393cee7a48b5f16c632d45ad8f3b1cb93b0e19386529e773cec7614ba58c8604845d24ebb993a32a47504bf997f2194c0a68ebb0c852fe631c8bf919522b24321869f1e7e36b4827c63f1bf218f48608bab197a171482783911a22055485d4dad8c722fe465486431592) (ReplayFast.packedGroup 6 0x36c06480d9011202448518be50c92263c3268e930c422a7432b8dcd1cda33a41668e310c96302c83c852f19f6411c77480ef1dce40147e48cc9045e089c6928b1d162a320a774c63d0c7243445f290c11dd2409c8478f351d9e3a6c20f8c491b11302e62f863921a20ca464885e518163a44740841f08da322a5f0cc5f06522f8467e5079a0f23a8a83dc2a50ca53e0615386529e8b09843294ea784ce194a564c2a10ca53d5e15786529b5736ac62f4eb584d6194a61ccc5f0292194a620c2990ca5392614b86529d873b0c62f4eb7856a194a77cc1f10ca541fe176907e9b13362477c4fd39fa63a42639c6210c9941d683a8c72a1c7438c31c4bfd97fa3ada62acc550c7141b657f906c9ca33e1c7288e4899e73e1c6798e48997f3e1c65f8e48986f30dc6204de99bd231027facf871fe931fe7c38c7e9e733e1c79c4eb38c963acc61c8eb49f1b317c5e48f8d0ca5413682688e09763317c5e48f8d0ca5413609b88de9a0f18e41c690e2979319343108bc8972b317c1948cfc9793317c32b8bc902da18fc0b38641088e37e42e08655063a171465e8cfd172a414c3258d07209a37ec5d88f57174e18e2826c63f16be41325e4cc5f17ce170432a8657063a2f240928cbd1baa2b24829864b18be195c2e08655063a33f464e86391792049465e8ea7059a3d14795822718a22c747c086369d4f18e48688c9d179219042108ea695932f9c62f8655063a18e48688dd5193a2b2483d8640a147428c62f4bc998be2f2432085c10caa0ca4828863f024242fa828d0510b822f2465e85c50c9a190476e90470c42195a823cc5f0c8219541948cfd208e3bc47a28cd305d2355a76ecc5f0c9a059c31086569aaf2f9c62f81210c724344320832919fa2be46ea8ddd0192036c06c8091011208bc6ab8be51a4a3b743248b1317e6041c7ac8e96979319345e48c5f1f0e41442e0865520f2343c1948cfd0b16238431f85c51b3e2f1c7b88de9188232f482989b90c9628b443f85c3119233c4537908b18de32746ab86390f5e263c8688cd9177a3dcc7bc8d231d4e30f472e908d1a4e0cf41a28bf110ee44048378e8115d2236446a8b7f19da3944675862112ee39247268d491b9a30cc7238d93204a37944c08c351cae265c4d98e37185a28c46018e5f135a3ea46c78f991776301c75f4c6f97ce317c2e08655065218fc0909048a11733a48458656995b3e1c6564bc998be170432a832919fa17146cf8cbd20a6192c683904d98be2f9c090904d209218e45d384171791341e64e863921a22f947bc4d9f98be170432a8329197a414c3258c491b3e3cfc31f8cfd0b8617846838601209a31ba683cbe718be3cfc31f85c10caa0ca465e90530c9631246cf8f470c9a188432b8d0702423752828c5c10caa32f475e8b6d0c82414422d864d0c42195c83d8c9d1bcd414662f8be7197a17045b686410caa3af42e2864d0c42414432b8ef102ce0b346618cd3191e0814800810d1dd237747a88e9a96073e7c5818dd2a14b2a2c83c8a8c9b0b317c0938c089e27317c3268cfd1bb1379e5f38de718bd3e067c090eb1e25343e81586529ecf029c1fc83f71ecd397661e8e5c9dcf03ac7734b0398be194c19082a116053e1e5f3893e98bf190c5f3cbe70cae189c3264be78c9a2f9c318862d0c4e195462f8653053232f47c38d0f0c7a3af431c8d85214a43448608ee31f3a43947c7863f1ade43b47998f3f185239f46e44c5f8c5a19547c38be71a1e3f3c24a8d851dc52f9e31e8be721a218e25f3cd8517ce18b43264be79a1e19045f3865718be18f475e8655059a38c4326864b0c62348c3298dd11a9e330c5ce90c9040a2b4c1438b1d053a3d2c1128ea915c631e25f3cd0f0c3e2f9c7c386549a1f1b343264c1d8c8224246b08c1c99fb193467e86210cad33f667e81211f0e343c31c8af9220605b432090c10c7d33f67c38d0f15f2193467e863f02da188432b4cfd997a33f432590530b8218f267ec1211f0e343c31c8b1f1d42327467e91030c822db45ec90610c722fcc6e590591fb2192473a8d5499fb41e43268cfd0cad343e68786570c421932687cd0f0c9a3a4c83c8f870242051c31f8639178a32746718cbd20a626e4325863d0b8617146ee8df90f5e36bc61b8c41153a237c4648a2d184e2a2c0b38ce90c82241c5e18f7117f2111c6e68bbd10fe39b46188287217a2d2485d8b5f184530c6537864d109e3db46188be318692f1631e863921a2051c31f864d1d26343c0908f8720f22f14860864119c605e467c8bcd167a14bc73a8e8118ca324476585d508da089c114822b0cae3b3c1668def1992029c718904516a2192c5a1810706623eb45df4cf9978a19347498cf9137232c47184cf9984e051c46f88c919e218e431f8bc52182242465f8e49109e1ebc6d78c37188231143208d61160e235c6768cf91c8e392c43a863d21a22f9467d8bbd187a32ec85888d519d6398c6c98de51cae21c4687864d20f23e1c0908ce3012202247498a9d145a2a2c5378d6b17a640a432b8dcd059a33a47368e310c96376c64f887f0c6e313c7c088d118d2326c7348f1d1cc236847b78bdf1306342c4d790a71366316c6c8900321c2263a6b5cbc50c9a3a4c6b5864b196238c26b5c64d1ad6188432b4d6b984e18e40a3863f178a430448488df1192213c3d78daf186e)))) (q (q (ReplayFast.packedGroup 6 0x36ac75a8bb10c824304636863f0c6e35d46b64b6797fa14b43248b6516ce3bcc65e902b1b563ad432090c10c7e0a2c7968637004e0a045d88ed49f4b193464e8ebb1f4a04948174f2d8c960bbc1758b4d21363cb47398c9d1ff12ff65fe828b0c95377e61c8eb51bbe3e825ffceb517fd2ff665e902b0c82430431f8c390c7a42645ad8b5916ba0b8c58882ef05d62d3457f90af17fa39c43248e7f203a195c7e98ea1024a40bc6ce8ff89fa732f4860863f169a0bac58882e3213218f457f8bfd1ce239fc80e865716ba2d6c5ac90af0c9232747e98e9909c2137c1409037205e42045d4841b1d2139fe65e8eab1d3e049464e864d1d32137c8178e7f0cae38b467b8c789a2f34fc75d90191a2e18dc875908ea097412c8064cfd99fa317a84ed09d18bd2f9e5f38ba49d5b2f9c756504998be2f9c8244d8b97ce362a881cbe7220536b66d68c5e9ed32f9c7b44f879f0e319a735cf871cd5382e7058c5e9c7b3e1c71e4fb39f66317a6e2cdc518bd2be65f38af89f6b3ed462f50dda1ba317a749ce9318bd38565f38e149edf3e1c7b750a5a14a3f8a7edcfdb18bd378e7c38de2996332c462f4f659eca317a81bcbe7206d3f067e08c5e9f7b3ef462f4df99bf2317a696cd2d18bd352e6a58c5e9c1b383462f4c259f0e309271fcf871c7d37765f38ddc958b2b1462f4ce599ca317a745c16718bd3c360488c5e981b303462f4c0f981e317a76dc16b18bd328e6518c5e9fa705ec62f501d82da317a753c14718bd37565f38dd49d572f9c7554ea197ce3a825d8c12118bd3a7e5f38e9ea05b0ca462f502b97ce317c8158ec31b5640b40b08af8a05b40b45d8864b1e923a9c31e8639205636ac761901d197a304c766cc5f0c7243440908ecd1d763f4a80ecc5f205a18f431c90d10c7e2ec43258f491d4e40ac6d58ec3203a3b6c3248ef31e1a43bc32b864d0b523e347458fc5014e39447ef8c8d210e3e4c73a8ecc976318f45d88be718be40ac6d58ec302422be47b4828b1c62054468190fc97ff36745ff4e518c72049421a8ebb01ba3f4e73a8fd29d4f40b431e863921a240ac6d58ec31d4e3d1475a86491ca232f47ab863f196e3adc75d90e30722376c3258c83051643f275bc12118bd3d5e5f38c5f205639447ab8eb7188232f475a86490c9a3d147538d99205a18f431c90d11b563b0c0b090bf1eea35fc0638c9d20ae2ce46048d85208204a45dc840307e60b446b98d411cfe1b4c7e684f11bde192c32b909f15b235c2728cc5f20563b0c31c8dab1ca2048475d4e51a05618e4728863f0c7a3e346b08ec31d6a19248688d17170e438c85a8e1b20a6192a728cbe718be40ac7618dab02c22be26b0d02d0872358259cc63921c611bc7e24f2198be3c347064d618c7a18e48688f8d1d1540b631e863921a240b465b8d609c1338247908bb69ac32f9c8528c5f1192358443f8b3911ae33c48158ec3024242fc46f8ced1ca218fc3d786391b5e30dc7bb88751bda23546758ff51c9643448168cbd21ae242479c8de51cae39246208dab22063da454e8fe31f563a84048865715f236a469d8d070c92263c64282e305160a043258c9b10823b9c6a98db3211e18e48688ebb1a8a037473a8fd29a8b192c324863f0c72434486b8ebb1a8a03a45708ce11d71351631c90d121ae39d40138d450c6e0e441c683f9196a3b3c81890891d2d354e62f8f87214a26e4325898f0c9218fc31c90d121ae19346a98daf11be048446487af1b562f54592907b15d603940748ccf1302381487c8e75004e2ef44cb8ef5197626cc5dd8c1d1c6e3ea47b78df49dcf317c7c388df1192358431f87af0c7236bc61b8f7710ea37b446a8ceb21a2435c4848f391672235c6788ced1ca23fd4725816302ca04840a780f519063b9c3de8b2513022ef40748997197643e40128c1d145a32ac7ee4c8597ce317c683902b1f5636ac7618da91a7640b47248f690c72434457c816302423a8408b8111190a054407a8bf316462c947188d7101ca192c1178f7f1c4a366a683cc5f17ce40ac7d58dab1d8636a469d902d1c9232f47b4863921a2193409090bf0c7e3aec57c8d0721c60e448368117022232140a88bf317aa2c947188d7101ca192c6698e0519a2318a836cbe718be3e1c8158ec3024242fc31f86391b563aec87188df119221fc6b087af1b5e30dc7bb88751bda235467590d1205a32f486b89091e72392462091031672235c6788ced1ca23fd4725828b0502192c4dc8c9b20da42d44208c811af23c545de8cbb183a3dbc7214da998be40ac8168e490c7243443268ec3024242fc31f8dab1d763d1475a8c83190a19246d48119169a341c871864b17e60e4462a502d97ce317c8158dab1d863da431c90d11f56193409090bf0c7e3aec80e8edb1bc2414c3248ea7205a320c3258d0721c632148478391169a315665a8c629f57317c5f3864d0c7240ac7618121217e18fc6d58ebb1d423bcc6ce822d0c923eac62a86371b72192c31e90d121de43dc7b48c7b21c603747ec83911d6e2fcc65a8ccb1d2e2d346d14c639b463a5a816cbe7205636ac7618f69013a40b47d34d9b9b36318a815d02b179218f2815cc5f2056059c32b86210c9940ae5f390a51f0e317c1948cfd0c72304c43f8121217e18fc86089090c7a4344877902b145a2f846d388df1ac2232457c8dd51bba) (q (ReplayFast.packedGroup 6 0x39d457d8f411bae3a645f98f0b02220454819863f203a40ec8778fb51bc218dc8758b350c9a359c74e503b9af640ea7a0c1251d422b1c73a863d1d763aac8608ba90c7e3d0420d8d7b202a18da57dc1251d863aec7559049197a392457d90c117de303c053841b0c7e334c32b8ce50c9a35d465c861d1ae134060928ebd1d4233f46808cbd0c7a31d48688afb08362b1a680cbdb1d7a33f40928ebb20923bbc6804dfd9bfa3a62680c63d179234045d48f410c6d2f6e5ed8d469af73ccc75a813301bd2f6e31e90d1086e2bea5b6d01d0cad351e3268d4721822c7c0928b6d1d863aac75d90490c7e407432b90570c3a332a6a3cf8d0c7941268248ebd19fa3af4824902b0c82351c6d58fdb163e1924140828b050e2ec457c864b1d7637e45ed8d7b203a3fa46488db519ca39d47488fd11a453fa67f4828b1372412481589071192213c3208f711bd2311443f8ae911ae0a041438c9b1082215c43b910111aa394c63f8dab1d7a2be46bd901d11be33ac79c8de50f5e18fc6d78cef189e23447348e611ede342c4d98e37130633a46a38b1f1fb619245d88ea11d76192c5ed8c3f19e233cc7258c1f131a29bc7118ea516363be411682331e8a33747488a2d1b6642dc73a8bdd1c7a30947648e6b17be311c71c8d17135e31646f98e45153a330c7f08a33145e38ca6bdcd4720923af46d58b1f1fb619247f48bb11d423aec145864b17b630fc8158907119233c442786411ee237a4622887f15d2235c6798281050e326c420885710ee440446a8e5318fe392c3d789b9183e26346bd8e231d4a2c6c77c82331e8a33745168db3216e2f746cb8871189e23447008e671e7239846f28f6f1a16260c4d98e37196618fc46f8daf1d2239ac73a90a51d92345c54e4cb3a0923af46a38fdb0c92307c145864b1b562c7c5d88ebb17b630fc58d8cdd0c6e3a947a28db3050e0a0481586411aea32cc5af8e751a463e546fd4d7b9a8e412475e8dab163e3f6c3248bb11d760a2c3258bdb187e307c1438281205619043268d7b0c7a35d46728d231cea3f4473c8e7716be42126bdd0492056351c75e8bb11b562be458f8fdb0c920a2c3258bdb0c820a041438c911bf23aec6da8ce51cea3a447e88d229b6b18fc6da8d7b088e18f261fcdab1b3230fc7f68e9097b7029c5ed8d129fd30a2c824902b120e2324678884f0c823dc46f48c451fd22c1c46b8cf310ea3af46a38fdb0c9219345e08dab163e2d3432589b91e923cec2788f5b178e30845958bcb172e210442b910111aa394c63f8e4b1902424c84190a91a463a645168a9d1a4e3b0479090a51f0e36642c2857f1d4a2eec3d78fa9177a3c7471a88d11caa32b457c904d1cd13e1e32b86490a4e2e5c32684f11192213c8178cdd024a18dc85b90dd0f5e3fac7c38e751966237a790cd471b563c8486b4c819d7a36ac5d88eba98432d3475e8d471fb61924326864b09e23d247ad8dab205619046748c211902195c5b082051df2420c7b58fa496573af43258dab21ae2cac5d88eba965736ac6a38ebd163e415c8548cc316560a1c7f250d78c7e40ac86b86409eb7192c57f8f5aa1af18f47c690c0a09340b482490d70cae2d346a3863d21de19347f8863f1a3a2ea45e48c3918ae40bc60f8fdb0c91347632690d70cae18f48248d47169a3474639828b0c963a0c7ed86489fe3435c32b863d209219347f890d11a8e2d34860903317923474145864b1d063f6c32450d7a1ae3fc431f863d21a240cc145864b21822f248248d47169a3d1c6fc8e8b175e3a0c7ed86489e8f18f486b863f1fe2430457c8bc91b55435e31e90ef1fe243446a38e0d1792435c7e74e0d98723832824c64d051610f47f88d47169a412420e863d0c96434469190091e8e40843248b4f1a4e2e9c6e78ba90c7e121423f8bc91ff630e470c8b0309de2d5c8568b711d654126092863d1fe2434464e90490c7e10748194ff1a05619026a3ccbd1a8e430481586409a8f351c7f8863d21a22d6465e863f1e7e30e457d8ec517ce327420f8b469fe33fc481586409fe319346a3858b197a3fc42949079170236f431e90d1083e2bea7f8cb59197a3fc4860863e9fe332f479f8bb71fe23e3a63ad0c118ea43fa6a3cd470516192a5ffcbff0c91351e5d8902b0c82351c65e82eb1e26430431f863d21a23ecc3268b111d76420c1408db7021e35d46cc90f319ca2d7c73a8e789a8f213c81586411ee237a46228cbd1f66241c5ac82f1153a23246788b1105d621fc1408cfd17622be45748c9b1d76235c420863d218233cc42b90d11ef218fc47088772202348c5b08d471aea407467688d51842429463f8ceb1c963ce46f28b5f0c6e426c8258a2d0f5e33bc5de8c4f1e3a23447348e611ede260c7fe8e3f1cca37dc72088691eda120c2028e8c96bf2d7c5b08bb10502377c051864901ca339460f8d651b3239d473d8b7f1d1d2d661758cbd16ba2d645ad909917622ff481586411f663aec145864b15fe42bc8418e990c922fcc84d8bdb21212ff65fe828b0c952ff63268b5d197a2d6c5ac90af0c922ff42c58f2c97fb2ec45fe852f21320b8c1758cbd0516411481b8cfd0c9639c47d684bd20f2324436d8657181e195c84c8bcd1baa37746388f291d3243346be4bfd96222ff4296864916ce0a0414590371ad93cb6588828b050240dc6b6ccbd2056) (ReplayFast.packedGroup 6 0x36ac8688e149d4f18dc3258ea7172b2e5431c4ea79d4e190475e863d0caa34fc5d8863921a240fc7ed90690c92359486d864d20ca3a4c65e863f16da3aaa753c6390c7a195475e8f691d4e18fc6d58ca31a7e2ec486890a91dae3c1c5628b4d1fb6192464a8ad51b8a2e346c54ad59fb62b5265ec61d0ca93f6e5ca86550c9a3a4c7ed8cbd159243047b4864095932e543268bfb0cae376432a8e930c7e2b247994c0f8c7a43446074fdb9fb62e546ec864c972b2e548158640972b2e5432490531f6614cc762863d1792430483c86db1f9e195a7d9c5890c992e5631e8b951f6618da5cad053172a18f45e483f917513ece75e864d20a62f248688fb32092327474f8621181e195a824cfb320a62f248688ec5209233f42c58d2f18ea188478b90c120f2195c86c8c9120de3edc607904f1ef13ece8298bc91f65414e6d590531d862ec475d50539d8a414c32b863d1dde383431f8ba71d322c7c82480a717620442777cec51d323bbc58f8ec320923674324864d17622b140888115204218dc0528c771ec637f2829cec51d323bbc7619049163e414c3258d59158a18da6acd0191bf9414e7628ec320a618743264e998c7a434474c8d590866340274cce9921a23b0c8248d011bae120c2188e8c9d3318f48688e991dae18f48688d01085e120c7c68e8c963f3b0c58f8bf31996334c74c8bb11d75332e7618b1f17e62ec475d8e991d863b14824861319953b16762902d0c7a43447618cbd1f662ec46808ebb086230bc7464ec5a05a3b145ed863f15f2195c79f863d21a239246208ec30c9a32f47d9902b20922ec48108ebb21ba42f45a48d2d0c9235947798d811d1e3fac8578bb70c963f0431b8f4d096a411470e80a7013a3a3470990d9022a31dc07e8585177235d47df8f811d0e346458290669c3b18dc08b8e1d219631da696cbb11f6634b42418e8d014e045c07e90809a5b2ec46968d591a46334c5f98111165a3e9c59d8d5d17e940b6762902d19f93b167628c13197a31d417690c10c7e19342c5862120f2195c648901d20fe3ab2762c63d21a232f476290d9218218fc79f864d20923e3c63a858b0c423af483c86570c52324480e8c291ae232c469e90d320e23a027c7c63d197a430431f8f3f21a23e3c7628c6d0c6e30e457c8ac71aca19246978be7193a348c2418bb120412f9e65e90c10c7e30e45f34ac78c7a32f4860863f0c9a195c3108c3917522f9c868841f158d304e31e8cbd218218fc6098c6d0c6e412461c8be71e562b1257cd01d18723b0c57c4d019762408631e90d120423b0c7558df91d7634047b88de910d241248818cbd119239245ed8cf1182618fc470884f1e7e40746d68c450c9a195c4838b07217a32fc46b8afb1da23b7c676844f18fe392c5f78cd3165e3ad4200843b0b52357c3258b6f0c921934755901d1e7e37e45ff8d7b1cea3a525b7c5a919a63aac6fc8ebb068235942bf8b6f1fd634c47e384b50b7a39da75acc131e7e3aec7b8863701463ad43248d651d9a18dc0518eb5131a1924755901d0cae19346cc8f451f9a16a4278902e9f9b18dc0518eab203a195c434864b137600dc08d8fcd1e1a31745164fcd8c9600dc051902f1f9a2b6483a8e871ae243a46724f0d9d423c3431b80a3109e37a477e884110ae311443a8eab1db6407456d8fef20162a7459a90a51aea2ee407390b701e2008c6cb8cab1ebe3c746f14befa0923b0c75d90d117dd3ad675a8f00a20741247618ebb2042434488186570c9a415c82a5103a1a23aac6fc8ebb203a440c31f8447174e3b4421c8ec0a0433b0c7558df91d7641247779021203a440c31f8bdb0c7a111c5d38ed11e163b067608e98a04318f481090491d863d9c669861319953d9e8108f671d863aac7508ebb1dde195c60686491c163e7c6489049217a3a6476b8bf30222193476c8d6719953b667618eab1bf219341048e811db240dc5c44e0b9d863e7c64890491d763bbc32b90bd1d5637e4705909d19a6402474c864d1e163b645b48ba8981b3b0c6068fd115ea2c3a7b3d02120923b0c75d8eef0cae42f47558df91d4240ac7688edf088e18fc7b386491fa236045634f679d863f6a810c63d1d863aac6fc90491d763bbc32b90bd15f632f4326902117523c2c7b38bef0c9632d457f8e091db22ddc6c65021a04219247618bdb0c7e32f47558f3302662ccc7d050218c7a3b0c7558df920923aec7778657217a2f6c31f8dad1dbe3cfc57d8ea11fa240846c08ac6a17b3b0c85e8f3d19a63a647858f851dad2f6e65e90c095f73b0c65e90c10c7a18fc6d68b489a03340477781251d863aac6fc8ebb20922bec31e8bdb197a430431f8f3f203a36b432b8ef31e7a2d2476f8d650c9219346f08ed916e637ec5b28bee9bc332447994ef3a092334c5f74bdb8c7a2f6c6808eef15f63bcc0928ec31d5637e475d8ea1209237845878cd31e5631441048e991dae044408a8637206e19347858dfb1fa243ac5d38b730c922cd431f8b031a963d92587cdf92092382c1808649190e05547e88ede9bfb332c8298cd31bf92bee6808bdb15f53cf664385f31ae12dbe6ac84851d29384e31b8bf31c2635645b78f3d1bae3e147f54d819d763a847558e751af619241a086371b022b140518f2b1e0e03746728ccb1ae22c3c59a8d7495f718f476181251d563aec7509049158e))) (q (ReplayFast.packedGroup 2 0x2fec31c4eed972a36ac7768e151d7a2ec47508c9d1d5637e4815864116c241a431c8fdb1cf93bb6776863c96c318f45b08b6316ba190466b8bd71692410c64386051a3e1952815cebd20563da432a4bfb97f6303c32b4e158c7a192c70a8ea71fee40645ca86549c2b2ec464e8ebd0c7a2e5432a8ea10c72) (q (ReplayFast.packedGroup 1 0x3af46ec864c9d7b18f475e8bb11b563a847558c9d205619047768b950caa19345fd85cb0c72434483490651f7a18fa5fdc64d172a3af45d88dab1d56) (ReplayFast.packedGroup 0 0x172a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20000000000000000110000000000000000010002000000001010220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000110000000000000000010002000000001010220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x20000000000000000110000000000000000010002000000001010220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 60, 97, 112, 184, 188, 257] 0x20000000000000000110000000000000000010002000000001010220001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
