import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x117e2826c)) (leaf 0x1d62b45582b)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x720c414827) (leaf 0x1e234464851)) (.fork (leaf 0x14a23444885) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d21e438869) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d2394718a5)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13d84a)) (leaf 0x1171b3)) (.fork (leaf 0x1be1842f81f) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a626c4b893) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1528f4)) (leaf 0x1d2344648c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1181ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13a8c4)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1962ac4788b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b8e6)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1c43782f) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a454869)) (.fork (leaf 0x1822844f89d) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1c61ac31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x116a2b)) (.fork (leaf 0x16e25c49817) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2b9)) (leaf 0x1ba3346588d)) (.fork (leaf 0x10117b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 29 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(start h 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x11e635270)) (leaf 0x15a2944682d)) (.fork (leaf 0xf21642b849) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35469895)) (.fork (leaf 0x13222442809) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1488e0)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43584d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ba2744681d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x133e6027c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742c851) (leaf 0x70060))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1568fc)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1f21e43b859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10714b) (leaf 0x1e23a458871)) (.fork (leaf 0x16a2b452825) (leaf 0x108609264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12964b494)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23644c859)) (.fork (leaf 0x10f18d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16bed029c)) (leaf 0x1aa33462885)) (.fork (leaf 0x1e21c436831) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c230450891) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1438d6)) (leaf 0x1f22e45a839)) (.fork (leaf 0xde19c31827) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c234450861)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622a444829) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 34 5 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11b62f26e)) (leaf 0x1622b4558a5)) (.fork (leaf 0xbe15c29847) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1b635469853)) (.fork (leaf 0x12e23c43883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1478de)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3184b) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2844e895) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x130e5a4b2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10aa13) (leaf 0x5a034))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16a25449885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1816fb2a8)) (leaf 0x1d2364688c9)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x119802))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x126e4648a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe16c2981b) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13a2344280d) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x165ec4298)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc34851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e891) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13f6774ec)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea19431845) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746c861)) (.fork (leaf 0x1b22844c897) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 36 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 33 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(inc h 51 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x139842)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642a819) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15aeae55a)) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x13666527e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13225c49817) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x18c711620)) (leaf 0x1b63346584b)) (.fork (leaf 0xf21a42c839) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x12c651278)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1706d95b0)) (leaf 0x1ce32463847)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629c528a3) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x148e8a288)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd219c24829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ce39471863)) (.fork (leaf 0x13a26c4581b) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0x1021c430841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c879)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 38 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1378be)) (leaf 0x1762ac4582b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xd20e414825) (leaf 0x10e1d1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x14fe9828c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x12fe584ae)) (leaf 0x1ea2d452895)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x4c018))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1538f6)) (leaf 0x1b232462889)) (.fork (leaf 0x10c175) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x104e02262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x125643274)) (leaf 0x1e2304588af)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14c868)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x108a0f) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422744c891) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13be704de)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219431825) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1422644b895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x63e)) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1622a4538a5) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 52] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 45 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 36 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(finish h)⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x11f637270)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21842c855) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1576a754c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43284d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x134e6227c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c21842c851) (leaf 0x7f07e))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1181dd)) (.fork (leaf 0x1aa2d44a885) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xb4561234))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x12a64d498)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23644c859)) (.fork (leaf 0x19e23c4380f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14f8ee)) (leaf 0x19e32463847)) (.fork (leaf 0x1e220438831) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x10e1a1) (leaf 0xfddf425e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x146685286)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21a433849) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400708de1b836050060)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021fc30841) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(inc h 31 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 47 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 34 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1388c0)) (leaf 0x1622b45282d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1121fb))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19226444887) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x153ea053e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13e8cc)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2c851) (leaf 0x43))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2644a815) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1558fa)) (leaf 0x1d232444849)) (.fork (leaf 0x101177) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x16a2a452825) (leaf 0x106e0640a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x128649490)) (leaf 0x1822c454891)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c236464899)) (.fork (leaf 0x15a2744680d) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x168eca29a)) (leaf 0x19a32462885)) (.fork (leaf 0xe21b434851) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1822844c891) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x141e7c284)) (leaf 0x1722d454899)) (.fork (leaf 0xde1a433863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c237450861)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x112a23)) (.fork (leaf 0x1622a452829) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 46 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 34 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12263d272)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf21842c819) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c4688b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15deb4294)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1de1c43786b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ae2644b887) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x18ff1862e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b886))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1ce2a453887) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12d653278)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfe1842f84f) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x151872)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x19214424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1458da)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xf21a432829) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ce38c51863)) (.fork (leaf 0x17627c4d81b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0x14621441803) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 32 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118e2a26c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xea15429845) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xd20e414827) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x3105209411822042804) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21c434849) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744d895) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x12f65727a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be1fc2f857) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17aeee2a4)) (leaf 0x1d232463889)) (.fork (leaf 0x108175) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x124e42274)) (leaf 0x1822c4578ad)) (.fork (leaf 0x109159) (leaf 0x1fe3ec6f87f))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a23445885) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x161ebc296)) (leaf 0x20230458841)) (.fork (leaf 0x1de1c43784f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f899) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1a432863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x16e25c43817) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2bd)) (leaf 0x1da344668c5)) (.fork (leaf 0x104a07) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 52] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 50 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(start h 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x11ee36270)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf21642b819) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15222442809) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x156ea6290)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x13466127c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c21842e851) (leaf 0xf3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x13a25442815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x188f0a2ac)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f21e43a869) (leaf 0x11a884))) (.fork (.fork (leaf 0xda14426845) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ca2d452885) (leaf 0x108e0a412)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x129e4c496)) (leaf 0x1121b1)) (.fork (leaf 0x1ba1842e81d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f236464859)) (.fork (leaf 0x13e23c4580f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x16ced229c)) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c434851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x145683286)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xce18c23827) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc38841) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 31 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 34 6 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x11c63126e)) (leaf 0x1622b45288d)) (.fork (leaf 0xae14c23817) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c69853)) (.fork (leaf 0x18e29c47887) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15369f28e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61bc35863) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13165b4b4)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2e851) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16a2744c895) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x181efc5f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x16a2a452885) (leaf 0x106605408)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13b8c6)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf616c2981b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2344280d) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14d8ea)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c437851) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1428d4)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xca18c22825) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c2374688a1)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xa213424811) (leaf 0x10d1f7)) (.fork (leaf 0x1622a452889) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 59 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x12163b272)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc216424819) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69897)) (.fork (leaf 0x115189) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14a864)) (leaf 0x1822fc588a1)) (.fork (leaf 0xfe1c43786b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d2394648a9)) (.fork (leaf 0x1be2844f88f) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x158900)) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e434839) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12ce52278)) (leaf 0x1762d459833)) (.fork (leaf 0xfe1842f857) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a22844888f) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1736df2a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x149e8c288)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe21a432849) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1762744d81b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x14622c42883) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 32 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x11a62d26e)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xd20e418829) (leaf 0x1181d1)) (.fork (leaf 0x14e23c44887) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x150e9a28c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10c169) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1306594b0)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x54028))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e6f52a6)) (leaf 0x1d232462849)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x105603404)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x126645274)) (leaf 0x1622b454891)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23846c8d5)) (.fork (leaf 0x15a27446885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x164ec2298)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc36851) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13e6754e8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xda19431845) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c68861)) (.fork (leaf 0x1b22644b895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3346288d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11c888))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 52] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 45 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 36 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 51 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 40 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x11fe38270)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xf21642a849) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x157ea854e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21b42682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13f84e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x380400610bc16028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3846f8db)) (.fork (leaf 0x10f195) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x18bf102ae)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f22043c859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15229c51827) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13c8c8)) (leaf 0x16e2d459893)) (.fork (leaf 0x10315d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1141d9)) (.fork (leaf 0x1622444788d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x16fed85ae)) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1141a1) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1448d8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1762744d893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e438841) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d45c879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(inc h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 47 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 54 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x11de34270)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21842c857) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235469895)) (.fork (leaf 0x15226444885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c817) (leaf 0x1546a1540)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xd618c2582b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13365f27c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xc217c28821) (leaf 0x64048))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a885) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1857032aa)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2b452885) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x128e4a492)) (leaf 0x1822c454831)) (.fork (leaf 0xc21742a84d) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23846c899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14e86c)) (leaf 0x1ca32462845)) (.fork (leaf 0x1e22043886d) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1c230450899) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x142e7e284)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x202384688a1)) (.fork (leaf 0x1b22844c819) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f7)) (.fork (leaf 0x1d22a452829) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 76] (by decide)),(prev h 46 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 60 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x12363f272)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623c45883) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb6294)) (leaf 0x2023045f841)) (.fork (leaf 0x1de1c437867) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1408d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x108139) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x16e2644b817) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2b5)) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e29c51827) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12de54278)) (leaf 0x10f1b3)) (.fork (leaf 0xfe1842f81f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a625449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1776e72a2)) (leaf 0x1d2324638c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1c629c51883) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x14c69128a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21c434849) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17626c4581b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c234464891)) (.fork (leaf 0x111183) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d62b45588b) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(start h 2 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 44 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11862926c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xba15429815) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x720a413809) (leaf 0x1e238468851)) (.fork (leaf 0x18a25444885) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14685c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a424829) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11519b) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13d8ca)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a6ed2a4)) (leaf 0x1b232463889)) (.fork (leaf 0x102175) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x124641274)) (leaf 0x1622bc568a9)) (.fork (leaf 0x104159) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1616bb296)) (leaf 0x1822c450841)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1822844f899) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xda1a432863) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x16e27c4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2bb)) (leaf 0x1da3346588d)) (.fork (leaf 0x102a03) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 29 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x11e635468)) (leaf 0x1da2b45282d)) (.fork (leaf 0xb215c24819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444885) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1566a5290)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x133e604be)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc21742c821) (leaf 0x73))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16a2744a885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1887092ac)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f21e43b839) (leaf 0x11a804))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023c458871)) (.fork (leaf 0x15a29442825) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x129e4c276)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f236464899)) (.fork (leaf 0x11718d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x16c6d129c)) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a428831) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c230450821) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x144e82286)) (leaf 0x1822e454899)) (.fork (leaf 0xee19c31827) (leaf 0x420740c815))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021fc38861) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023e47b879)) (.fork (leaf 0x1d22c454829) (leaf 0x112e1e26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(prev h 31 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 61 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 34 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11be3026e)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xbe15c29817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1aa34c49853)) (.fork (leaf 0x14e25c47887) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744a81d) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13165b27a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15f) (leaf 0x5b036))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a885) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x181efc2a8)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x119882))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4748d1)) (.fork (leaf 0x15a2a452825) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13b846)) (leaf 0x1822c456891)) (.fork (leaf 0xb614c2581b) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235464899)) (.fork (leaf 0x19a2b446885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x14d86a)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21bc28831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c23045089d) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x142854)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b819) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3344684d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1d22a453829) (leaf 0x10f617268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 30 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x120e3a272)) (leaf 0x1622bc5588f)) (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x113189) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15b6af55c)) (leaf 0x118a2f)) (.fork (leaf 0xda1942682d) (leaf 0x1021e430859))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x136e6627e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x158880)) (leaf 0x1d63346588b)) (.fork (leaf 0x1f21e434859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e2a453887) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12c6514a0)) (leaf 0x1762d459893)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1622844888f) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1508f0)) (leaf 0x19231c43847)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1005f925e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x14968b288)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21c434865) (leaf 0x14226410819))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x14621c42883) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 32 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 48 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 35 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119e2c26e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1520e414825) (leaf 0x1101d1)) (.fork (leaf 0x12e23c44887) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x15069928c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x13065927a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17def42a6)) (leaf 0x1d232462889)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16a29451885) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x125e44274)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14c8e8)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21bc36869) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844e899) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13de744e6)) (leaf 0x1722dc54899)) (.fork (leaf 0xea1b432863) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 30 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 84] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 45 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x11f63746c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc21642a819) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x19226444809) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x157ea8290)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21b43282d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf55e33c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x134e624c2)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x380400610b816028020) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1578fe)) (leaf 0x19e3346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15229c51887) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13c848)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16fed829e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e21c428831) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1101a1) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x144858)) (leaf 0x1f22e44c839)) (.fork (leaf 0xe21a433829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e438861) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023e47a879)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 31 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11d633270)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b849) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444887) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1546a128e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf61ac3184b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x132e5e27c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2c821) (leaf 0xc3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2644a885) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x106a0b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1e23b458871)) (.fork (leaf 0x1ca2a452885) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x128e4a276)) (leaf 0x1e2304588a9)) (.fork (leaf 0xba16c2681d) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c236464859)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1696cb29a)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c436851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844c891) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14267d284)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31847) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c236450861)) (.fork (leaf 0x1b22844c889) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f7)) (.fork (leaf 0x1d22a452889) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 31 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x122e3e272)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c4688b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x15e6b5294)) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1c437867) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x140850)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1c619431823) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2b3)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ce2a453827) (leaf 0x10be10266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12d6534a4)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a626c4a893) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x176ee62a2)) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21d432855) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14be9028a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219424829) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c51863)) (.fork (leaf 0x17626c4981b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e2384688c9)) (.fork (leaf 0x3043085109211421842083) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762b45582b) (leaf 0x11662526c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 32 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(start h 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 35 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 44 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13783e)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xaa14c22815) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x720c414825) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3105208c11021441004) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x14f69728c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21a424829) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d88d) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x12fe5827a)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x42004))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x153876)) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a175) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15229451885) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x124e42482)) (leaf 0x1822c4578a9)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64899)) (.fork (leaf 0x15a2744688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1626bd296)) (leaf 0x20230450841)) (.fork (leaf 0x1de1c43782f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1c23045089f) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13be70280)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431845) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2bf)) (leaf 0x1ba3446688d)) (.fork (leaf 0x1fe2043f83f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 28] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 33 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 50 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11ee3646a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec768dd))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a44c889) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1576a7290)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1346614c0)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e821) (leaf 0x7e07c))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x10f1dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x188f0a612)) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12a64d276)) (leaf 0x1131b1)) (.fork (leaf 0xba1542681d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23244c859)) (.fork (leaf 0x19e23c4580f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14f86e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021c428831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x145e84286)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21c434867) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3605009912c25044018) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043f871) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x11361f43c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 31 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x138840)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xee15c29817) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae34c49853)) (.fork (leaf 0x15222443885) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x153ea028e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xde1ac3184b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13e84c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x60040))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x15587a)) (leaf 0x1d234464849)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b474871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x128649276)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1686c929a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c437831) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e821) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x14167b284)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237468861)) (.fork (leaf 0x1b22844c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1101f7)) (.fork (leaf 0x1d22c4548a5) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 52 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x121e3c272)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x10612b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13623c4688b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x14a8e4)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x17e27c4d88f) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e2644b887) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x18ff182b0)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e42c839) (leaf 0x11b806))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a453827) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12ce524a2)) (leaf 0x16a2cc51893)) (.fork (leaf 0x1be1842f857) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a22c44888f) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x173ee02a0)) (leaf 0x1ce35c63887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14585a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21a432829) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62744d81b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c234466851)) (.fork (leaf 0x12621441803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2ac5182b) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 32 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 63 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 35 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11ae2e26e)) (leaf 0x1131ab)) (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x1520e418829) (leaf 0x1ae35469853)) (.fork (leaf 0x18e23c44887) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x14785e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1b435863) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422744a88d) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x130e5a27a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10815f) (leaf 0x5602c))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x154878)) (leaf 0x19231444849)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23bc768d1)) (.fork (leaf 0x15a2a452885) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x126e46274)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646a899)) (.fork (leaf 0x19a27446885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1656c3298)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21bc36831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1422744c821) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13ee764ea)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda19431825) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1da3346288d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c4548a7) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 51 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 40 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11fe3846e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215424819) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x3103205409011221842008) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15a6ad558)) (leaf 0x1101bf)) (.fork (leaf 0x1da1c43684d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0xf5de43c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x13f8ce)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x380400610bc17028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1c237c6d85f)) (.fork (leaf 0x16e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x18c7112ae)) (leaf 0x1b63346588b)) (.fork (leaf 0x1f22043c839) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x12be50278)) (leaf 0x16e2d459833)) (.fork (leaf 0x10915d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22444788d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1706d929e)) (leaf 0x1ae32463847)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a1) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x148689288)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21a433829) (leaf 0x820e410819))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a26c4981b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e430841) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e45c879)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 48 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x11de34466)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc21642b819) (leaf 0x1181fb))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba354698c5)) (.fork (leaf 0x19226444885) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x148860)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13365f4bc)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c21842f821) (leaf 0x6604c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746689d)) (.fork (leaf 0x13225442815) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15687c)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x10614b) (leaf 0x1e23a468871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x132834)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x12964b276)) (leaf 0x1e230458831)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23846c859)) (.fork (leaf 0x10e18d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14e8ec)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436851) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844c821) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x143856)) (leaf 0x1722d44c839)) (.fork (leaf 0xde19c31847) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20238468861)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3c861) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1d22c454889) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(prev h 31 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x13a844)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c4788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14b866)) (leaf 0x1822e4588a1)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021e438869))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a464869)) (.fork (leaf 0x14227c4e899) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x139e6c280)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c619c31823) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10b139) (leaf 0x10d1df)) (.fork (leaf 0x1ae2644b817) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2b7)) (leaf 0x1da334658c5)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x10c611420)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12de544a6)) (leaf 0x1111b3)) (.fork (leaf 0x1be1fc3085f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a62cc4a893) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x152874)) (leaf 0x19231c62889)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19216428849) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x14ce9228a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xf21c434829) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x10113f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c234464851)) (.fork (leaf 0x12a23444885) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2ac4582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 39 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(start h 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 44 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84675882119d66084674d82119d3a084610882319c8208c67308231843608c6749822b9d0208ae67c8e82843739a473c42119d3a084674d82119c6e08466738e388053071c014c0291c8d071e0e38211845a38c20e3c1c70423089c71041c78222071e0e38e10803b036400e411181b204460888dfe81b30364108c1cb1bd5036606c8211804e084610582119baa08466eb82119b9608466e682119b7a08466d482119b4608466608da4803b0074108c1110423071c108c029042308b4108c22704233a64108ce69042339e4108ce9704233a0c108ce81042337fc108ce1104233884108ce310423391c108ce6104233904108ce43042338dc108ce39042338bc108ce1f0423383c108cdfd042337d4108cdf70423056c108c70b191500a60148211845a38ca014c0290423089c7114029838e00a60148e12838f04440e3c2311c05044608881c7839637b2088c0d9022308ac6ed40d9804e036610d8dbe804f36dc013c1c71b71007600e80279cfa39a200ec027003b08c400ec029003b08b400ec227003b072c00ec21b003b398c00ece65003b393400ece4f003b036400ecded003b380c00ece13003b388c00ece33003b391400ece47003b38dc00ece31003b388400ece11003b37fc00ecdeb003b0074088cdbf02233754088cdcb02230444644401d9b6e007600e8db881b308ac06cc21b01b3376406ccddb01b3373406ccdbf01b303646dc40278422009e1168027844e009e01480278462009e0e580278456009e10d80278416009e72480279c96009e71b80279c66009e71180279c26009e70080279c06009e6fa80279bda009e6ec80279bb6009e6e580279b82009e013823b9b4636a2118c1cb046308c46f741cb9bc6072e0e58de4842308b4108c2111c6908b6713822d800638a2108c2270423084471242279c2e089e0ee8e18842300a4108c2111c2900a611f8029846200a670280299c0e00a66fa80299bde00a66f1802980523792108c211044f08fc7044211844e08461088df2844f08b4113c2271bc108b611d822d845a372211dc243047708ec6da4243a38e090e8e28da0847f084411fc2311be1084611382118422377a113c22d044f089c6e3422d847608b61168db28477471411dd1c31b3d08c6108823184563772108c227042308446e24227845a089e1138db0845b470c116d1c11b3908ae108822b8436370a108c227042308446d74227a382089e8df8d9a8437084410dc20b1b5908468df8211a37a3662105d1bd041746ec6cb4203840645f2102d17b0407328c8bc400b801640f20fac00b207507ce005903883e3002c81b41ed801640d20f5d0330017326481840098012002e69e800a83d300240f4cd3b0015001e00480079a72002a002c005000f34c400341e7800a079e697800683cb00140f2cd2d000d078e00481e39a02002a001c0050007338400340018002000e66e800283c300040f0ccdb0005077e00081df99b2000a0eec00103bb335c00141cb8002072e6678002838f00040e3ccc90005071665281c5993632d20e1cca30387326465941c1993607066528cb0837f32640dfcca3195d06f65ac800a83772d5c00541b996aa002a0dbcb4f001506d65a6800a83672d2c00541ad9692002a0d5cb1d001506a658d800a834f2c6400541a5962a002a0d1cb130015066e588800a83332c3c0054197960e002a0c9cb0300150646580800a831f2bf4005418d8016063657d80088317002c0c5caf900110626005818995ee00220c3c00b030f2bd400441858016061657980088307002c0c1caf10011060653f800682e329f4003416f94f6001a0b4ca79000d059653b800682c729cc003415f94e2001a0aeca3b000d056651b800682a328cc003414f9462001a0a5ca2f000d05265168006828f28a4003413f944a001a09bca23000d04d65108006825b2874003412b9436001a093c007024f28640024125800e049650a80048247001c091ca130009048600381219422001208fc007023f283c002411d9082000a08dc781001504663bf800a821b1df4005410b8ef6002a084c7790015041e3bb800a820b1dd400541038ee6002a080c771001503e6343800681eb1a0400340f18cfe001a073c67b000d039633c800681b3182c00140d58a3a0022068c5190011033e28a8008819b144c00440cb89c60022064c4e10011031e26f8008818b137400440c389b6002205fc4d9001102f626a80088177134c00440b989a2002205bc4cb001102d626480088167131400440b1801202c625c800a815f1154002409d88a6001204dc451000902662258004812f11240024095888e0012048c4170009023620a80048117104c0024089881e0012043c40b00090216202800481071004002408187fe001203fc3fb000901f6002807d87ea001a03dc00500f70fcc0034079800a01e61f6800680e30efc000406b877a0002034c3bb0001017e138800080bb09b4000405b84d6000202cc1c70011014e0e1800880a306fc004404d837a0022025c1b9001101260c78000808f06240004045830e0002021c0cd000901060658004807f0324002403d817e000201dc087000100d60428000805b0204000402b80fe0002014c07d000100960268000803b012c00040198092000200bc0470001005602280008027010c0004011807e0002007c03b0001) (ReplayFast.packedGroup 6 0x1c26b44198ec604ba20bc53b082f14d40e14415922a253a209c9091929104634784118d4e0702207cb3d081f2cfc207cc8d081f0a04109440d9546329a205c58d08150e3e1c78c9c8817079c205c47508310ad615a840b992e102e46b8c90880f325c203c753080f320c4a4440593da2b8a1c5cc9d07170e2c202cd23071d100e1c58c9c880310bc200c423037d0ffe488894e87fb10d464e43fb86aa0fee5f983fb83320fee59681c487f3325c1fccc6907ef24744a740899952022604380898112175a128cc7504a10fd64158c8e83ef1edc0fbc1f719250fce54283f3951e07021f8d0f707e3001487c43ef8f0e1fba1f6cbb91921087e402821e819f174c067c0cf0bad0fae0d681c487d316ac1f4cb4117e50f8e65383e395220f765bc8c2c87b72acc0e0428385060f6e42e8c8c8797315465443c999220f1e4348892878b05d41e2c0a1190d0ed65fb83b59b1a2fca1d3c86911250616172818585c606161738185874e06161da8184875f29441d7ca450381019603283af8c4a321a1d5ca41075d06160c283ab99520eae62e83ab97560eae64983ab977e0eae1d58c88876b0e9c1dac2e7076b0b8c1dac2e5076b0ed41e2c2b319110ebe65483af98ba0ebe52683ae87872dec1e1c52f193d033606683c381a215d21dfc575077f34a42b743bd81ca07021dacca9076b31741dacbab076b324c1dacbbf076b2fe41dacbfb076b0efc1dac3b5077b32341dec2af19110ed665483b598ba0ed664983b5977e0ed662b83b597560ed61de83b5835a0ed21e0caad03810efe64983bf977e0efe5d583bf98ba0efe60083bf875632221dec369077b2ca40e243bb86d20ee63da81c4876f1b0445a43b599520ed661b83b5958631521d7c1c1075f2ab41d7cc0318a90eae15783ab85660eae64683ab97f60eae1b483a996520ea659981c4874f23541d3c8c3074f325c1d3c2e319250e9617183a585e209aa1d1c2810ad90e7e5e4839f97820e7e649839f8b2a32a21cec9ed193d0e6e3cf839b8f1207121cccca707332eac61a4395986a329a1c9c79107271e0c0e241db991e076e0ed825c87231d4c1c8cc890723322c1c8c0a30723036c0ba438d991e0e361328385843a0e1611181c2870332a41c0cca7070330041c0cc630703315c1c0c1ad18690df664a837d981a0df637f890886f7322c1bdca9706f72a441bdc17906e702ac64f43718bb232a210fc80b043f087c1b8c1c506df07a40e1436b8bae32a21b4cc9306d31ea41b4c86b116d09b664b826d84da25221b3c949192d0d565fc83559b0a2fda1a9d1b72391000600090b886a3000485b434f800242d21a6c00121650d2e00090b0838f071c7b9433b838e3dc2197c1c71edd0cb60e38f6c8647071c7b54321838e3da200ec01d1df9043e0878ee88637043c7734319821e3b9218bc10f1dc50c460878ee083bf077c760430f83be3afa185c1df1d790c260ef8eba8607077c75c402980523aba17dc0291d5904460888e9085eb044474740d981b23962179c0d91cad038e0718e3c85a3038c71d422d845a38b2164c22d1c55089e1138e1c858f089c70d40ad815a3832054c0a91bf50b160548df88397072c6f442c38396379a013c0271b790b060138dba8417082c6d542bd841636a215dd1bb1b290ac66528c10855732945e942a7994a21ea151cca30b7d0a7e65185968523328c2bf427f99320e6213dcc9906d109d664c835084e732641a6401f9932007a138cae304e32b94138c13504e336040e0426f990e09be017826f996e00c2136c1a1191109ae4a78c96807300e46434269992209663c6888a84af235412acbab17f5094e6518253975a1602128cbab17e5091664a82458de60916606890484871eb4121c7bb038908fe64f823b866e0e1a10dcca704372a54616421184fa09720f0c53903c314f40e14001a15a000600090ae838f3d940e3c1e11ecd00a608880299d2a00a6014821a82ab03f40aac0ff02ab324c0aac1bf02ab1b1c0aac1e50381044606c811182aa0442014c155005300a473040d981c6036606c8e3e82ab03640aac1c71c85038e71b80e39c72037e06f80e39916038e35280e39912038e0718c8681bf037c64441119cba044673a8e6881b30364088c22d1c5d036606c8111844e387a06cc0ad01b3044470740ad815202b606c8dfc815337d4054cdf7014b0294054cc8b01531944054c6590153321c054c0a9191d029605280ad815a055664381558caa323a00ec10f003b0074775410f9dba043e0f18ede803b0074087c029021f071c087ced9021f3b14087ce69021f0554087ce79021f397c087ce61021f3934087ce41021f38dc087c10f191105560ef8155803a055606c8155822205561138155838e055611681559db2055673481559db6055676081558462055675681559d26055610881559bfa0556707815582aa08ee70f823b9c5e390a118cec704633b14118ce9b046333fc74e415581b205560888155844e055611681559d8e055676281559d26055674a81559d02055674181559cea055672e8155842205566fe81559c1e055670f81559c5e055671f81559c6e055671c815582aa08c63828c8a84233a0c108ce8104233b1c108cec5042337d4108cdf70423055c108c707191500760ef801d803a3b0a0efceb503bf077c75b401d803a08460e382118052)) (q (ReplayFast.packedGroup 6 0x17d42c8c5f319590b5626382d48a8b31842a2457d98ba15f22c7c7950b1f1e342c7cc870b1f323c2c7c0a103b516063ca8c868aff1e942bfc78b038915f6159857d854a15f6157857d992215f6649857d991a15f65df82548af732342bdc7e70af704043f24579991a15e659c857990b61f922b5c8a319251596648856591261596078888a8ac721a42b1c1851929157e644855f8f1a157e1578c8c8ab32fec2accbbf19511556052855581561c8a2a9cc910aa7236c22c426184c2323a2a8cb390aa32d042b6454f83d207122a6cb69193d152e3ca854b8f1a152e3cc854b990e152e647854b8142097a2a3c3b90fdd15165568ae684b30964648453d81e2104a17dc337193d0bae37682eb8de6070215ec2eb057b24ac6494231992608c60e28231877208c643c88b684172eac64841df9522077e63084d28397209c6474115991e04563f9882c821f05140df40a99cd239c200ec01d0053043c014cc890053077c014c0d90053038c014c22d0053089c014c0ad005302a4014c1cb0053009c014cdd10053372c014c029022b3b5408acec5022b0bcc08ac1151c99077e0ef820b8222082e7348e7083bf00a40efced703bf0c3c0efced503bf08c47544027804e077e10581df8576077e6c981df9b22077e15e81df9b46077e65d8da48053077c014c02905f70bd417dce8305f73a0417dc2fb0a7b3a6c29eccf91d390a3e29e828f991a0a3e7ba828f851e3dda29ec53d0a8b323c2a2cf770a8b21447ba453d9eea14f61418f768a73322429cc2b51fa10b9e29c82e7992a0b9e29e82e7992e0b9e80482e785ce401a29cc5390a8b32a42a2d0090a8b24a4803453da01214f617890068a73402429cc2ed200d11a6869846983ca4352206c40d08d3327c234cca708d32a44882440d881a11a66458469a20a11a62349102881b4414206c40d220514ce89a8533800e44da298d14b0a6313848a4452fa2a614be00491548a37329c28dd1970a37466428dc51b0a3b303c64a451ba332146e25b91968a3345fc28cd1810a332eb46534517a30e145e1cf9188899f3234267cb3d099d145620b83708a2740fc289c95b208114465d58bf88a1f1e343f240d781ae143e07084708a1b22d4649450b992a142e37d850b90e6104a253c4a7191d14263c68509904e1426425850990a20cc61988c968a0f0ab464944a79096129a277cc9509df24442774505800a070214ec86f053b0a746494501990e13ee0e684fb83b2105a27cc895192113c68d591ae89df21a4209445d88ba3242276cca709db2a7c26942f990d20be216bc2d7192913962728c9286c30d8465544e5992a139617784e5853a0b5a1e2c891078b224c1e2c0df078b352c1e240bf8ae202fe05f856c89c73bfc271c7b71e0111d6647847588ea0992270c50509c32cfc64e44df993e137e4ec84df9aea275a26ac1cb01510d8e81f836392ca41021add05306b741541adc35b06c70d8c65544d189aa134226ecbbf18b5136e12f84db9a26099a26cc0a509b302ac26844d798b232a2143cbbd17f10a0e14382838506325a26acc9f09ab35244ef44d39862329a268c9d9193d13166298ca885e30bc426244cf991a133e3c784cd8c461f92265cc33194d11d66478475998a0982238c47108eb11d40df44598f2a1162264c0a10993073412e44c78272131e0a081be85f3324c17cc91105f322f445b42f185e20be648b8c9485db0bb417cc2f9098f325c262c91f192505d605581748987329c261cc05098731741cc44c198f213065b58c2c897f2b9c25fc14715c512f61ab84bd8a9216120bcc915129905de645817782ee05e66718178875b0eb464f44bb992212ee468825886f72a541bd41f983f2070a25cc0d7097303840df44b7896e12e62de8ca8896f301c65344b5994e12d65ae8c3482ff05fc64544b394ca1232258cbbb04a912be14284af851612be64784ad8f1a3232255c28509570a2c255cc8f09573234253c78d104d128e43484a390de127616a8c948423323c108c1cf0421126e42a849b90b6126e42f849b991e126e6468497839e097224ac3370759123e525848f947e0702246cb3717e512260ba8c8a8903323c240c52d04b911fe64f847f96be11fe0dc89de88f31e2c0c5c871112d060e0c58183830611e62a1847988f232a212ac8db04a90e1e1c38c9c88f7322c23dc72908f735443954479971211e65c581c487731ea41dc447793f611de4ff856c88e7325c239cc8508e721544a44463990e118e327846392b2181222fc3d30ad9074e0e9845f8f32323222ec1cf08bb074c22ecc8708b31a8c44544578392115e10483bb882e15d21c1cc9307070eec45b437f86fe0e0e1c1856c88ab2eac22acc7317e5114e35184538f2a2252228ca65087f10fc64e444f991e113e599844f9652113e3ef844f838a113e413844f836e20ba019cc870067331c019c033190d0f7665383dd97560f7654f83dc84eb327c13acc9d04eb256c13a443388664392226c43321c510b62169142889710b48a244498866439a223c43321d110ee21691468867437c219c1e721c110b689f842d83d2450214fc411053f070414fc86d1129031665480c58bae03162ea80c5873e0316062829e87e30fc487e442b87e243ea214c3f121fd109e1f891008843459c210c54322d1107e2b6841f8ae2107e05984168837) (ReplayFast.packedGroup 6 0x42a40004351a14e0d422f4d0a506a10d3e851834e8bc342841a7434da13e0d322edd09d06990d2e84d834a8bb3176482c40e381c6411a2ecc0e32085002e817800a8baf40b400541f5a05607d22e7d02903e907ce81381f28b9b40940f941f1a04607c22e5d02103e107b62e581ec83d740740f640e381c607aa2e5c0e3203d0c8e7fb83228b8f3fd419143219fe20c82188cfef062116fe7f6831086073fac18145bd9fd20c0a173c5bd05cd0b467f282e681c7038c16845bd81c63f9a2ddcfcf0bb516de7e685da8b6b3f2c2f045b39f9217822d8cfc70bd116b67e285e88b533f0c30c45a79f82186229cc5a70a710b267de853881c7038c16445a79f7e038e0718fa08a673e94071c0e31f1114c60718f8c838f3d840e3452f9ec6071a163cf5f058d14667ae82c6858b3d6c16245179eb20b12161cf57058513567aa82c285831354160428f9ea20b02071c0e3051d13567a980e381c63cd2234cf3901c7038c78d444d9e3e038e0718f0288973c1c071c0e31de111260718ef486373b4c18d43199d9e0c6218bc449062d08b6765831681c7038c116444981c63b32187ceab061d111e754830e86173a9c185443b9d4a0c2a184c43b0611089e750830881c7089c071443b9d46089e1138e8481b3089c74440a981b202a2179c2f30151089e7358227844e3942219c2271ca9009e01384d486a746cc1a9442da36a0d4a15dcd91057510ae6c982ba8407080c2d34205840a145a101c2030b5108161028518885310a42d94427884e17ea206c40d0a5d10a621485b4884f109c2fe440d881a14c2214c4290875109e213844a881b10342164429a26616da213d1310c011036897853287e30fc42dd433b867616f2197c32f08190cb6196860487e310cc213433b867610a2197c32f07e10cb6196842a886710cc87a433b867643ca197c32f21e10cb619690ee886711a4223433b86761122197c32f08650cb6196844c88d343442df433ba19e171a197d0cd08d10cb6865860883d7406c0f543238b9e16b2190c5d70b950c462ec85cc8607184430642e78c260b9a168c60b05a33f8c30742c99f7618520e3c1c70b610b1e19d85f2858b0cbc2fa42c3865a186a160c3230c390a3e14782c19e9e0c82116cec90621038e74f8302815b02b40714227844e0b42056c0ad0459089e16082c8815b02b411342c1858e0b0670582c1858a0b066e782c285770b0415dc2bb1b4d147625b851c886f10dc33eca5b193914265d68ca6856b0ad464443c5878a324222bc509191d081e1038456853f0a7c64843ef80e60fba227c7db089d164e5b5859283bf077c65344c98992323a22cc459192112ae14984aa88a7114c64843ff87fe325a1d3c3a7192119ee2708b4287231d8c1c844db89b6323a20ec94f192d00ce0198038819f033c654440b883a102a069c00301a5147e004851e85b30b6464a42d385a63252167c2cf19290a861508c928ba7174c6544679921a325233bc94d192d19d64168c8e8ce720a464746719296325a1d9c3b3193d0e261c48c9c8cdf3144654466d8e52322a018c031190d084e1098c8c8cd722c4649466992163252333c8b91925199645b8c928cc722cc64946619126324232fc891192119766168ca684a7094c653465b93ba327a0aac0ef02a919660f48b1e8caf267c64e45d58baa32a22e8c5d1195119564ed8c9e8ca7269464e4651800e2c2a155cc2f194d07761cf82aa81830774060426584ca323a131c263191d099e1338c8e84bb0974647464b8fda3232324c7e71919191e3f78c8c8c8b1f9464646438fd23232320c82f191d18fe3938c8a8c7b1c8c64546078c0e321a097c12f191118ee4468c908c73222c648417b82f6322a0bec17d19150ec61d88c9e881307942044037806e321a017c02f190d18de4d08c9c8c6b266c64e42298ea61ca210fc229043d18ce647863384c218ce12e8633844618ce10e8633816a070a318cc970c63320c317cc970c5f1d4c4a6462b87b215b203ac075191118a64ea8c9e8c4f329c313cc730c4f2eac6164625966a189659581c48c430794513423b87a608ee031823a85c70b8c310c2e90c433254310cc051951187e646861f917e187e1dc87ec804f009c6e8428f851e3de230ec28f1ef5186e1478f7c8a7314e47ea46198a723f5a30ac5391fa5184e7fc8ffc8c233fe47ff460f9ff23fea173c2e720191836173900e8c170b9c805446988d24362304c46921ad103620691088c0b103488345338a6644e2300c533227514c6298914c8bfb14c48a7452f8a5e455a2fdc52f22b1146628c91828a2f145c8c5451b8a36466a2fac28f1efd17ce1478f808bd314e47ec45e18a723f6a2edc5391fb917667fc90008baf3fe480145cf9ff240122e6c2e72021172e17390128b8f11a486d45bf88d243722dec40d221516ee206910c8b6f14cc89e45b58a6245422d9c52f22b516c61478f828b5b0b9c80a45ab8a364672014c0291df516a628c91848b4f145c8c6401d803a3c522d1c8550b47215c2b6459d900216763fb81c486e72dcc1b9cb7106e70dcc64745979922165e2b285979116165e35481c087df018c1f7c07707df0fbc6434595814a165605585958142165664f8595990e16564ac85959522275212fcc8f04bf2db412fcb6904bf0dcc12f4593991e164e5b6859396d2164e1b9825c8b23))) (q (q (ReplayFast.packedGroup 6 0x3d664680f5992e03d665380f5949a03d652080f58d9603d665480f5977e03d65fd80f5966603d659480f581ea1b360ce86cd99221b3636286cd838a1b3660086cd89961b361f986cd952a1b3643683c481eb324c07acca701eb322c07aca9501eb197407ac4cb01eb06cc07acc0301eb0ee407ac1c501eb03d40e046cb991e1b2e64b86cb99121b2e17686cb99de1afe14286bf8bca0cc235ec3370d7b029c01746bb994e1aee5d58c9081eb324c07ac87901eb198c07ac0e501eb03d4336468998161a265af839487572cf43444231991e08c635d8231992608c66468231994e08c635f82318d7a08c66548231977e08c65fd8231875608c65998231965208c235ecc8f0d7b1b0c35ecc890d7b1aec35ec6bf0d7b290435ecc930d7b323435ecc970d7b329c35ec6cb0d7b2f1435ec2850d7b33bc35ec3310d7b324435ec6c50d7b0b9435ecc950d7b0f2435ec8690d7b1e5c35e46cb99261b2e64b86cb994e1b2e5fd86cb96661b2e59486cb850a1b2e67786cb86621b2e64886cb8d8a1b2e17286cb8ac61b2e0e286cb992a1b2e28686cb98161b261f984ca8d871aec361c6bf0d87324c361cc8d0d87325c361c6c30d932efc364c5e519511b1664886c590d61b163c286608d87329c361cbfb0d872ccc361cb290d871794361cca90d870eac118c2310d873004361c4cb0d872b0c1e546bf994e1afe5d58c908a1b03c428646bb991a1aee64486bb992e1aee14286bb99261aee65386bb8d761afe2f286bf99de1afe19886bf99221afe0c286bf97561afe34c86bf992a1afe0cc86bf87921afe43486bf8f0a1af61e286bd838a1af654a86bd9816132a35dcc930d7732a435dcbbf0d772fe435dcbab19211436072850c8ac72eac2b1cc970ac733bc2b1c3310ac7158c32f46b989c21ae62d4855083bf077c64f428390ae0a0e1418c8e8d6f202c35bc8050389074e0e98c908327064c5f946b586661022359cc9f0d670f4c34d46b189d21abe1e985728c432ec4310ca8d0c43258431046ad83f22ba21cec39d1939174e65485d385da174a355cf330d57167479846a58b5209c2350cc9d0d430f4c1c3432b86560d9a34fcdcb0d3f01d46e643c19f0a0f0614e8f8683df3c040f7c1ef1dfd0d86681821286b30d641b041f995620f020fbc1f703f11a7659e869d8d12154216cc23d05b11a6e64f869b814e1252340c6750d0304543404699975e1a665998bf282873a0c0a1c1431d011a5e57486979af62b9224ac495193d1a561ff8c928b8b02942e24693964e1a4e59881c48d1b139c346c4f3038506665f9819983322fe2345cb7918711a261f08c9c88370d1420d4687867e106a342cbc503891a0e5938683978a2fda340c7f90389087e64a821f843e19a233fd0830cff26c4840461da0ca1876830861d8c2a187233ecbbb17f519561f086558a0615b230ed0790c3b41d430ed08f0c3b422c30ec5e90c33178430cd0c50c33430c30cc6190c3b17f430ed127085117662bf8c86842b08540e145c590420972028c0510b8b070c2e2c4eb0b8b03242ba415f8c52057e32a815f8256057e0af81c08b87019c643427195ca09c60a882708b5311dc2cdc3e7193914e664f8539952214e64fb862886970d2c85f4533a0de4222298d06f21090b9e822905681c7038c82e42d1a08a41720f8c2e703e107ae16881ea89833e8c2d442c99f460b22160c2c11f150a3e1478f8a862f0c5c79b44699e3a3cda226cf1d1e79112e7798f0486133bcc785422d861208b2113c227045911262cd80e381c607b60f682e785ce112629c84498a66112629882c1858211262348317862e11321e2c3c519150c5e2258317862e1122103c1d1040d0c5e184831685730ad415c430981b20c22056c4c1194d009e01380ac85e7009c17940a9804e02a22e0c0270cf9166e01385d881c7009c07141ed804e07b2173c02705cd14e601385388a67009c2994531804e14c2160c027058111a60138468889b009c226444b804e112a224c02708910c5e01383168613009c1844433804e10ca06cc02701b11626013861c8a9324cc5ee4493982e3052182c30509251246182858888df1244237444589221112011c49100450e862a483a08043152401043578a920d5a0ffc59b03fd11b62e2846c8b33170c2e0436d8b86166217fc5c306d904462e182fe815302a4088467d81523a2a30ec0a90cf90bce179861c886710cc74340ad815a3a1a33ec4331d1918760568e8c81b302b406c45f58bea469a2d5c5ab2349186e2fa91a4840745c41014601a2de080a214c42922c90fc61f886008c330fc488d4001a12a00022f9d0950be5185684985f28c2741a483e4611a0ce41f2307d06920fd002e00590508baf002c82745bb8bae413a191c5bb0645171e2dd85c68b6f16dc2e3460d9f363eca305cf9b1f69071e7a381c68a5f3d240e344479e9214ba00ec01d1e5d0c3e00e8f2c85eb0bd418741118222111a219c4331cd902b60568e6c8c1346a48d742bb9b460aea302cda5057510ae6d1842a8bf736942154427884e458a206c40d22c10cee19d85fa8c030cec88e45fd8676445a197c32f222917ee1979118865b0cb488940ad815a394a054c0ad015110ce05684328b5746542d545f5a32616aa28dd1910a35080e8bb8202840b45d41024429a25610a21f8d0c907e1000685580008be7) (ReplayFast.packedGroup 6 0x172c1ebc5e107af41241ebd08d07af416c83843b38d8205521c7c42b071f17e415d42e983a60ba63c98c8e835f323c0d7c521035f072c0d7c721091105d606881c2827b05fc09eccd302f503d604780f5827a05fa06aca9701ab2a4406aca95018705d464f40b588b602d623381be809b325c026cc89009b0abc026cca7009b3244026cbab009b0ba4026c0f5009b2a5c026cc97009b3224026cc8d009b236c026c709009b06c4026c19d009b06bc026cc8b009b132c026c65d009b06cc026c04d016b115405ac6eb016b2ba405ac3a9016b05a405ac151016b1e1405ac4110c710136648804d97560136645804d8aa60136643804d91b60136228804d81f2013652b804d981a01360b4804d8302013664e804d992a0136573804d8c7e0136336804d80c60136052804d9392013606f804d993e013619b804d87ae0136017804d806e01361c7804d870e01363cc804d809a02d605a80c38186035633080d58386035614e80d58a4e035616b80d581aa0eca384cc910e133234384cca70e132eac384c2e90e1303d4384ca970e133224384c4cb0e131974384c1b30e133244384c8db0e132eac384cc970e130a94384cc930e131b14384c3a90e1315f4384c2550e1332a4384cbc50e131afc384c6e9191d1c1e3cb87078f0a07121eacc8d07ab2d741eacb6507ab07141eac7850c3d03061ea80c0810303dc040c019010306fc040c08107151b4603786d08b0332342c0c0650b03018c2c0c5810c891c0e72687038d82393a174cca705d303d4174ca9705d3325c174cc8905d31c0c174c2e90e0f0bb4383c2e50e0f324c383cc950e0f3244383cbab0e0f230c383c8690e0f0f24383c65d0e0f132c383c1970e0f06cc383c7050e0f0abc646470599261c16648870591861c161c187058d8a1a12381cca70e0703d4381ca970e07325c381cca90e073244381cbab0e070614381cc950e03301426546e3993e1b8e4f686e283ef090c0fbc00903ed18661688619a0ee186684886198bd218661738619a0e61866846861881eb325c07acc8901eb0abc07a46fd8f3a321a37cc1e703811bde59086f5978a2fea378cbf30de335bc5fe46af8a06117a1efc5030d5d027e049809f813e32aa036c3df00db01b40604521814a148612681ca81eb329c07ac0f50a432eac64840ff81fe06fa22bc52103850b8e0518c9e848f07e41e540f5991a03d607a82479912091e6538247848e0b8e64882e38f1a0b8e46d82e385c6115e12c84578cc2115e06f84578de2115e6498457874e115e362845790de115e16b845788ae1bd637a86f784aa1bde5f986f782921bde5e286f788221bde37486f79516197237acca70deb2ca437ac6f50def1ba437bc71b0cb9115e3c68457992e115e6458457833a115e2448457814a115e37a845784aa115e2be8457978a115e65484578dd2115e2f284568deb2ca437acb330deb1ba437ac59d0ce51bc61528c968d872a5436142e3991a0b8e46d82e38f1a0b8e65382e3992e0b8e0c282e3992a0b8e33082e387920b8e43882e399260b8e17186f185d21bc61ca86f199521bc637486ef965212c2376cc8d0ddb2334376cbfb0ddb192c376cbc507251bae5fc86eb9ace2ff2374cb610dd32dcc0e24247991a091e07a8247992e091e6448247994e091e64882478dd2091e12386eb87ba1bae64f86eb8a5a1bae67786eb8d7e1bae2a986eb99521bae64386eb8afa1bae35986db967a3272361cc030db5091e646824791b6091e07a82478f1a091e64b8247850a091e64482479916091e0ce82478662091e15282478d86091e12c82478cc2091e649824781be091e43782479ad6091e2448247848e0b5a374cc8d0dd3236c374c78d0dd3329c374cc970dd30614374cc950dd3345c374c3c919250af615e8ca881eb325c07acc8901eb0abc07a45058d8e141628281be8dcb1f0437246dd8dba329a373c42f0d69158e3118c9c861b24c4186c54903b903d664680f5991203d664b80f581ea0c360d8830d991e0c36653830d856a0c36648830d97560c3618685638d7e158e15285639952158e64985638afa158e5df85639652158e599856397f2158e56785638d8a158e265856398020712186cca7061b3244186cbab061b325c186cc8f061b0a14186cc89061b03d4186c1b1061b0614186cc95061b345c186c30d0ac7324c2b1c5630dcf21a4373c3c90dcf249c373c6c50dcf0f14373c7970dcf1c14373c4130dcf3034373cc0b0dcf1044373c3830dcf2f0c0e240f5856a03d2372c7bd03891b8e4ac86288dc32a7c64f46db8d1e1b6e35386db8db6104236fc9ed0dbf295c57146dd980a132a36dca410d5906ae0d581c481eb325c07acc8901eb0abc07a46d98d46321a36aca91193d03d636a80f48daf036c36bc5810c711b5664b86d5854a322207ccc9101f3322c07cca4d01f3290407cc1c101f3104407cc65f01f303e433646d38dee1b4e37781c08da3015c65546bf8d7e325a367cc8d0d9f192c367cd470c911b3610e82d68d972d74365cb6507711aee2968c9e867313547c74231a07e08c619c9040844b3ccc112c2251e6103d664980f5991e03d664b80f5991203d665380f5846203d607a86bb8d761b2e5fc86cb977e1b2e65486cb850a1b2e2f286cb85da1b2e67783308d772eac64840f5991203d664780f5846203d635d80f59926)) (q (ReplayFast.packedGroup 6 0x1ece0e287b398020e523d8c52d0745199679086659e46199678b866583de112a0aec66502bb057433340cb994e032e54a84d28193032c064c0c906e11eae64587ab8ea61eaa3d7ca9519151eb61e987ad89fa15da3d5ca950c791d262de874986061d267f0874985921d2621487488c0b4494302c42722d5006e643801b8c0a006e00d85fa81df3934077c0ef1c9d1e9e18c876888533ccc214c7fb1e610fc686283f187e210a62fe84288edb1db464947a3856a1e8e15287a38d8a324a3cdcbc519251e66646877c8f2729043c9ca4d03811e461cd85648efb0abc64445119186144231dcc910c772eac3be434799220d1e3ce83478d460d1e31d83479ad218e2118c347046308c464341ed87e207b60f68429a24e10a23bec6f10efb2c9c3becc910efb0e6c3be478f9e021e3e3728efe8f0f32a43c3cc05048d1e0e5e28bfe8c77324431dc79d0c771a8c31d477999221de63bc81c48f032f0c5ff477f952a1dfe3a98ae287833e141e0cf8707830f043bfc87519291df6648877d8de21df6461877d8d261dee43586608ef30e6c3bbc8710cc11dd63c687758b1e1dd61708c8e8ee745cc3b9c4210c01194659a8651976a19423b8cc930ee321a4333476f967a11523b6c3c919290df664a837d90d20df23b5c3b90c851ace23084888c5b0b7464a45298a5218b6279856c8c3b15bc30ec56d0c3b14a420b4619878615b22d2c6b315d9162627085898b4a2fca224cc97089323941b3433b90960cee27f8c8c85d30ba419dc62d0c310cb6174832d8c5a18720f6c62d0675075e316832c80ef075c03bc0770891071e0eb81c780ee07b200ec01d038d14be00e852e888f0074223402780ee009a179c07705e510ce03b843281b301dc06c431b80ee1622184c1d7061108b603b822c815302a418d45c180ee17020f8c1d703e301dc0f840e383ae038e03b80e287e318b41f8444b83ae112a214c2e90851109e1748426881b0ba420645fd8c5a17f2197c62d065d0c5e03b831783ae0c5a160c0770583075c160476983ae3bda2a6c1d71df100a60148f1288cb1184232c54d08c91d9e5d5863888cb119432e46cd8d9a15b239fcc9f0e7f193c37144059522101203acb6b00eb1cfc12e406580ca01d603a8c8c874b0bb41d2cca9074b24741d2c915074b324c1d2c3a519290ede1db8c928c6b327431ac9590c691d96645876585d619b23afcc8f0ebf029c108475d994e1d765d584508eb713843adcb9f0b511d664d78759934e32b23abcc73194d1d4639c87518d0e105a380c2af19111aee0308c88843314ec10cc4eb0ae9085610c82148d67059432d469f80621a7e137869f805a32aa343c4f50d0d0d36017834d80b20d3619f8416861f0724187c1d103850bd62ed82f5869a0bd6215853084571aec359401d80520076187801d9e32007678b801d803a08ae77f822b9a0a3c02054c077015302a4115ce9d04573a6c115c22b05e910ae84b842b88564262316d0eb0c5b43b452f42e9a2be0ba61e1915c805300a40ebc62d03af321c0ebc2e903af32340ebceef03af075c776462d8c5a1a7e647869f9dde1a7e3d18eec85d33bb4174c2e91ddd18b6776862d83a63bba03bcdcd00ef01dc316cc9d0c5b1a7c316cc8d0c5b18b46e540779b9a01de644807780ee372a00ecf1100390bd62e082f4846308c4380c70119391d3e0b181c087270f342bb410996c204263748109872604223a6cc8d0e9b164c3a6c6cb0e9b074c32146ed991a1bb61dc86ec892b0f4c24a43c38786329a24ac495193d0d0681f83418682410216ac2d51929125605184948e970f843a5c3e715c5010602081be8213042432045158a2a32a23a4c469051d162673485888e8b321c3a1c337005d1d064e18741937e181a39fcb6d194d05d605f817582ea15c239ec4fd0e770f842b647398ae21ce669185748b5316a42b646fb9d061bee37d8e808e6f2fec39bcd7917f10af664e82bd89c21c9a0c9c2ed0579063e0c781928ac7158c32146358c4618d239acaed0e6b30ec375473389c21cce2a887338d3a16a62d48ae28e633244398ca410e632934398c4110e630704397c8730cbd013664b804d99120136159804c8a4b323c292c5250e5f088c130435986b20f2a22bc56f08af15c422bc4e708ad1cae573872b9aee2ba22a3cc8d0a8f151c32547298c7a1ca6073863e8d9b02fc366c5710d9b13cc0ba46c199161b0632686c18d4618f21c1c6c107050a6664a829985321b32387cb330e1d1c9e1e987278a5a15b2392cc9f08bf13f422f4723991a1c8e3c685f88e2b42f438ac9ff21751c3e466870f977e1c3e5d38bfe8e174154385cd1f20a50d1e81f8347868e41022a9cc910aa72eac2a943398b7a0ce679d83398672169a384cf8f1f4d07de78081f783ee3bfa19cc3391f4d149e64685278f2a149a2fbd10f0bef444407ec48501fb120c0df40c19c9a030607e8e4e80df01bc060442ba10610ae692908081270884049c09304c10aee21582bb8bee0aea380d03f0e03257c82043cb87120f2e68e840284e7327c139cc8704e7259413941a5898a06960d283ca8a4f149c64642439e02090e1218efe86bf41541afc35f20a51b0645f8c9286f70dec360c3f30d83079c26345f9991a17e645f85f98c3e17e61dc85479a9e191a293c8bf0a8d11463808ca687af16f41ebd0c307af) (ReplayFast.packedGroup 6 0x31d40b2cbab0995053e27d8738819f07e4067cca9019f1f84067cc9f019f27b4067ca93019f3244067c249019f093c067c1d3019f329c067c0cf029f321c0a7c6a3029f25640a7c73f029f193c0a7c7e7029f118c0a7cb69029f196c0a7c2e1029f188c0a7c165029f325c0a7cc8d029f07040a7c48f029f31ec0a7c1c9029f07440a7c4bf029f053c2e9c4170ba7178c2e9c7390ca5033e65380cf83f2033e65480cf8fc2033e64f80cf9922033e12480cf849e033e0ec80cf839e033e0e680cf89f6033e63980ce860f2dc4183c9570ca1033e0fc80cf9952033e54980cf819e0c1e2f186de819f3234067c7eb019f329c067c3db019f07e4067c575019f1fb4067c1c1019f0544067c255019f139c067c1c3019f167c067c0cf060f174c183c2b5060f0c1c31747ed994e1fb654987ed82d21fb65d584ca87b72abc1ed47eb994e1fae54987eb96d2189a3f4c85b0fd323441b347e78d461f96327863c8fc3327c3f0ca930fc31f943f0c7e10fcf178c3f3c5e50fcf329c3f3cc970fcf31d436f47e189c21f8664887e184921f8612787e183a61f862ba87e18fc21f9e27d87e7991a1f9e64387e79a9e1f9e35184628fcb327c3f2ca930fcb2e5c3f2cb3b0fcb1cfc3f2cc8d0fcb073c643462b8bd618aa289c2310a27144c64f47e185021f860e487e183a21f8612783ba8fbb0b7c64a43dd98ea0f721d5cb3d075732741d5c3ab0fbb0f4c3eec3e70fbb327c3e9c7530fa72a4c57146118c220cb23e8c6190fa1027e04f826285270fb4149c51d07290a0e14182938526325a1bdca9506f7322c1bdc2df06f51f462b687d187da1f4629687d18daa19723e7cc970f9f244433b47cb967a1f2e4728bf286d713841b5cb370c310bb665482ed85da0daa3b1c91d0ced1c8e1f18c9e8e2b323c38ac0a704c519ce653867387e619722d5c2830b570a2c1b345a39952168e1b585a39a86174219dc33b0ad90ef60ae83bd877a199a267c283099f168c19dcd430ae502b664480ad8ec602b676280ad815202b62a680ad805202b673480ad994e02b663a80ad885a02b68cf80ad992202b67cf80ad878202b633980ad824e02b609280ad8f9602b664f80ada13202b611880ad815a0cee8b9833b82c60cee5b9833b96fa0cee5b0833b8e2a0cee52b833b8ea60cee1f9833b9d3a0cee265833b981a0cee601833b82e20cee0c0833b82d20cee64a833b9fc20cee654833b89e20cee841833b9d060cee888833b88420cee2e0833b88760cee18c833b8ed20cee787833b9e560cee267833ba23e0cee576833b93fe0cee19d85ab967a16ae59385ab8d2616ae4cb85ab930216ae78c85ab8f3216ae1cd85ab8d5616ae83585aba0aa16ae79285aba02e16ae33085ab9e8616ae79f85ab821616ae43585ab888e16ae16385ab9e0216ae64985ab9f7216ae30685ab9f2e16ae78485ab818216ae2db85ab9f5e16ae79085ab804e16ae2dd85ab8b6616ae79d85ab844e16ae30885ab864216ae16285ab889616ae2e785ab9f2616ae23485aba09a16ae7d585ab858616ae83185ab8b5a16ae7c785aba0f216ae2df85ab9f4e16ae84785ab8b9a16ae2d385ab8bd216ae82585ab8b7a16ae86285aba0be16ae2e585aba0ea16ae82485aba11616ae82d85ab865a16ae2f085aba0e216ae3b985aba18616ae84385ab8b561c8e2fe87238bb61c8e1028723a24e1c8e8608723a2d61c8e2138723865e449219dcca90677295c19dcc910677322419dcc750677115419dc5dd06770cec391c7cf0e471c8c3e8c2ad19251f3e15b8c88899f322c267c6fd099f295c267cb61099f2df4267cc91099f31d4267c3d9099f1184267c5e3099f1efc267c33b099f0294267c0ab099f028c267cc87099f1e74267c4cf0f9f19843e7c6410f9f04643e7c6930f9f0adc22a41638732058e0b1865c815b329c056cc75015b2dac056c0ad0f9f058c1cc47cb994e1f2e5bc87cb950e1972339ca570ce73244339cca70ce731d4339c7cb0ce72d84339c3990ce706ec339cc0b0ce7325433946fd99221bf606f86fd81b61bf637e86388ce7329c339cc750ce71974339ca970ce73224339c7630ce71d4c339cc8b0ce71f3c339c6390ce7037c339c3e30ce71efc339cc9f0ce70294339c0ab0ce51f3e64887cf8ec61f3e64587cf994e1f3e32e87cf952e1f3e3ce87cf990e1f3e06d87cf8f7e1f3e05187cf993e0f8a3e5cc910f9732243e5c7cb0f9f2cf43e7cb270f9f1a4c3e7cc8d0f9f0e6c3e7c6610f9f21ac3e7c2a919251f2e64487cb994e1f2e63a87cb97fe1f2e5f987cb8f9e1f2e54787cb8f961f4609d87d183821f465e387d1855a324a3e7cca70f9f31d43e7c65d0f9f31d43e7cbf30f9f2ffc3e7cc910f9f32243e7c7cb0f9f0e6c3e7c6e90f9f19843e7c86b0f9f0ab464947cb99121f2e5e287cb855a324a3dfc7bf191516861cf85a18b422fe23e2cc8b0f8b0b7c3e2ccf70f8b1f141fa433b8b460cee270833b86762fca23ed06b08fb1c2c17342f799520bde23e82f785ee0daa3c8c0a50f2302ac0e5453d81ce14f209dc7911921043e09d810e8f8f30f45fc47c5814a05f23e1c3510f870fc43e1d0c3069f17841a7c34f0f8710ac84347c1867e070a3dfc17d0f7f33dc24447bd98161de23ddc1cb0f77343c41847b998ea1ee61d287b9830a09aa3dbc51d05ad1ece65387b38dd2)))) (q (q (q (ReplayFast.packedGroup 6 0xe960ce826c86270c4c1d2c283074b0e9413546bb8d461aee35d8c86862b03ac18ac3150ced1bce05286f381561bce05386f399161bce36c87aa8dbf2d7c36fca911871135e65484d787e6135e5de84d79562135a0e4c8e5039332440e4c7950ecd002e7dc800b8152002e786800b8052002e792800b9e8a002e28c800b9f2e002e7d7800b8b66002e190800b8a5e002e306800b8b6e002e2e7800b8016072682681c98b82072621d81c98f4e072678481c99e4207267a081c98a2e07267c981c99f5607262d681c98b7e07262e681c9a096072683281c98c1e072601381c9844e072622581c9889a072626a81c99f1e07267d381c98b4e07262de81c98b96072682481c9a0c2072683d81c98be60722269cc7b09a72a4426946db91920ffa363c84b0d8f2394135459b93fe166a240cc8f090302ac240461d8c3a1b1e20b86c79a5215d2361cc8f0d870a14240469795161d92340c9111925194e0538c9e8ca30a0c328c27d06cd193e836864f8e1641aa310c0ab0c431e44310c855191d03ae0758c8887072f141c145d383260cc22e2c0610b8b018c2e2c5c50ba71b6c64645c580c21716032864487cf27d41f3c3e702e9103620685c4835f06840d744278eb62b8a101c42704051716213916c805300a4795454d80523ca2054c0a90a990ece72683b39c9e0ece06083b38766324a0d8c7a11921068654b8ca681d70684075cc8b01d71d54075c1b1192d020607580808a53363c36144578a52115a084c109191d16263408c8e899f2154267406d851a01b22c0c0730b01024e0498c8e8a432934310425f96d6097a183c797060d142628485888a030a0c290413d827a322a1b0c361191911f60e985c4871f0e3c6434463853a0b5a20ec75717e5032e15a80ca87af2da432e40cb81960f5e64883d78d4e0f5e0e983d7976218e2065cc910197074c065c0cb07af0ad41ebc56507af2eac65340cb83a6032e64f80cb81960f5e3a983d7992e0f5e16d83d787ae1076646841d856a107664a841d994e1076644841d952610763a9841d9922107620e84639756118e31384638cc2118e5af846390e2118e1d4846398e610ce6538433992210ce5d58433899610ce60684338e622fca20ec2b3192d0f5e06583d78ea60f5e64b83d7855e322218cd071063341cc18cc47d20d90c5e27d857085d72454176424f992e093e42d824f98fe1072124c6c70cd507262e081c98876072618c81c98ed2072664981c99f72072606081c98b5a072601381c98b7e072611381c98b9a072618481c98cca072682581c99e76072682f81c989aa072683a81c99f1e072684881c99f4e07262f481c98b4e07261eb83f082cb05245fd40cf9926033e48880ce82bb321c0aec6a302bb188c231401d803a0576306815d815205762a6815d80520576794815d9e86057628c815d9f2e05767d7815d8b8e05762dd815d8b82057621d815d863205763b4815d9e1e0576792815d9e7e057628b815d9f2605767d5815d8b6a0576190815d8b9e0576826815d8c260576219815d844e0576184815d9e42057679d815d89aa05767c7815d9f4e05762d8815d8b7e05762e6815da0960576196815da09205762e5815d8b7a05762d3815d898205767dc815d9f6e0576147815d89c6057606083168197329c065cc730195033e434815c8197327c065ca9301973244065c0cb019f329c067cb690c4d032e06780cb991a032e0658165993e0596549816582ca07260e081c98392092664e824993da092652b8aee83932a4c0e4cc91039309240e4c24f0393329c0e4c62703932eac0e4c5530393132c0e4cc870393300c0e4c181039330340e4c1d9039307340e4cca9039332540e4c41703930b7c0e4c739039318fc0e4c5e3039327245734165993e05965498165992205961248165849e0596092816582ca072664e81c983920bae52082eb8d2e0bae0a382eb91b60bae17585018d72140622a8ca685d7178c175cca905d7329c175cbbd0ca107265208aee828f17ac39e40cf8196033e64f80cf9526033e64880cf8492033e12780cf839e033e0e480cf83a2033e64380cf8fce033e2e980cf85be033e17080cf994e033e64a80cf992e033e37980cf85d6033e63d80cf819e051e0a38501993a05964f68165891e2bba0a3c501028f1d7465440cf994e033e64f80cf9526033e5b486268197327c065ca9301973244065c2490197093c065c1f9019732a4065c0cf01973274065cca70197032c0a3c1c1028f05440a3c14702cb0594327cc8d0c9f073c327c1c90c9f0744327cc870c9f1f9c327c2e10c9f325c327cc7b0c9f1404327cb690c4d14062818501882e14062b9850187ce14061f084be82cb32a40b2cca702cb2a4c0b2cc9102cb0594280c5010c9f325c327cc7b0c9f3244327ca930c9f1404327cc970c9f2344327cca70c9f0924327c24f0c9f18bc327c64f0ca7321c329c4fb0ca71ce4329c5dd0ca32eac375464f9922193e3f3864f8ba6193e229864f85be193e4778c948a033244280c2490a03093c280c5e50a030b84280c7390a031f9c2804165994e05965b48626829f1fa464b40cb994e032e54980cb9922032e0b780cb82d2032e2e980cb990e032e0a780cb96d2032e63b80ca829f32440a7c249029f093c0a7c165029d174e35185d38c9e1cb20b2cca702cb17940b2cc9702cb) (ReplayFast.packedGroup 6 0x7be0f7860d86821832305c3410c1707bc305482986823e3a413c231209120863fe90c0805300a47a140a981523c3a40fc0291e8920761a08f9290270d047cb48118462412a407c2312099202e3fe90c2900b1ff4862480381523c323f5d0750fd7416c299d0910a651bfe74186ff82861bfa3e1c1691009143e573850f897e143e0b481c0835f0a0c0d7433f8a1e32320eacc8703ab0cfc0eac1d5005d1aae64886ab97561aae461880c865b1ff4196d065065b4184196d07b065b423c196c5e9065b0004196c3f1065b0cb4355d0c30d57193c3f5454d94ae1f2a246ca57091914ce83883cb8ffa0f2a297cc8f0a5f02ac13045138ea6144e642895285eb14cc17a4447844a111e3558c8e885302a4214c65308530d04214c23108531ff4214cf0d08533c94214cf3f0853145c214cf9308533eac214c5ad08530bcc214c43b08531e9c214cf0908533c84214cf3b08531354214cf8f08533e9c214c5a708530c44214c5cd0853412c214cc9508533f84214c143085316f4214c0270853172c214c22708534124214c44b08534184214c469085341d4214c28f08534244214c2c908530004214c1eb08530b44214d071079742343e143c1879632720f7c02903df111c0f7c1ef078332541e0c52f078310a47a641ef805207be22381ef8a5e07be1128f4a805302a4014c02903df3c340f7c3c103df324c0f7c54d03df07bc78b43c181520f0601483c19e1a0f062a683c189c63c621a0c3c1192108c62898231993a08c611883418682327a223cf43088d1e7e3cf876d975e18e20bcc179192d05d612e817584c205d602581748e130f0c1cc46bd991e1af60d886bd8e2a1af605386bd9a1a076a054c0a90ca73b1c329c0eb1d89104e17984138876104e18584139d36104e0a1802686c732441b1c78d074d0b163fe82c599220b161e082c59f3e0b1679d82c5858a0d8e7c983639f560d8e2d683638b7e0d8e2e68363a0960d8e1968363a0920d8e2e583638b7a0d8e23483638b4e0d8e161870886830d8c1a0c341190d04c61af813186b604c609881be860b1af4643407580ea0c166468305855e322203acca700eb147403ac075060b104c182c3050ca7321c329c5530ca70ad4329c6530edb33bc644470d89c21c3659c87268ca7322c329cca70ca718e4329c4cb0ca7037c06a4305994e0c1603a83058a3a0c1618286538ca63272361c1a10d872a441154653994e194e1c18413896e104e1428412896f0ad425bcc91096f345c25bc1850ed9104e63a84138662104e6778c8880eb0c1403acc9d00eb324403ac28500eb1e5403acc8700eb1e3403ac1b100eb329c03ac51d00eb01d4209c413096f327c25bc4b70ca7322c329c7750ca70f0c329cc7307311726434865e896f329c25bc51d096f0e0c25bcc75096f317425bcca9096f2a7c25bc2ab096f0f0c25bc739096f172425bc331096f33bc6444413814e1b0a1c1c7f10707132c1c1c1a1045501d6653807598e201d61cc80758fe201d63298074860b0ad4182cc91060b12dc182cc95060b3224182c2af060b33bc182c2a5060b3234182cc93060b21a4182cca7060b1474182c3c9060b197c182c1b1060b1e34182c795060b1e5c182cc8f060b321c182c285060b323c182cc91060b3254182cc93060b21a4182c803060b0e0c182c669060b104c182c705060b1adc182c1b7060b099c182c2ab060b0284182c70d1915054e1828152883b295c20e44b7991212de25b880b9016203e4078811850a323a407cca7101f0a0c407c807101f0abc407cc8d101f2cf4407c2a5101f324c407ccef101f0ad4407cc91101f1e34407c259101f151c407c7a3101f1594407c661101f037c407c7b5101f228c407c6e9101f2fdc407c2ab101f1404407c3af101f0684407ca8b0f7d2036436865e9017201c405c2af10173234405cb3d101733bc405c2b510173244405cca710170614405c3311017094452b48098ee6186a403c2b3191120160a881c09007064c401c91106610576643815d8f2a057230ec61d19510f6e88783db87b6444237fc6ff19291dae646876b8c4a1daa400c51710030b14400cf4b1003089479d470ba0ca1c2e83c870ba0f61c2e835870b8e16417a2e9c93d0ba51ffe25787748c0b17f4302c32f0c0b449c302474d991a1d36365874d8e9a1ffe14186488ffb42f43fec59b21751fee28e804c8fef0b6c3fbc45119291fd62848618873b13f41cec52d07391cb66398aec8d6b232439641d3885e074e23386b48363074c0d8c1b1191d1fce32e87f38366132a398c7950e631a4439847f1994e1fc626587f19afa0e52344c689194d1fbe0328c888fdb2cdc3f6cb390fdb32743f6c07319191fae82d87eb8bc21fae83b908a8fd30a043f4c5350ae910fe52d843e8fcf329c3f3cc7b0cb91f860308c88878f22f41e347a182e2196a1f6c3ed194d1d9e0d087678e4205f219ccc9506733f7c19cc42906710e0e649838383120e0a227c44f0ecf1f7c3b345c38b861d123b4c19d19111d9e08c86408ecb295c64e44ef992a13be48884ef90d213be2778765837619e23adc0390eb732fc018475783961d5e0db864085f7321c17dc2fb005d1bd659486f48eab2ce45fd473f97f61cfe455864a8e7b0e94644432b81d60cae141832a8e6321cc44b472d977e1cb66348bf8895b0184256c4ad0b89)) (q (ReplayFast.packedGroup 6 0xfe8cf803f8c3600fe3b9803f992e00fe3b2803f9f3e00fe7db803fa02e00fe665803f9e3200fe06f803f87e600fe313803f899600fe3f9803f90ae00fe1e1803f8a3a00fe31d803f8d2600fe3c7803f83ca00fe354803f867600fe647803f9e9a00fe428803f83c600fe435803f900600fe643803f8b3600fe16f803f99a200fe330803f9e4a00fe0e7803f8e5a00fe64a803f9fbe00fe080803f820e00fe40f803f881e00fe017803f807200fe131803f922200fe344803f8ee200fe2fd803f8a3200fe1bc803f802600fe02e803f805a00fe79f803f902600fe28b803f9f5e00fe40e803f8b6600fe7d5803f864200fe2d6803f8b9e00fe2df803f901e00fe2e6803f902200fe385803f80da00fe01f80d981e6036607e80d9803e03662d180d98046036618082fc80db3224036cc8d00db0abc036d01700db0aa4036cfb700db3e7c036cf1900db200c036cf2500db3cfc036c51700db2074036cfab00db16b4036c5bf00db1734036c81100db3a74036c31b00db10ec036c74900db3c24036cf2100db3cec036c4d500db20a4036cfa700db169c036c5bd00db172c036c82700db4184036c1ef00db16dc036c5bb00db41ac036c81f00db1464036c81300db3ebc036c5b300db0c84036c5cf00db203c036c61300db329c036c2b700db166c036c72d00db447c036cccb00db39a4036ce4d00db04bc036c0d900db089c036c44b00db11a4036c28f00db0b24036c1eb00db0f2c036d10f00db17dc036c08700db121c036c48300db01a4036c04300db1104036ccab00db05f4036c44300db01b4236c46d08d521866468861991221861548861855e21864218861992e218615b8861856a21866498861923a21865df88618a1a21866538861975621862888861825a2182431c33b10c7166c287486194821c0a42fcc9710bf247442fc8bd0ced1e1e29e8787992a1e1e09a878787e61e1e5de878690bb1a446434857994e215e5d588578c4e215e26588578786215e3e188578676215e2cd872c90a72efc39b466f995219be262866f8cde214e6018853979e0702345ca910d151d9627087658a061d963b2825090a31aa4428c13510a3321c428c65d10a30f0c24b484f8332213e4278bf8907f037c41fcd4b107f1e2441fc39b107f321c41fc6e9107f1fcc41fc0a3107f0e5441fc1a1107f302c41f4431884a10c621884c6909f2f1c427c6e90ce521366a58c8690933274424c0730d410efe1df88498aea212664f8849878620ba381c3f30e071be40e045059c9a141672785058e0614160778504800717dc001c00307b50a6e64a829b85de0a6a422c7e9108b0864422c30f04b9210e64b884398ea329a2f0c5e110152106113844a907f1efc64a47b58a8e1ed664687b58f6a20fe1568c92907b0adc644483b855a322241cc8f11073302c41cc39b0cc11bfe26586ff8f862ba2231c46319291be660184ca892b125464f4415992e105663184148537325414dc2d505370a6c0df4497991e125e050849687970b441e5d07707970c641e5d091079700041e544c99d02132608784c98dfe1be21a0cc8f068302841a0c3410991125e64784978502125a41bc5db1041202640484f0906b14b431548338b9a20423d8c3d90f611a2679986898d6e3cc2327cca70c9f31cc1f14533994e14ce63a853384a214ce34483a8821f3a0c087c10f1d010ba6174853385a214ce3278533a0ee14ca417cca7105f2a443f3482d89aa20a23bbc027044d162e3c287768a47329c291cc630a4730143f844df8a2a137e2c581c2899313241dd43f18b96209a1adc17109bd0c8e1c2832386460d6e0e684da86470e14191c1c30647148c1304133826605fa117c803045f3c94117c81f045f1464117c813045f0bcc117c43b045f1d24117cf09045f3c84117cf41045f145c117c81d045f3ec4117c60b045f16cc117c323045f16ec117d06d045f3274117cc95045f3f84117c143045f0c84117c027045f173c117c227045f203c117c44b045f184c117c44d045f1854117c4d5045f20a4117cfad045f16b4117c5bf045f1734117c811045f4194117c32d045f41e4117c827045f423c117c5cb045f17a4117c5bd045f0fc4117c5a7045f202c117cfa9045f1784117c28f045f422c117c469045f41d4117cf31045f417c117c22f06b508c67cf823185e608c621d82318e9208c605482319e4a08c640f82319e1208c679082319e8208c61638231902608c67d7823183de08c62d98231864608c62dd8231992a08c67f08231828608c61128231864208c601382318b9e08c61138231901e08c622582318c2608c2415c6ff1d011ff6841832c8f4f0ee41de475b8eb6321a329c3c30ca72de4329c5750ca7323c329c4fb0ca7028412e434183b2097219fcc8f067f323419fc33f06831e341a0cb2f06832c942c442c591e21982118c2310589002e3fe800b8682002e329800b8462002a19cc341067100763fe801d84620076329801d8682007218cc23106311d2632987a68c231ff430843f18ffa0fc2306c3410e910ba611882e98ffa0ba203bc34100ef194c03bc23100ed071e1a081c78ca6071a1a5c7fd069508b6329822c844f194c11345d78462175a173c23105cd07c61a081f18ca607c2071c34101c7194c07142d184620b422ddc2310b750b0632982c186820b02147c341051d) (ReplayFast.packedGroup 6 0x3a640980e99f5e03a62d980e9864203a62e780e9901e03a678480e99e4203a67a080e9900203a640e80e99f5603a62d680e98b7e03a62e680e9902203a683280e9a0da03a683c80e98c1603a62db80e98b7603a630780e99cd203a664480e98f2603a61ed80e9800a03a60b880e9837e03a684180e981d203f621480fd845e3cca06ccca701b32eac06cc51101b3066406cc89d01b320fc330406d992e01b6141806d91aa01b6644806d87f201b61548c9280bb323402ec2b7191100fe644803f991a00fe15a803f856e00fe157803f855200fe665803fa31e00fe64b803fa02e00fe421803f992600fe7db803f885a00fe01f805d81d601760cf805d8252017608b805d874a017633b805d8f9e017642f805d9c9a017664a805d99520176278805d9a860176653805da33e01765d5805d8eca017630d805d8ee60176036805d993a017602e80d98d22036611f8c8680bb329c02ecbab00bb076c02ecca700bb144402ecbc700b901b678c806d992a01b6734806d882601b63a4806d815201b6792806d903e01b6653806d975601b67cf806d83de01b67f0806d8b6e01b62dd806da23e01b6646806d81be01b652b806d8e6e01b6341806d8de201b6202806d978e01b6455806d913a01b6598806d993e01b6780806d8cc201b6223806d9e1201b60d8806d9a9601b679f806d9e4201b6643806d858e01b6400806d814601b6409806d903a01b6017806d8b8601b67d7806d9f5601b61a1806da0d601b62d9806d8b5a01b6190806d8b7e01b62e7806d8b9a01b6407806d902201b6309806d8e1601b602e806d824601b6347806d800601b674e806d885201b67a5806d90323d3202ecca700bb09c402ec3f300bb166c02ec62700bb0f0c19d403f991a00fe644803f855200fe649803f855e00fe421803fa02e00fe64b803f856e00fe665803f856a00fe06f803f90c200fe654803f8bc600fe6a1803f994e00fe5d5803f8eca00fe01f805d993a017606c805d8f9e017664a805d80ba01b6348806d8d1e01b6073806d8aca01b6643806d836201b603680fd842603f607e82e3887e08fe171823f878608fe2ad823f905e08fa171c3df05c7327c171c64f05c7323c171c2df092d0176646805d994e01763b2805d97560176654805d80ba076e09681db9482076e3c981db87e6076e0b181db8996076e1e1886281b3327406ccc8d01b3329c06cc76501b32eac06ccc9301b3037c06cc71301b303640edc12303b7049c0edc69103b7039c0edc0f103b715940edcc8703b706c40edc06d03b7084c0edc0fd03b72b3c0edc62703b70f0c0edc19703b70f7c0edc6e503b7327c0edc3bd03b7193c0edc91103b7323c0edc7dd092d03f607880fd824e03f609180fd993a03f665380fd992603f637880fd833203f60c880fd827603f637280fd8cf603f664780fd877a03f65a280fd870603f648880fd892603f628e82b081b31c4c06cce9d01b341b406ccc9d01b332a406cd18f01b310b406cc4f101b3467c06cc61b01b31dcc06ccca701b32eac06cd11f01b33e7c06cc1ef01b33edc06ccc9301b339a406ccf1901b3323406cc05d01b304b406ccacf01b31e4c06cc3db01b3189c06cc4cb01b31fcc06ccc0d01b305c406cc18101b30f0c06ccc9501b33f8406cd08301b33a0c06cc3df01b316dc06cc5c101b3327c06cd09701b316ec06cc43b01b3193c06ccb7101b31d2406ccc8f01b33d3406cc78f01b302a406ccf0901b3089406cc2df01b308c406ccf2501b33c8406cc02901b33cfc06cc49701b3393c06ccf3b01b3200406cc51901b3321c06cc4d501b3207406cc81301b3352c06cc82901b33ec406ccfab01b3198406ccfa701b316cc06cc5ad01b321ac06cc8a501b3169c06cc32101b316fc06cc1c501b3095c06cc5bd01b3173c06cc5cd01b3066c06cc5cb01b3203c06cc81101b3415406cc8270c21017664e805d991a0176653805d8eca01765d5805d99520176649805d9912017606f805d8a220176378805d833201765e3805d87e60176313805d899601763f9805d90ae01761e1805d831e017628e805d838a0176090805d8d52017619d805d87be017633d805d90d60176643805d87ca01761e6805d993e01765a2805d8cc20176327805d892601760d8805d82020176647805d85620176109805d81420176488805d805e017601c805d84c60176333805d86ee0176009805d80ba036601680d9825e03660798caa807f323401fcc89007f0adc01fc2b5007f0abc01fcc97007f329c01fc765007f2eac01fcca9007f210c01fca57007f1cdc01fc03f01b31a3c06cc6a701b31c7c42b403f991a00fe644803f856e00fe154803f992600fe653803f975600fe157803f908600fe52b803f8de200fe598803f856a00fe341803f992e00fe3b2803f999600fe06f803f807e036609180d9824e036634880d981ce036607880d98aca036664380d98362036610980d980da036609d80d98dca036664780d9877a036605080d99222036664a80d98f7e036616f80d9834203660ed80d98786189a036cca700db1fcc036c4ef00db0684036ca9100db0b8c3df403f991a00fe644803f856e00fe154803f992600fe653803f975600fe157803f908600fe52b803f8de200fe598803f856a00fe39b803f978e00fe1cf803f8d0600fe654803fa31e00fe216803f89e2))) (q (q (ReplayFast.packedGroup 6 0x11b65d5846d8b1611b652b846d993a11b6644846d887e11b6224846d874a11b6135846d959e11b6488846d8fe611b6649846d8752119e2c08412815f00fc057cca9015f103c057c5e5015f325c057c5dd015f3254057c0af08cf0a0c19944438d52110e34887c285eb104c17ac0650c8507b61e981ed8a5a15ca03bc80500ef01dc0f6c0e303db41cc0f6d08d03db0d3c0f6c2f503db202c0f6c82103d90cce653833391ca0cce648833384a20cce3b7833397560cce2708333993a0cce2c5833387520cce299833398160cce64f833387a60cce384833a815f3254057cca9015f1794057cc97015f00fc057c8e5015f3224057c26b015f2444057cc93015f0aa4057cf17015f0ccc648409b80c61d0a04bc09b012f168c04bc0af012f025c0bd433399120cce6548333881e0cce2f28333992e0cce64a8333994e0cce01f83338bba0cce472833384d60cce488833399260cce06083338bc60cce20383339d3a0cce1d2833388920cce216833389e20cce8cf8333a31e0cce30d83338ee60cce88f8333a02e0cce7ef83339cd20cce06f833384a20cce3b783338d320cce5d5833389c20cce5948333993a0cce83683338d120cce7cf83338b160cce1d483338a660cce3f9833398160cce64f8333a1320cce0d08333826a0cce563833387320cce1e98333a2220cce1e1833396c20cce19d8333991e0cce7a6833385120cce13b833381560cce1d6833387620cce0be83338666110e19a84438076110e04e844387fe110e0fb84438262002a04dc0950137026c0bd440f9952103e20784438bca325a207cc95081f103c221c2b508873224221c03f0887216c221c3a5088710fc221c0df08872ce4221ca5708873274221c329088709ac221c9110887324c221c4130887160464844139912104e674812e805700ac00f440f9952103e20784138bca325a207cca9081f1774207cca7081f00fc207cb39081f2394207c251192100fe01f8c9087ff1bec26442d382ae0b4a1efc43b0e910f36464885283cb17dc0f2c1e507b50f2e65383cb96d220ba073c0e7079703c433c4389887e0e2652b83c086f320bc64f42479952091e29e8246811b02341e040fd91921f3a01fc03f01fb320407e431b8eee112a180c8550603323c180c0a109350b8e64b82e391aa0d9a146c2b5051b0abc1b34271992e09c646a826a845f1984117cbfb045f21ac342420180da324a020c04105a904a60758129833a19da07ec2b501fb322407ec0fd0253067c094c19d0253325c094c0eb0253329c094c03f02533234094c3a5025319dc094c4730253323c094c12904030804117c073045f08bc138c271051b2da4146cb95051b2e64146cc9f051b0944146c23f051b04b4146ca41051b15940edc3f303b509e665382798cc209e62b2827991e21b22138cc8904e33234138c07304e3323c138c82f04e3058c138cc9f04e308fc138c2a904e3324c138c66104e31594138c89d04e31e4c1aa422f991208be15b8c8c84033224100c03f040304a4100cc9d04033234100c2b7091904a65d58ca681fb329c07ec20101fb00fc07ecc8d01fb04a407ecb6901fb2dac07ecc9f01fb0ad407ecc8f01fb02ac07ecca701fb2eac07ecc8901fb037c07ec48d01fb327407ec07301fb08fc07ec22f01fb03f4138cc9504e30f24138c06d192503f664480fd993a03f603980fd991e03f605580fd85be03f63df80fd827a03f622d80fd88ce03f609c80fd80da03f620080fd898e03f664980fd825e03f604680fd81fa09c610683c0845f037c117c6a3045f11743a24129840204a601f8129856a04a66538129975604a632e812982c604a61ca8129991204a66468129891a04a664e812980e604a61578129975604a62468129993a04a65488129993e04a638f8129834204a606f8129992e04a6094822f8f7e08be64a822f981608be1178271991e09c611f82718aca09c633082718f2609c643883fa847f037c11fc1b1047f352c182422f992e08be5d5822f88e608be42a822f959e08be135822f833220e2100cc8d04030adc64441db8a1e132a094c0a302532134310412385c2035208bc1a1022f2a4408bc7bf022f1e4464f40fd991e03f665380fd85be03f606a80fd8cba03f63f980fd878603f65b480fd96ca03f62c980fd993e03f633080fd83a203f629780fd90d603f62a7838481d327ec074c13d01d305fc074cc9f01d32da42ca405d995201760fc866e807f322401fc03f00bb0a0c02ecd1500bb210c02ec05d01d30ad41d2406d8552322202ec03f00bb345402ecc9700bb323402ec28100bb323c02ec84300bb10b402ecf4b00bb159c02ec28d00bb09e402ecd0900bb322402ed19f00bb0174036d18f00db2354036c5ab00db01b4074cca901d313c4074c5e301d3186c074d11f01d31dcc074c0e901fb0aa464940e9994e03a65d580e9992e03a61f180e9a13203a664f80e98e2603a674e80e9850603a646a80e984d603a680b80e9991203a678c80e9991a03a606f80e987fe03a615480e9999603a610080e99f6e03a67cf80e99dfe03a605680e9993a03a606c80e9825a03a621f80e9959e03a609780e9870e03a61c480e9899603a619b80e9866603a604680e9990e03a628280e98d2203a67f080e9992a03a60a180e98b8203a621d80e98e9203a605480e99e4a03a640f80e98a32) (ReplayFast.packedGroup 6 0x32aa0f6c7f3075107765b481dd8d96077664f80d98c96036636780d98c9203660d880d9990e036603280d981461d1204bc4131925000e01f800391ca000e65480038bce000e216800389e2000e00180979cd2025e644809781be025e6488097812e036609680d9887e036652b80d99482036664e80d9a0da03662ee80d98bca03662f180d99a8603668c780d9994e03668cf80d9a02e036688f80d98c3603665d580d981b2077614181dd90b6077642581dd8ee6077664781dd85be077614d81dd8fce077626581dd8fe607761e181dd8b1e07762b281dd8cc207763c981dd867a07761ed81dd853a07760b881dda106077611581dd8252077631881dd9d3a077615381dd848607760ee81ed89c207b65f281ed875207b63f181ed83da08be362822f86d208be78b822fa12e08be7dc822f818208c20eecc9103bb19840eec56503bb095c0eec22f03b90a9e1e182a7991e0a9e16f82a7800e0a9e5b882a786e60a9e64f82a784c20a9e358838483bb32240eecc9303bb104c0eec06d03bb01940eec64303bb042c0eec1a903bb0a9c0eec1dd05631524440422b909608ae647822b90b608ae141822b926a08aa14dc3f305371b0c42e422b85e208ae16f822b992208ae653822b8fce08ae265822b878608ae28e822b91f608ae2c7822b8aca08ae330822b8a1e08ae231822b8b3608ae2b9822b89ea08ae274838481b3324406ccca701b32eac06cca5701b3327406ccc8901b310fc06cc8e501b30e9406cc26b01b30d9c06ccacf01b31f9c06cc7f301b30364115c3a903cb1b140f2c78501c7324c071c66101c7038c20940d99922036664480d98b02036612b80d98826036664980d98d8a036637a80d9913a03660e280d9832e198204bcc91012f00fc04bc8e5012f32a404bc5e7012f000c04bc5dd012f179404bc5e3012f350c04bcca7012f447c04bcbab012f115404bc76f012f0fa404bc6eb012f066404bcb39012f327404bc09701b30a0c06cc84b01b31f5c06ccc8f01b3159406cc33301b307b406ccc9f01b32a4406cc82f01b31fc406ccb5f01b3215c06cc51d01b30ea406cc11f01b3048406cc6c501b3077406cc2b101b3124c5eb40979922025e65380979756025e3758097873e025e47280978ede025e64e809788aa025e59c80978332025e80b80979952025e644809781be025e3dc8097874a025e1358097880e025e115809781b2025e647809785be025e04b81e581aa079626581e58fe6079628e81e58752079636281e58f0a079664981e58cc2079614d80e382160fba06ccfe101b3050c06cc5c101b33a7406cc43b01b31d2406cc0a901b3322406cc3a501b3324406cc69901b3066406cc44701b300a406ccca901b310b406cc4f101b3467c06cd18f01b3186c06cc77301b3329c06cc76f01b341b406ccc9d01b33e7c06cc1ef01b339a406cc0df01b30f8c06cc78d01b3327c06cd09901b3159406cc66101b30f4c06cc0d901c7324c071cfb901c70304071c5b701c7009c071c5bb01c7089c071c30901c71994071cf2701c73d04071cf3b01c72004071c2c701c72074071c81301c73ec4071cfab01c716cc071c5ad01c70c84071c5bf01c7173c071c5cd01c7203c071c81101c7184c071d06501c741e4071c5f301c70c34071c3c301c71ba4071c57301c7042c071c3ef01c7104c071c42301c710bc071c4c701c704f4071c2df01c7083c071c6e901c70464071c64101c73d2c071c02701c7089c071cb6101c7090c071c44b01c7046c071c10b01c73f84071cf1701c7191c071c46901c70b0c071c82901c73e9c071c5a701c716f4071c5ff01c7172c071c5fb01c7209c071c0e303cb41840f2d07703c90c36653830d822e19720f2d09103cb0d440f2cf4b03cb3c5c0f2cfe103cb1ba40f2cb6103cb04640f2c10b03cb090c0f2c64103cb191c0f2c42903cb01dc0f2c5ff03cb006c0f2422b992208ae653822b975608ae47d822b8b1608ae479822b873208ae265822b8fe208ae330822b8dd208ae0d0822b9a9608ae647822b8456321a14dcc890537104c14dc423053710bc14d40af861a24b2001cca9000700fc001c42d000713c4001c40f00071774001c5e50007178c001d18f0007467c001d11f0007186c001c7730007000c05743ad87a60eb21a8c5e906a30d44219c42b21150cf6520833d994e0cf63c9833d87e60cf660684ca8007295c001d06d00073274001ca41000704b4001cc950007329c001cc9700072394001d0170007037c001cc9100072eac001c46d00070cf4001c27900071f5c001433d81be0cf6236833d994e0cf6648833d97560cf652b833d993a0cf6644833d887e0cf664b833d91ca0cf633b833d82520cf6567833d89960cf6606833d8f260cf6072833d8d220cf62b2833d990e0cf63e4833d80c60cf6209877080073244001cca70007095c001c84b00073d34001cc8f00073254001c8e500072eac001c58b00073e7c001cfdf000739a4001cc890007037c001c911000709e4001cc93000706c4001c7d900071f24001cd4b00071e5c001c0c100073c5c001cf010007321c001c6c300070e0c001c0a10007018c001c7f3000710cc001c8f7000723e4001c745000700bc001c1c500073a74001cf3300073a0c001d09700070cf4001c1a70007000c239d055001511b6648846d994e11b664b846d91ca)) (q (ReplayFast.packedGroup 6 0xce62f488048637173c40742bb8576321a12ccf4b04b3323c12cc33904b3183412cc1430635052e249814b8296096664782598006096615a82598efa096612c8c8c8927329c249cbab1921120e48e89528857210423442c3991e0b0e33a82c38b12120a0d1cc870347028c2e1414b892a052e249814b991e052e64b814b854e052e161814b9096052e646814b9912052e215814b856e052e64b814b9926052e48e814b854e052e001814b8d6a052e464814b977e052e5fd814b9922052e31c814b8cbe052e3cf814b902e052e3c4814b90da052e32e814b82c6052e3d9814b8256052e0d1814b8382052e0a5866a88573224215cc8f0857325c215c2a708570b0c215c84b08570aa464640018be60006000842b8856423a24acca7092b2eac64844939912124e6488493992e124e6478493854e124e16184939952124e2ee8493994e124e4258493991a124e001849391aa124e5d584938926125640b84958f121256154849582c6125664984958d5612563c9884e8927325c249cca709272eac249c8d50927000c31c44878f262fe2153c5e7054f0a9c65444838b3a0b5a239cf3b10590d3e168834f86320d3e83b834fa11a0d3e843834f869e11ce2ed8473901611ce410860488db0294236c1a108db1c843df43f7992e0fde45e83f6865b10a4196c32d08db19fc1d94447886205fa207c413081f1cfc64943f989c202321dacc91076b1e741b4cbab0c710b0e1618369992e0da6647836980060da6648836991aa0da63ce83698c720da65d58ca68587321c161cc970587323c161c00305873244161c8d505870b8c161cca705872eac161c639058706c4161cc890587036c161c4ad0587193c161cc9f0587028c161c745058702b464e40e9887a03a621880e981d23272158cb5f05632dc40e2429b8ce20a6e6b28676832b02943b3413f992e04fe425826a82131914084c6470213068c08440038006324209dc84b074900fe0e2803f875219f2001cca70007000c01fc2a7007f322401fc03f0277037c09dc8db02772eac09dc13b027f1c7c09fc713027f1a8c09fc4cb027f321c09fc529027f300c09fc19f027f104409fcbbd027f17c409fc2a7027f322409fc85f027f324c09fc5eb027f1bac09fc737053504ee653813b800604ee153813b827e04ee158813b991204ee16e813b865204ee152813b809a04ee649813b8a3a04ee644813b833a04ee653813b975604ee01f813b91b604ee001813b854e04ee06f813b832a04ee1ca813b826a04ee091813b950a04ee647813b8bda04ee5b0813b8dea04ee09d8246856300fc158c8db0563000c158c2a7056304fc158c0df0563325c158c2b10587324c161cbbf05870fe4161c85f05872474161c36905871434161c84b058703ac161cc8f05870b7c161cca705872eac161c8db05870354161c4cb05871fcc161cc0305870ea4161c79317fd0ac664b82b1807e0ac646d82b180060ac615382b199120ac615882c384da0b0e09482c38b5e0b0e01f82c3994e0b0e5d582c391b60b0e00182c3854e0b0e2a682c3993a0b0e20782c384aa0b0e37582c38fae0b0e09682c394820b0e2b28702856300fc158c00305630a9c158c13f0563111c158c5af05630a0c158cc970563212c158cc8f05630b7c158cca70563037c158c0d50563189c158c3c30563163c158cbab0563132c158cc0305631fcc158c8590563211c158c8db05633224158c54d05630b0c158cc9d056319dc158c74705630ac41dac7df076b0ea41dac3b508db104c236c06308db321c236c69108db1aa412343b585be0ed621f83b5886a0ed621783b588460ed639a83b5898e0ed609e83b582fe0ed664f83b581420ed2158cbab0561111e64b8447807e111e46d84478006111e153844784d6111e2d782c288672cf4219ca5717fd0b0e65382c397560b0e64482c381be0b0e2a682c3993a0b0e20782c38dd60b0e09682c3887e0b0e52082c38e060b0e1618412881f329c207cbab081f2ef4207cc3d081f132c207c395081f1fc4207c1a1081f0fcc207c3c3081f1a44207c495190d0a6e21f829b993a0a1e0318412848f0704123c793050d05f60bd817d99a205f209fc40f027f325409fc003027f329c09fcc05027f0a6c09fcc89027f037c09fc13f048f0674219413f992a04fe602813f992e04fe48a813f8bba04fe223813f899604fe09f824797be091a223cc95088f30143c3440f992a103e001840f994e103e602840f8536103e644840f81be103e2078447833a10ce0918194881f000c207cca7081f00fc207cc97081f3254207c915081f2394207cc05081f14f4207cc91081f2eac207c75d081f0cf4207c28707e50fa60318096876b321c1dac9c5076b27241dac9e9076b1644303433383b21a1a161c6910587018c64342b1876a0ac62b287928537000c14dc29b054f3174653429b991e0a6e64a829b80060a6e01f829b85360a9e64b82a78bda0a9e64882a7994e0a9e26182a791b60a9e5d582a796c20a9e5b982a78dde1de214dcc950537000c14dcca70537301414dc915053714f414dc29b054f1794153c195054f04d4153c3f3054f2ef4123429b992a0a6e001829b807e0a6e647829b922a1b1a117c5ff045f180c314408d811a04ba001cca90007000c117c5e5192d06566538195899606565d58c9082670654099422b802e) (q (ReplayFast.packedGroup 6 0xafc15ccc8f0573325c15cc2b908c31654230cc9108c32eac230c461099b327c266c5db099b12242e94491978e124643681c088c33244230c8d508c3323c230c2810b9d0afe64782bf992e0afe15c82bf8b2a0afe64882bf97560afe15f8461991a153213ac0b904eb021413a442d850610b6646842d992210b6050842d847a10b6643842d8a96133215fcc91057f2eac15fc8d5057f1cdc15fc2bf085b327c216cb5f085b15ec64442bf87860afe64882bf97560afe64782bf89260afe05582bf88ba0afe140825c8573324415ccbab0573325c15cc8d505731cdc15ccc8f0573068415cc0830573197415cc7f30573132c15cc29105730f0c15cc5c30573124415ccc890573118415cc2bf0573327c15cc57b0573323415cc7cb057310dc15ccc8d05732cf415cc2b9085b0f0c216cc91085b2eac216cc97085b2354216c737085b10b42e6c58f0b9b104c2e6c6610b9b1fbc2e6457b878615ee648857b975615ee154857b892e15ee649857b990e15ee5e2857b8afe15ee3bd82b0885b0a0c216c281085b3234216c2b9085b2cf4216c413085b1fbc216c649085b15ec21645db953e19722e9c0a10ba7321c2e9c0a50ba7035437145cf991e173e24085cf88ba124a2e6c6430b9b042c21645a589261d4a2cacc910b2b2eac2cac8d50b2b1cdc2cac0d50b2b15342caca570b2b12342cacc8d0b2b14242cac1990b2b0a042cac7d10b2b166c2cac77f0b2b2bb42cac4890b2b05442cac0a50b2b16542d2c0ab0b4b02842d2cc9f0b4b321c2d2cb5f0b4b15fc2d2c9590b4b16942cb45cb8a9a172e20e85cb894a172e64685cb85020daa2e1cc910b8723542e1c7370b87323c2e1c54d0b87295c2e1cc8d0b8714242e1c1990b870a042e1c4970b8711dc2e1cc870b872bb42dbc57f0b5f110c31c459d886e167625087f48b230a0432a425f9922097e64b825f91aa097e2c9825f84be16461418591847a164620384888b171fb42c043ed87da162e28e858b8fe2162e149858b993e162e1ec861885a70e14169457396be15ce5b8876a8adf231415d456798d20f322a7c635193d0bce2a782f289e313c4179455b8c120bca25ec56f097b15b425ec52b082d0b6616c817e885b06a41584353873e0d4e61e851484e710fc5f942538172094e1398253897a094a119c23319290c663e58c9c85e70d4c179c2a708590b1e79f82c681ff04dc3e140ef98161a2a048ce4d0123393c048c0ef01fd022e045809181220bb203bd17300ef0c2403bc51900ef3ebc03bc5b300ef3f8403bc32100ef0c6c03bcf3f00ef141403bcfab00ef16b403bc5bf00ef20cc03bd06500ef41e403bc2f300ef325403bc14300ef009c03bc30b00ef3c2403bcf2100ef3cec03bc82d00ef3e9c03bc5a700ef16f403bc3f100ef418403bd07500ef424403bc33900ef01dc18cc841063311a418cc28f06330b2418cc1eb06331dcc18cc34f0633081418cc51b0be908ce35b823285a30b4418c444996c2112637484498d261e0a11bc85b089107ee0fd81ff83fe08da2acc8c90575153e4048ca887231f1c13541e18342078654881e18722327a02ec1e100bb105c02e45498b3615261f0872c8a7b197429ecbf30a7b0f0c39944c98786132629684c98992327a299c6d10a5332ac294c00f025d136e20b84db89b6070a290cb3d0a431c3464e4517991e145e05585178a5a05d226dc4e90add0d2e647834b870a136a04dc09b190d075e1a581d6858f207c16340298052145a28cc81f0a2d02a60548f248613200c792422d845a0c22113c2270611112e116844a83e307c441341f583ea203a0f9c1f310210b1e16388128a2f146440945058a2e2072185c30b0e9103a616f80e8861b0c346454117952a045a084c10919190c8e1918c8e89bf177426f44ef8e06329a26bc8d50ec90cf66bf833c889f1f6c227408198e6135a007c00f01010aee15d8c968927124c64544d58db6325a07ec0fd192d04ce0998c8a89a7162c64844c989a6329a1eec3dd194d12b662e870e88d70684235429585060a5214dc29b192d00ae021802a866714ac199417d82fa322a24dc2a70ba5074e06e81d2862b0bc418a443b8d521482148c3ed052110a615384298bd610a62f18558865b3f84196cc95065b050c196c5c1065b10ec196c749065b3c24196cf21065b3cec196c4d5065b20a4196cfa7065b169c196c5bd065b172c196c827065b200c196cf25065b207c196cf3f065b0b1c196c813065b3ebc196c5b3065b0c84196c5cf065b203c196c517065b2074196cfab065b16b4196c5bf065b1734196c811065b4194196d079065b07bc196c5b7065b16ec196c61306590f5e65383d7953e0f5a1a8cca706a3293438142bb922209aa03bcfe100ef00a403bc51900ef204c03bcfaf00ef325403bc14300ef170403bc43b00ef1d2403bc0a900ef3c2403bcf2700ef3cfc03bc51700ef207403bcfab00ef16d403bc32100ef173c03bc80f00ef3c8403bcf3b00ef135403bc82900ef3e9c03bc5b100ef16fc03bc5cd00ef204403bd06500ef41e403bc5a700ef16f403bc5cb00ef209c03bd06100ef41d403bd09100ef0d4403bc1ef00ef171c03bc5bb00ef184c03bc00100ef10a403bc07705770aec1ed4495993a1256836849586be1faa239cfa708e73c8423943ad993e0eb605583ad8a5a0eb2249c0ab0d65) (ReplayFast.packedGroup 6 0x21e648808791aa021e015808780de021e52f8087831e021e5d580878332021e5fc808784a2021e03f8087991e021e06a80878786021e0108087993a021e3f980878996021e0e280878a3a021e04380c7992a031e0aa80c796d2031e5c980c7818e04f664f813d95da04f63bf813d84fa04f60c2813d8a5e04f661d813d827a05ee044817b85960b520aacc9102ab2eac0aac4cb02ab1fcc0aac8d502ab14240aacc8f02ab0a040aac49702ab1f440aacc8702ab16dc2a440c79922031e46a80c796d2031e5ca80c7993e031e20380c788b6031e09e80c79912031e09c8400810f3244043c02b010f2eac043cc8f010f0354043c7f3010f0f0c043c8d5010f21c4043c661010f15fc043cc87010f0284043c211010d01be03780c7855e3222061cb690187030c2c9406f991e01be06a806f878601be648806f91aa01be015806f804201be64e806f975601be0aa806f992a01be03780c7828a031e14080c789ae031e24b80c78e72031e30c80c78d5e031e03580c787ca031e64480c780e6031e20980c7825e031e64980c78126031e04780c7990e031e64780c78502031e46a80c79756031e26580c78a3a031e02380c782f6031e20180c78032031e06382019956080610b82018a6e0806187826482f702141294047808e05ee024817b82f6080625182018d46197a049cc8f01270afc3df406f991e01be06a806f878601be648806f91aa01be015806f804201be64e806f975601be041806f852201be3f9806f899601be2c3806f8a3a01be237806f808201be140806f892e01be357806f990e01be64f806f88d601be644806f800a01be039806f882601be649806f8af601be5fc806f8f2601be34886aa80832da4020cc9f0083116c020cc8f00832da4020cc9f008302ac020cc9500830f0c020cc9d00833224020c07300830104037c59300df14bc037c09300df1494037c06f04031174100c2090403085c100c30f040304cc1ac4041993a0106644804180e601060978041862601061068041811a01020aac3c302ab00ac0aac02102ab32740aacc9102ab23540aacbab02ab125c0aacc8702ab32240aac07302ab104c0aacc9302ab0f240aac86902ab352c32f41459922051646a81459756051612f814596d2030e22e80c2816f012417e40878056021e647808781aa021e64880878eba021e65480878786021e04380b7850202de26b8844810f0f0c043cc91010f2354043cbab010f00c4043c283010f2e54043c25d010f2fcc043c1b1010f159419e40318ab20802015cc9100572eac015cc8f005731d4015cc5d0057325c015cca900570b84015c28500571afc015c2e500571654015c5c30057126c015cd17005712dc015cc9500573234015c0b70057324c015c1b100571e54015c797005721a4015cc8700571c14015c0a10057302c015c21f04cd0086647802185720086170802185be00866688021992e008664a8021804200ae648802b975600ae1cc802b981600ae261802b995200ae2a6802b905e00ae646802b993e00ae296849280433244010cbab0043323c010c2b900430b84010cc9700430084015cc8d0a9900861e18021992200865d58021991e008615c802185c2008664b802191aa008639b8021873e008616f8021992a00866688021828a0086259802180fe008652d80218522008612880218a1200860cc8021850200862c2802186d600861bf802186ae0086010802b810e00ae2ce802b8f6200ae1f6802b893200ae64f802b84ea00ae175802b96be00ae291802b856200ae33b802b995200ae0f1802b90e200ae10c802b8fd200ae32f802b8cc200ae187802b8e2600ae2bf802b820e00ae0be802b806200ae137802a810f2eac043c8d5010f12cc043c281010f296c043c251010f0dac043c59b010f01fc043c291010f160c043c599010f161c043c445010f0f0c043c37f010f1424043c737010f0e7c043cc95010f1104043c77f010f079c043c07b010f021c0aac2bb02ab32a40aac49302ab1fa40aac1b302ab1fcc0aac2a302ab06840aac3f302ab0bac0aa42bb992a0aee48a82bb8eba0aee60282bb83420aee1f981558a1605f20a2c3c3028b32440a2cbab028b323c0a2c2b9028b0b840a2cc97028b23540a2c737028b0b7c0a2cc95028b33440a2c5cd01cf0f0c073cc9101cf325c073c8d501cf3254073cbab01cf323c073cc8901cf0aa4073cccb01cf324c073c12f01cf2f14073c3c901cf2444073c86901cf0aec073c0fd01cf06c4073c19701cf197c073c28301cf098c073c71301cf1adc073c17d01cf19a4073c67901cf039c0a2c37d028b06cc0a2c14502ab05542f3c1c50bcf04043b845db9922176e3d884d68b9b32442e6cbab0b9b06842e6c7f30b9b1d742e6cca909272354249ca5709271074249c48d09271424249c69309271fa4249c1e3092721c4249c2810927197c249c66109270864249cd4b092706c4249c1c30927321c249c0b909271f8401742b9991e0ae615c8493892617362e685db852601322e7c3310b9f1dd425b45cd8786170e2ca85c3991a170e64885c39756170e14285c38ffe170e25b83308b2b0abc64444cd90d2197a249cc9109272eac249c493099b32342a644938572124e1578c8888c3323c230c49308c302ac15fc45d04b90ae664882b9992e0ae65d582b985720afe646854c8573)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cfc060c50501833eac060c5b501830c84060c5d7018339a4060cc8901831704060cc8d0183447c060c6c50183042c060cc9301833ee4060c4130183030408dc5ad0237019408dc0630237009c08dc5bf0237190c08dcc8702370e3c08dc30b023707d408dcbe50237154408dc6b90237116408dc22d0237112c08dc61302370dd408dce9d02373c8408dc44d0237185408dd0530237071c08dc2c1023720b408dd06302370b9c08dcfa9023741e408dc5310237169c08dd08f023716f408dc339023707c408dc1f30237418408dc2e902370b4408dd0750237423408dd0870237178408dc837023717f408dc32f0237075c08dd1270237449408dd1230237080c08dc40d0237081408dc51b023717d408dc55b023713c408dc5430237300c08dc54502372ab408dc93518b5038e64480e381b2038e1d480e3838a038e2c080e38dea025a06cc1e5191101de0378077991a01de0578077993e01de5b8807796be01de121807796d201de84b80779cd201de6448077991e01de0158077804201de64e8077840201de64a8077844a01de06a8077878601de78b8077a23e01de648807791aa01de83680779f3e01de5d58077a31e01de7a680778a1201de5fc8077841201de36280778f0a01de64980779f7201de31c80778cc201de2b28077882601de0608077821601de08d807780ca01de031807787de01de3a08077990e01de1418077a10601de21d807788b201de3e880778d4a01de1ed80779d3a01de2a48077928601de0fc8077a02e01de654807789e201de2108076815f3224057cc8f015f00ac057c021015f3274057c06f015f0804057cc95015f3234057cc91015f2354057c0ab015f02bc06cc07f01b3297c06cc42301b3094406cc4c701b31c3406cc17f01b30a0c06cc285080d02be64780af805602be01080af993a02be03780af840202be06a80af878602be64680af992202be46a80af975602be10680af81c602be10f80af850602be14280af862602be17180af84e202be3a380af948202be1e980af991202be64680af992202be3f980af899602be10880af875202be5fd80af81b202be2c080af823a02be0d480af822202be61e80af913202ba10fc3d3043f323c10fc727043f02cc28b421194820846644821183c6084636282118f0a084664982118cc208462b2821188260846085821186a208461f7821199520846141841e81c73224071cc9101c72354071cbab01c70944071c20901c71c34071c6c501c71e14071c28301c50836644820d991a0836648820d91aa083659c820d90b607760ee820d8b02025a100c0d504033234100cc9104032354100cbab0403134c100c2090403297c10042099922082646a82099756082612882098fe60ea2100cc8904033244100c8d504033234100cbab0403134c100c0d504030f0c100c17b0403327c100cb5f04030ac4100c3a904031bd4100cbfb0403324c100c1a90403104c100c06504031604100c64304030a0c2c7417b991205ee648817b91aa05ee5d5817b89a605ee055817b82a2055646a8155975605563f98155867a05561d4825082a315940a8c73102a306c404d40c5991a031664880c591aa03165d580c596d203165b280c596ba031659c80c590b6031664f80c5838a03165fd80c5991203160d480d880df3244037c8d500df00ac037c02100df3274037cbab00df323c037c06f018b03140a8c2e102a30b7c0a8c39902a320bc0a8cc9502a3327c0a8cc0b02a332240a8c08702a301cc0a8ca5f02a314240a8c11102a323c40a8c87102a309c40a8c3fb02a30a0c39341118cbe044611f8660818b3244062cbab018b00ac062c06f018b323c062c0d50cb902de43680b78922121a041cc89010701cc209406f992201be46a806f805601be010806f993a01be5d5806f991e01be1e1806f80de020e170808385be020e6688083992a020e04180b7806202de14080b789ae02de35780b78fa202de64f80b796e202de5af80b79afa02de29180b78fe202de65480b7991202de10c80b78fd202de03980b7861e02de04a80b794be02de1bb80b797f202de0cc80b78a9202de01780b7838a02de2218478812b325404acc91012b235404acbab012b104c04ac12f012b324c04ac0e7012b244404ac869012b2fe404ac3b7067900c646a8031975600c65b48031993e00c6043803194be00c61288031972a00c2043cc89010f01cc043c413010f324c043c3c9010f21a40434083992a020e1e180839922020e46a80839756020e0d08083810602563f98095899602563ae80958522025628e8095981a025665480958b0e02562c1809588de0256088809586da025609e80958502025626b80958e72025635780958fa2025610c80958fd202562a0809588d602566448095861e025603d8095812a02de03980b7816e031652f80c586ee03165fc80c5833203162a480c5805e03160a880c58afe165a05bcc95016f104c05bc12f016f324c05bc0c5016f244405b413d992204f646a813d975604f65b4813d993e04f6018813d972a04f65f9813d867a04f6644813d999604f6439813d8aca021e11f865e80df0f0c037cc9100df2354037c02b00df0084037cc9d00df2eac037cc8f00df0354037c06f010f297c043cbf9010f0664043c087027b0554063cc91018f2354063cbab018f0514063c27d0185) (ReplayFast.packedGroup 6 0x17e5d5805f98ea017e64e805f80be02ce646854c80ef166c03bc3c300ef125c03bcc8700ef323c03bc28100ef31d403bcc9100ef235403bcbab00ef068403bc4a100ef2bb403bc0770167327c059cb5f0af5017e059805f80be02e664780b9850202e61e180b9992202e65d580b998ea02e646a80b9993a02e639b80b9991202e652b80b989ae02e623b80b98172031664f80c596be15ea05ccc75017302ac05cc5db01731dfc24440b3834202ce1e180b3892e02ce64380b3991e02ce14080b3992202ce5d580b398ea02ce46a80b3993a02ce39b80b3991202ce52b80b38b9602ce26b80b388ee02ce57680b380ee02ce64f80b396be15ea03bc1a100ef324403bc48100ef06c403bc5af0995017e648805f9756017e63a805f91aa017e64e848c80570a04015c05f005715d4015c4eb005713dc10a4021991e00860158021804201da040cc9701032eac040c33101030614040cd1701033254040c5c9192501de03b8081992e020617080818526013203bcc9700ef0b8403bc59500ef323403bc3c300ef0a14037cc9700df3244037cbab0b9d0086648802197560086015802180ee0086010806f993a01be647806f991201be0378081991a0206042808181aa1972037c02b00df0084037cc9d00df01bc040cc89010310d4040c0770101021e648808790d2021e07e80878cbe021e38983c481033244040c8d501032eac040cc8f01030204043c2df010f20bc043cc95010f021c64f4081992202065d58081991e020606a865c80ef00ac03bc02100ef327403bcc8f00ef01bc03bc07701033224040c43501033234040c3c301033244040c8d501032eac040c08101670b84059c2df01673254059c4d3016702cc05cc1550173082405cc73101732b6c05ccc8701731f3c1f440b391aa02ce56880b395b202ce12880b385c602ce141869c810300ac040c02101033274040cc8f010301bc040c07701033224040c43501030834040cc8d01030f84040c3c301033244040c8d501032eac040c0d501030804040cc9501030204059cc9f01672dc4059cb5f0167038c059c28301671cec059c58f016702fc059c509016702cc05cc6610173159405cc3850173290405cc8d501732eac05cc2110173132c05cc3510173071405cc51d017332a405cc6f509c9020664780819922020610f80818b4a02061418081850a0b8a03bc3c300ef324403bcbab00ef164403bc46500ef0f0c03bc59100ef2da403bcc9f00ef324403bc8d500ef2eac03bcc8900ef10d403bc2af00ef021c03bc7dd028901be015806f80ee01be0378081991a02060108081993a020664780819912020604080859922021646a80859756021616f808599a202161cc8085905e021664a8085993e02162698085981602160a880858752021619e8bf28103323c040cc9101032eac040c02b010301dc040c0d50cb900a66468029830e00a6121802880ff2eac03fc8d500ff159403fc66100ff18e403fcc8900ff323403fc0d900ff01fc040c79301033024040c3a901032fec040c5810103192c040c4130ad501fe46a807f975601fe128807f97f201fe2a8807f8d7201fe1d4807f8a9201fe07f847e80ef323c03bc02b00ef008403bcc9d00ef01bc03bcc9100ef235403bcc8d00ef2eac03bc07700ff0b7c03fcc9500ff134c03fc0c500ff3f7c03fc2e100ff405c03fccd100ff0f0c03fcf1700ff447c03fd06d00ff322403fc08500ff01fc040ca5f01030a44040c25101031424040c19901030824040c58501030ea4040c2b101030684040cc2701032a54040c3a101030024040c1ad010306d4040cc9f010305f4040c15101030f4c040c081017315dc05cc3b1017314fc05cc09d017300ec13f408599120216648808591aa02165d5808589a6021604280b9993e02e66be80b9856202e60aa80b98dea02e639880b9992602e61438c86810b39a4042cc89010b467c042c3c3010b3244042c8d5010b3e7c042cbab010b463c042cf4d010b323c042c17b010b0544042c3d3010b0684042ca85010b35f4042ca8f010b2a54042c3f3010b0cf4042c3ad010b0ec4042c247010b4264042c3db010b3a74042c17d010b079c042cbf9010b0664042c18f010b02e4042c085021f0274087c2f3021f043c08dcbc70237056408dc6890237024408dcc9302374154005c1f7001501de6478077805601de0108077993a01de0378077840201de64a807781aa01de1e18077991a01de648807791aa01de5d58077991201de03b811b80fe046e52f811b8846046e128811b97f2046e104811b898e046e3c2811b8c72046e330811b853a046e057811b8aa2046e2a4811b8756046e0bf811b8142046e265811b8886321a057c283015f0a14057c313015f101c16c407780de01de6468077815e01de64f807796e201de5af8077848601de5b48077a2e601de84b8077991201de6478077805601de0108077993a01de1008077992a01de1128077828601de7f0807781aa01de1e18077992201de46a8077a0da01de5d58077a31e01de7a6807780ee046e071811b8506046e39c811b8b1e046e2b2811b8f26046e33f811b8052046e1d4811b838a03065fd80c18dea03060d480c185ea324a014ca4d00531594014c3db00531e4c014c66100530a0c014cf9f005307bc014c02901833ebc060c5c701833c5c060c3090183)) (q (ReplayFast.packedGroup 6 0x65c036c581081d017e0d0805f8786017e63a805f9922017e46a805f9756017e128805f97f2017e104805f89c2017e269805f8f0a017e64a805f8c72017e16f805f808e017e386805f8aa2017e64f805f8a92017e26580519922014622180519876014664380518ca632a2023cc91008f2354023cbab008f134c023cc95008f1e14023c661008f0a74023c2df008f3224023cc75008f0a0c023c0d9008f10bc023c423008f131c0574041811604ba018ccab006314fc1c9402b991a00ae644802b98ea00ae648802b91aa00ae5d5802b841a00ae59c8272802f0f0c00bc01f002f322400bcc75002f324400bc8d5002f2eac00bcc8f002f01cc00bc017005700ac018c2e100630b7c018ccd100633254018c095006300c4020c43f00830664020c2810083140c020c6af0083327c020c52300830ac4020cca900830864020c7e9008100ae00b802b991e00ae00f802b991200ae039802b878600ae63a802b992200ae46a802b975600ae06a802b818e00ae140802b8a0600ae24b802b8e7200ae357802b8c3200ae643802b80d600ae64f802b87ca00ae5af802b80be00ae21f802b810600ae097802b855e00ae2bd802b992600ae043802b84ae00ae024802b992a00ae049802b811e00ae647802b850200ae63a802b91aa00ae5d5802b899600ae028802b8a3a00ae132802b842600ae023802b805608aa02fcb5f00bf322402fcc7500bf324402fc8d500bf2eac02fc57b17f1005e6478017803e005e644801780e6005e1e1801798ea005e648801791aa005e5d580178342005e00b805f85c2017e16f805f99a2017e64a805f8eba017e09e805f9952017e140805f8a06017e357805f8432017e3f4805f993e017e020805f8562017e0cc805f887e017e19e805f8106017e439805f9926017e32f805f9222017e5e2850c8083078c020c8710083070c020c65f00831984020cd4b03a9005e01a8017803e005e644801798ea005e648801791aa005e01080179756005e64780178082005e14080178a06005e30c8017802e017e21f805f80ee2fe200bc01f002f008400bc035002f010400bc3c3002f323c00bc281002f1abc00bcc9f002f2d7c00bcb71002f140c00bc619002f0f9400bc739002f01ac00bcc89002f01cc00bcc75002f324400bc8d5002f2eac00bc083002f04bc00bcc93002f15ec00bc257002f2fe400bc049002f323c00bc281002f068400bcc75002f324400bc8d5002f2eac00bc4cb002f014400bc51d002f097400bc265002f084c00bc08f002f058400bc02b002d012636283a8802f324c00bc6e5002f005c024ccab009303cc024c04900bf128c3314051948201460d88051840e01462b2805186a232a2020c1a100833224020c073008331d4020cc9100832354020cbab0083323c020cb6900832d74020cc9f0083074c020c1110083132c020c06d00831474020cc93008321a4020c86b00830104021c43f07f500d663a8035992200d65d58035806a010e646854c806b324401acbab006b31d401ac8d5006b1cdc01ac3c3006b007c01acc89006b323c01ac073006b123401ac03500870a04021c37f00871abc021cc9f00870abc021cb5f008715ec021c2df0087334404a4035991200d600f8035992200d65d5803598ea00d646a80358e6e00d61e18035991e00d620e8035891a00d62708035850200d63578035993e00d65af80358af600d616f803599a202e200fcc9d003f007c01acc91006b2eac01acc75006b235401ac021006b323c01ac54d006b295c01ac41d006b123401acc8d006b066401ac4e1006b0a0401ac023006b0b7c01ac82f006b0e6401ac3bf006b325401acc9f006b130c01acc0b006b14b401acca9006b1a4c01ac219006b1fa401ac1e3006b21c401ac30f006b105c01ac661006b106c2ec402381aa197200fcc91003f2eac00fcc75003f327400fc01f004732342a6401f991e007e059801f8502007e02f801f85be007e64a801f99a2007e1e1801f9922007e5d5801f98ea007e46a801f993a007e644801f8042007e2a6801f94ae007e20e801f89ae007e23b801f877e007e0cc801f831e007e1b5801f8172007e062801f8952007e3bf801f82fa007e028801f993e007e291801f8562007e654801f83c6007e438801f8fd2007e10c801f8a82007e32f801f8cc2007e187801f9a96007e083801f84c6007e643801f806a007e3f0801f8466007e109801f8072007e11c801f8086007e009801f8046007a028cc8f00a30a04028cc9100a32354028cbab00a3332c028c0e700a306c4028c26300a30d84028c21300a3324c028c86900a30334028c05101fb197c07ec41b1099039e46a80e79756039e1e480e78552324a062cc91018b2eac062cc75018b3274062cc8f018b017c062c2df018b3344062c0b3018b135c062c0b9018b2354062c2e1018b039c39b40b991aa02e652b80b9831e02e60cc80b9991e02e614080b9877e02e61e180b988ee02e620e80b98a9a02e664a80b98e6e02e60d080b98b9602e63f980b9899602e63ae80b995da02e634980b9995202e60f180b990e202e63f480b9843202e62a080b98cbe02e633080b9861e02e622180b9820202e613180b9990e02e63f080b986c202e610980b9807202e601680b9802602e60fd823281673244059cbab016731d4059c8d501673274246405f9922) (ReplayFast.packedGroup 6 0xae7a6802b890200ae12e802b993e00ae84b802b82d600ae0ad802b82da00ae5af802b856200ae740802b9d3a00ae0cc802b8b8200ae1ef802b815200ae28c802b9f5e00ae0158035993a00d683680358b2200d639c8035855200d61578035822600d62bd8035a23e00d65268035830600d664980359f6e00d680b80359c9a00d612b8035816e00d68b48035810e00d635580358f1e00d62d98035804e00d60cd80358cfe00d664a80359fc200d61ed80359e1200d64208035a0aa00d61188035844a00d619080359e4200d622680358c0200d679f803588d200d618d8035905a00d62828035851e00d683180359f5a00d67d38035859200d62608035a0f200d62d6803583d600d61818035862200d6847803583e600d61f88035867200d682f8035869e00d610280358a3600d62fa803589e200d66018035955a00d648e84dc80571a4c20e40219922008646a802181be00865d580218c72008606d8021990e00863ca8021991a008663a802196ba00862bf8021964200865fd8021978a00861548c928017323c005c00b00430084015cc8d00573244015cc9700570b84015c8e100572eac015cc89005700ac01ac285006b035401ac331006b020401ac2a5006b064c01ac4b7006b061401ac883006b1e5c01acc95006b0aac01acc0b0e0900ae010802b991a00ae64b802b85c200ae1e1802b850a01ba010cc970b29007e0dc801f82e2007e2bf801f8922225a005cc750017323c005cc890017007c005c00b00430084015c085004731d4011cc9100472eac011c0d50cb9008664480218042008e21f80238016008e00f802398ea008e648802391aa008e5d58023991e008e64680238106008e6498023855e008e011802b85be00ae32e802b992a00ae3e78ace8047002c011cc7500473244011cbab0047323c011402982e21342010c00b0043007c010cc89004331d4010cc9100432eac010cc8f00430084014c02900573244015c8d500570944015c4e10057002c015c01f00572eac015cc8f005700ac01ac727006b20bc64f402b991200ae646802b80e600ae648802b91aa00ae128802b89c200ae5d5802b98ea00ae0cc802b965a00ae015803585be00d632e803582c600d61cc8035992a00d66058035838a00d643880358cbe00d63308035826a00d60d88035820200d61b080358d020ef2015cc7500573244015cbab0057197406a4029992200a60058029803e00a6644802998ea00a65d58029991e00a61408029991a00860428022802f1cfc138400b803e002e00b800b8056002e1e1800b991e002e644800b8016008601d80218e72008664680219922008646a8021804200a65d58029805200d616f803599a200d664a803589a600d619e80358aca00d60a880358e6200d60d88035993e00d6643803584c600d63ad8035856200d6199803581a200d602c836e8053007c014c017005300ac014c3c30053323c014cc890053002c014c03b00531ce4014ca41005310fc014cc8d005300d4014d06d005331d4014cc9100532354014cbab0053463c014cf4d00530804014c58f00530354014cc9500533f84014c56500531fcc014c029099500ee644803b887e00ee63a803b992200ee46a803b975600ee141803b850a00ee036803b86ce00ee0d9803b959e132a005c01f0017005c005c02b0017017c005cf1700173234005c035001741b4005c3c3001731d4005cc9100172354005c02100172eac005cc8f00170944005cbf900170664005c4e10017002c01dc70d0077154401dcc9f007735f401dc2b10077152401dc4d300771e1401dcc95007718e401dc2df00770144265400b9922002e46a800b98ea002e0c7800b9756002e0cc800b84a2002e7cf800b8786002e734800b9912002e8c7800b9e9a002e647800b8506002e144800b84ee002e142800b808e002e1b3800b880e002e80b800b8412002e1d4800b8562002e563800b9d3a002e0be800b81aa002e542800b951e002e56c800b836e002e64f800ba132002e1d6800ba222002e16f800b99a2002e8cf800ba23e002e799800b8dce002e1e9800b866a002e64a800b9fbe002e1d8800b882a002e1ff800b8ade002e01d800b813a002e179800b9926002e098800b8766002a02fcc8f00bf007c02fc01700bf322402fcc8d00bf00ac02fc05f00ef10fc03bcc9100ef2eac03bcc7500ef01dc03fc06d00ff0f0c03fc8d500ff008403fca4100ff01fc047c2df011f3344047c173011f3254047c2bb011f0cf4047cca9011f1594047c731011f06c4047cc87011f098c047c75b011f01643a8407f991e01fe00f807f802e01fe646807f805601fe02f807f948201fe63a807f992201fe0d0807f975601fe265807f878601fe644807f887e01fe03b807f80da01fe39c807f806a01fe836807f91aa01fe8c7807f9e9a01fe100807f8b1e01fe64a807f9fc201fe2b28029828600a611280298f2600a61a8802982e200a66548029a10600a629a80298a7600a60458029993e00a684b802980fe00a6014808f8752023e06082b080531ce4014cc89005310fc014d173005331d4014c1e3005300a4047c1c3011f13d439d408b991e022e055808b8c661c9a036cc8d00db31d4036cc9100db2354036cbab00db0a0c036c28500db011c036c06d04e101de0d087f280db3234036cc8900db038c036c3a900db))) (q (q (ReplayFast.packedGroup 6 0x1edc61c406f856a01be42a806f98f201be0378077864e09b2037c06f00ef2dac03bc85500ef31e403bcc9100ef01dc041cc8d01071e34041cc8901071bf4041c2b301070ab4041c3670107324c041c75301070e9c041c30d192901de15b8c8880df2eac648404380ee010e037804396d6010e42a804398f2010e64880438106010e5d5804391aa010e0218085836202163c480858f1a02163ce8085991a0216042808f992a023e644808f9922023e5d5808f8966023e64e808f887e023e37e808f87f6023e0d1808f81de327a042cc91010b010c042c789010b0b74042c2e3010b0e64042c65d010b3224042c719010b0684042c43f010b1bf4042c3fb010b06ec3e240439922010e0438043992a010e021808585c202160428398808719d4021c11500871fe4021c0431911021e16f808799ee021e31c80878396021e32e808781be0652042c2c504d5020e03b808399ea322203fc2f9192501de648807780ee01fe46a807f975601fe037807f96d601fe42a807f98f201fe644807f8dfa01fe042807f80fe020e16f808381063252042cc89010b2354042c855010b3234042c78d010b2ce4042c579010b0194042c413010b0c74042c017192501fe648807f91aa01fe644807f90aa01fe03f8085992a020e1548083855e1a5203fcc8900ff1bf403fcc9100ff0e6403fc65d00ff11b403fc3f500ff072c03fc1bb00ff0e6c03fcb2100ff2fec03fc2a90f3501de6488077907a01de646807791a201de63c8077991201de03b807f85c201fe16f807f827e01fe64a807f922201fe1568c9280ef322403bcc9100ef20f403bcc8d00ef1e3403bc8d100ef01bc03bcb6b00ef215403bc07700ff0cfc03fc06500ff01fc041c3a701071bf404b407f9756324203bcc9100ef20f403bcc8d00ef1e3403bc85500ef2dac03bc1cb00ef322403bc8d100ef01bc03bcc7900ef325403bc07700ff1bf403fc46d0cb901de5d58c9080df2154037cc7900df3244037c0eb00df33ec171406d991a01b6644806d83ba324202fc75315dd01466468051967601466488051878601465b4805196ba01465b280518d9601463a6805187aa014664f80518bf2014636780518fde01460f48051836201462a58051990e01460178051868a0e12011cc8900470084011c02300a3037c028c0db00a3321c028c1c900a30adc64640239912008e0108023991e008e02f802380a2008e21f802380da008e41e8023841a008a036c02100db017c036c05100db327452b405f9672017e41e8c8c80a33224028c02100a3323c028c05100bf10f402fc83d00bf083401140518042014602f8051993a0146028806d992201b6647806d81aa189a028cc9100a32354028cbab00a331e4028cbff00a3323c028c3c300a3164c028cb6900a32d74028cb6500a306c4028cc9f00a318e4028c56500a30144036c85b00db2e64036c30100db3234036cc8700db030c036c46100db1aa4036c1a100db2bb4036c7c30995014605580519922014646a8051975601460d880518c72014663c805197fe0146644805180a201b60d0806d88ca01b64fd806d95da01b6265806d888601b6643806d839e01b62fc850680bf322402fc02100bf323c02fc05f00db10fc036ca5700db3274036c83d00db0834011405f8506017e648805f91aa017e5d5805f9912017e63c805f8042017e647805f80da017e32f805f80be01be64e806f887a01be41e806f991a01be59c806f97fe01be2c0806f882601be649806f856601be44e827080bf324402fc8d500bf31e402fc31300bf0a0c02fcbab00bf2cdc02fcbff00bf158402fc28500bf155c02fc28100bf09c402fc36700bf017c3a9406d992201b646a806d98f201b6189806d850601b65d5806d991201b6010806d991e01b62b0806d850a01b62ab806d850201b6138806d86ce01b6646806d8e2601b659c806d97fe01b602f806d993a01b621e806d81aa01b6106865c80bf0e7c02fc42d00bf27ec02fc48900bf068402fc46500bf2bb402fcc4b00bf0dc402fc51d09950146648805198f2014624480518e26014615982e28043323c010cc910043002c010c02100a3325c028c2e100a32384028c28500a3037c0404035853a3252010cc9100432354010c00b0043037c010cbab0043323c010cc890043036c010c6390043197c010cc8700431e54010cc8d0043008401ac2df006b325401ac869006b0aa464940219922008646a80218016008606f80219756008664480218c72008606d8021990e00863ca8021804200d60d880348077324401dcc090077124401dc2a9192500d66468035991e00d61408035890200d664f8035992200d65d5882e80570d84649401f991a007e63a801f9922007e46a801f9756007e647801f84a2007e5fd801f949a007e140801f8902007e64f801f8552007e548801f93ea007e649801f9872007e268801f978a007a010cc9100432354010c00b0043037c010cbab00433224010c6390043036c010cc8700431e54010cc8d0043197c010cc8f00430084015c2df00573254015c86900570aa464940219922008646a80218016008606f80219756008664480218c72008606d8021990e00863ca8021991a00866478021804200ae140802ba2e600ae1e1802b9e3200ae3d2802b8cbe00ae082802b836200ae7cf802b9cd200ae63a802ba31e) (ReplayFast.packedGroup 6 0x3274033c06700ef0cdc3504073991e01ce16f8073992201ce0d88073804601ce2c78073890201ce60080738786077a014c2b1005101b646a806d975601b6128806d833201b60c881c480a32eac028c78500a31e54028c79700a300fc028cc8700a330041c140438b4e010e26080439f72010e147804389c610aa01dcc8f00770b7c0444023991e008e16f80239922008e3c280238f2a008e3cb80238b1e008e6438023838a008e29580238142008e0f48322803f0ad400fcc79003f324400fc01f004703ac011c0930047010c011cc8f0047008c01dc03b00a33234028cc8900a3067c028c3a500a304a4028c05100db01b4039c1b100e7073c039c56500e71984039cc8700e71aa4039c07300ef0aa4649407398f201ce44e8073816e01ce12b8073950a01ce5ca8073973a01ce2878c3880db31e4036c01f00db00ec036cc8d00db3224036c06d00e70aa4649406d80a201b603b806d81e201b663c806d992201b600f806d865601b6021806d991e01b6049806d81d601b6011806d807601b6646806d891a01b664e806d991201b6039806d80da02562c980958252025644e809586aa02560b1879280ef31e403bcc9100ef007c03bc04300ef323c03bc09300ef008c03bc03b00ef323403bc48d00ef327403bcc8900ef01cc03bc11100ef0f2c64f406d891a01b664e806d992201b60368077879601de0888c9e80a331e4028cc9100a3007c028cc8900a304a4028c04300a3323c028c09300a3008c028c03b00a33234028c32b00a303ac028c65f00a318e4028c06d00a306c4028c59300a30aa4028cc9300a321b4028c89d00a30d54028c1630f2500ee42d873c8047008c01dc2b71911008e63c8023803e008e646802390b6008e1d28c88803f31e400fc093003f00ec00fc48d003f327400fc043003f008400fc003003f008c00fcc8f003f324400fc65f003f18e400fc1b1003f322400fc051003f323400fc651003f01cc00fc06d003f164c00fc077003f037400fc0db003f321c00fc01f012b138404acb21012b0d8404ac57f012b0ca404acc93012b19dc04ac911012b21b404ac89d012b325404ac355012b0dec04ac793010b302461c40778b2601de0218077991e01de63c807781aa1972036cc9100db0b84036c2df00db19dc036cc9500db01dc036c8730679014664880518086014601d80518042014663c805180460146194814e807700ec028c2b7191100ee63c803b992200ee011803b991a00ee0a7803b85663222011c0930047008c01dc003007718e401dcc89007706c401dc65f0077041401dc0950077325401dcc790077014401dc06d0077010c01dcc8f00770b7c01dc03b010b15a42c9403b8cba00ee1ca803b951e00ee567803b97f200ee01d83fa80db024c036c04300db323c036c09500db3254036c2df00db008c036cc8d00db000c036cc9100db021431c40519912014615b8051804601460018051812601466488051991a0146028806d990e01b63ca863880a33234028c85b00a3010c028cc8f00a30254028cc9500a30b7c028cc8900a31d4c028c09300a331e4028c0a100a3036c028c1e100a31224028c17f00a303a4028c3cb00a31974028c13900a3327c028c0b500a320ec028cc9300a30144036cc9d00db018c036c3f900d9025601180958126025604a80979912025e00180979922025e32f809790d2025e1548c92812b008c04acc89012b024c04acc79012b324404acc8d012b216c04ac095012f123404bcb39012f327404bc455012f160404bca5f012f000c04bcc89012f0ca404bc56f012f324c04bc413012f036c04bc1c9190d0256646809590b6025601180959912025663c80958652025615680958ade324a011cc890047010c011c02100470adc011c0430047323c011c023012b0b7c04acc95012b0b8404ac021012b322404acc79012b323404ac85b012b15bc04ac2ad1925024e5d58c90811f21ac047c78b09f10226647808984ba0226295834a810b15a4042c55d0b1d020e0e6808383b2070a03bc87100ef23c403bc4b507f500a664f8029950e00a60148c3880df21cc1f9404380de010e02180779922157a021cc91008701bc021c79d0087321c021cc790087010c03bcb6b00ef215403bc2e300ef0784313406f80de01de1938077992201de5b5807780ee020e0d0862680ef01dc041cc9101072eac041c0890107010c041c08f091101de0418077992201de46a8077975601de5b5807790aa01de63c80778a2601de042807780ee20c2047cc91011f31e4047cb6b011f2eac047c621011f0f8c64f40899922022646a808981be18e2041c06f01070c9c041c08301133244044cc9501132dac044c8550113045c3134085992202165d5808591aa021638e863881073244041c8d501072eac041c0df0c7101de648807791da01de47b8077912e01de38f8c3880df3244037c06f00ef235403bcbab00ef215403bcc7900ef09b403bc07701071564041cc9301071234041cc9d01073224041c58b01071bf4041c4130107297c041c25101072ce4041c2a9191901de63c807790aa01de648807784e201de178807791aa01de136807785c601de5d58077808601de5b58077992a01de03b80839912020e37e830c808302240204077992a01de64880778e2601de03b8083853a225a03bc71700ef1c6403bc7bb00ef)) (q (ReplayFast.packedGroup 6 0x66362801980ca00662708019993a00663748019825e00661e08019811a00663d6801983d200660cd80198032025e02d80978a7e025e14a809784f6025e17f8296812b00c404ac84b012b324404ac78d012b003c04ac0a5012b039c04ac911012b322404ac0c7012b034404acc7b012b007c04ac097012b129c04ac757012b0f0c04acb79012b2dcc04acc9f012b0ee404ac45f012b327404ac547012b13fc04a4097992a025e16f80978156025e06a8097993e025e5bc865c812b00c404ac84b012b324404ac78d012b003c04ac0a5012b039c04ac911012b322404ac0c7012b31ec04ac01f012b0adc04ac4bb012b198404ac565012b226404ac547012b327404ac095012f03042534095992a02560628095812602565b9865c8063003c018c0e700632444018cc9500630bc4018cc9100633224018c0c700630344018cc7b0063323c018c2df00630284018c0d50063321c018c795006300c404ac23d012b010404ac4630cc1010628e84ca8063007c018c00f0063323c018cc890063031c018c0d10063039c018c91100633254018c0ab00630b7c018c0d500630284018c0db00630294018c9190063246c018cc7b006300c4020c859008324d40204069992201a60508069990e01a63ca8069815601a605c8c9e80833244020cc8700831e54020c2b700831984020c89900830104034c56d00d31384034c4fd0ac501066438041992201063ca80418c72010635480418aca01063628041993e01062cd8041808201a631180698c0601a630b8069993a01a632d8069828e01a63ac8069897e0702020cc870083190c020c04100d33274034cbf10e95010664f80418ae61b8a018cc8900633244018c0c700630344018c0e700632444018cc950063323c018c00f006302ac018cc9f00630284018cc8700631e54018c2df0063007c018c0db00630294018c2b70063025c018c661006318e4018cc9d00632264018c4fd0063192c018c647006315b4018c603006314e4018cb5f0091003e073800f923a003e654800f9222003e64a800f818e003e644800f98f6003e00f800f9922003e007803181d600c60cf8031827600c61958031804600c6647803181b600c616f803184c200c612e8031844600c610e80318d1a00c625e80318aca00c631c8031868200c604e80318aea00c62cd8031990e00c620b803188b200c63548031817600c605e8031806201060d080418a1e132a018c19f006303ac018c0d1006305dc018c4090063131c018c1e703b5003e063800f81ce003e488800f992a003e0078031909600c664880318f1a00c6644803181a200c663d8031856e00c615980318cc200c61b38031913200c63a980318c9600c63df8031834200c63f98048801f039c007c911001f3254007c91d001f0bc4007cc89001f031c007c0d1001f31ec007c01f001f323c007c0db001f0b7c007c0e9001f0a0c007c281001f0a14007c277001f0a24007c367001f1d4c007c7bf001f05fc007c095001f03d4007c133001f0504007c041001f003c018c4e10063192c018c8990cc1003e654800f81a2003e007803191321982007c547001f191c007cc9d001f0194007c12f001f003c0184041827201060a0804185be01066548041992201060d880418f2a01062a580418446010610e8041859a0106346804189be010602080698a7e01a62bb806980d21752020cc87008332ac020c69f0083013c020c349008301040df40e9991e03a664880e9991203a606380e981a203a607380e9922203a664a80e985be03a606a80e9803e03a606d80e9923a03a665480e998f603a62c780e984c203a612e80e9816603a610b80e9844203a610e80e98ada03a62ba80e9868203a620b80e98cc203a62b280e98c7203a62cd80e980d603a664380e983a203a644c80e98d4603a635480e98f7e03a60bf80e9812a03a609980e9894a03a60a080e981d203b649a80ed8a1e132a074c54701d3191c074cc9d01d30194074c3e50a51039e64480e7855a324a06ec0fb01bb03b406ec0b50e45036e1e180db8a5a0de2011cc8f00470b7c011c1b10047008c06dc4810da9027616f809d94be027621e809d8862027604e8c9c81b331ec06cc01f01b3194c32e40b3816618e205cc4e1017313f405cc4ff0173327405cc3070171034664880d181be1b5a063cbab1921031605280c581be031664880c58142031666880c58156031612d80c581aa031664380c5993e03162b680c596f203162cd80c59062031626c80c5845e03160de852681830f0c060cb790e4902ce06f80b389fa02ce64e80b389e602ce27380b3991e02ce64880b385be02ce31980b38166030619180c181aa03061e180c18a5a03061ce80c1990e030626480c18d220302061cc0b018730343d340c189a203060b8848e8173327405cc0a5017302ac05cc0a10173327c05ccc8701732a4405cc9ed0173188c05cc95901731b8c05cc6430173181c05cc63701732d7c05cc10d035502ce27980b389ce02ce27e80b389c202ce64780b385be02ce31980b3864602ce29680b3873a02ce2a78c86815f323c057c1d906450276202809d993e027604e80af834202be54a8176813b14b404ec8350b51025e64f80978a8e025e3da80978ba6025e3d482b0812b0b7c223409385be024e06a809381ba0dea011c7f3004501de10d830c80cf) (q (ReplayFast.packedGroup 6 0xfe06d803f801600fe16f803f8b1e00fe63d803f8a9a00fe64e803f807e017664f805d87a6017631c80598006016605f808a807f002c01fcc91007f2eac01fc0db007f0b7c01fc58f007f31ec01fc7f1007f017401fc903007f000c44b400b9926002e644800b992a002e005803f807e01661548c8c80a31154025c5810097297c209403f992200fe007803f98f600fe647803f909600fe647803f8f1a00fe5d5803f89a600fe2b2803f867a00fe647803f8f1a00fe5d5803f833200fe34c803f8dd21622005cc9300173224005c00b007f0aa464640238ef2008e3de802396c20e52005cc910017003c005cbab0017036c005cc9500173224005cc7b00171534005c0d100173274005c04b00172454005c12900170144005c00b0047327c011c3d30047008c01fc69b007f321c01fc731007f18e401fc003007f148401fc33d08a9002e602800b9922002e5d5800b9522002e345800b8dbe002e61c800b801600fe5b8803f800600fe0c5803e80a30144648404b9922012e007804b9756012e63d804b8a9a012e64e804b9912012e068804b803e012e06d804b992a012e649804b9952012e02c804b8156012e1e9804b8676012e270804b88aa012e52f804b9482012e032804b809601a6001806980d201ae425806b8276119a034cc9100d32eac034c00b00d309e4094404b9922012e5d5804b809601a6037889680cb06c4032c7950135016664880599756016663d8059993e01661f18059992a01666448059992201666548059993e016654880598096016600f8059801e01665d5805998f601662a68059993a016606d80598006016639c805981a2016602c805d98f60176648805d99120176007805d97560176068805d80160176094805d8fe20176478866080b3324402cc1b100b31e5402cc58f00b3321c02cccd100b3018c02cc26300b30d343ad404b9922012e5d5804b8c72012e648804b801e012e5d5804b98f6012e3c2804b8cbe012e4398154801f3224007cc7b001f3244007c00f009717b4025c5dd009732a4025c04b00b30a0c02cc3f700b30ab4649404b9912012e0258059856e3232025cc910097003c025c05d009731ec025c5ed00971774025cca900970164025c3f70097000c025c04b00cb212c032cc9500cb01cc31c405d9756324202ccc8900b30ab4649404b801e012e2ee804b9952012e2f6804b8006012e63d804b9922012e48a804b980a012e228804b82f2012e1ca804b958e012e31c804b89a6012e262804b834a012e3cb83ea807b06c431c403b81be18e2018c86d00631a4427c400f801e00c66468031856e3222011c1a108a100666478019861e00ea007cc89001f31ec007c00f00330064011c28300470acc135401998f600666448019801e006600c8023856604fa00cc0230033323c00cc0ab0033007c00cc0690033324400cc0c70033036c00cc56d0033028400ccc870033016400ccc7b0033322400cc0d10033003c00cc12900330064018c0a5006300c401ec0d5007b163c01ec59b007b33d401ec2b7007b0ab401ec2b3007b0a6c01ec26b007b1d1c01ec761007b211c01ec04b0079016664f8059814a01661b9805992c614e201ec031007b31ec01ecc89007b04a401ec0d1007b035401e404b8c72012e362804b993e012e032804b8f9a012e301804b8c2e012e32e804b825e012e32d804b8eb2012e158804b8b2e012e5e88248807b31ec01ec7f3007b0ee401ec0490c8500c663d8031992200c66688031991e00c63c68031806204fa011cc7b00473224011c00f0047008c01ec2b3027d00c61d3862c80470064011cc7b00473224011c00f004704a4011c0c70047007c011cc8f0047036c011c023006300c401ec25d007b098401ec04b007b1b3401ec3c9007b325401ec0b3007b15d401ec06b007b323c01ec221007b085c01ec04b007b04a401ec0d1007b0adc01ec2b3007b33d401ec62f007b122401ec17f007b04cc01ec099007b00f402ccc9d00b30f94299403d8c7200f62b2803d8d8a00f6647803d825200f6068803d81aa00f6648803d8fe600f601e8059990e016631180598d5201663b58059800e017201ecc8f007b02bc01ec1d9007b13ec01ec1e9007b017401ecca9007b071401ec12d095900c6648803185be00c61e38c9480473244011c01f0047031c011cc8f0047036c011c019004731ec011cc890047003c011c0d1004706c4011c79700471e14011c7950047163c011c7ff0047098c011cc8700470b7c011c26b00473254011c7d700471f54011c7c9004721a4011c65f00470ab4011c7710047033c011c07f00470394011c3f30047132c011c7f30047030c011c1c5004704dc011c12d004707a4011c1a70047195c011c4fd00471d6c011c06300470334011c05900471f040174019991200661568c92801f031c007cc89001f31ec007cc91001f0bc4007c0e7001f2444007cc95001f003c00cc019004704ec011c32b0047059c011c1570047008c018cc8f006302ac018cc9f00632a44018c0410063128c3304019801e0066052801981ce006648e801999520066648801999120066063801981a2006600f8019806200663c680199096006604a80198a0200661268019807a00665bc8019993e00665b9801996c200661e180198f1a006615b80198566006667a80198212006630f80198bf2) (ReplayFast.packedGroup 6 0xc005c00b007f18e401fc3b5007f1aac01fc1b1007f1e2401fc09b007f014464e4039803200e60148039829600e66488039975600e60018039801600e664880398c7200e632f8039836200e643480398fba1202014c03900533224014cc7b005300a401fcc8d007f04ec01f4029801600a66488029801e00a65d580298052014e33080538aca014e01c80538032014e00f805389ae014e43580539756014e63d805380a2014e64e805387a6014e30c80538ce6014e0b18053823e02da028cc7b00a31cdc028ca5700a32f1c028c4490ce500fe005803f992200fe007803f975600fe014803f8cc200fe435803f879200fe64a803f807200fe01d803f98f600fe37a803f909600fe374803f822e197201cc0290073006401cc00b0073324401cc00f00732eac01ccc89007331ec01cc01f0073323c01cc021007304a401cc039007f22743304039975600e612b80398e6e0af2014c0190053002c014cc910053003c014cbab00533224014cc7b0053007c014c1b1005300a401cc6fd00731e3401cc79d0073323401ccc870073135c01cc1a30073028c01cc0610073327401cc02f007300e401fc213007f0f3401fc345007f014c30e4029991e00a62408029804200a6170802985be00a607580298f9e325200ccc9100332eac00ccc7b0033327c00cc3e30033327c00ccc9100332eac00cc0290033014400cc019007f000c31c4019801e006600f801999220066646801989ae00666478019807e006664a801985be00665d5801981b60066548801980160066644801998f60066010801981d600660ce801990be006665480198fd2006610c80198032016602c866080a3327c028cc9100a3003c028cc8f00a300fc028cc9500a30b7c028cbab00a3036c028c02900a33234028c49700a3321c028ca9100a3002c028c1b100a3352c028c25d00a3197c028c05900a301440104059992201665d5805998f6016618a805982ae016602084a280a33244028c00f00a32eac028cc7b00a3002c028cc9f00a3323c028c03f00a33254028c2df00a3007c028c0db00a300a4028cc8d00a3125c028cc8700a310ec028cd4b00a33224028c65f00a302dc028c00500a30494028c6ab00a30f6c028c2a900a33edc028c2af00a3405c028cf9f00a31e2c028c7a500a3135c028cf1900a30894028cf4d00a32a44028d09700a3463c028d19f00a31fc4028c7f300a313bc028c2f300a305a4028c06d00a31e3c028cca900a3295c028c5e300a30cec028d06d00a339a4028d11f00a3166c028c32d00a32b9c028c7531d3900a66478029993e00a601f8029992a00a616f8029992200a60078029975600a606d8029801600a663d80298dea00a62c78029805201460018051912e0146417805190d60ac2014cc7b00533244014c00b00533224014cc9f00530144014c19d005303ac014c85f005332a4014c00f00532eac014ca9100530104014c31500531534014cc9d0053323c014c03f00533254014c2df0053007c014c0db00531ce4014c53b005300a402cc4f500b30b4c319402998f600a66488029801600a66448029993e00a60288029833a00a6075802990be00a66548029803e00a60078029975600a6647802981b600a65488029833e00a601f8029992a00a616f80298b1e00a637a80298b5200a619d802981b200a652080298b3600a66438029993e00a636280298052165a028cc8f00a300fc028cc9500a30b7c028cc9100a3003c028cbab00a3036c028c58f00a30084028c0030c7100fe648803f801e00fe5d5803f801600fe644803f98f600fe488803f90d200fe094803f804200fe001865e80173224005cc930017002c01fc2a91919002e005803f992600fe648803f801e00fe5d5803f991200fe63d803f803e00fe2a6803f81a200fe64e803f807e01466478051829601463c680519096014609d805180a2016664f805987a60166025805989c2016630c80768097115402540519922014663d8051807e0146647805197560f8a01fcc91007f003c01fcbab007f31ec01fc54d007f327401fcc89007f034401fc00b007f324c01fc0db007f0b7c01fc58f007f00fc028c84b00a304ec028c05900a3000c028c05100bb324402ecbab00bb00fc02ecc7b00bb0f8c64f4059992201665d58638807f002c01fc2df007f324401fc01f007f003c01fcbab007f036c01fcc7b007f153401fcc9d007f00fc02ccc9f00b30f4c02cc05900bb324402ecbab00bb036c02ec00b00bb0b7c02ec58f0c7100fe63d803f992200fe007803f80ba00fe001803f804200fe18a803f991200fe0cf803f81d600fe00f803f975600fe06d803f807e0196005806585be01962c78065992601962b280658cc2019614e80659522019606d806598f601962a68065993a019641780658fe2019629e80658a3a019652680658532019616b80658a1e01962cd806587ce019627a861880bb324402ecbab00bb036c02ec00b00bb0b7c02ec58f0c7100fe648803f801e00fe5d5803f81b600fe005803f85be00fe2c7803f98f600fe2a6803f993a00fe644803f81a200fe649803f807e0176425805d8276017602e8065993e019631c806580060146290805080bb31ec02ec03f00bb324402ecbab00bb036c02ec00b00bb0b7c02ec58f00bb1a2c02ec9030cc100fe648803f803e00fe007803f9756))))) (q (q (q (ReplayFast.packedGroup 6 0x323400cc2a900330abc00ccc9300330064033c67700cf329c033cc9100cf2eac033c51100cf2f1c033c89d00cf197c033c66100cf1044033c81500cf205c033ca8b0135016e4648762801f0ad4007c84b001f3234007cc89001f0abc007c023001f003c02dcc9f00b7324402dc3dd1915003e648800f9096003e646800f80b6003e281800f9912003e21f800f8132003e1e9800f8552003e157800f9926003e04e800f9952003e267800f8786003e653800f801e019e63a80679756019e645806782c6019e1a38067813e019a055ca4106a1028e637885e80b7327402dcc8900b7212c02dcc8d00b70adc02dc2a900b70abc02dcc9300b7291402dcd7900b7324402dc09900b7329c02dc05b01472eac051cc750147095c051c65f0147227433b409f948a027e648809f875e027e208880c813b31a442f405b8132016e653805b8016016e63a805b9756016e645805b8822016e0b1805b9516016e40d805b80b6132a04dc05b1871019e0338c8681331d4c04ccc8b0133002c653403180623242023cbab008d025e05280978c9a097204ac8cd0ea902361578c9681173a0c045c6d31d01021e54f808796e2197203fca8b0df100be1a1802f81c200ba03bcd0d04c501ce00580738efe322a037c00b0f5d01b6634848280d70eac2a8406982421a5a032c2a700cb177c032c179195100e642d803880c3322c030ca9f0fc9017664f805d953e18f202dc1810c7d016627f83a280a7027c6474051801601466458a94809717741dd4047994e011e00580479916011e63c83d6807f0f3c01fc53f0ae100e663c8366805b1274016cd0d059d00a6152802986c6324a011c019192d007e21b801f8872007e21a83188033002c653401789ee005e6478017861e0e32009cf3b00272104791400b856a002a007cc91001f2354005c00b001f0a0c007cc91001f003c009c01f0027008c009c28b0027101c009ce9d0027004c00bc017003331ec00cc4d50033325400cc1430033170400cc3df00333f8400cce69003309ac00cc3f70033405c00cc28100333d2c00cc5ab0033322400ccbab00331bf400cc32b0033463c00ccf9f00330064014c1ef00533c64014c0a900531464014cfaf0053171c014c5bb005300a4016c565005b1984016c89f005b2274016c899005b226c016cfb7005b2fe4016c737005b3c04016ce4f005b16cc016ca4d005b2b3c016cadb005b1e4c016d06d005b3c24016c027005b0c84016c3db005b447c016cf21005b2104016c31b005b3d04016c44d005b184c016c505005b20b4016cfab005b3e9c016c5ad005b169c016c5bf005b0964016c833005b0fc4016d19f005b0f8c016c4cb005b0bcc016d099005b05c43fe4029804600a66448029802e00a664880298f3a00a60d88029801600a663d80298b5600a65d580298dfa00a61f18029993e00a60d18029815a3272011cc8900473244011c00f00472eac011c01700471bf4011c013004731ec011c00b00470cac011cc8d0033324400cc78d00332eac00cc6f500330a0c00cc36300331b1400ccc9500331ba400cc1170cb9005e009801798f6005e64880178016005e19580178506005e00780179756005e6448017991e005e0108017850a005e14080178006005e2ac8017991a005e64a801781a2005e37a801785be005e06a80178fe6005e3838017802e006644b801990d60ea2009cc9300273224009c01300330aa464640138016004e10780139926004e0098019801e0066648801998f6006664480198016006614180199756006600c80238dfa008e19580238a9a008e64e80238096008e59480239666008e01c80238cc2008e1898023804600a664a8029853a00a60168029807e00a63f98029899600a607180298a3a00a62118028807f0a0c01fc1af007f11b401fc44f021100b6648802d801e00b65d5802d98f600b62a6802d993a00b6005802d865600b6023802d81aa07b2009c00f00273244009cc7b00273224009c00b00272eac009cc9300270064009c32b00271534009cc9d002700e4009c3130027007c009c31f00270a0c009c407002709ac009c24b00273244009cbab00271bf4009cc930027012c009cb3300272ca4009c03f0027327c009c3d300271384009c6390027000c009c6610027008c009cc950027021c009c29d002733dc009c3c300272d84009c6e9002715dc009c0e30027078c009c1190027042c009c05b0027297c009c42300271684009c64100272fe4009c0a5002711b4009c7bf0027132c009c0dd002702d4009c51d00270e44009c2a10027034c009c35300270b3c009c0c90027004c016c02d00a302c4028c23500a307fc0fe403f8cc200fe141803f992200fe345803f96f200fe28e803f8f7a00fe64a803f810e00fe14e803f85ae00fe12082c28073322401ccc910073006401cc78d00730aa4646401998f600666488019801600661958019850600660078019975600666448019991e006601080198502006664680198a9a00660688019993a006600c804a805310bc16a40199922006600780199756006663d8019801600661408019991a00662a68019993a0066644801981a200660018019865600660238019839200661d48019990e006636187f280173224005cc910017003c005cbab001700e4005c6fd00170064005c0290017052c005c0ab0017) (ReplayFast.packedGroup 6 0x31e63087f68153000c3604093a132024e4e590968123031c009405b8b36016e1ec805a81030cec654407b8be201ee1ec817480bb000c02ec01300bb029402ec0a700b901de0528077836201de03b847c806300c4643406b80d6004a023c003008f004c023c633008f0e34023c0a5008f3314023c6d90c79010e00180438c7a010e23e8638805308ec64e4027808e329a011c0031d35004e64580038006329a000d06d000307bc000cf1700031704000c3df000302a4000c2c700033ebc000c5c7000316ec000cf3f00031414000cfab000316d4000c32100030c6c000c61300033234000c079000301ec000c35f00030244000d0630003009c000d0790003089c000c0430003004c000c00100470c44011c5bd004720cc011c3f10047417c24a40219906121a005c00f0c65000e01080038006002e0058023992e008e639802880432eac6484003800600860058021992e00861528c888007002c001cc970007008c001c2dd0007324c001c0db00070204001c00300433224010c19d00430cc4010c28300430a2c010c20b00430acc010cc8d00430084049cb7301272d84049cc730127012437640818016020664b80818046020616e8081992602066488081991202060ce808191860206062808181260206257808081b7002c06dcc9701b7008c06dc1851921036615a895281ab002c06acc8b0ea5034e3978c9081a301dc12e40cf992e033e46a863081670214653403b89c200ee27e8bf2805300ec014c0290cb900ee005803b872a00ee28e803b807602ce0a580b385c2013201dcc91007702cc6444029992200a625580298e4200a66448029991600a66488029851600a6646802991b600a61428029895e00a62558029833a00a601d80298052033e236865c80533244014c8db0053323c014c029192902ce00580b3833a02ce15280b38166033e0c280cf85ba0cc2066cc89019b0324066cb39019b3234066c793019b2fe4066cbc7019b0aa464940c982ca2fca037cc9100df2eac037c25700df22743304061801601862a98c8a806300c4030cc9100c33234030c00b00c3322c030c6a300c3114c030c06100df2264037cc9f00df0324037c45f00df3274037c06f019b02bc066c72b019b188c066c16f019b190c066c48f084d032664680c9828e032664e80c98c56032631180c989c2190a025c1cd00970764025cca900971774025c04b0193167c064c68d019316e428a40c7994e031e1e180c78a5a031e370865c818b0da4648403590ea00d2060c1c5018315fc3b640938046024e0a5809385be024e0018093854e024e64980939922024e65380938016024e5d580939912024e0268093833a024e05e80938d56024a011c023194d02ce6538023804602ce64880b3992602ce64a80b390d202ce46180b397561982011cc910047008c059c78d0167329c059c00b0167325c059c0b301830f0c060cc8f0183329c060c00b0183325c060c2e1018331cc060cca70183002c060cc9101830304062c51d0099008e01180c5991a03161578c8881872a5465340ab98ce02aa03fc07f194d02de05b8c908117048404540c1994e03065d58394817b329c05ec51d099502ee65380bb952a1972057c00b015f322c057ca95045102060408c90811302bc04440499ace012205cc4ff09ad027604e8c96810f021c653402f805e321a032c5ef00c901b6464806c816f2354266408f811e324205ac419191100b60168c9481671ffc64840b191aa0942056c00b0f55022e092808a811b2354026403d8bca00f6046803d991600f654a803d807a02b6638865c812f18e404bc1050cbd00f615a803d96d200f664f803d96d600f61e1803d815a00f664a803d991e00f616d803d816600f6646803d8ebe00f6643803d851600f6058803d811a00f6645803d98e200f601e8097812e02d654a80b58f5602d626587fa816732a4059cb39016715f464440b1815a02c664a80b196d602c664780b185b602c65b480b1993e02c61e180b1995202c604680b1991602c635180b1990e02c664480b18ebe02c664680b1967215f2056cca9015b31c4056c08d015b322c056ca950db902360a5808d85c20236005808d99220236638808d811a02b63b480ad91b602b664480ad809a02b606880ad8a3a02b609184ca811b002c046cc8d011b02346444085992202165d58084811720ac045c08b1915028605080ad814e02b664580ad87ae327a04ac395012b197404ac12b0e9d0216042809585663222042c2b5010b31c4042cc89010b0abc042c2a5010b33bc042cc8d010b3244042cc93010b2ce4042c7a3010b0254042c6f7010b2fcc042c09b010b0524042c0ad010b197c042c661010b1e34042c707010b0084042cc8b010b021420840ad98e202b664680ad967202b65f980ad812a02b60a480ad8dee02b604d80ad992202b643680ad8cba0fca04dcb5d01350216545808481372d940e240138b5a004e2d880139f72004e7d3801389c6004e009882c8087089c021c473008500e601c8c9681331a8c64840679912019e157806680e712cc1fe4067801e019e1b3806798ea329a02dcc7b00e5003e007805b98ea329a00cc5f10033178c00cc05b1951003e0078019991600660058ca6801f3224007c84b001f3234007c2b7001f3244007c8d5001f003c00ccc890033026400cc84b0033)) (q (ReplayFast.packedGroup 6 0x19c00ac091002b045400ac12d002b0cec00ac4e1002b13f400ac4e9002b13d400ac0c9002b011c00ac105002b010c00ac31d0029011e46a8047825a011e64f80478fe2011e653804781ea011e03380478216011e0c08047992a011e0708047808e01861c28061814a0186065826280af166c02bc3e100af047c02bca4d00af03b402bc50f00af049c07c4021992200866448021995200860108057855e015e15480579926015e04e80ec80433224010c00b0043327c010cc9100430454010cca700432eac010cc75004303d4010c7f3004332a4010c067004301fc010c09100431fc4010cc8d004303b4010c02100af324c02bc09d00af01242be402198ea008646a8021825a00865d58021854a008615680218cee008600a8021987a00860738020807b329c01ecbab007b03d401ec2b10261005646a801580ce00565d5801581ea005606280158cbe005606e8015826a005603b8c948017002c00acc75194d002e00a800b994e002e648800b9756002e005803d807a02ca005c06700170054005cca70017028c005cc9100172eac005c06100170354005c32500173224005c057001714b4005c3d300170264005c4e1001713a4005c4f500170954005c32900170494005c739001704c4005c00b013732a404dc0a901370c7404d40a981be02a607280a9990e02a627d83048137019c04dc52d0137043404dc0dd013720940ba400b80ce002e653800b9756002e265800b856a002e270800b8192002e06a800b864a002e3fb800b80fe002e3ae800b987a002e082800b992a002e035800b821a002a04cc067013314b404cc32501330ca42b64061802a01866448061855e323201dcca70077324401dcbab0077032401dc4b1007701fc01dc7070077041406240259912009664880259756009615a802580ce00961548025813200966498025812e009637b809a802b03b400ac025002b01b400ac29b002900de0538088802b019c00ac52d002b239400ac12d002b324400ac0a3002b322400ac057002b329c00ac061002b2eac00ac0f3002b1bcc00acc87002b044400ac4cb002b0cdc00ac03b002b297c00ac0f9002b0e2c00ac005002b005401bc35d006f12e401b402580ce009664680258502009664680258a06009204acc91012b232404acca7012b2eac04ac6ab012b02c404ac097012b032404ac6f7012b026c04a4025991a00966448025804a02a61548c92804b019c012cc89004b015c012cc8d004b3244012c099004b2354012c0a3004b329c012cbab004b197c012c10f004b084c012c0250151026606f809981ca026604c83048153044c054c389015322745fc40a39912028e05180a9856e3232051c067014702a4051c0a3018714b4061c3d3018713f4061c5ed01870c942b640a9992202a646a80a9994e02a605480c3807203b2051cc9101472354051c0670147329c051cc89014714b4051c3d3014713f4051c0ed014704cc051c33b014732a4051c0a301870ab464940a985663222036cc7f046d01ae4a9806b81aa329a033cca700cf31d4033cc8f00cf019c035cc8900d7003c035c0ed0519019e646806791ca019e6478067801e019e09080679912019e076806780ce01ae036806b854a324a033cc8f00cf3234033c8e500cf3244033c78d00cf019c035c66100d72eac6534067991e019e64680679922019e3c6806791ca019e00780678242019e65480678bca019e641806781b2019e644806781da019e0358067993e019e0548067990e019e03380c39132030e1528c9281533244054cc8f0153030c054406b822a323a033cc8300cf3224033cc8d00cf2394033c0ed00cf04b4033c06700d70f0c035cc8f00d7003c035c64b00d7151c035c02900d7297c03540679922019e033813b9756329a078cc9d01e30cdc078c06301e30f44078c435070d019e648806780ce03c664680f1894e03c664780f1856a03c613480f181e204c6653813198ea1972033cc8f00cf0ad4033c0ed00cd0446641854c81b3003c06cc0ed01b100a627080288103233437a403b8e9600ee5fc803b8076020661e80808217329c085c0fb026101a607a8069991e01a602e8069821601a606e806980d204460c08111992a0446088813b811204ee068813b93a6032a09cc0e5190d04de273813789e6011a09ac677026b23bc080413381da04ce63d812c82633034265412d850604b61928366825714746534023992e008e00783668003008c000401388b2004a094ca950025033e0678012824b2a5400940bb8176004a04fc09f0025048e2038012810f021c00940c38186004a03fc07f0025017e02f80128243101c009411f8fa6004a08ec3d70025046e0ae801282331aec00941178aa6004a00ec023003904561ee80128197032c009400380061ca207cc00301f1044e3178012822313b4009410f88ba004a086c5550025042e001847a82130a7c0094107880e004a082c41100250406001866c81ff091400940fd953a004a07dca8b002503d654f801281e72a5400940f18e36004a077c6a7002503b63a9801281d31c4400940e78d1e004a072c6a30025038e001814c81c3000c31f40dd800618f204cc0130133073c04cc099190d01a60098069800601a66538069824a01a206dc01301b7329c06dca9501b70ad406dcc7b01b7197c06dc9010995031e00980c7952a) (ReplayFast.packedGroup 6 0x15615a80d280a3329c028c0f300a303bc028c0e700a31bfc028c2b517f1013e1598c8880970acc64440419a3601062f28041995201066488041994e01060798041899601066028041992a01060078041991e0106063804180fe01061428041817601061e18041817a0106046804180620106020804b80ee012e056804c808301fc020cca70083003c020cc8f0083031c020c0f3008302f4020c08d008318e4018c0ef0063039c123400f8062003e644800f801e01066538041854a010615980418f46010664980418102010607980418dd21972018c799001f0ad4007cc97001f003c0834029967a00a2017cca7005f31d4017c081005f2324017cbfb005f01bc017c89d005f1c1c017c65f005f03a43f940279912009e03180278972104a011cca70047325c011cc910047235409940118e6631ca006c0df025d002e005800d98ea329a005cc9100170034005cc9300173224005c00b00233274008c2ad00230aa4008cc8d00232cf4008ca57002302c4653400d8016003664e800d801a004600880238ace008e64880239756329a008cc91002332a4008c00d00232324008c0270023002c008cc9d0023019c008cca700232eac008c09100230044011c2810047043c011ca57004702c4011c4e100470cec011c05b0047026c64f4011801a00460058011993a0046653801180ae00460308c8c801b2324006c00d0023044c008c2b319110036644800d85660036644800d856e0036646800d801a004648e8011995200462c68011804e00462ee80119222004664a801180ce00466538011992200466448011884a004607b801180fa004603c801183ce004646480118016004664e801181da0046099801181e60046011801180960046395801188160046238801180620046008802f86ca00be176802f825e00be095802f808200be06f802f805e013e264804f976e013e056804f993e013e03b804f8236013e03481088097329c025c0f300972474025cca900971634025c5dd00973244025c48500970bb4025cbab008100c6653803181e600c60068031923a00c665480318b1a00c62ee8031992200c624f803185da00c65d58040805f019c017cca7005f2324017c133005f03b4017c91d005f32a4017c5dd005f2444017cc95005f0bc4017cc91005f14b4017c6f3005f0344017c1b1005f012c018400d805e0036644800d801a013e15b8c8c801b0034027cc91009f329c027cbab009f2324027c00b009f3274219400d804e0036033800d805e0036648800d994e00365d5800d81220036464800d97ce00365e2800d977e0036654800d8bba0036006804f818a013e04b804f807a013e64f804f80b6013e02c804f991a013e383804f8fe60142006c027001b00bc006cbbf001b32a4006c5dd001b2f1c006cbc5001b2f9c006c067001b3244006cca7001b2eac006c091001b2324006cc89001b002c006cc9d001b0394006c105001b321c006c0fb001b013c006c7f3001b00cc006c707001b1b14006c661001b00f4006c8a3001b327c006c05b001b003402ac05900ab073402ac4fb00ab151c02ac28308ad00ce15b8c8c805f329c017c06d005f3244017c8c9005f3224017c00b005f3274017c067005f2eac017c737005f2f1c017c061005f3234017c055005f026c017cc9f005f01ac006c0df001b0394006c105001b00cc006cc87001b0014006c00d005f029c017c02f037d01ae033806b992201ae5d5806b812201ae030806b991a01ae140806b813201ae464806b8e6e01ae32f806b816e01ae44e806b992a01ae035809d801e027603b80ac813703d404dc00b0137327404dc0670137324404dcbab0137024404dc0610137323404dc2810137026404dc8c901371cdc04dcbc701372f1404dc09b013b208c04ec2b1013b025c04ec86b013b040c04ec105013b03fc04ec077013b132c04ec181013b0384076409b81ea026e648809b9756197204cc8c90133324404ccbab01331cdc04ccbc701332f1404cc0670133031404cc3c90133198404cc0e50133041404ccc95013321ac04cc89d0133321c04cc0fb013301ac04cc00f0133034404cc0a50133029c04ccc9f01330ac404cc35b187101864648061992201865d580618e6e01865e2806180ce01860488061967a018602380618f9601863628061990e018604f806181f6018604d80618792018603780618132018664a806180d601861408061801e01860688061814e01860308c9e8137324404dcbab0137232404dc7cb0137027c04dc0fb01371cdc04dcbc501371fcc38340999192026664880999756026604f8099824e026639b8099978e02665e2809980ce02661e480998cc202660378099992a0266451809980d602663218099850602660078099931202664c9809981a202660528099814e02660af80998562327a036c00b00db327402b4061860e01861588061838a01866048c3880af324402bc8c900af019c02bc05700c33234030c10f00c32eac65340579922015e4648057967a015e653805797561072023c117194d009e01380478016011e64e8047966e011e648804794ae011e0588ca6804f3224013c0ed004f201c013c2b7004f01b4646402181ae02d2005cc910017002c010c021004f03b400acc9f002b235400acca7002b03d400acc75002b2eac00ac027002b1fc400ac057002b))) (q (q (ReplayFast.packedGroup 6 0x5e00c80ec80130004004c3d900130ad4004c01d00130014004cc950013003c004cc8f0013002400bcd0d002f005c00dc571003702fc00dc56d0037138400dcbfb00372fcc00dcbbf003732a400dc5350037006c013cc8d004f004c013cc87004f020c38a401b8caa006e64e8a56802f000400bc007002f325c00bc01901d9002664480099922002615a8009800e002664b8009803a00260028009992a00260008009801e002664780098012005e2f180178852005e654801789c2005e48e80178ace005e35a8017977e005e64e801781e2005e52f80178702005e64380178092005e0728017811e005e64680178182005e08780179092005e0f48017866a0e32004c00100130f64004cc9100130ad4004c01d00130014004cc950013003c004cc8f001302fc004c56d001300dc004c4e10013321c004cbfb00130394004c0470013023c004cbc500130304004cc8d0013002400b4007803a001e6448007800a001e64a80078002001e0078007991e001e65380078be2001e16d8007854a001e6498007856a001e0428007855e001e15980079922001e03a8007991a001e0408007809a001e14280078036001e3d180078026001e3f98007838a001e01e8007990e001e0038027993e009e053807a803b003c00ec091191d006e6538128800b3224002c0050037325c00dc2b30037322400dcc910037001400dc01d0037006c013c2b5004f1fcc013cc97004f042c013c0270057324c015c8690057197c015c10500570324015c04900571c046464027854a325a00ecc91003b039c00ec2b501a5006e653801b81ea006e64f801b81fa006e000801b800a006e64b801b8be2006e085801b801e006e647801b8382006e142801b80360076048801d87b200762b6801d89c2007615a80c88037329c00dc001003717c40424005994e001600280d480230a140114005994e001609280059922001646a8005825a00166448005821600160008005994e001626580058cba00163f980058786001600d800581be0016072800581ce00160828005803a0016330800583620016002801180ca00460138011993a00461d7801180660046008802b8f021c1a013cc87004f0004013c00f004f323c013c147004f018c013c11d004f028417d40058dba001665480058cba00161e180059922001646a8005821600160008005800a009e0648027948a009e2708027993a009e066802787c20cea00ecc91003b235400ec4cb003b23c400ec677003b322400ec869003b0a94649401b8202006e480865e800b1fcc002c65d000b3244002c8d5000b042c002c00f000b323c002cca7000b02c4002cbf9000b0664002c18f000b1384002c1c5000b134c002c097000b3234002c105000b0464002c10f000b2f1c0154001994e00060798001899600060208001992e0006076800180860006000800582160016648800591aa0016067800581f20016478800580a2197a000c00f0003323c000cc9500030894000cfe10003010c000d18f00030104000cc97000339a4000cc89000303b4000d017000302ec000c3c30003329c000c0f3000302f4000c4cb0003447c000cf4d0003467c000cc9100033e7c000c8d50003033c000c123000304b4000c2f10003012c000c0ef00030394000c0e700030144000cc870003143c000c3db0003297c000c0f90003295c000c0ab00032b24000c59b00032e64000c0050003022c000c17100030604000cc9d000341b4000cca900030bcc000d08300030384000c33b00030294000c07700032724000c09300031384000c4e9000302e4000c4f500030344000c661000301bc000cc9f00032fec000cc8d00033c5c000c00100370e1400dc083003713ec00dc0350037324c00dc39f0037007400dc5d10037147c00dc02d0037009c00dc01b008b0114027c071009f0e5c027c0e3009f054c245404b9922012e46a804b809e323a021c0410087325c021c0ed008702ec021c3c30087003c021cc8f0087329c021cc9100872354021c12d0087010c025cc950097012c027c0ad009f01dc31c404b801e012e021804b992a012e020804b992e012e648804b91aa012e076804b825a012e1b3804b8176012e1e1804b994e012e079804b8996012e077804b81ca012e073804b990e012e287804b9732012e025804f9952013e03f804f81f21ab2025c59b0097323c025c33b00971774025c137009713f4025c57100973434025cc9d009713ec025c9ed00971c5464f40438082010e64b80439922010e46a804381da010e64480438f9e010e1568c928083012c020c04f008303b4020c2b500830c94020c041008702ec021c3c30087329c021c0f30087132c021c00f0087323c021cc9100870154021cc9500870b6c021c04300af03bc02bc0e500af039c02bc05100af321c02bc50f00af03e402bca5700af02ac02bc47500af166c02bc18100af327402bcca900af088c02bc21d00af038402bc0a500af034402bc1d900af021426d405599220156027805581da015615a8055994e015607980558216015607c805580a2015606d80ae809f329c027c0f3009f1fcc027c0bd009f02ec027c00f009f323c027c04f00ab322402ac04d00ab0b6c02acc9500ab015402bc2b500af066402bc18f00af071402bc4d300af0abc6464055821601566488055948201563c98055820a) (ReplayFast.packedGroup 5 0x1c00ac009002b322400ac015002f0ab46494015992e0056648801591aa005648e811280230024008c2ad19110036004800d856e3222005c0a700170f64005c31701a100260038009992e002600e8009991200260028009992a00260008009801e002615a800999220026004800b823a002e039800b993e002e005800d8022003600a800d991a00360a7800d90b60036127800d80260036017800d81d60036643800d9926003635e800d99d2003631c800d8b8a003200ac011002b002c00ac009002b322400acc91002b0ad400ac007002b325c00ac01d002b001400acc95002b003c00acc8f002b043c00ac2a9002b034400acc93002b028400ac139012900460048011823a004664f8011991200460038011992e004665380119672004659b80118fda00466468011993a004601280ba8017001c0114009801e00266478009802200260038009992e002615a800999120026004800b9926002e154800b991a002e009800b990e002e000800b803e002e648800b801600562f180159952005603f8015802a005e59480178052005e64f8017807a005e04b8030802b000400ac00b002b178c00acca9002b0ad400acc89002b002400acc93002b0aa400acc8d002b004c00acc87002b003c00acc8f002b329c00acbf3002b00ec00ac017002b300400ac3831939002e003800b992e002e15a800b9912002e004800b9926002e154800b991a002e009800b990e002e000800b803e002e00e800b800a002e64a800b801e002e647800b994e002e34e800b97f6002e1cf800b8032002e64e800b8706002e095800b80160056600803a80170f84005c0bf0017323c005c73b001713d4005c3850017018c005c739001733a4005cc910017002c00acca9002b0bdc00ac03f002b0bbc00ac541002b13ec00ac053002b168c00ac021002900666448019801200666498019855200666468019800e006664b8110802f324400bc2b5002f001c00bcc97002f007400bc005002f325400bc00f002f329c00bc18d002f062400bc7f3002f00f400bc0fb002f327c00bc3af002f1af42b24009800e00260078009991e00266488009856a002664b8009803a00260008009802200260048017993e005e00b80198032006e5fd801b978a006e01e801b8d8a006e646801b8caa006e64e841c8033000400ccc910033003c00ccc8f0033001c00cc2b50033004400cc0170033329c00cc0090033327c00cc0f500331fcc00cc65d00331fc400ccc970033007400cc4e10033186400cc73b0033166c00ccc9d00331cdc00ccd7900331a4c00ccbc70033025c00cc105003305a402f40178002005e0038017992e)) (q (ReplayFast.packedGroup 3 0xe0068003991a000e648800391aa000e36280038002000e00a80039952000e2ef80038046000e0098003990e000e00e8003994e000e0058003993e000e07a8003810e000e3f88003817a000e3f980038772000e0e280038c4a000e0f480038032000e05280038006006e49a801b8c92006e5e2801b97fe006e04f801b9312006e4c987a080070294001cc9f000703d4001cca90007177c001cc9100070174001c0e10007000c00dc0ef0037060400dc1c100372f4400dc96b0037196400dc183003715d400dc59f06e10066647801981a2006606580888017002c6474017800e005e64b80179922005e46a8112802b) (q (ReplayFast.packedGroup 2 0x6653800198e600066538001975600060088001800e000600080038012000e0118003803a000e0028003828e000e0018c9c800b0034002cc8d000b001c002cc97000b3244002c8d5000b329c002c03901d9000e0038003992e000e6498003802e000e1788003800a000e0078003991e000e64a80038012) (ReplayFast.packedGroup 0 0x1922)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000200000000100000000100000010020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000200000000100000000100000010020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000200000000100000000100000010020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 124, 152, 188, 225, 249] 0x200000200000000100000000100000010020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
