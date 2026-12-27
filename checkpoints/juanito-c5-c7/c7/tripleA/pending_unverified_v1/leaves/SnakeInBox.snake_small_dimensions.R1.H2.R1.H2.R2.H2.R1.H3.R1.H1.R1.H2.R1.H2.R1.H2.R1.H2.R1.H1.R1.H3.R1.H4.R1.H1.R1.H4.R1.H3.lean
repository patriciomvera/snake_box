import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1f21e43a869) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e23c2780f)) (.fork (leaf 0x11519b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12c828)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15226448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19216428849) (leaf 0xdcdb2362)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x119802)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x1328b4)) (leaf 0x1ea3b4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ce38c33863)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xfbdf025c)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x5d03a)) (.fork (leaf 0x16a25449885) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe75c738c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbb56f238)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x13583a)) (leaf 0x1da3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 21 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 3 2 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10d1f7)) (.fork (leaf 0x1fa1f43d875) (leaf 0x124641274))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xced96242)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c23045089f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10c15f) (leaf 0xf75e725a)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x2023f47c8f1)) (.fork (leaf 0x11518d) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12781e)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb5d642c6)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10c611420)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x2023f47d8f5)) (.fork (leaf 0x14621c42883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd8daa248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1ca2d452885) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1015fb260)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1201c02803)) (.fork (leaf 0x16e25c49817) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xed5d3254)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xc157b2f4)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x11762726c)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 23 2 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fe3e47b877)) (.fork (leaf 0xfe1f43d83b) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xf4de23c2)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdf5b724c)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb355f2bc)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10a60d264)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021fc3e871) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xd65a5246)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d232454889)) (.fork (leaf 0x15a2a452885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfddf425e)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xf3)) (.fork (leaf 0x13a25442815) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea5cd252)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11d80a)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x114621440)) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 19 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 28 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1fa1f43683d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd1d9c336)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xe21a428849)) (.fork (leaf 0x1c230450891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf95eb25a)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e478881)) (.fork (leaf 0x1a626c4b893) (leaf 0x143856))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x128820)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb85692d0)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x10e615428)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdadae24a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f23a46c8c9)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x104e02262)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xb21240c809)) (.fork (leaf 0x1762744d88b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x109159) (leaf 0xf05d93b0)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc3d802fe)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11ae2e26e)) (leaf 0x1e23b468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 2 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 12 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 24 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1f21e434859) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc958b240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf3de03be)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13623c4688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12689c)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xb155b2b4)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x10960b264)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0xd55a3246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x15229444885)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x64048)) (.fork (leaf 0x16a2644a885) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1298a2)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xbc5712e0)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11361f43c)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 7 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 28 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1fa2043e83d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0599244)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1c23045089d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf85e925a)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023f4788c1)) (.fork (leaf 0x1a625c4a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x11b886)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x10d613424)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023f47687d)) (.fork (leaf 0x18a29442883) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xd9dac248)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x15229c51827) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1035ff260)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x9211404805)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12b826)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xc257d23c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x10a175) (leaf 0x13783e)) (leaf 0x1e23b4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 20 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 5 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x10117b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xccd92242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c628c31823)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xf5de43c6)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x19a2b446885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe05b924c)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133836)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10ea1b)) (.fork (leaf 0x2022043f871) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18220420821) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1622b4548a5)) (.fork (leaf 0x16a2a452825) (leaf 0x158900))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xffdf825e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12a8a4)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xbf57723a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x115623444)) (leaf 0x1fa3b46686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 19 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 22 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1f23645c879)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c629451883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfadee25c)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x4e01c)) (.fork (leaf 0x13a2644a893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4386)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xba56d2d8)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x110619268)) (leaf 0x1f23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15226444885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xdbdb035e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6e8db)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x106605262)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17626c4981b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf15db3b4)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc5d84306)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x138840)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1f22043c869) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x420740c815)) (.fork (leaf 0x1422744d88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf35df258)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdd5b3364)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb0559232)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x108e0a264)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1021e438869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xfc5f125c)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x43)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xe7dc838e)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xbbd702de)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x112e1e26a)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 0 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 21 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 28 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x122814)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844e899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf7de825a)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15e23c4580f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe1dbc24e)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb6d662ca)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x10ce12422)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x14624c42883) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xd95ab248)) (leaf 0x1822fc5c841))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1161a5) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1025fd260)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3205404805)) (.fork (leaf 0x1422644a889) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee5d5254)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11e88c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x102175) (leaf 0x11862926c)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 20 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 23 4 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 29 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x121812)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x820f41081d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf55e33c4)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x19a27446885) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdfdb824c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11a884)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x10ae0e264)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1021fc3c841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x124898)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1722d44c895)) (.fork (leaf 0x16a2a452885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfedf625e)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1aa2d44a885) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xeb5cf252)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe57523a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x114e22442)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 4 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 28 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1f23d45c879)) (.fork (leaf 0x1021fc3b85f) (leaf 0x128649276))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd259d338)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xe21b42884d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12e8ac)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4708c1)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xe55c3250)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xb956b2d4)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x10f617268)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x18e29c47887) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xdb5af35c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3b46e8cd)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x105603404)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xd212414809)) (.fork (leaf 0x1762744d81b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf0dda3b2)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x11be3026e)) (leaf 0x1e23a4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 15 2 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 2 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 27 2 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 24 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 30 6 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x13225c0c817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e13c0)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x19623c4688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xdedb624c)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x109e0c264)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xd5da4246)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13a25446885)) (.fork (leaf 0x16a29451885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12f82e)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x70060)) (.fork (leaf 0x16a2744a885) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe95cb252)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbd5732e4)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x113e2043e)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 25 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd159b244)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xa213424845)) (.fork (leaf 0x1c22844e821) (leaf 0x151872))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf8dea25a)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x2023e4788e1)) (.fork (leaf 0x1a625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc024e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb7d68236)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x10de14426)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3105209411821441004) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xca13422805) (leaf 0x12581a)) (leaf 0x1822e450841))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1a2334648c5)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x131832)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x9a11406805)) (.fork (leaf 0x1762744d893) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xefdd8256)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc357f2fc)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x119e2c26e)) (leaf 0x1e23b474871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 18 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 2 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10c17b) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcdd94242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x15229c14827)) (.fork (leaf 0x17e27c4d88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x12d8aa)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10714b) (leaf 0xe0dba24c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb4d622c2)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x10be10266)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x110a1f)) (.fork (leaf 0x1021f438841) (leaf 0x13d84a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd85a9248)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1722dc548a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x130830)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x115195) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xecdd2254)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xc057923a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x11662526c)) (leaf 0x3d83c0768ea1c83305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 4 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 29 2 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x123896)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xfb5ef25c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x5a034)) (.fork (leaf 0x13a25449885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe6dc6250)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11c888)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1e220438869) (leaf 0x11161b268)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x15222442809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb214424845) (leaf 0xdc5b1360)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023f4788ed)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x107607262)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf1ddc3b6)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc6d8630a)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x11de34270)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 27 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 18 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 31 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a624c29813)) (.fork (leaf 0x1422744d895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12c8a8)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1922a44c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19214424809) (leaf 0xdd5b324a)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x119882)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x108609264)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd45a1340)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfbdf03de)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x60040)) (.fork (leaf 0x13a2644a885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214424811) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbbd70238)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x1358ba)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 2 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 3 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1181f7)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcf597242)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x820f41882d)) (.fork (leaf 0x1822844e899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf75e73cc)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023f47c8e1)) (.fork (leaf 0x11718d) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12789e)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb65652c8)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x10ce12266)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x14622c42883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd8daa352)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x101dfc260)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x10a20c02803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215424819) (leaf 0xeddd4254)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11e80c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x117e2826c)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 20 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 11 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 23 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 29 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcbd90240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf55e3258)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15a27446885) (leaf 0x140850))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b736c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x11a804)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10a60d418)) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021fc3c871) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xd65a5348)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfe5f525e)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xeadce252)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x114e2226a)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23d46c879)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd259d244)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c629c528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf95eb3d4)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x2023e4708c1)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1288a0)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8d6a2d2)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x134838)) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12e23c44887) (leaf 0x13e84c))) (.fork (.fork (leaf 0x107145) (leaf 0xdb5af24a)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2374688cd)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x105603262)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf0dda256)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc458123c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x11b62f26e)) (leaf 0x1e23b458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 20 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 2 4 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf45e1258)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15623c4688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xde5b524c)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb1d5c2b6)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10960b414)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xd55a3344)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x19231444885)) (.fork (leaf 0x15a29451885) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfcdf23e2)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xe8dca252)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbcd722e2)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2026a)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 13 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd0d9a244)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x820fc1e83b)) (.fork (leaf 0x1822844e821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf85e93d0)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023f4708c1)) (.fork (leaf 0x1a626c4a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xb7567236)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x10de14266)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3105209411822042804) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xd9dac356)) (leaf 0x1822e458841))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x63e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x103e00260)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x11221404805)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12b8a6)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1378be)) (leaf 0x1e23b4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 20 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 2 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 11 7 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 23 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x102a03) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcd593242)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x12d82a)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xe05b9370)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb45612c0)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1338b6)) (leaf 0x1f23c4748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x10f1fb)) (.fork (leaf 0x1021f43c871) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xd7da834e)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1722d4548a5)) (.fork (leaf 0x16a2b452885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x1005f925e)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x114195) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xec5d1254)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xbfd7823a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1368bc)) (leaf 0x1fa3b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 11 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 22 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 4 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0xfe1ec3783f) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c62ac538a3) (leaf 0x153876))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfadee3da)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x54028)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5250)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11c808)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x110e1a268)) (leaf 0x1f23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1922a444885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212423845) (leaf 0xdc5b124a)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4788e9)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x106e06262)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x12223c0880f)) (.fork (leaf 0x17626c4581b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf1ddc256)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc6585308)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x11d633270)) (leaf 0x1fa3e47a8e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 21 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 31 2 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1f22043c859) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1322540c815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x11e23445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x12681c)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb0d5a2b2)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x108e0a412)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13c848))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1021fc3886f)) (.fork (leaf 0x15229451885) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xfc5f13e0)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x129822)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xbc571238)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11361f26a)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 25 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(inc h 3 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1fa2043e875) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x122894)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xfa1d41e835)) (.fork (leaf 0x1422744c821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf7de83ce)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023f4788e1)) (.fork (leaf 0x1622444788d) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11b806)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x10d613266)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x12a23442883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca12422805) (leaf 0xd95ab354)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x102dfe260)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x5209404805)) (.fork (leaf 0x1b22844c895) (leaf 0x148860))) (.fork (.fork (leaf 0xf216424819) (leaf 0xeedd63aa)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xc1d7c23c)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x108175) (leaf 0x118e2a26c)) (leaf 0x1e23bc768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 20 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 11 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 23 5 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 5 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 29 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121892)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf5de4258)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x13a2344280d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdfdb836e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb3d60234)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10ae0e41a)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1021fc38841) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x18210418821) (leaf 0xd75a7248)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x202384608a1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x158880))) (.fork (.fork (leaf 0xd219424829) (leaf 0xff5f725e)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a824)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbed7623a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11562326a)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 22 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1f23a45c879)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128649490))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd2d9e244)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c62cc528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfa5ed25c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x42004)) (.fork (leaf 0x1a62cc4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe5dc4250)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb9d6c2d6)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x10fe18268)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15226444887) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xdbdb024a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2023e4708d9)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x105e04262)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf15db256)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x11c63126e)) (leaf 0x1e23a468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 9 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 27 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 30 7 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14226410819)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf4de2258)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdedb636a)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x109e0c416)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1021fc3e879) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xd5da4346)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x16a2944a885)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12f8ae)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x73)) (.fork (leaf 0x1aa2744a885) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe9dcc252)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbdd742e6)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11462126a)) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1f23d474879)) (.fork (leaf 0x1fa1f43685d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd1d9c244)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x19231c24847)) (.fork (leaf 0x1c230450899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf8dea3d2)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x2023e4788c1)) (.fork (leaf 0x1a62cc4a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe45c124e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb8569236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x10e615266)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12589a)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c2364688c9)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1318b2)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x11e21c07807)) (.fork (leaf 0x13a26c4981b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xf05d9256)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc3d8023c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e)) (leaf 0x1e23b4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 20 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1fa2043e87b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xce595242)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xe21a418829)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf6de625a)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023fc708c1)) (.fork (leaf 0x10e18d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10c14b) (leaf 0xe0dba372)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb55632c4)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10c611266)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1161fb)) (.fork (leaf 0x1021e438841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9350)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1822e4588a9)) (.fork (leaf 0x16a2b452825) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1308b0)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ae2644b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xecdd23a2)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x116e2626c)) (leaf 0x10e1ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 11 4 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x12964b494))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd3da0246)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c62cc558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xfb5ef3dc)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c7250)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xbad6e238)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x111e1c268)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x19222442809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd216424845) (leaf 0xdcdb224a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x2023f47c8f5)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x132834)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x15e23c1780f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14b866))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf25dd3b8)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x11de34466)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 3 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 27 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 18 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 31 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2acc5588a7f150229b45378a6114963be44f589fd141a28745168a25144e03a428188b89df329bc5368ab31562278c4f280eb0a0a22e277acef11dea2aba778caa11d7a2a8a77acef51dde3bcc54e8a9f150e2a247788a2f149e35cc53f8ef794da244c5374d739ae62992778ca89150e28944858a269de73bbc7798a349ddf3bbc7728a1e9ddf3bbc6ba8a0e9ddf3bac77789fe9deb3b9c77a4eeb9dce3bac4f64ee79dce3ba44ec4ee79dce3adc77189c3138a26ec4de89ad1332264c47589949deb3bd47758eef1de63b946ba8a851ae629945418a6f14da27b44ff8a0f143e28d45278a2f146228945138a1d141a27f44f589e313ca03b428488b89ae73bcc7738ee91dd63bbc6ba8ee51c2a35cc7768a33138629344ec8a6713da29244ff8a2f141e287a779cef31dca2882779cef31aea2842779ceef1de62802777ceeb1dde27c2775ceeb1dd2276a775cee71dd62722773ceb71dce26ba75bc9a71d6e26a2776ceed14a93bd677a8ee51aea3bcc7778ee91dd629a45358a551c2a29346b98a331442284450089f113b6271c776c9bb11e626f26b9ca55144a241c5134e1594aa28ec4868a3c9deb3bd47778ef31dca35d47748ee714a2294c51d8a3d1c2a276c4f88a01142228845198a35144a287c50789ff13da27646b989af138602ac4dd4d73934e35cc4d44e159dd63b9c4e389c9137a26bc70a89a89deb3bd47728d751de63bbc7748eeb1dce3b8c51b8a39144a28845088a0113de27c44f189db138e27244dd89b10032264c4cc4eef9dd23bbc4ee4ee993a23ae44e94ef59dca3bd45114ee5942a3b0c50b4ef59aea3bd45094d75940a3aec5034ef59de63bd45014ef39de63bbc4f989f513c627744e88d7513a53bd677a8ef313ed3bd677a8ee513c13bd677a8ee9139d3bd677a8eed13713bd677a8ef113493bd66b48d6713213bce7728eef13bd3b967748ee513993ba67768ee9136d3bb67788eed13453bc66b38d65131d3bbe7728eeb13953b967748ee513693ba67768ee913413bb66b28d6313193bae7728ee713653b967748ee5133d3ba66b18d6113153b9e7728ee313393b966b08d5f13113b8e6af8d5d130d3b7e76f8d309dc334bc76fc8cf1a593b4e7698c1a9dbb3b4c60c4edb9da6305a76cced318293b5e7698c129dab3044769c8c5181d3b46004894300153b3e004894100153b36004893f00153b2e002893b000d3b260028939000d3b1e0028937000d3b16004891900153b0e0028903000d3b06000890100053afe00088ff00053af600088fd00053aee00088fb00053ae600088f700053ade00088ef00053ad646888c711bd3ace46788c511b93ac646388d111b53abe46288cf11b13ab63e2800a9d571f0c0054ea98f82002a753c7bf00153a963de800a9d471e5c0054ea18f2a002a74fc79300153a763c8800a9d371e3c0054e998f1a002a74bc78b00153a563c4800a9d271e140054e918f06002a747c78100153a363bf800a9d171df40054e8980161dec0044e8780161de40044e8580161ddc0044e838e62001a740c72f000d39fe39680069cfb1cac0034e7b8e52001a73cc727000d39de39280069ceb1c8c0034e738dfe001a738c6fd000d39be37d80069cdb1be40034e6b8dee001a734c6f5000d399e37980069ccb1bc40034e638dde001a730c6eb000d397e37480069cbb1b9c0034e5b8dca001a72cc6e3000d395e37080069cab001c36f80049ca7001c36e80049ca3001c36d80049c9f001c36c80049c9b001c36b80049c971b140014e498b86000a723c5c10005391629f800a9c8714f40054e418a76002a71fc539001538f629b800a9c7714d40054e398a66002a71bc51f000538d628e80029c6712dc0034e31896a001a717c4b3000d38b625880069c5712bc0034e29895a001a713c4ab000d389625480069c47129c0014e21800612940004e1f891a000a70ec48b0005386e24480029c33121c0014e1788ea000a70ac4730005384e1b980089c230dc40044e0f86de0022706c36d0011382e1b580089c130da40044e0786ce0022702c3650011380e1a080089c030cfc0044dff867a00226fec33b001137ee19c80089bf30cd40044df7866600226fac331001137ce19780089be30cb40044def80120cac0054ded80120ca40054deb80120c9c0054de980120c940054de780120c8c0054de5860600126f1c3010009378617f80049bbf0bf40024ddd85f600126edc2f90009376617b80049baf0bd40024dd585e600126e9c2dd0009374616d80049b9f0b640024dcd85aa00126e5c2d30009372616880049b8f001416780069b8b001416680069b87001416580069b83001416480069b7f001416380069b7b0adc0004dbb856a00026dcc2b3000136de15880009b6b0abc0004db3835a00026d8c1ab000136be0d480009b5b069c0004dab824a00226d4c1230011369e09080089b4b047c0044da3823a00226d0c11b0011367e08380009b3b04140004d9b820600026ccc1010001365e07f80009b2b020c0024d93810200126c8c07f0009363e03e80049b1b01ec0024d8b80f200126c4c0750001361e03980009b0b000403880029b07000403780029b03000403680029aff014c0004d7d80a200026bdc04f000135e602680009aef012c0004d75809200026b9c02d000135c601580009adf00a40004d6d804e) (q (ReplayFast.packedGroup 6 0x153c45d50b3919609ac15250b186220c3446687690d96232a857c261054942b6469823707d63e5a855c70d0e063ac2854c8b90a2e253428a50a78f5e20ea852c16b026e3f92851c54d2143176c2fc4e899d123a141d4909511a5427e11b82310472234c460884d111d3c963138f24a13b0a24464509b9172145c4a98518a13307f445f50978a5a14a47de50958fc21f8c75a4e1d918222e427885151c3a1902849c8b920623ac427685169f8f159c7e350918a5214b4491825aa11f1b3c36983c4a11b230c45a85c90ce1422e45d835b02d9422645b84950d0211aa843c2bd078942163d887b320f5420e09c8559117541e60999078a10306fc1c4845d078941fe11d8233206641f62e988c0a0f705b445d5079826a04e445b9077899a17ba83ad037079941ce095813f206d41c61408287078941be1a48eb2a0db1ffc451883aa0d713342aa85f6a0d31c84833c2eb119141961e4902303921632831c1fb117d418645b88ed003e22da82fc6c90d4941763ff905b8e963fea827d04f196941368268d02a0b3413c65b5057a09e32e282ad04d1a09414e45c873520a313cc28a504f99623b24659504d99fe3b3c680504b917e08dc0fd5049a09222ea7f6c59f1fd94126790891f02dd411e11b88bf046e08cc11d88c10ba61822806d00d199141168068ccaa087403466650419a3e0ea4690503f8c96193c32888bf11a60fac0fd503d9fe6173c790503b9172144428a8e611c4e3ac281ccecd066d40de1ce83951d6540d63278676a06719144605031897e134c758502f840622fa816c8d3088640141ce8eb2a05705bc45d502989ea038c4605027917214943a18514a04b230c2918670a0470f3c48f83c8a043230c29488b30ce1407e466852911661d0480ec6c90ed1406e14688c8a0330b8c16f8eaea02f192c33b50159f1a20ec74a87a51d69404e20884150fae22947d74f1b914a3c6a808c56d02b222fa75cceb9001a0152807c7330e763ac2806ccc51d96331a805c5470b2d4026297862b0ce1401e1ee880911793e6e2d28f9aa00b110c7048446a0073a9475a5001916e02440a0801a9fff10143dd883a9ffb1cfc7fdc7d710e13fe63aa8eb09fef1cdc3a38eb09feb22ec095814b1e413fce0de85d111753fc645e87ff0c5217ca7f7c88d11a53fb62cd8eb49fd722f47f4c5d30be93f9e2e985f49fcb22ec0b5816d1b423f8e7008eb29fc323247efc7130e0e3ac27eec03d08fa22da7edc8bb06c63f66021816a9faf1f641c688ca9c0f381c70683cc9fab045429388b89fa70f3449a83c69fa339b47e7ce251d613f367368eb09f971d3c7584fc99e0a04e40f685ee9f8f15ac75a4fc58f421eac75a4fc3846208fc79e4fc187123efe0dd83c49f7b24ac12d4fbb919a1d3c39a876e9f731b4c4664fb79032204445f83f311a53ed636488ca9f670d6c1ae88bb090616327d8c55d0a923ad27d7c7ff10f13eb61ea83dd10f13eae1768fa98ed623327d3c5530a863ad27d2c17d03063aca7d1c8d3109222644478ea510f13e8638e871b0e2a03047cfc04311913e7622488d29f3716a40c08eb51f333b3c7594f97888e234a7cac8bd0aaa3e4e26485ee9f23230c08986709f1f19c44614f8d908225ec41f4f8b9ab635aa760cec119213e267608c8e9f0f3b046464f859d82322a6b9cd7316b53e0e6b98b589f0335cc5ab4f7f9ae62d527becd7316a53dee6b98b509deb3bd45734ef99df22b4a7bccef915a13dde77c8ace9eeb3be45664f739df22b2a778cef115593dc67788aaa9edf3bc45544f6d9de22a9a7b5cef115493bce7798a9a9ed33bcc54c4eef9dde29f27b3ceef14f53bae7758a469ecb3bac5224f079e0e28aa7b1cf0714513b967728a1a9ec33b9450c4d759aea282a7afcd7514113b9e77389fa9e033c044f44f5d9e02279a774cee913ad3d6e77489d49d6f3adc4d64f599d6e26aa771cee313353d5e77189989eab35744c24f5391a2215a7a8c8d1103d3d3e46386b09e9b233c20b4f4b919e0f827a4c8c505353d1e46282709e8b233c0ed4f43918a00427a0c8cd0ed21dac72e89791d613cfe45b801b11c2007279ec67711853cee01288b69e73174c79a8f3787d622fa79ac5d30bbe3cce10088be9e6322f4797c54f0bdd3cb60df83c49e5722f411b8233117e23042e985f29e5308c41004f278c463c963ff88429e471b3c4664f2182ea22ea78fc8cf10020f8a78ec6291e371ffc41d4f19918213cc42986409e2f231c45b88cb04de1a3a78ac5690ade3ad2789c7550e013c4646486cb0daa232c787c26105113c363a188709e17213443a4f0987360e8c7594ec1990e3b046444d73969a3afc5a74ef39dde2a047798d729e07029405388bf1d5e138c7638eb09ddf3bac7778f029de73bbc7798a4e9dd73c1c7758a2c9ddf3bac7778a309e0f28945138f05811e22e42688095116d3c0e5258a6114c638545224eeb9dd63b9450e4eeb9dd635d45064eeb9dce3bac4fe4ee79e023b9c4f54f0193c6279477dc06b1172125c03388b69deb3be477a8ad49df32b1c7628ac89deb3bd47798eef15862ac477f8ef914ca29345278a3b145e02a45124ef99de23bd47738eeb1aea3bbc7728ac31dfe2b145568efd153229fc77c89eb13fa3bec5068a1d14613bfe5598ab1121e295277ecab315622a1c48b8a889df73b9c7758d751dca) (ReplayFast.packedGroup 6 0x144c45c52438ee22332920c76d119948fe3b988cca47b1dbc466523b9d8a1502781c09d1e0548e67678798a46f3b2438052358d52232275ecebd021148ce22288d2a4631104469522f8896234a916c6ad119148ae7668786a45311b445b522783de22f27a8cfb71ea13aee75d8076a44b096c46152238b2a22ea910c58f1175487e2cb88baa43b163445d521b8b2222ea90cc5151171485e28888b8a42b11c445b521388de22da908c5f11179483e2f788bca41b164c45d520b81fa22e2904c2a91195481e76382d6a40b0ab446552038ed22332900c023116d47fe00d88b6a3fb1aac46451fb8d4e23228fcc6a5119147de45c874323eb14a428b4f9b83163e6a8f9c1d10bc622fa720c8c11c82390c32351f1918622cc8f7c8c30a5219d28f6c6c3119547ae04891e9807603028f3c6cf0ff1479645187ff10e1478e3d687a31d6947867ee847b21c622da8efc09b01463aba8eecec70dd9476e46482e71e1f0af401d8f0ea3b308c411b88c1109a234a6eacdd51bb643da785c231046e230478588d2a2cf22ec3098fc70b29395e28890cf1cae39e48b351d791760d6c0b54f31917a13143128f30a3ab3b3c1a14ebf9d7e06ba8e9c5d3217d3ade75b89c0a2b345645b051d1a2b22d8a8e7d15916c947365d98bb6a3972ecc5dc51c997662ed28e3cbdb17bd47165ed8be0a3872f6c5ee5157a2ae2fba8e0d15717e146fe8ab8beca2ab45546555153a2a6334a8a8d15119f5453e8a78d0aa29b45346895147a28e34da8a2d1451a7d46f68ac8b66a37745645b451b997662eea8dbcbb3177946d65d98bbea3672f6c5f151b197b62f928d7cbdb17cd46b68ab8bf2a357455c5fa51a9a2aa32b28d3d155195d46968a98cd4a347454c66b51a1a2a233f28cfd14f1a1946768a68d14a33745645b55199a2ae2fda8a4d1491a993be677c8ae4a32f451c69c5195a28a350277acef515fd464e2e485cb078946462d1859d1d69463e45e91710bde1354758518d825204f4759500b8076011c80588b6a3170eac1d68eb2a313118c23088d6a30b22ec0589184a30f22ec064918583e205d28c1c039116d46062aa88b6a2ff234c7318e65111945f62b0854d1d6945ee38c88cca2f311ec24288b722ef02240604e399176163c71c858ca2eb22ec3d891738b9e16328b8c8bd0bea38ac2f7516f890211dc46b516d9df601a4288516b917a189c83b4e9d9d3a3ad28b4c23711a53ca679488bea2cf38cc75851658a22145473f9030a2c722ec0b5813d1fc945863d887bb0789457e7e38606a2bb13cc8194ead9d5a3ad2797cf2f1179456e71590329ed3022c0604ef389da13cc7584f578472196445f4ee391960c1487b8eff851e0a4c46a4dd99bb2379407e4ef19baa377c07e4ee9822a14b445c4f01917a17dc4b285f0a1031b3436590809dfb037c7574eed9dda297277acef51df33be477e8eeb1e0e3b946ba8ee71e023ba475b89c113763bc455f8ab11eca02c451d4efd9dfa3bbc7788abf1dfe297277ecef115823dc455f8efd15293bb67768e151eca297a776ceed1d6e27047748f011dce35d47728f071c2a290275bceb71dc63d544c189811eae264c47189949de33bc47798f6714de29b47b48a8712262a228accb5d1fe62d7a8abd157118245644618beb046a2fa28abd15711a62fac32b8be8a2b32fac8748be8a2af2fac8738be8a2ab329c7638ca8a2a7454c46588cd0e7e33428a9d153117233441878ccea2a733443a68ccea2a333dc7668cf8a29f34248888d06a29b343c7688d10a29335246a591492297215446051499a9643246a451479a66200469a51459a763edc69e51439d6640dc1a483c6a28320f473786a8a27f40dc7ce513d983a1a0c60f513b986230cc34e869511ad44e63ff8840a26f05d40b5835321d944d601c816aa267027c05088d4a263153c2c6512f902e2102896d0ed20f53ece85a8fb2a257182445f5129918213e42ee9032a24f17640eb88bea24b22dc891c12f028e40da890c5f71179447e6a98d54a23b174c45f5079826641e445e511b8e9621d2877c5d321dd443e045910ea23343b40b95117879237ec1e2511581320b5a889cae90ada2baa888c3610f722322887c0430181443623588b6a2173ba47805109842222f2883cc1d0d1a307a882cc31186609d413c88d4a20722444695101901a21027f9c1c11fe6230a87fc225045e430446150e59116234a7e0c7b90f6e3f0445d50e9a1d2439287ec3c9078a38246fd8eb2a1f70f741ea8876a1f31b3c3b450f791960aa447682aca1eb193c32988c1039622fa83bc55520ed43ce45d84830f6e16327d9c3591f662322878c0d301b63aba877c8bf0c96184430550ed82a2052c75950eb8396075c2fb50e9847e194446050e78476091446190e58caa22fa871c09b010e0322870c84d112a3eba86fc8a90fa221c278fc8cd0eda398c3b44f47919222dc3448dcd1e8e3c7c13983af07cd43760a6814f11a9436e3278674a1b322dc238894b08d9435e01c80870189435645f81d70401434e15288caa1a3057c75950cf8a3222e2866c2e51d5d41f683e88bea197021c0498eaea193213c20a88d2a18f1f1c43c50c5854e232a861cfb707d6210a860c529117142fe45f90b90bbe075c46050bd8e42429a85dc0c311ca031a85cc1ff117d42de329864f117e23040eb81fea16b))) (q (q (ReplayFast.packedGroup 6 0x4afc45d52c782f23aca962c8d32587193c46052c19b463acc1a48e0107994afe876925aa57b00fc45b52bb9176010c95cc35f24ad4ade7d48e6b1e8145368478eed858a23227bacc4b18c941566258c60a087308c61a4ed5984630ea8dfd1bf1da9472e5c291caa3932e148e4504da09a2dca8acd15916e5453e8a78b20a08b2c1c5905199960e2c9a7afcadd15dd3dce56e8af49ed73dac7b951bba3763d7c8abd157233240368069045208641368269055229f453c8cfd19f1eea3bb48a651478e362332776ceed228d3b9e10488c29d6f3adc7734f5d9d6e3d72775ceb71dd5465e75b9196a3773adc8dd4f5f9d6e3d7a8abceb722ad466675b9198a01b3adc80650459d6e4112821ceb72085413675b904ca0ab3adc82a514f9d6e453a8cfceb7233d3dd675b8f74a29b3adc8a651479d6e451a885ceb722153bb675b8eeca52b3adc94a4f659d6e3d9295ac66110454ace33086b4a563198434852af8eb21402956c75909b94aae3ac84a0a5531f942bb52a790ba216a952c24708394a8e123829ea543091c190529f863e0bc294ec31f00254a6e1d7829ca5332164410529790b21aca777c41b08313bae7758eeea32f3bac53b52959dd64a527b2cf65232d3d767b28f5ca217442c5394ee79dce29ca94ad10b14f1465e8cb8a789ebb3b9c53c4eed9dce3bb28a4d1491aa13b967728d509dbf349476f51a1a34234727b1cf631a39469e8d38f5c9e0f3c1c7ae5293a34e338a760cc711d813dee6388f7aa52331bc7bd528f988a3162946cc4518b53b4e7698c2ea35f3b4c616519ba33630b28dad1b5235d47068da91c0a09f413c8e0514b96fa2e527aacb7d172d35ce5988d72a33b2ccc6b951539666454a77acef516313dc677a8b169ecf3d9c7b84eef9dde4672885d10b14b13b9e7738a58a32f3b9c8cb4f5993263d627adc9951eb146564c991949ec326548ca5151a2a2346a8d4d1a91ec13d768d48ce49aeb46a466f5155a2aa33727b0d15519c13b9e7738a409dd73b9c775510b9dce442a8a4cd4722913b966a291489dbf34ac76f4ee19a523b828d0ccf123413d8e67791a0a34f327c8d34f07993a469a760cc851d813dee6418ec09f1332047c451d198fe3e227c3cc7d1f0d473e63d8f869f0b31e47c251bd98ee3e128ddd1bb186d3d7e7af8c24a3773d7c6104ed3981a3b4a8cdcc0b1da53b766048edca387301c76e4edb980a3b6a76bcc031db53b666008ed8a2af455c76b4ed597fa3b5a7afcf5f1da9455e7af8bfea35f2f648d751c197ae46ba8d8cbd5236146b65e991b0a3672f448d951ab979e46ca8e2cbcd2389471e5e591c4a33346648e351bf978e471a7afcf5f237d46667af8bc8a36b2ec48da504f975e46d28dbcbad236d41665d591b6a3732ea48dc5057974e46e28e5cba5239547365d191caa01b40348e651c9973e47327afcf5f239140365d08f5f9ebe2e0a822cb871ebf3d7c5b850439ebe2dd26b9cb491ae5454e5a58d729f072d1c7c151a5968a3e0a7c0cb431f01468e5a08f809eff2cfc7bf4f7d967a3dfa826d04d1ef9456659c8f7c9ebf3d7c8ac504d96763d7e7af8b1ea0ab2c8c7afcf5f1609453e5848f5f9ebe2bb28cfcaf11ebf3d7c56d4f759ebe2b7a7bccabd1ef13dde55d8f76a29b45347ba4f73956e3dd27afcf5f1ee545367af8ab89ee32a5c7b8519d952a3dc27b7ca931edd3db65488f6ea28f451c7b64f6b951a3db27afcf5f1ed5451e5478f5f9ebe29c2776cf5f14e93bae7758eec9ecb3d947764f5f9ebe295a8cbca5b1ebf3d7c51f510b9ebe290a75bceb722153e2e6ab8f8aa28b35647c54f5993023d628cac9831eb13b7e76f91949dc33b848a24edf9dbe465a770cee1228d46868d0919ca2a345448a651a1a342467a8a8d151229d46868d09054a2a3454482651a199ea46828a8ccf322a1469e8d391a2a35346a48d25155a2aa454a8d3d1a7208546a68d49044a2ab455480651a7a34e330a8d4d1a9198145568aa8cbea34f469c82b51a9a35241628aad155209d469e65291a6a353328c8d451559942455276acbfb1da946be8d79198a36346c48d551b3a36646b28e2d1c52381471e8e39156a37f46fc5e291c2a3932e748e44d739ae6466a7c1cf8323753e067c091bc9eff3dfc8e74f7d9efa47428acd159166e3dea7b9cab51ee53dae5458f6a9dcf3b9c7834f5f9ebe3d8a773cee71dc93d7e7af8f609dcf3b9c6ba4f5f9ebe27e47ae89bf1eb53d667ac8f55132d4326864914aa51745ec46452898906121478280c0a017010c80550a5a14a22ea8f0c48323c144567639114a2f3120c8bc4fc18f5e3f02943d0db118541de83b88bca16f43a485b506ba0d622f2942c2251185405e80b88c2a013402446152839df612727f3cfe711793c463678f10a5033c1426c527f9e0a135a789cec91e253bc677888b89bb3376445c4f479bea3d1a93ec677118541868308f3aa00b4014469527b9da20dd293cc207118149de0fc88bea4eb110c46952738c922302938c675118549be33c88c2a4db19cc461526b8c822302934c6431181499e15588caa4cb0a2c46452639112234a930c5171171497e01088b6a4bb007445b525b82e622ea92cc1711175495e0b588baa4ab181445f52538c8e2302928c603117d493e30688bea49b182c45f524b8c0e22fa924c5f51179491e2f988bca48b) (ReplayFast.packedGroup 6 0x50ae60e8269183d50a60a49038a84b3f1ca125427a3b222faa12d3971e6542be03190aea8470b149015295813642e270ac64b0cf544fe89f88d2a63704f41ab931a9ecb3d9470a9294a843363485c541f916e507613091fea8373c549115419919a14bca0a4d6d9ada2352a0bc3c912620f32a0ad14d0789504e1ac88c8a42729bc27c8a6c9c6749a47199252a313462477d9212a8233f2c74c8eb4a52f4a5c3ef540f91823fb49295069a0d20302a06c84312e22102a05ce0d079537fe6ff8f32a6eb21dc9ba8844a8130c344654f57a1ce3d5a747ce8b1d1d501e99e80c911923f7436791f8a80b11ec8fc5403860e0c2c8ef540183ea41ea9ffd11122c24536466914d24054ff609893fb839a489a9fcc8bd0e0a1c3c8188eb127ef177492353c186aa4f029fac143025a40da9f9c8cd248225bc91e53f191a60f6481b93f0a77322ec9dc9222a7e33e741fa83cea7df234c1f581cd227d4fb617080c4a7d7485c7139218a7d322e424990a9242e39fc9b353e7a422256c92353e5a42e48647138e7f21554ebe88b83c9069e4eba9f1c8b90926133490b53e1917e382c9a78eb3039a42e29acc8bf062e0c549ac53df857a0e2c1e2508786b2421a8b3d16711753a768ec82311d39459e2a79166a7bb32547dc8c92a3b723241ac91daa7b730cc4978c30a7b330741378c1ea7af3bcc92253d58c4e483a8b5c8bd0ffe45aa9e9ca6f09ea29b29e8caeb272e2ba29e7cb1d1f362c6a9e6d21f106e48329e5ccd919b6390618b83151d5d3a7674e8e41213e3a8475a53c99476029451e53c798be24cc62e53c3897a39849e151ed919612648f653c5983a1a2460f501b8f4e1a1c9155265a4ca24b480d53c3919a3f2c855923ea7830d2c75953a980864ea274cce9921c94b7e96f88c09d333a647f753bf95d63c5457453bd846e22fa9ddcc3304ee30c28f5d1eb1191459e45d861322ce3f1c9dcc951243d4ede8ec8876a76b471c64c8ed9239e309c6348c3918993c0e2708f02a76736dc46a53b1917648344ae921c9bf737ec9d7ce0d1d654eb617388c8a75711ec7ee88c927530b9c06053a7860a0c247574e9d9c823a729d2c5570a8a3ad28c0c8bb1fba00ec8c0921ca747317c14c8c5ca743477c063539f91724d54854539d917e477c85c83f11d5d4e6e4268876a1b322dc3a9936721b211949c48fcaa3db232c36491eca7331d1446653979e2a3b448685353919a4d9c2679352a72b156c45b53939d923ac29c8c81510854e3e41d896910894e361af9086a6230d7c988538b827644d29c4c68523b94066021901901814e1e02d805f11a94e1615f80411d754e0e02c805d11a94e064268878a6ff33643ab8cdaa6fb029c757537b91723c140489217092622da9bccfcb1fdd4dde420896110894dd64159338a6e71f2c3ea8eb4a6e32304406880b201e3fb427c9268a6df1edc4644f579eae234a9b1c57326c54db6406900e9d7b0c4c75e536b98be0a5462e531585c64c529b4c68923f14ad632f92b51ea14d9e25e84cf1d614d96465934f26ba24b48624e459c8a3ad2716ce7f1c594b5602192d524ad4d8e2b88eb4a3db1a048f653618e96232a9afc8cd0d921c5490152fd919a4bf43828eb0a6bb232c90490d304ba4d3a6dad0c521a635f46da88d4a6b703648ef53599d5e477c0e790b8a6af213443b53558e0a1c3c77953538e0a4c329a8c1d1039649aa9a7c0a1013e3bfc8ef4e45a4d23914819518b9a42462c68f534d899a22da8bfc8d3101a45fc420534b91723ac477984bd219d4d2639f88caa68f476443b534588ae234a9a1c8cd0e2a43e29a0c0892302483a99fc39f072e3aca99ec0c711e2032299dc8cd0e0a20f4735923ca66f22f445c870f0e0a4cda99cc87d24794cde7589031248e4cd67199260a66713dc2778eb0a66322ec911894924414cbe45b803b04c20194800532d8716232a995cc1d04c6307a994cb1d030a2c6a993c26100ca47fa992c8510f9221e2991d00f10ed4c8645e85d50a8a492298fce7f1d614b8e41e8e9f11924b8c4b69234a1ab3cd486a88c0a63b04dc09390ed25aa41ea98dc25f20714c662d485a51d69420e841814511793a3e747883aa62f11e424188b72626232298ac25d240d4c4e46582bd25ed4c4615e83caa5fb23347e592fca61f130c90b530d919a3f2c91e4fb586be0e1c7da88c8a16f42fc85b930ba1ce234a8c8cb1d23222c6a984c8cd229a4ada983c8c9057a4272896c8e7027e44b2982c2571f1d4c0e45c8ef321354c064dd804513794bfe5b6912716dd4bf697888cca5f72bac0a98ae8a5f304cc09c8135241e132445b4fcb8ea63f2a868d01121a14bde4658065215d4bd653780dd14d94bce7308eb11c5238ac91d52f1a47a25cc7d450afa15e232a977cda121a13f3674f8eb49c5b38b47e652559c864952976d0ed20c544ae407912aa5d738f497252e99b4a3f8a973c68123f14b963cf87a91d694b8e464879f107a3a7c8fd52e1868a0d3c75952db9df601a403092daa5bf3ad42ed859b24a54b7641d8e9510814b6e886868111954b663eb887aa5af1c7c85352d586ae0d3475952d384da40e2968c26720714b3e21c843b21714b3662f86af18b94a4e6218c3f25224a4a965c80b10854a4e62a8c5118d6319c8e891cf193632649498d7519d63d8a72dce5b1d614b268be88b6a57f)) (q (ReplayFast.packedGroup 6 0x1f543e588bd2932403c7e58e6d1cd639a44698233208e4b7c4b1925126c63a5c83d804523f552663eb88cb0582480c432886b041a526284bc7151199523e45e94750c2208344608fe70c9616cc33d51698fae232c46682bd11920b043a187152405527e3eb88cb119a0af446482c1293e22e43a19169291e1c54901548f8fa222ec0e287d711960b0415e88c9290e523c22f949f117245a484f88d3119a1f6c1e68ee9212e14a44609225109a512c38a87d711960b0446688b90e8648fc3ea87cb290a088445e92df2912526a803c42d200e21da84fc8cd0e8608dc38a9477a40652747749224a2d3228c466549fa91e117c45d88cd038a527c455889722d251d2a4fd49f043e1ffc45e549f8fb61f44a4388bb038a523c22f83cd0fae232c15e82c10faa1f2ca4f821f1176071422f9477119a0834460884d11a622f446488bb0e2a188ca46879f108e3a7c8fd922d008a252c8eb9073116d523645e948d1d69527e3ed87d1290e22ec0e2948f08be0f343eb88cb119a0af446482c10faa1f2c10f88bd0e2a527ca449475213e3d5c1188e8925bd527e466821f117a188ca4f94972946089c43b54a38fae232c46682bd11921c5445e87d50f964b7ca4c879f2942403aa4fc7d711960b0415e88c91176521c0e2821f117a188c46687150f9619a4901949f041a23042ee85db201e4dcc97294a19026211aa4fc8bd117649242af855b24ae00e445b5499918222f42ee8e33206616bc7139210a91f22eca4381c5291e068492b925b0296088ca4c526b8bca49aa886c7ff043e22f2a4cc0450fa21f5c46588cd057a232438a88a3058207143ed87d50f9622e43a1949d007222dc24993d7117a1ffc26694990ab621dc886842d0d1240e29ebc7d711960b0446688a3057a232438a88b9293a1d0c110820910ee22e424987d71196233415e88c90e2a0b04451886b24063ba491f87fd10da2304a42922508ae234c3a9874f27864f5aa4ec8cd0e8614a4901549b9d12427aa4cc7ff119a228c90188771dd211741e6922529123c2484f52ff96da2dbc97f85df1181525e106820f11721d0c43b5495917a4e3c30a92e5292717549245491963a2c6c2d0818d1181523e3eb88cb119a228c15e88c90e2a22ec16081c50f96218c8ec88652406523c469884d04162302a47cee90e2a115c912866d0a5220ec96e88b925ca087c10688bd118252367d8948b8bb64922a43c7d71196233415e88c9058222ec0e287d50f9644441ad83bb11461c5410e88bd20da1ffc30a8623108a22fca4491d910ca48947749202a913522445c94751eae08c4a435489919a228c3a192030232425c9128f57290f08dc96f880b11a552167ab88c111721d0c45191d9046e4d1c46987fd0ea63f2c7798e33206616c471592449def071422f8ef6a907518c87e4ead9d323ab4872546b8d9251aaa40c237112e234aa3fcd2720823b7a915c7ad100a48aaa3ecc330d3630c2a3dc8bf0ba6493aa3cc7b720d951de8ec9475922a4892a39cfeb118151c60e481c524394b6e03088b70aaa4b6aa34c7ff28d151be10688c0a8db20041ea8870a8d70e1c46554698f6e1c7c41d5467917e37bc0e68f33202243b491054658c96193c45f83eb11a5518e1c1834f0789518626188b8a8bf0f1c1e28383206d517603288b69ef33f5c1e24d739fee48629a5c6cf256d3f8e6d18fe2a0a7414c45c936726961cf490b531f919a48649f5931ea3774444200883aa78b230c3168f8ea527439c11b9270a867171c1ad88baa86350c4a199292a35350cc8d45301a6024f148dd5157a6024f148ab500da6024f14806519fa6024f148cf4f719ee235ca8cecf712339454e7b891529d6f4f1475b4f5da78a3d72885d3c522153d969e28f649ee74c047b94eeb9dd63de28cbd3c5232d3c1ea198f06a34f50cc8d351a1a86246827afd3011ebd3d8ea188f62a2a350c48a84d75a86635d28aad43322a9453e9e29301229d41369e293012099516e9808ae0a8b34c045714ef99df22bf2a2bc7ff241d3a767ab8fc71d3a22fa73cce791d6151562f3863d10ed4ebe9d783c4a8a711ec23f91d6a5170ba4945501d919a1cfc80e54519f6e0fe441e544f917604ec95d531fa4063c7c920870f263d3f767ee804511753f0e87388d30ca6193c45f8fc311813ca67e38f151e5150164648681280951367ee80392441512e32b864f2449512645c8ef324c1511e461861f250d4ae645d803f257151163ff939aa88744443fb9414a6d3232423d93689fc738347f15441a82e4b4481b4db79b6e48baa1fc39d06920f32963c17b258d37f64699275246637f42068eb2a87b497479f943b9af22352968c35125a150e68ff8dab04ce40daa1bc127026e3acaa1ac67d23b93d9e9e390549def0d6c1e24ef58e72214c43a4e2d917223343a192611c5a48f2989d32d262547ce0e991f311813dc677c8f7116062c0477a8ae9123a2baa775d3c51dd62a245438ef71ecd4f1e63993c718e950ce65d8cbd0e3a2332a18cd191fae345a77ccef926032b5c8418ad8a78b26f49e288c9260222ec24289baa78b26f402389ba9deb2bec77a4f67a32e3d9a995d32b278a232298dc3df263550be3a188cca69f496c47a8f20a79f4ca49e788c09b6b028404f91df1b9a36d294ac1cf25294f869f0934f1c02418aa16c8cb061a42be15e90af1195) (ReplayFast.packedGroup 6 0x40b485683a7074a073409892cf222a3ccc04f80a123be369c6d18ddb1bca418401a88d500ae3ae2a55cdd3116e52ac04887db0fae232ca1488bf11a60fac11b845f285e4fbc7ce913f1e6642e41d383a50262055c6d38da3013e418401a88d500ae497413591df27c2377c75c542f81221f5c46591db117e0fac11b93751bba44548ef93592172073c75782e1018e044408c88b9285e4fcaa41c8cd0e8648f288ad0c926ea1f5c46583db04d60b9488a883508464e6443b4dd3916e52ac04887d10fae232c8ed87db117e234c11b9429292a0fac22f9375221a1f543e58dd3227e40b48648ddd29064fb46df8dc307b609ac17288cd222a102c38a842327324e9c1a2887711723acc707904b1f4e046429480c1244a005c1df92669f4f232c901923d05821d543a892671df640ea825c7cb0faa443445f88d3046e0fac3e887db0fae232c45b9429292a476c048845f1ba640b489f94830282412a9f6c8bf23be418c85c8f15039e527c757848527d9520e3db91daa09722dc3eb88cb0122418401a802f1fba377486487db0fa250a43e587d5221a22fc11b83eb292a476c6e9903708be4dd4a4f8f15284a412c0e5809f014a477c05a88c11d8e0f6c13588cd222a087c92e871508464e6445c82a300ae21dca419065105206d42d78fa711aa4d4475183191bc1374e45b88bf1d8a073409891e3284a3ccca4f8da7090a4182a55c7d10fb622fc46982370fae232c45b942907d6117c88687d50f9652ac6e990f3079e0f1481b81c923b63b1424191e328cd43ce45f88d3046e50a4a4a83eb057a232424190f31d8a07348f19425293d43ce22f88bf11a60af4464871f058208dca149495206e0f340e488c909061edc879949f23f63a8c7d34dd38fa21f6c45f88d3046e1f5c4659429292a0fac22f9375221a1f543e5911106b20d144648483293e3c54a12904b039e0734a4281cb27de40b481b8eb31182374c7078eaf1d8e233438b90f705820efc8fd94771d4622e475a94750b8e38e287bcdd3221a1f5c46587db0f961f4483290f70b763e9c9d390271d423a8c45c8ef309be3c4aa55c631221952a63a188b8a9230af41ac83cea34f1d0c90b5291a52231ac8e88c9b18ce473c64c91a718c646f464b91a92342339c6755495917e0fac22f81c506b652541e64de1a46e3bca6edcddb1bc242b28c8d19129223e628a8d1511a453d6e45b8f5b001e3d82a53ca3b013a28f2a52cf7728b550a61a783d92851528e08881192431525e148841324f5526e8f18e432771522648684eaa85309b4a145485839a234c1f593ef1bba40b286ac8bd0a9e43549245369a3f24da4a25c26f116d3a5e0aa8eb2a5bf117c46491db210e22dc0e49330a6572c742d08b1aa08f326c8d38d75208d436623c848324d7476c45b53c3898e3ac29c7ce7f1d6239ac7349238a6eb228c466549fa442256490d510da21a228c466510d919a44343a1822311714436886845711a61174a4f8877109a082c46054878e0a1c3c7585339a67221da886c7d10fb622ec0e287d711964e34464910d0e2a2332886d10d11761f440e294870fb60f141a991110fae408c88b949f1dee1f543e593750492071477b83c522224e3c4228fb72786230445e83532046094ca3a88b904425254469880d101621349ab8eb51fda1d2439c8eb11de649aaa4ac8bf072a52529e1c20911794dd69c788bf107622ec0e28111023222e4466874327c622dc01c8ff5206e3acc4698e0b26ea10cc87b510d8fa222ec0e294870fb60f1488887d711964e34464949f1dee1f543e5910d2786234c405880f117e233438a883b21b24cac45e8623244a08c48ec92dea6574f0c469949f119a087c45c8743041223041109356a78744347db88bb0fa20714a4387db078a0d4c88887d711964e344649023293e3bdc1ca90371d8a4dcc40a88bf046e43b49128f33039a22f4311883b0e2a2332886c8bb0fa20714a4387db078a44443eb88cb271a2324a4f8ef7108a1c5446650d99eae19949125495a06e43b48b4c1cd1e65527e3ff821d1179521e45d81c50fae232c3e582c1057a23244669487293e22fc8b4845f08ae234c4518715292a4364435910d0ffa48fc45c874f0ea64e2c45b84932786491477982091181436645d87cb0fae232c15e88c9293e22fc8b4845f119a228c38a949508ae234c22e9487058207149c792e52716436410f88b8a1b322dc2a588cd0e86124c43b923f1096436289cc6152271525645e87ff292945a646688a322d1425e45e855b099a425c4b1920ea7b34f6499588b6a08f33ac7b1513584122302a3bc8cd0e8651da774c529244952569c7879f117a3ec4a4a51698fae232c46682bd11921c543eb88cb119a45a4774949f117e521c16088bb038a44d4912949d1172087c10688bd11821ffc8234df7a3ae37dc7f2536395d64d8c574525191a621349bc5047917a22ec3368feb2933157c2ad948fa306495a8bbc03922ed44d610e87d71196527c45f82bd119244d449588c0a26b1f543e59135117a1854a46879f102a211a89ac7ff117941ce8399134a12f22f42ad84cd242145a63eb88cb057a23248b488b9212e523c10f9498a91f1f5c46582c111760af4464949f22d222e484b920310d6071445f821f291d52667ab87d711960b049018865119a1cec7d4949f117e521c15e88bb038a)))) (q (q (ReplayFast.packedGroup 6 0x8bc10b82231182230c2798ef3115639fc83588c90d9242ac3ba506ba0d651144694e7f91961d043659240a8ef232c3a0891b117a065c0cf8fcb11a651dc4648e7f1d6239ac73190e7117604d40938137116e378411188c3115641ac3658f1ea0d70d7c81b83cb058a3c7a873c8d321ee1d0448d88bd21ce449446188ab123622f43a091251186187c0cb819f23de41ac45b9123282e114c3ff9376a0d722f46f08e3920d6085c31988c0a24b246c45e8197033e115c11194171bc24492873c7cf23c9519ea3388c29cff43dc3a0891b117a39fc73e8e39116e439c3e788a72851439e48d88bd032e067c8738dfc9c73133424a851aa1cf115c46188a50ffe21da87bc741123622f40cb819f045e43dc6f088b708a237f68919416a8ef3fe47e588d311961d0448d88bd032e067ca3b8451044a08bc87b88c31bc222dc0a38135025e448c45d83cd0c3e37f487391f0a8ef232c48d88bd114651da915c7d30cfe48aaa3bc6c90e8251dc78f8eb0a8ef1d0473e87ff10ed3fe63a88ff8a1ef1d0448d88bd044a08bc46188b51bc222dc09a88bb28cf173c879c61f1f1d37862668fa7892a485a825c8bb026a22da89ed3d9227a232a707c21711814fb629184c5242d4176452905ca7c3214c81854538f6e232415e82c5119a232ca17c5290e82480a7ecc8bb02663f629a4cf7926914e1e9c381a4a3270f148c9942ea93f432443c542f8392230a9a4c3c5100210ac1c5934910e1376e461852f21f7230c32592709e5b3f5c79654ab8f6e18b441d5115a1323edc42252dfa2221ebc7bc54859f6e5212945d0c910ed5216864887f1d714246461852f0c5e3e3a75cc8d321ce3e5a6e9c8c30c32194c93851ed91961cfc8f64ddd9ffa232aa48c06503494e2e9c588baa92b2db48f98b6ea59f419485c524f91a63e5c4a392309ba303046e880c89dcf3b9c1e252eda5da22fa7e7d24d1f9e493a906cff323263b9e4a383ca9cef3ebc73b8870a72b22f47828089272a483a9ebd0b7248d51c629788cca403239c90050d5a1aa22e2832cfb707fa21029e6c21711715096888943310754fbe6f5835328bd4f761ca83792045410e62393db20854d6e6348f8926b64f72895d23512da47ea959d2b30945508645b8f3f23fe497401b8d7711a9364e6c99420a7bb51fc9ee8c99208d495645f880f24aa44aa8adce2722b538ce74c8fef1fda20347194efd81aa3bf293acff30b8e4e3445d4f319f12411c64c935ba39e3e1c9e38c62a13f073c91353b984ce3aca86ac91124153cbe428948c9cf320343848840a25744ac45f4e33a4d238cc73c52539182213492954758b5a494a7eac84b1d613e4e2ad8f929f7f0e2c7df4d8d9b1a3aba739cb0b161a2c0497d8f5ea49b4934739924ea8531d0c43a4e01908a259441e4e039c0638047ce51a7917214a48d3538191324e02859c8cd097e14a49864ee38142028c04d809f11964e9c77180632166477a9bac8bf0fa2117c9ba910d0fae232c3ed88d3046e50a445e8fd50392171c2da9087244a51d44648119117223343a1921729464fac9f984d31cfe3ac43aa90ad219210943ff88769fab3f548869429117a1f449ba87d70fb61f543e58627117a153c45f88d307d608dc797911106b6488c78a87ff21a93cbe45e854f117e0fac11b88cb0ffe43549248f2f1e2a42fc78281bf0146026c04f8d7108be421c1e683c511920e9c1d282c1057e4ee4899909f02ce22e408893a72706030490582e526b53f568869429117a153c45f88d307d608dc3e8845f0fae232c3ed87d50f9618947ea87ff21aa3c540df90871192120c3db85989fab22f488681c90b8e16d491294751faa22e479884c510d6485aa14d10d285222fc46983eb046e117c3ea87cb24ea0f6c17288cd081644441ac834f068a232423d821f11721d0c9f7942527994fbe886855111a608dc3e8845f26ea1f6c0e693ef206e3acc864840d10ee20d4832947127ad4f3622f88d307d6102c1ac88c90e2a443423d835b2222154411b9375279a486c33581c9106a087c77392251172230408c82210e86483491e88770eaa43248565275a85222fc46983eb046e1f4422f910d0fae232c3ed87d50f9649d48ef906321723c540e781cd03963abc4608ec905c2233496788bf046e117ca4a90372922232423d87b7241b154490d920d0cd607242da821f244a04648295275917e234c1f582370fa21f2c3ea87db0fae232c8869375285249d49ac855108be37744668f9d1ba61d0c75c88cd08be20e484894829d73233445f88d307d608dc22f8eb9290a0d3c1ec840b25160b9c91f88c9211e11ec96f4eb9919a22fc1f5823708be3ccc85c8f151d720d3c1ec840b25160b9c05980ad017248fc46493ab211e4b7e3db94709d7322fc11b9495206e3b1475c8fc525bd3ae623d8eb8a4eb154445f88d307d608dc22f9275215a432488a840f295623346e9874310ee43ec6ed9495205a5214a128ec51e6642e46d0942f081620bc1db949f28a64b7aa17c2e7016602b405c88c927563ae68f1921a9bb70fac22f834f081620bc17388c908f651c4847909ea22b22fc46983eb23be42e40e781cd1d5e40b417092cf869e0f6420554ab88be22fc85690c911a6103c6e988cd0e8620d443b4dd3843e22e2a14c8bf11a60fac11b845f0fae232c3ed88b7285202446e994ab24ea) (q (ReplayFast.packedGroup 6 0x4c4aa85d4db10ee4e6498952a1a542039aa84cfb923f139ce38a8e72a6b7314461c8c6d189a3b049ad55078bae491aa82d47f1dc9540e7358eb0aa03214443a545fa8be234aa7fccd91ff2336aa7ec4fd11814f6e6218c5518ae311c9ed8c3ca5632e3482b4f178d824a0c78b92b1094553ee4668717203953e670881a4a03720142b0901aa9ef482470981a4a8971a24a2554f5a9ba3ad2a79c211117953c664a8fb9192553be7eb8870a9db3d5c8ec8feea9d70894105939b118153a66d48fe31e65539e36488c8a9cb1a5c75a4e158b8e3852a71cfb91ded53863519236a9bf2334451923ea6df186c9b754dd90e23a9c43b54b58aaa1304a5a54db90ee25d443c54d98f5e1ec446480431175535e61c91cf18a6319aa0dd41b117553564618899250d534e0dd83950799419e8bd9066a9a322ac43854cf8b9219ea7f4c6111fd1500605a9400a99b037c6c6540fa21a3c32776c8b90e823bb2a5dc8c11fda52eca0752bda57a507aa65c6cb2405532638a88c8a98f228ca62c71b107541a689284e91fba41a2a61c8bf205e24a484c50ffa60643fc98954c191a637bc206913ea97f3cec474925ca97b0aec46a54bb9d0649ca9c8c7a1272152e61c49416a617210c2ff9222a8d751ac8475305a24a3fcc98254ad8c46409ca56930aa96f22ec876934ea96b17742fc54b3917606ec95d536f901e227442050b5807242d49b74f939f2622f2a58c039018137f66fe88ba9f2304447c854af850a09fc8ff54ad849e4494311889d250e409c4608659047e22fa7e1c24d1fe63f0c79e4f13899a00e445b510f8e0e1c2c384910f1191409e892824f24e14d3677d806900ca22e49a691a69eef1f2439f887a9bff3f8c6ff510391a6403c40687532205515e31688bd0aaa515a961d2c324d93a5e0ad8e96a8c33bec0349461242d3b4e5cd8eeb15ee3be45878b2f234a2dec5c89059235a46748a5904f23863b4c61591971eda52945798b0b1656468c5bc8b8d20ae46ac76b8c2918864a3475b8f6b1ebe46647be8b77171247348e38ed9184e30fc62b8f7b1eed37f68c692bea1cf22ac39f8874a25744ac464502ba05607c40644e63924a489a776c49b242d3ee67dc8eeca0d7010c062545fa8be40dc49a83cca58b47f44a8922ca1ef22ec0e291d6a5e31ce4a245477919a229c466874321f343e446653b5919a480ca359414a82322ac7c74f0b9fe606dc7c74e399c7222da74ecc4927b6311a83fd0c910e93ab63ae8eaca2bb2304429915ca097084446051dd8806495a6c6c0c91ba236329b7c03900764d149b788baa68b00e47ee921ca1ff22e43a694489c6738cc4605443a886480a77ccef91629516677c8b129dd73baca2c4f03947628f49e48f03117d449608988b90a5604644615353897a4d4a8a0c707228142ce26990b2a63b4c7445d549ba93622ea9f2c75b27c944b689688baa5ab4b5445d4e579cae22e26f0cde111714fb69f688b89e5b25f4796520d8b9248329cac08b272949d62e49274a8d31894a34509fa13e22f29fed3fd11794e160e39384a6f7022c9bd5181808646029d5c479275548ae2ab922aa37720048dd531b871e4c6a9a7d34f117539ce451883a9cff420c465891b032e22f473f84d30e8e39cc89288cd21fe14a429688c3100e082c90888c112c622fc45193b791864edc9ab9345244942263e78870a24b39cc4658e7f119a1d1c48d88bd09a6420c89288c30c42187c45d8135116e42246f0868b01ea03e406088070e224772892c747123622f42699083044a088c105909b242e2304403921128aa18f4453889710e6234c35e912523ba1c344644e739cfe246c45e84d32106201c9074e7f923622f484188cb1cfe39cc3ff91709ce723343a5891b117a39cc460820b042e230c294861f1bc2412a739c91b117a12fc84185dd1e0139fe48d88bd032e420c4658e7f119a14a487f88c3041639cc45d862711821d042968529117a41fc74e87ff23ca49243e485db1f8a228c9fcc8bd0ffe21dc42993f910753a76461845f244941fe460852911861d0445e8f5720fe3a749079121100a174c2ed88bf046e476478588d30f92504274ec8c1117a140c74e85d30bd24d1c45f4e9d9eae230445e9249206620148ec885110a63a747e7507f8a52230c45e889711a608dc45f85d31fd64484430850320fd39ce48d88bd1ce61ffc83c4e739cfe233429488c30446246c45e8135116e13344658741092a491410588c121fe420c45194551e01410e6268c4f20863122a2dc64f1d7142267ee80432112232273fce7f11993dde8cb8f6d1eee516c45f8b9b2792415c75b91ab1ed63b5c7b98e7318522c9461e8f7d18a22ddc6368b8923a247349da9046a2173994421524d917e192c9265233a46624a49174f719ee2452c77594591df22c4c59691a516f62e448e0919b232e3db47bb945b15f22c3c59491a316f22e348db91ad238630ac947910b1ed63dcc5858b251efa2ddc5c491b923563b5c6149431184e3b648e391cd23962e6c5cc915922264f248a74e7f914639fa926c5d3249939fe73f88bb28ee232c3a092f11d6243dc9f988c8a1ef1d0448d88bd0c4e43dc8f287ff10ee3a0c42988c1042e486435c9240a1ef089410c90f711864b148f852f191961c149784e7fa8ee232c3a0891b117a065c0cf8135024e04dc45b8de11c72) (ReplayFast.packedGroup 6 0x42e2aabd0ed20914d2e5798f6fa94a3db47b78a8928434f4c75b51cfa39e549a78ec8a511853e367b58f5e9fab435446054ef919a22b43d786cf256e3802900c223240253bc46984bb0996255411788c3113a1ffc73c8eb1109621dc39988cca9df53bc7ea88c32402255425d87ff119a1c6c2979091298e3e343fa92b69fab53bc90084bb12aa3f5446690911fe6230c297871b11961ffc78e884122224adc7dc838b1dcd53be45288c2a403088c90094ef118643a44aa92710a5e2332900c8a5118535de46687af0d9e4adc4234d8590ee39f491e4d83916e018c6c18d8501b235dc0688eaf04d64804a1054ef844608bc46194ef11421ffc4aa8229042e23049a588bb28ce173c75c87b109ce139442391732442155c7508eb52a9f2144863534b92aa53bc46188a10ffe132445b8fd51196018c25d8f05026a4af446487af0e3e211c466852f269553be4aa94ef08be114c46688c311a6228c29790db042e2302a77c22312aa53bc45d954f29de22ec46188a50ffe132445b8fd51196018c4aa84bb1e0a085c1c588c1119a424438d852f2aae3fcc93890db210e519446988c90f6e211c95b8fb928c649dc1e4554faa9e230aa77c22f06b6230c45287ff099222dc7ea88cb12aa12ec46690910e3614bc7f994ef071654347df93091192557c3db8846a9df53bca495567909621da9c9cd931d5d42be85788caa31731d44658def2746462c9c95565a3c64882a08d411118540d681a88c2aac735ec0d2556191960e4413690d2a9ef232c1bf94f6a4ef0e2c45b9123206e06946d58da31b523cec05b9276aabf22dc45d813506b600e492b5035913240d2aadc8cd1f720af4a9a8fa8aabb232caae92090796434c705826d2ab555761bc83832ab5524e4669087283254d638b88c8a5ff09b48ff4fd59faa089c97f4ed9a08a3b648ac9535239230fc8df9492a9f7234c44b92509e633b64a9a8c3f1e614e4e8238edea927315c7984fb19d6a3ec4a494f319daa314c8218c6d1d823cc297aca6d1dfa4bd49c952ff91864bfc4698899099612ec466873f0a5e1c6c98652ff9186255497f9111119a14bc45594fb11920d6438d8f1aa5ff3f5497f845111862554466873f0a5e22ac7c78ff3119a22ac218871b2831556e89692bea37b46f4a995505aa0a447aaacced72a55555e46188ab1bb5555658e9319163550462979410a6b72324623947d26b5554e4518ffcaaa3229478d93251f89553e2e394709dfb29bc77e8a6ca013230c4559008a8e3230c45294711f1d553639f94d0aa8b22ecaa288b69efb3df4a9b554b9db23134a9a8c38aa833b5c76c952b2a81552675b8f6a9d731514a454de591322134a6d4ddf9bbe379475c55479db254d2aa2c0312a893ece1ad94331f6555167908d6f1e75550e45d925b11ce422a7eac8cd11463f52aa0d535208d41f68ec823320f954fe1bd83851d6554f697a8a6caa7746647be9537171247348d98ed72a56411ca9a8ed92297471c8e28bc123924ca482291589fab12ec265895525fe3f54466873f22961ffc38d91e529b63c7442091111cfa48f491f852f1f7254ec461514ba296088c461553b837e3de2a9ccfc71f9d452e11192ff119a14bc25d84cb12aa3f5439f8f8f1fe64794466852f29f623241ac873f1fae1c6ca0c54bfa97e22da7eac8cd114623347ea845f08a6230c469852f21b6085c4604fd5919a1cfc3ff871b29b6210473e923d0a5e230c22b8fd511a53b4ea6d95138c6a492297fc22f119a1f3c39f91e4aa231ec4a63513da27a5442a78d4f125fe544c89e8ed29ee353c489e951325fe3dc2821d13d20855296a8994a4a52353c49485301a5fe544c89e9300a2af4bfca899156a01b4bfca89900ca33f544c8cf4f6baa263daa8d7d13d235d3c1ea788f069dab44f476a514faa26453a8cdd13d23354136a8992ff2099456697f9158a2a7454c97f914a9eab4bfc8a98f54aa6f4bfc5bb5535a27a309aa99d4f1192d3be677c8b2c9dd73bac57c55319df22cbaa97d2ff16f154b697f8b7aaa5744f46145529a27a30aaa93d4f119315496a788c9aaa473bac57b552190020f54924519d98a230e4636919caa0704ac09f8eb2a9fb420c92452f594de4bd4a7e4e7d9cfa540aa8fc13524ad54769208f1f1cfa3ac2a6bd4651f4a23027eace791fa944c689888baa86322dc133813f23fd541e45e87ff0c2a541a823d4f1188630fc62b8c6b23a23b04823943119323a74a6b551b86b6071422f83cca20f0fac7995205a40a431415c9382a7b30ae415f90dca8b344441e554ab8e2a52aa8b9d17311754216a6c9084a14f1c54853519d989a3cc6a788c691e6150a63e888a72851525649e844ca4cb499446451539df2454ca4a88c1233a4cac59a54959df24ca48a94ef99dd63be457b9495117e516497d8b00a92b3bac77c8af728b2444c58152ffa5fe525445e513da27a23249ec91071195454e5969152aa33495c7fa93c09e8323343a98f40a1b7436c46155178b0e011492b55159fae0e4c7d74eeb9dd6544e5599125156150ae45e854f1fcd441e883942b116d44169dd9105019a3aba993d327116d5446a788c4318aa3dec45e92ff16fe50c46358c2723a23b6482391c7193247348e78b8918ce2ddc6288f7d187a2c946198b1d16363a7c98c545da8ba232aa87d1110f624f7aa86d3990e7e))) (q (q (ReplayFast.packedGroup 6 0x22ec6bb80430ffe4bb408891251186233492a92711f224c1417383631fb2523cab9907b24923f5476987cf0f9a1f1c3f587e70fde085c46588c124ca43ec31a85db117e21dc75a8153201e1a7c91c8e65256d3b4e43c8635042e23027eac7ff25da044489288c3119a49546bb930511760d8c7ec948f2492010c83d957324e23e443678fd50f9a1f1c3f587e7042e230487d86350bb622fc43b8eb502a61ccc807869721564adc91c4fd5a5da22ec088912511864c146bb87ff06c63f64a47924924e221e431a8217118135de92a92ed224a044446193050ffe232446690a7080a1c54a4795731aed4bb646692ed24aa22ec7ea87cf0f8e232c76986230446230a769c7ff24023c1485388c90086477410b88c104523faca4588bf1d9655727ead2ed0ffe49547ea88d31da6188c22b88c29da71ffc4388e7710f222ec85388c900861ffc85388c90e7e232c28793991e0a01a486a88c110a208a48ee948ba2e24924a4385db202947767829083129e4c9a7eac8710e7e232c28793991fa94bb611192ed0c46230a7eacf0510f201a44268fd4a897252ca2591fea5db088c97688cc9cbb547443b52ed842e4bb422988d2a5db495497687c70f9a230c3ff92011e0a23049cd884d0c9e40d4a6a8e5d22b63fcc3f3875d0452557c8ee8893116e206c4a7948b1d694bb646687ff10e2143c43c939911863c14aa688cb00d24354460884d08a6234a9b6c79d0d2e47ea953c65b1ea64a9c32e54ada7321cfc86a80691195477645d94b1007204d48ee5255917606ec92a555da67a026c80c4f1d9fae3b9a92ad255224a04444618f1d2aba11444698623250e086c460555da4aa23340888f1d118622ecaae94ad0c461ffcaba948f2ae64db4469894725da2324021907b1da6232c988940b1fae22fc8f28e77201e521c8974ed382223c7489288c30c4649c43ff8ed2a5db1ffca479573119a449445d8715281a40747db92b711963ee41e58fd707060de48f2900f102e22fc97690ed016241ea9b6c8bb0222230c46686232aea1ffca4795731e3a449493894ad26da538494388c911824aecab7938320ce02cc967555da4aa044478e88c3224a22ec229835b11a61ffca7088bf2aba23247ed82e70c464e0e892920102223c74a7088bf11762324021907b1e0a41ac7d1948f119a55cc9c18e590e0a557a9c1c1111e3a4494a7088bf01e649c446480431e823ee484e8df91da643b40a5814d1192010c085810f11964c1ca05837904ba4cfc9c19364a9c3230c329861124e1557692a84530ffe22ec1ad948f11a623340888f1d11864494a5687150c460fe480e9271250e55cc32988c11e8255bc7dc80f32172557405288b709aa557c7e5880d29c2211aa00d08b016240baaaec8cb11760d6c031955caaef07dc06250f1919a3f2c80793f29f4722ec019814f20f5495692a88cca673142c99c5255885222ec78288a324aa44441ad8fa10ffe20ec31182231185495692a86230446230a928d15b11823974807880d24a149568a2948f1a9e495445d8f051f46350c7d087ff20da210496e90f111a6447c22b89472aee3b944618bf9042e2304a0088c9008641eca0588cb2a9a4c947478eb51fb2522aa05d3110706502aa00c8bb280222dc01c813524ad50065cd8bc1160622ec97d9523161e54c446087a92aaa2ca47c1952d1eaa413c8cd8ce72402523c3ff95731e0a3e8452a93c91eba133426a8a8929fe50047b6873f201e52944658c7528fa2bcc5858b251f0254bc5c99059235a470ca948c41251a2e6c69390411dbe22ec3d487ff04520e2c5bf924926e64c445c685db166a311c82b92e52356214476b8faf2a563aa462f913ca8170de487654018ffe479443b8fd71cfa3b9c7dc94dea1e322ec7828fa31f421ffc4209201291e55cc92a880d2abe403c76384d523ca511443b88b71fae2304864887d007245dc6e880c920f6495c878940103e244b4a6f92791f72502a7d1d201291e495445d8f0508be114c9d488c311a623247d087ff080e42ccab980c12962031c7ee88b7014a13547e5955f101a211c91b86a10d261a8c7a0923f0a4214c49cc873f11963e8c32788c1269a43527d1c8d32abe20347e588b711863cf492892631f46392446092e52312435289cc7d721cd495645d8f05117e495422e845108b63c7446688d3101e3e8489c5255917e22ec78288cd24aa44441ad87ff0c2a228cabdcfa1107555e6407940ca4ab22fc900957711a6225ca4788bf11763c143ff86151f42203cab98841108e117c9d4840711862324a5880c70ca63e8c97288b724aa1354271955eaaef523c45d8f0508ae114c4618f1d0c221ffc7d0957310824b7440b900f10e2537443b8fd71d1e3b9c75a8fb90baa48fc9248e7d2716135445b5339897e134c2878fcb27e54b6639f92d8a6db2334a06871526da4ce2abad11106be532478d53738ffe49242ed9372aae713048b89571a71622daab7d0f5224e4922ab6c8bb006603146b8907aaad322ec46495690086097c7f24ed38452085c76988c09b1b52c401c82e51b19523e45d9083129e523a9b9c7ff0f3e1ea479793731f5d55ae4a788b6aad323240219306a9273f4c1e688cb1fae5532aafd00f2ace3ac2984c3a7074a4e0a7a0cf411f5142ce4668743216549de9e58ec329fd53066f494c0aaaf555c45d546383b2) (ReplayFast.packedGroup 6 0x8a445e5505aa0a234a857c8b7215e2322a93c52924d9531631894c4a34b1d748724e059c0a3f92ab4cfd311920b9c84383792ad137e66fc90c49ecf3e1c7b18ceb235246f47b38f849f07407446455339f72480aa6fcfb929bd4ffe438883b1fae4ffa873cfd70716439c46551a1a06e46847594dc38f6e543c464533fa67e23541d08dc2a3430d1c1e34ed79d5e4f2c76b541da83a22daabdc7b12af53c1e78391a09ec73c1c7b14f859f0a54caa98d5311f053be677c91a4aa4b54c48d24eeb9dd62c427b9ceeb161d548ea918b0e9ed73dac7b94f899f1254927c3cf872a4d3b7676e95289db73b6ca954f839f0654b28d2d1a52a593e067c0952ea347468ca9754ada95a22e2719ce3311a5462e6f4918aa40b481446550f9a1f24ed2abac6232ae955fe4bb957ea6734ce446654efa9de2332859c899216536066c08d82a207228c881542fa85e233280cd01911853b0676088c29bdf37ac6f751eb8e3647aa976d2ed11853ece3108fb29d733ae445e54ed846e53b2a4ad4951f39379e6f38dfea1e743cc46153e58ec24f927ffd5951ffd56868418562ab3f3f5c3ee5587ab0e230a99ec38526794e160879384a4a3494445c501b8f9a406aa8bcff32a2d48ce91988d2a58b4b144645027a1d2409a796d5951e595146aca9450ab3b08bc45c4f4b90023d2a844c74b2111566e58e818b16355666387955ea033192c79e519d919231249dd919cab272e245859592ab03232c034838b2b01370e1cc8eb29d83148c93855118c625442a9bcc5527b631227bfcf7f2a6d44b62948f8ea3a34744a9251c3a38654a2a8ccff52a324f048964def917637bc76053c79f1a4112760c129296d4af645b806325794f5645e854f27a95636386958c9ef73dec76093c718d53b5e4658c751dad37066e08dc3011a4062acbd44f116d502e45d80432815565622c889511a5564e5928f7cab23230c297862121194e1602e9384ab1f1ffc907558d8e764e228f3d1e7119147ae833871523d5562e947953a9db323045e09555238e3b62aa5cb8925224734aa55189a312480411488bcab131f243e98eb4ab0f49b44af9270a5eb36fc97a55859186171c79e52558b8e3e42965ceb51f8a4b2a8c4d189112a085c92a55838f6e1c54423554ba38e552aabec03b0181440675894872201494647c920aa9cf233483382e729ce48fa92ad2552312088c460884d1186193c22d8453119a494443b8e6110524de2928c8c1109a494292ac2232312495446184291182193c316884d22b62334abe8229117955f63ff94452afe4404807533d828e4b42805c26520014cc691193312442420c45b8fdd00c6507a721c5452492390c060518991a6116410b91889c87390c80554ada95a21c295ad2b50cb546264699255228a447c8c4845308a2115c6a18d4f119a339c772947f267a08a4abe5581857a434aabfc705290e3c9e80793f990a621daabec715189223243828e591182230c3168bf91e0a22f43ff957d27f24c8c2bf8f26a7f33c1445e87ff0e2a232483388c30c5a49c46bb876510ee214ca4384c1116e00ec0604f27917a3c9c2e38b35118218b43ff8eb916fe2f0452a8f050c964c8c45f90830b0215e44a7855727922c0457588b72a1a542c030803b29ba4fe431b8639283e47fc75a8a89163a29bc63982651d3e49dc61994f0aafb22f4461862d0ffe3ae438a88c920ce4f147c8876529ba3f14a3cd18101814cf692a88d32312115c4618453119a1144460933d1fe608a4a3c4f5189aa130473e555192ea232aa3cc62d117a3c6ca3c87ff2222232475c8fc52aa2214446582bd2a2a3b9a9aecef126b9450641e88c9246a450474f8f50a6bb3764927541d8076507299ed33d045222f299ed25511a6462422b88c308a618b44608451119a51e44648f3d0c9622fc7c88f05267a4d7446984571186230492a862d0ffe08a475c535d8c5a3c6c88887ff1f8a5544a6e885111964e647d782bd1fae3b9c0e181b300d24d728c4c8d32312115c4615189919a462492a862d24aa173c7c890671e0a1ec438a88c90182460411488bca313234c8c484571185462646984532311532e39f94caa52b4a5445f5189a4aa18b43d88f1b045222f297ac2e12741484e90992f49c93213443d54a59f364d427b6cf6d29493a6e1e083bd2715479e36791e71d364d36916894b23f53b5e9b59046a81722ec1af940b20f54dce7eb8870aaf3186cabc52cf99b2336ca7f8437086a3b1c9ac5383a3e643d492952738f9e5532715ce271d61495692a82291179389e7138e2b24e547b646587d723d94c46aa688caa6f3234c8ad93789ebf3eec9b352e7a5ce22da976c61b21f54b9e0218fdd29b24b9c4645255a4aa22c49765549aa923d7a732c8b5119949965928f7d17113b4e46186231f1d3f5646186231e7955ce888951eaabb557445f54ef8e2a53ba976c22f25d9547e45d80392a3d35de892811124e14bb697681111186188c6bb4e5d87220dfc876544b919247eca25922ca9173d747b694a515e62c2c5929199163a3d7c31f8f6b14de3adaa47c8bb20f6495c09b90ec9aef4bb446681111186449492a88bb1f221ffc6bb8043291e522c3e787eb0fde232c78d91dd1cb21c141149171201e3972991d24922e218d4991548b9176010caa688cb23ba39dc43c821711822144114948aa91f)) (q (ReplayFast.packedGroup 6 0x23e41178fd7045254a43ff88a50c462324a068fb729561c547399575211e524c96e8e8f25be3d446cd949d24a2558c4658de52b12234c76285db29a650fc1d39247249250dc4a78e3f034a22dc6bd803929b2496479d81911b2235bc94e8f42aac706eca9486230ffe4e14ab18ed12106495a768c6230ffe49247f585db117e4b94768948eaac736e40dd80b5007222dcab19083129e06949238d7b23a636746b65563837649247f585df23a622fc84c8d9d02c2558c9ec4d9baa521ffc45288c9045208bc10b88f91dde55d47a881bb0c4639cc96f94931b7223047eb80c11fba00cc0208039018e22dc6cd87c929b6214c7ef4d9baa5255d43ff81bb292623248478715114a52ac311940d293a49446cd8e0b218a1a248fe8e6f2ada234ca69943f074e50dcab188d49ea3188c38a81bb1fae423c73994ab118250349cc94dd10ee511491f92e511a6176ca69943f248e50dc7a888b70072495a777d5290ffe229431188c9214e2332ae0d5c10446230a998c6230ffe14bca6395111e16010c8889256ab8308a4ae093311dde22ec46695c311924ed6a9486230ffe08bc10b88f91f5e553446088cb1d7221447ea8fc52afe20ea998ceef11762334a94862304525704ae188c90ffe08bc111821711824cc47ca93b52a1622da998c2292b82570c46488cd1dde54a431188bb0ffe085c4608eb926622f041118bf911f208bc7eb8b0119ce3124ae28dc90e3a3d2c78d91bb25ba50b41f38fc52b124e64432874325363b447528ea9119649447ea82bd22060f3c90483a51bc635f47a455c5aa52188c3ff8eb92b8a232c4ba8d83296a55f445b55c594aa353c7eb95290c462dfc3ff8d43166a57147ea82bd27321ccc4ba873b0e86403cabf95812412440463a94ff15124944764884125ba3a3c6fa8dcd1bc6541477e88171cde5554a5388bf186653c69e894f09c87390c7e291810181376e45d95290c461ec42e79181018150b67eb95290c461ffc78d92dd1f8a5624a6e942d2b3a45ac45b55c5aa52188c3ff8eb900d23f546c1959d22d622dc01d80c09b07188c3ff94dd2afe3f1478d4fd5a2e252d4841941ca66322eca9486230ffe1f3c3e687c70f62173c4658eb510863a849984eef919a54a431182292b82570c46487ff1dde08bc11182171f5e553446088cb10a24ed494f80430e3a46ec8ee86350bb63f5480a8ff327bd477692391dd24914ed6a94862324024ed4832c635248d537e46690910a5e531c38d87f5240556fe02180c09ddf2334a94862304525704ae188c90ffe3f5c1178223042e23e44608eef1b9e06ecaba938d2692232c3e987c912ea3794a6d95bf11a650fca698043286e030438e827d10824b74a6f91ff1d6a3d448514dcf8c461ffc6e7929f0e3a3c6c83287eb1faa40d48108d831bbe49426e7d0910fd6531a94fc04301813bbe4608fd7119a54a431187ff2732537443b944510a6234c8bd81bb2aea56fc9a4943f29a650dc02180c10e3a09f442092dd29be47fc735917d231d45eea9486230ffe1f3c46583051b061fac7d0883aaabb253c9234d839b064244aae55c191462332ae1c2292a521ffc1178223042e23e446188c12b863ebc42890e111a62334a55954d1176232c1c595c0ab8754a43ff82231186570c45d94ab1199570ea9482231186085c47c822f0452570c3ff8623217a06ec8bd8f1b25be3ee46e48f4b07ca3bbc1f4929f1fae41c48dd940d1f6e230446682ef293a3b246e28dcf2ada234cae094d31d4e53747a69399201e516cae2556d9182193ca22884d2732403cae2d12924a13f7e340940d0e2a1b2496e917d1fbd570e114822f11f2088c461821711823f5cae195290ffe188ca068fb7119a52ac38a8e73214e46ec0dd92df211e524ca4e8db924a2571446582bf057a06eca9482231186188c8dd8217118223e43ff956d24024be47f88ddb276a069445f90b71af636bc899556d837623e41179177018e55b47a38d9b1c164312ae2cfd70ffe1f246f295c111a5382e0dd8e0b1afa35b446a83a1286d570ea9487ff27325374a2288d32b83188c46687151ce6429c8dd92e529a63b142ed81bb248e4924a1f894f21063acc45b8df5007247faad8c5d3248d3f7e8b8918f1fbe56c2975d5290c461ffc900871f1fe2483c9758f1aab7f233438d91bb28313eb64268facab7b22ec3da9172ab77185c80c522f9fc648baadcd03720460ddc8a1558ba386562aadbd03511a53e2e7db946510795416a828f8aa23f447c7c551a1a97e36ac8d055b3878e56cc1e255b582ba2352ad9c385206d5406a8088c0a25f1f24a80510fa21e44ba6b6d25b24ae36c46b655b19cde47f28a2d06710755366a6c88c0a8e3230c31794709f173e2caca9144ab5f2ca4a9855ad90a221caad5c85310e53d9e6ca94be9eeb3dd47b355338e3a54caad4c8c312be436aa09d35f28254df642892d89b8f371c9e5919ca94f28ec51e94a726f940ae461852924e1536698c818eaaf74444abd94d924ad461e8c3891f20554b9e01c92e6a8eb219ca3a55a7a03a232a869c3c30772434a821c5c727893b5676a9042ab4b036490555a3917a04a49fd4dff8b9e4f126c1c61b203155ee316957aa76b14bc31792709c671d74719552f917e0e5481b839d231a43b4aab81cd0162530aa96c61921f5479e464879d23cd54ae0a59168aa53) (ReplayFast.packedGroup 6 0x52c445b51e79cde47ea7d7c22924914df6864911aa17b177480753cd83ca4922a89c1f1018941fe20f907eab233c149d55469a8d21f442e488a92a5256443ff86232a26420c2a4854f0ab622ec9e688c12a521ffc85e88c920ce4e544669015257a4df446553cdaa52083410d8ed310e214349e65513aa52085c4608229045e088ca898faeab2354a40cd95910a9e156c45b88bb06b6547aac8c2171182066c111822f034208a4a3487d10b9222a4a94959110f23fa442888bf2a26187c45d88cd05ce419c1ad88c924b6547c0a988b723ce406c7f68eb50b7e176c91d84672421544ea898f3cab231ffca94549f884a527a877d0ef117d51a6a9486230ffe51a43e885c9115256449ca9175045208bc11182171f5e3cf44608635248e49248bb956aa2eb188c45d854f22ea3f740605591aa521ffc3e888a9119a54a431092012b2214bc113820d043e533c43c906511813f9e7f3821f203151a62e488a92a52449448a8ed29cef420c2aa9256a2535634758917d1d6a1784908534da69a2322819c8c1206644a42ed94e5a9ca3ac2adec8bb0c3e155423d95bcaa2b22a446686cf29393a363d787b111924ea445d5147a28e088c46151479dde3c14a9487ff0c462294a04890901ee085c90792471182420c71e91471e364b748888e8d1d6a4c9442888cb2a2a39dca349457215d39de45d81bb017a495a893d1271181502645295290c463bbc78287ff011602249079247116e420c2aa88bb281206ec11782171cee21e446085dd10a245f496e92bb1fc15026a9486231dde3c143ff808b241e022445b8555160622ec9238e3d21062dfc8a9808d010a295459a940901f203bc1178223042e2a245368bf911822f048cb85d30bba3db445f8b9b1ee64bec9e4904f2a4a2bcc75b94b323362e445858f8d1192311c82c8b2b233246b48d18f7d23862e345c4928f20ae47348d5914b2ab2551c4668d4f114a188c3ff8d431ce656343cf92e52b123a9c75294dd0e66403c88191011d92339c76b9504a81354a43118f050ffe022c90792471c7a22943e39015045e085c46085dd2afe2332777ceef0446230a777d5290ffe188c4528eef2402502496b94691192451c78d8229241e3e542a288b71f8a4c9498952d79dde22ec11492d7119a54a431192010ffe483c9238e3d03764be445294c70e364cc48888e8d25ba4f7c75a932511954b5e11492d7119243844665325845e085c99288c0a5af54a477792010c461ffc96b88bb2012451c78d857f0452483a804ceef25ae233445d822320114b5e7eb95291dde229431187ff25f24b5c46481bb119a14bc998938d0e3655d4aa89414a5af3f5ca0495291dde480445286230ffe503496b871f25d63c6c3e481bb25be232c7dc80690452527486a9247119a5114460852f0bba556c735900ea8133bbc45295290c461ffc9cc940910e22334186842f0a5e531c38d88cb240642c4888944521023fcc8485409aa523bbc90088a50c461ffca048ddb117608a490785451f8a531c4664ddbaa523f5c9cc8ddb0446537a6edc1bb119a1c6ca22c8a50c463c6c8889418a9bf4e6445295290c461ffca6f52eb84524baa777c8a51dde51141148ddb276a23326edcddb20ce3bbc45d80430181376e11494451dde22946ed8dcf2a52188c78d91110452511477787ff1c864f7c46688cb045e5532721c8bb008654a43118f1b22221ffc45292dd0f4a08bc10b8faf1182214475a85db2492420c92b4dcf8452511477788a5037622ec6edd3b5119951161178eef288a376c7eb8229119a373c7219417117654a431195c10ffe085c47c88c11d7255fc8b88fd5296a420c46588b7034a52fcac4933d1c1a36ac7cc4e43a0ce2294a9486230ffe3fcc0df8e431f1e408475387652b3a21da6e7ceef288a376c6e788cd04522c0445d907118922294a9486232b821ffc78d92dd285a543c46595891d72085c460542daa52188c4528e8f0ffe4b7478d8b7f1fae29546a18b351fe6070c0d981bf228a3e3c8108bf9285a3f14ac4875d15124944399886f0e763aac4658c752b02336c10b88f91a9e339c58e9315057a097c4608bc1241240d490995bb1afa378ca8288bf220a3c0ca784dcf845e23347779445045222ec6ed8dcf20ce54a43ff88a52812390c7eb86232b821c1410b88f901f62304ab6957f11a645c4a5a9083116e0694a5f8dab2881390ea9486230ffe3fcc7215409a7321f24a0494dc9c87390c45d4dcfa7322294a9486230ffe50b475c821711814516a9486230ffe3ae410b88c09bb722ec45295290c461ffc6ed87b1228951167eb8eef114a54a431187ff008623341149445045e088c10b88f9118203046e7906725ba06ec1af938d11963794ac488d3287e534c964544584523bbc46680431fae2294a9486230ffe4e641178223042e23e4460944522f6234c0dd835f271a50fca6988cb2592562496e90672b7d4b2676285db1d66491c924894f286141c645295290ffe41c445d94ab119941c6a9487ff114a188c7eb8eef0086233485381bb20e20302777c8c904523bbc46690e1aa521ffc45286232b8252ac38a8e73214e22ec96e9111037608bc10b954d1f5e524c46088cb21c221441c588d325ca50fca698ec50bb650dc81b924925a64b22777d5290ffe22944648eef117652ac4664eef919a3bbc0dd82171182))))) (q (q (q (ReplayFast.packedGroup 6 0x51947ce550b8ffe15142aa8557259622dc424950a9f870edc7e18f9ca9f30d3c970913f06f653e29e3d1cd23962e6c8ac9113278d40d609f90a787064b4a8c1c8bb2106156c8c191d69b1b0fac11e90b8aad7234c30f90e90c6a3e7492483a70766420c2aa943d03494e4e74f912a9f1754a43118f8a9bbf377c9c992509f1708a44548f8b224a55ac4668d8d214e232481a88bb0086429c4649529045e48ec93991dd119540d62e78f909b1b233445495291f164c14ab58d8d2312449412c9467117623e47c7903524e136366c688a92a523e2c892811128ce45dc087810b1aee241481393052ad62334a34822f042e23e40799273118243ec86d94652a9e22fcaa2908322e2492499185db0c6a394443c87cd1d6a521c85d5545aa9e3f6c46486cf2a8a253c80d92492646176c3828eb50f3a1a5c9a65545919622dcaa280392a3e3c84a8c8ff51cba0534a7b900527824ecaa88d46523a5363646688a92a523e2c982956b224a0444a33917711f235dc7c89035845e085c93988c1206a232a8bbc8a91f1622ec2e78f909f1755ac46688a92a523e2c8bb8d8d2a2222ec785813301163e84abd906caa233634454956b119a45dc85388c92a52173ca8887b1011641b48c093a89b1b22a4ab588cd22ee51a48a391891f16491c91dd529045e088c10b9271118248ec2ee957ea7531c740605177845222a47c5952922ee3c2cab588cd045e088c10b88f924e649c4a338f8f1182232c81a9189119a54a4454956b22ee3e2c785822f11f2088c93894671f1e085c4609273119640d49008f05275223243678d8d10ee18d47d794b10e3a480a6c6c8cd2a5222a4ab591771f163c2c11788f9044649c4a338f8f042e230493988cb206a480478293a911921b3c87d88bf2a9e519486d90e927321ccc3a18ddf24164bd46c68d931d5e22dc17294fd129e130480d80c10bb64c8c8558eb5008a4db281ad54f2a52491c9078e3d0c6a1774841887910ee403c7ed87cd0fde1fac39d870511923ad4ac8934d245a47ec45b826f008a02248ff51779f1622a4a9488bb0446519a7c5cf8b042e23027c5cf8b23122334ab588a922ee40d445b822928ae429c4649189241e420ca595035a06a233429788a92ad645dc85388c900863e2c8c4952900c204d4044822f24e6553c465941f2146405438e929ea2ef40d47c588cd0a5e55ac454952922ee22dc6e093651fe63f2411495292312428c92385dd045e4d129b2d5b71f153706a9491890aaa3da28bbd0351f162334297840722ed3da6114920ea06b3e2c8c488cd0a5e55ac45495291176173c81a90a70f62232483691810e3a3da4060808928ae22da81acf8b1176173cadbc45f08a656da7c5c8cd0a5e55aca3488a92a52451c114822f042e23e493988c11f1640d48bb88b729fa176c2ee85d3117e4d141b18dc12752010c78280f70186483c73b81b9036206649b25345aa9e2324367901b27f245cc75a95910f3a4d327e4d3a91f923f6a8b9c4d52b194fe63b293f921555646a728697201d539643b94dd10a6539285dc79b294140d67c59469119a14bc10b88c12a5255ac117927311f2088c11491470a5222a445d85cf2b763cf481a90e928ca1ec485d88b70aaa483cac89172a17722ec8a388bf0f62232c4609529011242ec0608ddf0146026c9a2944d27424e9c84185570aaa09ac903925d07ae0e2c86993972922431479a8f331b56384c7a2913f03ba43249528f4c9f1751a410b88c1044608a48a388a92a523e2cade88d3280e0faca3283fb117e3cf42e98ff329fa431ea8f88b6ab7b56f44669469228e0b9c46486cf0a5e0b9438e95292ad608bc93988cb042e230447c8223045214a4454864f109a40d49cd8879218e4e64399873b0eba1f343f587e71126512c45b94fd269a176c7e6544b919254a409a80390112512c90594cd2065501e7c595bd28d2451c466852f05c20b94a94956b045e49cc4658217118223e411182290a5222a446994070ba640647f5924729fa3fcc8418f05116e00e4a8f80c91e423cec1a583551b1e369c7598eaf06fe104c778922f2921501ea3488cd0a5e08a4294914705c20b947c595bd05ce2324367871d2a5222a41118217118255ac11788f9117e501c79e903d116e53f42ee94f521063f247468f26a9eb085c460822f29e93a3674688471cde4d32793cf27231d53d61ad95290bba176c46488b720363fcc367871d24ae02ec7468847269a39bc74f900f29e940f67f981350072022481e90e3019254640fa8eaf1de24012a03d5bd28d2451c466852f05c20b94a94956b045e49cc4658217118208a429490e9280e22dca7e91d3015a377c8ef54fdaad654a4aae8fae9f1756f4a34914705ce2324466852f05c20b9438e95292ad608bc93988cb042e230411185291152173cadd87b51e7a40d445f8f8b21d2234ca0388b70aaa11ec7d7859902a63ce2a03c0390112438c6ef8eaeab7b51a48a382e71192233429782e105ca1c74a94956b045e49cc4658217118223e411182290a5222a445d95bd0b9e56ec3da88b71e7a40d445f8f8b011243a46ef91df280e474ca7e4ddf9bbe0c149285407917e22dc8ef8eaf2172501c6ca826f24b955ae3ff9528a2eb04bc0a38eb29d874e649d3923f1d863f2a91dc5db0c6a431c80a53c182c64f040c381a4a96354a47829201129e) (q (ReplayFast.packedGroup 6 0x35dc8f488c911964c949c98eb4a3d30b9c8f453938e2a4364060803b2726560a86cc2e722563a7cac14ddf9bbe192c10b88c09bbf377c86c819d2ad6436446688ab1bbe49542e395290a9e22fc77893411c0a3e2ca32864f11a63c5406080c71fba027c050930922220d6c898530988164c244658ffd25b218d4a905309a6123f4a78acddf0b8e3bc49a08f14a1b3436446688ab1bbe49542e3952906b644448988359119245e41fd854f21d23bc49a08ddd118208348968dca9bbb54a47788ddf21b2233445592550b8e0d6c888913106b223248bc93411e29436646688ab1bbe49542e39529117e43a477893411c0a43646ee88c125ea0fac46994ad018e500c86a852904a243caa56d5290a9e55bc46688ab24aa171c87482e7119252b429490f32672087c90754adaa52153c45f934121aa086c9cc9403295a537410980c9205e1f5492481692936506a97ac8cd115649542e388bf2a523bc49a08e0525ea03040639403216a435445b852921e6087c8b552f5919a22ac92a85c72a52153c9a08dcb0a5209448794ddda1b223344558ddf24aa171ca94854f117e43a477893411c0a51946ee92f51b0e0b94060840b1fba05a41eb83db243e44c492487ab272e3cd26eec64f28ca43a446688ab2a524d74294825121e5500e051809b28064e9c6ee4dcba1aa54a417282e11b0e086c1828ddc9b0f22fc8ef8eaf217e4a5492450d9a1b2085c46050d99f1623347789311079a0f146ef85c7117e4364455925521d24d0470294650c9e3c5420588d326ba030406383a72742361c6e583d324a236d67fe8db49bbf23e44668ddf1fe654a445581bf1f1e14a40e181b303764c147789311117e4d047028d9322220d3c1df8fb31fba487491085570aaa085c9cb88b7118240fca32864f1dc63f0c39f90c9045e21da6c9cd93042e23026c9c8cd1bbe3fcca9488ab037e3e3c29481c3036606ec9828ef1262222fc87493411c0a51943278d9308164d7406080c727423f741ed83d31b963ae49288db5264a55347e295892302488475188c90e2a44aa6efcddf01e2373410b88c09b9b37347c886671f162334778931121d222aca32864f26e63ce2988cfd707160e249884f39aa523ce41ac88c9069e38e46d0913f205a43f47dc93230e061d547d45373a1064dcc71c873f265937366ef80f11b993e0e38e82e71f0537366e6821711814f3685f93cd217137366ef810f02163e4433390e91de223344558f8b28ca193c4698dcd08164d247dc949329d23c7c991c229045e4c8aa74c8cd11563e2c39f88cb27be232438a95831f5239ac807822922e1524e4668f8b115654a49a49341210615541179493076636e41d381a5287a37d4a7490369b9b193c46994651bbe3e4433390e92a523bc49a088cd11563e2c38e82e7017e02cc4649511207e42e480e8da5119656cc7dc8dcd045249226e6d0830aaa15fc2be936923fd377e6ef82171181377e47c864f28ca54a477893411c0a22fc7c886671bbe03047ee80c721d223344558f8b1b9a44441ad834f25de4dcc90d8f392022434489f94c125153ce646988bf1e723ccc92481cd03c653e29b9d083045e4dcc71c52ef86b223241a7835b2222234c45f95290e661cfc11488cb045e0e2c71c9083249245c490d86351e6a42ac43c92ef272e0e547489509079138e60d294f91b52368c7994dcda8ca22ac20593491f72361c6e68743293a1c549aa88c927be00ec71c88ca9bbf377c10b88c09bbf3e2c46688ab0e3a0b9c464901d11960e2c17082e5117e43a4a32864f11a6377ca0a953327e60d3c1e49037045e21dc864945b062a39048ef94629bbf4e643a18dde9f233e4410b88c0aad7085c4604f91919a22aca948f91117e43a477893411c0a5194327956b1e2a44441ad834f01823f74910921d2106155c2aa9397116e3ccc03094f9045e36a40d28fd707164c429a0d5291e0a022c9a0556ba8ca22fc86c88cd115654a47c88ef11c0a3e2c78a840b0182031c9a48d8711f2373604f88ab2692193c469946521d24d748ef83db1b960f4c6e6925129260e941d383b31b6a536c864956a9e2b43647788e0511f2364e17388c905c20b943279465119a22aca948f91117e43a49ae91df1d5e5444064903f252a364c8f0924902ce3ae49288557045e4e64a6e8f152ac9436646688ab2a5214a411190f2a5b70b841729465117e43a48ef8eaf2a224a549234ef18ffe54a2873c38921cd54e642888532a71376645f91111e6642e49cb91df24363764778847b089a22dc1d891231fc606927d9d0e90182032417283fb042e477c460864f26b943ae399873f2156232c9ef88c8a8230e2ca0a4e05919a1c6c466852f1156381411195869c0b54a44668e0506b22324241941121d614bc90084eb1f664b6c86c8229241d50467f981bf282143aea948805119a14bc9008e0506b2232424184eb1f6643ac466852f1156088cac350ebaa520d6446492db069e0d6c88890e921b2486c2fe88bf014a4e5c81f902f21d6230286cd0e92106085c460864b0c9e519445f94f9014a40fc6d290b89c0b23347028ff304a25042702ce05119a14bc4558f8b21b250647eb838929a14366a9492010e7e232c86c838b09d60f14aad8e6d201e38bc11492469c0b1ffca945307919200fc13093069be70f141e38df31c09446688c88baa477) (ReplayFast.packedGroup 6 0x234c1d383951b0e102c9e68df70162500c0208fa1293a4d74905842d1b69361e4698395074e54a48c1939511760d6c45f8fa3119a22ac38e82e705ca0b84a4e88c91b0e47b49ae8305270a449408580bf1dfe3e0c92b8df91fc94b6e96d821711814b6e96d8ddf11763e2c1ad88bf1f460f141e68db91f7255ac46688ab2a525194327840b11a650fca6983a7291e50dc11480430082496c0d292bf11920f5c6fa8715293a4f5c9d09125021603cc80e90dd1afe48129ebcf0501564f5a9d0c8bf21d254a49ae91df274242dc9008ff0a5b755ac7c58ddf11760d6c77888b7078a3ee446688ab2a521c74a4e92db042e230296dc2e105ca22fc87488bb06b6519432788d329a6523c05d80bf26ba4b6c4a78d869de3377c45d835b2a3d55ae3ff95289bbf23344558ddf2ad63fcc0df8f3caad723e4ab588cd115654a46ef8ef11c0a153c2e395851fce51ba702d56b1de238147f4d529042e08a47f488c09c0b54a47c588cd1de24c44ab588ab1bbe35dc9a08e052106155c2a285550446069445b8217045208bcac38f3d23de230429085310b8a15fc2be85790ba6491c756947b249a43bc712900f10ee5374a9c8eb51cbe39647678e9f246a0d64a5f803b1c0e4ee66d593b923fd3ab646085d31d5a22dc8f491fa9d5b2304469939b109a3ab492951fb9182174c92388b707d647ec1a2834f214e4b1c7cd8db727f23ee41e493af074a3f8c6d48dab1e7600d401791a511aa090c10251fb91922304847871527f247ec7138e2526323a7c30753f9919223049fc9590aad723e446688ab1bbe55ac7f982511e7955ae46688ab1bbe55ac1119584aad73bc4ab588cd1156377c9c9821711820d644648229045e088c75c9171241e561c9fc91e711a64e6c426873b0ece1d74807887926f2439474c8e6f1d4a4b147488eb4a3cf23346ef95291156088cac3852127260d64464822f1de255ac6bb8217118208a48b893f92492177c8f7920f1d720d3c1a2835b2222381445f91e70b9a1714988934107d6528491592891f720ed415f82b91bb24da47ee91792b4a03241728241258e3afc74b949723bd4da674288c9117e486c9b491fb23f2385c72f8e910d0e4a04a4f887110f2136c9cc884d2552482c8628f9d0aea35f412182412b69376645f83eb06b223241a7835b222235dc9a0959122f2569417282411bb14a2645f83eb119a22aca948ddf04463e2c9c983591192561c1178ef12ad635dc10b88c1045245c49fc92490bbe0d3c888931126820f2481b92891d7622dc9d58f270d0e48d473795829d770e9c1d288bf224606946d1817f213244cc01a8ebaa5130e5445f83eb119a377ca9488ab0446561c290939306b223241178ef12ad635dc10b88c1045245c49fc92490bbe47bc9078eb9069e0d6c88891e70b9a17149a09289116e4eac8b98f272436564486887670ec64264a6e94e5014a3ad47509236a5134e4c1ac8ef12ad623344558ddf1aee085c11488c111923ae490791112622448c0d2840925124362915ce051de254a49a08ddf119a22ac6bb88bf2ad6479c2e285cd2726085c46082291d7249248b8920f044647bca5083eb06b22324ac3822f27f2177c1a7835b22221cfc915905f1bca536c7ee91e122f243246e880c905ca539c9d391df1c82376490592331b6603641da83a51d7644caa50c8cd2a5222ac11195870a420d64464822f11824fe488888cb0d9248acac8840922f14e4eab58f8b119a3bc498888ab1bbe35dc9a08e05042e08a411788c11d7245c49c988c9210e47a446588b72a9a3c9cac487a12afe52829c9cddf119a22ac11195871de255ac114920f22e2085c4608eb9045e3e2c98883c51f720f346bb93411c0a4fe49c9932511a64e6c426873b0eba403c43c937921ca39bc84a8e9125894c967028ef1268223344558ddf1aee3e2c98883c5272655ac11491710446561c117821711824fe429091ef241e3ae41e68db91f72479c2e685c5264a0afc3db88bf074e56948fc95910d0e22dc8918daf034956967ee91e122f2374406482e5274e44ccad291deab2323048fd91f91cbe5394ac89399201e3ad490586930d32214446b85a709f649a2992c2170452233445595291bbe38144608ef11d7235dc9a088cb264a48ac75a91e328094e4e173828301815016a0288b722464e4c7ee91ff0d0648b474f9582a3cf233445582231e7955aea9488cd1de24c444558ddf1aee4d0470290830aae15142aa8223034a22dc10b8229045e561c79e88c10afe15f48f488c92ad60d3c7cd8db727f24364469939b0e761d9c80791e729f543667c590a71c0a3bc49a088cd1156377c6bb88bf069e0d14963931121b2102406080c7006a44cc15c91a4a0bf2324aa686bf20bd36de46085dd1c4e491a86cc3eb1c0a3bc49a088cd1156377c6bb91e9119208bc10b88c11f164c4446593251bca536c75a90c921b203040638035226646941d28db6a14f061c0bf92e0a34b0f249d783a502fe44ca86cc71d21b155ae7c59529119a3bc49888223042e155c70288c11bbe22ac79e9083034a15f42bf9587045e155445b85451aee4d041e283cd1f7236e4ab582bf1b5e234c9cd884d212a46926d7cdaf117e22dc8f488c907d61c549b4925d287a36ac121809f206e031c85c90a707ae0b846ca8eaf019e3af2ab5ce051de24d0446688ab1bbe))) (q (q (ReplayFast.packedGroup 6 0x39cca0687152b1a3d549728e95209e2144aaa8f77165231d48d18229172608bc5bf9247044641646a794dd10f22e342ee8bf9235a1ccc8078ea51d52415ca7f919b238644047378e6b2206317c8d5928f2a0a3b9caac8fb923fa3ea467384690a5e44f48ca8a5516163d949a55439aa5223346ef87ff2622230445594ab26822324a1c864f1aee542c96c88cb057a38cc97b88b7296a08a49079077231256746e1957f20d94b6642695290ffe1cfc96c8f7710f63bbc3e9918921424b2aa85d5290a9e542c2148eeea87354a46ef87ff119a22aca5588c926823e2c98888c111a650e403482bd1dce4444a63906d0e3a1c14a0e8d8323124c8c2e3925528f14c8ea9487ff1dde4c8c6bb4d83aa521ffc4668d83217a17e2a0ed0830aaa5072a1cd5290ffe233445588cb287208bc7fe5439918254a446988cd11961cfc6c18f8b1bbe1ffc45594ab11924c448c49417268250e411788cd115654a46ef87ff26823bbc6bb94db0c6a08a49245439aa52420c2aa88b711f200ec0d29439297d360ea9487ff1b0608a49074d83aa5223346ef87ff11561514114822f248e17746c14ddf9bbe3bc47f995b7042e2302778cef1119a377c8c489452736547c45b952911763fa495d88c92b1a114c469845b115608a410b920f248e23042ee864f109a3f2c43c90e51d323a948be539b9de24e6c10b88c0a737377c22988d308be116c8c488cd115654a4327884d2736436c43c82290eba483c75c90e51d32155c8014fe9a10604cc9074ef18ffe54a26efc8f91bbd55ae782808b241d46f68de8ed518c5377e6ef88bb03762334ab593112ad6377c45d835b1de2547c45b8fe9042e23027f4d5290ba654a47f482292ab93bc67c58ddf11760d6c1e28fb9119a22aca948ef11aee55ac45f8f6f272a460c460820d24e247bc29790d51f92500c46480c9018e00e438e82e1116e45cc8f68ec3274e234c0ea8d8ca30754a47c58ddf1ede460cab59395117e22ec1ad83cd078a36e47dc88cd11563bc46bb8fa3109a4b644659569270a45cc79a938129f538ce9cc830d27354e0642688cd1156088c109822d24e24e049cd87d51c6553ee8b9917129f63f2c38a923f101a403a79ad529119a3e2c6ef88bb06b622acab58f6f1f46213496c88cb2ad23bc46bb83cd078a36e445f939523064e148b98fb9287e10f41ca83a9087e1c5479a91631bfa0f6420580b503c242e279ac8cd11565274a94884d272a22fc6bb924922e23cd485f8fcb21da500c449923f1d9a3eac9b8920aa70b22ec9c2835b2a5222dcaa1938b0072053490792012672438c0648dd1274e44cc6c0920a9f473e2c6ef88bb06b60f344699073116e22fc1f583a7072a50fcab595291ede4e547d183c51b723ee446688ab1de235dc7c9821f03d607a411691631bfa47bc20590391ffa010417282e11b0e232c12182a111aa50dc9054f939f16377c45d835b079a234ca1f8f6f2ad60f146dc88cd11563bc47c9543781b203447574f9391760d6c4699073116e54a46bb8f931f9223248f693852306483c266917124920e9c1ca9395117e3e8c11190a5286e08bc79e925b257e3c9c2dc935d1d9221c412181f527322354063925101b203448664f6f9ede085c4604f6f9bbe22ec7c5835b079a3bc4ab588cd11563dbc42693db208221346ef88bb1f160d6ca8f88b7078a3ee41e688cd115654a46bb8223045208bc9389249241e45c49cd88790a5e176c26a94fb1f96557c8758fc921ca39bc84a8e8b2699410645d835b2a3e22dc1e69529075208a4117920f22e213547e5955f101a224a9edc84d11760d6ca8f88b72a52420c2b0854d129e4aec117909511924e6c111822922e649c4923875d0bba224c406955e9edf377c45d8f8b06b6547c45b8b35117e3e8c1e688cd115654a47788d772ad62c0c469943f29a6088c10b90a5286e2fe493891ef045208bc5e08043034a4afc2978b7f1a9e232452a91731ede55749244f6f8086311c5cd88bf25f6548ca928f55209e466c5c89059235a470c94788c927923d747b78af316162cac8d18b8d20ae46acaac93db1ef62a24020835b079a234c1d39041223e0f146dc8d270bba53fc9ae824311aa35ec6bf81891af229b462e8b1d1eb231ac592904d22ae4c047be8b8b239641548e39547187e3b546288c6918c63e247c38f851aea45546768f071dbe4524770915119ce33a29aec8bf11a60fac85f80ab016a4d7420583d723bd3bc6ab588cd26223bc43258217118141ce83988ba9de33e2c6ef88bb06b60f141e68fb921d255ac46688ab2a5222fc77888b725b6460c6da88c11b964f341f588d32ade5064892940103ee43c4a9a88c8a1e323049ca88bb20d6084c7c95535aa5245cca9a870321e2084c8b855359f523f2c1099170a8334e5446688ab1f163eac9cc9403018e032ca0c80432a694f3646095291f16377c8c188bf11760d6c1e283cd1b7255ac46688ab08164f34a01809f1f56043c058908b1bee43740f88e071c12035c93c4fabaa524e5486a84cd0426483a6e5d52923064e5445f88cd11561c7417382e1293a23248b991ed1b960fac4698ec321aa44941098fab22e23f2a6e5c8cd11561c74a4e952923064e548748d871b9655bc05990b89b6b54a47c58ddf25b6460cab5939511760d6c1e688bf1de222dc1e28fb921d2233445594650c9e) (ReplayFast.packedGroup 6 0x54b294cc64f1d814f0e25c93c29e2f4a0c78b849f25324502aa6c39506ee0f328a2c83b27fe370c9b04d739ae622e28c9c83b22c3514c8b052f19c9a4bc272dcef510f2396c43a4d739de635ca90acfd70712446a8fbc5cf23ed4b0e10a82212585491645c924521334e24779514ba38e452c5e194211f193e9e45c874b1f4d4dae45f93a326d63acc87681cd2b46426404b91dea0a322e439c90509f3b232c45b874b261d384674192189fc743b47f18e111f3948a64649229242a098c7ee909c9bdb0ffc6f681e707aa4af445c88012326232c3a59145119a14a4455954d20b6536c7eb8211043a230442990ab1fe606ec7c7862d117542ae46681a51df648649f586392b0e22ec7ed835b119242aca0a530f917212549874e4f9172393c72984b92891534e1bd94d2ab5b1f24ad651fd8d2e47f29b1d363277e22fc97d88baa32723348c98ded03ce0f5495e88b910021d0c29488ab29a2437c108821d1182192ca62941124d9437e40083d5257a22e43a194d1115614a48c990df210e385488691a92a4d464e8c988d31bda079c1ea92bd1172200445f8f3321d2092c11e88c1119a1d0c29488ab2a4e5344ac3941121be421aa08c8bb1fae3fcc0d294911df622dc8298f1f0e0a1fbc1ad94109e67464c46988bf07d637b40ef81e707aa42e479993f1119a3fcc6b892bd117220043a188ab200e53448648fd71f3a3e5c6d88dbd1b3e4e1c2e49086a7e308749f888cd1f72464c46988bf07d64af445c83db0e8614a4455900721923e5c9ac9240a7e3077c8c988d3117e0fac85c83d5257a22e41ed880127e222a48a288cd0e8614a4a93900728da43247eb82111f2e230431c90a9116e37548ef53f1919a077c8c988d3117e0fac79992bd11721d0c29488ab200e51b47c790c91fae4fc40a5862d1175464e40083d511324af445c821111824d5c3a188cca10f3f5c7f9908711924af445c9433232616d47dc88cd293a1d0c29493e527e537b61ea92bd1172200410888c11bda22649ab8743119937b61ff83d91bda10040c9819511a641d4454821d03be079ca6b8fe31c1a496c75985cf2b76379c874862d24f9535e1ec83d529ae37b42008193032a234c83a8801228a3eb4465523ba1d248ea7d6c8a9257a22e43f883d1057a2334a4e87151191535e10888c1032a064c2008ded07b2535c7d688d320eb114c83a4fad91323eb2a6bc3d5257a22e440088a910e21d0c46654c5843a561a6f6cda3032637b420081e724b643a410e92bd117253144529586a98b14a44664ded87aa37b41ec8fa50302064c10e8da303be079ca6288c1257a22e440088bf1e66441ca6b83f511a6496c44c926f109a4d5c93495a8a28b4af445c88a921115316460864b257a22e410e81e70802496c30b94c5114a49c2a62c529119944d695e88b91156549a70ac617257a22e429488ab1f1e385489a5341a4da46a64b38f8eaa6f310ca9b526f9182193c46092bd117222649ab884d24da49a62839268a3ef22a47c75107a20e22fa70dd1a71c3647daaddc21d042256ec460546180ca22dc2919460ab7f56fc8359185244d49e64909278a69b2324367934cab17466cac54e759d6239d4a245017a02e192c4ab926ea37b2004493920e9ec7249c9235549aa9241128e7cc67208a473c8ac8f63239233ac8df91bd2351451e5928f8d1619535e1f694d6a57b54a431192bca5ff22dc09f92fe9bbf54a431192bda57a066c46688ab2a524af49828ff31bbe1ffc8a381bb117652ac9a088c9298a08a4a948ddf0ffe233445592bd037622eca5588c923124514a2b8fc5116e543411794dca57b4af4a9487ff231250e41149529248e174c70752bda872233445592bd1f16449408890fb042623027c5cddf1f1654a4466930b2aea4af47f3938b116e35dc7e994990ffe4e54ab5943911563e84887906d25ba4dbc469839522c6010c46491730f52084c460864b0ba63fb4a5d8e2b0bf13f9e95e9529119a52643ff9395287222ac2e38fe6a6175264a948ddf0ffe4e54ab58d772872233445d85c71b861ffc455906d26164ec4834867a9fcf084c7f352bda87254a43ff93951fd6085c4605499a872377c46688ab29314e566bb94392a52377c3ff88cd11563e2c8419499272a153c2ad88bb116e55d495e8063007223248ff8f3b24b255e41368da728bd52668a38223042e44947fed0fb118135dea9487ff2872233445588cb1aee3ff4a4c821b045a51ca7f3cfe71181526646695291bbe35dc2a788bb2aea52626bbcd77042e23026bbd529119a377c3ff94391156192c2e98d77228e46241149246a873085ca1c54c58ffe41b4a629180a97b0b0ca5e5499a93222ea8c0d1810e3a0302a1cc8c12a52377c3ff88cd115650e445d95752a3e22dc73b90a511a6193c426917f0452483c8b88f27099a5672852d5291bbe1ffc7c588cd117655d4a8f88b7262222ac7738fb9214a0af44648e73281a1c543d48e95293a3da48c484c1256e44948a3959d0452523479787cb10f13da6a9487ff1ed142966ef8f8b2a52233445d95752a3e22dc3ff93111156232c39f8f69231248041e694d3214a010c46491ed281244949af4e77a872377c7c59529119a22ecaba88bf2a3e22dc58192fb2a461ffc9888bc111824f245cd8d431156420c2ad85610a9a39dc4a792bb166a3f744648c472a4a)) (q (ReplayFast.packedGroup 6 0x4e0ca4154259c2a38426f7c8cd116638547f985c90b8e53446f794251f76234c228946b1c213eee93a8ff30b8e23344598e151bde50949c588b729a253142e48fbb1f3e51ac4209189101a3d7c45c4fbb9c2a38426f7d4d10b8e22ec93a8f051c2a53142e4861b0c46198c45f8def203a234c7dd91f30396230446688b3295251d47244fbb919a22cca9488b911a63eec45d8f051fe650449df8141116e133c25e93671e823f2c97e880d1f723e7c93188cb108a3c241c99458a03b171c45d8f0524ea5344311861b117e37bc70a8451241a3ee47084f0d88a24f72a68c8cd11664af445c94d10b723c32a68d4c5119a22cc70a85c90b8e22eca68835f119240744659433222255c4a4e8fb9295248f495e88b924ea3c147f988011cc24e0c4699191267620f49f48fb7116e00e409d90df20c223048a18ef304aa486493892ed1df616d4874942120fe4d6492751919a9e5344a198d43298a55c42e388bb119a22cc70a94a9247a20049c1911f1dca172446987fb1cc20d7c464901d188e0d4c1a48b8122a64af45438f0519ce2c0c69390ab0c36198c3178bf9117e2e6c52a92fb2792568ca918f5d23223acc7b68b292b5e2bcc5c88b0b20b22c948da8f8123362e3482b91b123864a3c88495232b5e2e4482c8b29150e3d747b68af316162c947c08b8d20ae46c48e188b911822f049e991ab1d6e55647c690451efe2e248e691c72a8e462ca7f93eb0b56389aa68d2bd119a3854459949d2952531491e92751fe6171c9c588b729a217247dc88d303463b9aab8c8cd29524af493a88b31c2a53142e38ff30c4617b49f194252ae149d646688b31c2a17247f988bd0c4649d4a5487ff293a42cc8f294251f723c744695275917a188c46688b31c2a4af43ff90b3284a234c45c84cd116e171c45d8f130b92114446688b3298a3fcc93a8fb92a4e232c8398fd2a4eb114493a546b9f7251ac45d4f9f88b622ec1ad8fb928d751ac7cf9086a1674af485988b89c232334455949ca4eb171c2e48ff3210d56e64008ded108137be09481cd277d385670a88cb1bde56e41c9927511921c5446655b9ab72188ca9488b912d620c44668f0d0b6a38426f7ce15119656e43119529117222f430d88bf1056198c4b58831298a171c2e48ff31bde565c2da8f0d1199565e7f985c90b8e5314adc896b0cc620ac30d88bf0c4622f4a948e15119637bc4668e11ab72188ca9488bd12d620c4a6285c71fe61c5438291a711923844acb4def9172419c45d845111a6233438a87050e1e23241af92bb1bde513ca05931b210622dc784849324c6433c3ad94d09c2b56e43119529117220ac331896b1062531482d849b1c2a114446695270e821d7c9f592191fde3a0ca434e15ab72188ca94896b117a53142e385c91fe6233445c849b20ce22ec38a87050e1e2324021835f2576513c84390831f72433aadcc8cd298a56e470a8e312452232ca7088bf0b8e22ec1af804320ce41ec38a8705213a4af445e906711723bb472b8f05206222dc8358ecb04ca477a83dd4c51f72233445992bd2a4d53862e485c71fe6385495d9229119638c445e88bb06be010ca70907b1be6554e22e88cd0ffe554a83dd4e10cde48a446594c51f724af4a93c8b90936549aa70c8cd298a38c445e94e111a63fcc2e388bb1c2a010c2e4835f20f64aec91488cb11661c1493890fb21d2230480992bd1172395c82e88b708a255347019502a453385471885c711760d7c83394c5257a233438a8705260e395c45b4e318b8e22ec70a835f1fe63f62867c8cd117222dc98f95270e6a232c7589367057a433c7189228aa4f233445c8741263d46a646688b3257a52a498f55998e0a566270ac8c90e2a233272bc8b9117a133472b54e1913a5382708c8b926ce124c39c8e1110ed395e45c88bd0ab6124c72b9120ab731c6c4665061a0c2369c8245143a7ba4fbc8a14ffb917a489c9df88011ff548362e388bb0b923fcc90695b8a10f37cc92b520d8b8e22ec1a983812419504645e83df027a489aa62c8cd0a524af445c5383917a4deca9487530e9e4fa481d88b70b56437c09d9383244d437e45e937b0276398a9bad3751e1956fe854863924e14c1645e9125100220c498291f7117604ccadf54d18ea61d8c9f453478e864d1a999ca6f266629b2a97c8bb20464fbca9753898e264e2284cd36721314efe49392269ca71d2c3e98870aacf1ce4ab3556180ca55828c3c8bb117a024401c813b230e489aa10c26b012647fa8cccf5d1eda2bcc5858b2523324ca47c69421118149968d591b3178247349949264aa83548c7ae8f6d15e62c2c5959531172241647c08b8d20ae46c48e18f7d171247348d9914b2a81567e49081a4a52f314c6288e9d18714cd646688bd11724fcc3a78fcb0ea640c499a9210aaaf22ec01c95032aad435e04d90d6a54f38d47418639254d4fee09693fa9d533aa47a792972b3d527695e949d117142ae311821d117952a695e94a8a2831d0ca754f31807204d40bb518d843a230aa1ac8b91d621cd4a24512b9172232438f85230906426c89584eb09da39c445c93031fee200ca1a5549a32e3db47b98b2923462bcc5858b251efa2e3c82b91b917322e2c8ac93c92a9150fea1f918ca59b317c96686b720754a2e4008421251547168df91c51e6150be46686cb285d54b610888c1114a) (ReplayFast.packedGroup 6 0x3bca8cfd19f11923a1c45c874b285e437c3ff897f21363c1474d82532609467e74388b90e9625fc9af542f9d0e399445c4e9b9172233474d8e64a657468c7c08b3526562c929fbd3f711794b3e92392010c5e3a7c29193ed24c23bec760887710e218f47eb92ce9d83086411288c10c663b028f8c8c30c4647c279bc03925fd4e2645c88cd0e8638b43fe9388a3a7474c2e98f36a7cf4f9c45e4e659cca50ba77ccef9232e3db475b8f6b1dd62ca48d18b93233e2c345928f7d171e46dc8d691c31eaa47048cd904522b22e2c8dc91ab2ab2310c94695372b2647148cf904522b247248069113173544a6439897d10ed4ba610e88c3115643ea831d06325d242e2790c6271176188c4618f210f9e232c8949125119a1d0c9a188c90086443478284cd116e04d4993510d8c46230c313910d117606dc9998fd70f9a1f1c3e788cb225238ec10588c11e4223343a1822510ee214c8a0918d224a4d0c46480430c2a22fc743916d24c218f49aa8f012906480c84191d70fd2421492b81a5108a0d5c7db8fe29c77188c12488c2a253189c31188c3117606dc30a88bf266648948ec8225225221da885d10b10754d867eb838b26c221c2711d201117a3c1491391f3118222e426188b7098e12e49e18d730e72214c77a90511e32069470e8e231c763aac7cd931903165684968856511924aac88492e525c64a0a750d201117a3c14400922723e61fec46084c3116e131c25c93c31ae63bd478c81a51d56062c98c85a51f364b4446492e5107a3a8488492e3243640d446551099fba120c89b558fab1e22f2967c1a5124223029c6c1c527194dee461889f250d3d8e4008f62a24f177c89350c1811643049bd4f2385ce3c8a74dc8b91f4214a49aa8f0524c13d9e95e88b905ce54544644d8b9b163d9a743c223257a230a742ce851d0e4d8a94bcc3f252d4b9e45d81b71fb5532602194c925cd3c8e79188c8ab33226cacc50178c36405a94cd299118556c6ad888bca0cf5344833553d9c9a54f29a0d0c910ed4c1e3a18870a3eb4af445c874323e955068cc9540aa7354e445f4d7380c235ca7d8cfb11179426627990989b8f36fc6e35137a26e22ea7c1cf83119954468749510aaeb0d6caba54cb9142532a91dc64f24754fee9fd88bca843508445b52998c5e4a629a6c211117956c631195b0a47308644605279a4f22302731ce631179410e82188c2a06b0d4c81a4f1b8c463c6a70dd2bd1c3544d689a88c2a34f4af48d3553d9ca254f2846c8c30c4614a48464e719ce248e274fd08303d2483a894cf210e862332790c22311714ef62e993bca667115c99950858c4e22ec4509085269e3c8442280391cd622dc46491291d3e4d328e7d59b2746473a71ed20f1c7a491a999d33304162302999c8cd11a6228411188b90e8610a49ab553daa7a4ccc45c5201898a480445c4ffb9076437e38e88cca78f1fc47bc5147a0ae46e45cd8b892226451c7be50f9919a1c5487c55939ed6564c9e354cb919a149438d94caaac3558446551f7a3ee230a833c62f204935ce77d80651ae6232a6efc1b3074e0f32aa9c21111794d4e26688bca8e30114888858b24ad4b0e46692c30c4651c4469959529a24d4c22e95531bbe232c3ff94a9117221dc294867b27c6220483388b6a6a72334961862329a2408495e88b8a58754a445c92c30a522332961d2c329522332961c8cd04aa22f49bd9529117251c4469959529a249b432790f511824b0c9a988b70276437c7fd8801119621dc4409067a9064fcc83388c906be4c1a961c8bd2b2a53449615353a8e2234ca9488b90926469c9f588bd26f6133caca94d126a64c34ab38fa1106209647c75471ab2a5344228845308ae23346a18bf928e244d495e94a9117214a48218ed3268222f474d849327d64b3c52a88bd1702442446694a9257a22e429490a909262c0c45f92fb2a462a1c9e48f5d1eda2bcc5858b2b2a622e448a98b9b20b246d48cd8d4f19ce23045e0932b273e193c9e9863920a646b45929483223e3adca148e6923863e047728f8d18662e348228c4120ae3dfc94691ab171204cca599559239a54dc61e91c72a8e4d6a74dd59508ae53444668451257a22e42949341117e114ca3894a91da622f49bd904316062a1c89a90e914aa2fe46a18d4f116e00e409d8e9b209205440a5913b234e46a490c93eb1c6a4a2c460932b0c9e18e42789505227221dc63a8801244e06eca8f81f306a6232c45f93c925f62e6c5c088bd265e2324623936b0da246c2945ce35117a22dc09d88bf1cc6072c31d8801251621dca6e88831d064a9c7a98e2110be4ab4957927f09fe3b1c0709029273944ee45e88b7027600e45c088bf25f64af454393c91736233445c852929524decaca8d4f1df6126c247849123fe232c63a826d04c23acc4648c472b364e8c9f988871c6e541488491b1aa463d747b68af316162caca988b9122a641648da919b164a3e045c690572362470c94788c1178219349e991ab22763adcaac8f8d2a6e30f48228c511efe552aa68c8cd29a24af42db91a6a9a3534493a84511c2a234a93ad2751bde17b440094d10b8e22ec78288cd116653142e48ff3284a3ee4a35835f1f6a232436488cb1c2a234c80e8f0d241a50fcad18e63117e08847fe4e15a4ea37bc2f69529117220042e388bb119a22cc70a94c52952)))) (q (q (ReplayFast.packedGroup 6 0xfbc9be4dd39b7e4b3c45e938b1ba6234c94c82111181374e6df92cf117a4e2c6e9952d253208444604dd39b7e374c96788bd2996148c317938b23ee451c7db883d2222514c8b08dc31ef256cc1c488cb1d8a1d2c7e282112a0154b66df92cf117a148c9c5952d1b7e374cadc92cf2996148c317938b23ee49c48749147117e475c888945322c20f1cad9837b070a4fec0579062a3af18bc41d87fd23ae3c1471651d79b7e4e2c317852324e243a46e988bf2b724b3c9fd937d23ae4fd29becdbf1fae0e2c1c2838911964df489f51d79f7238429facdbf0c5e374cadc92cf117a532c291938b23ee451c1e493f51b7e4af4291862f259e451c9c590671076475c9a687fb0ffa20f481294831c5a39ac7114dd39b7e4af4adc92cf117a532c291862f271647dc93890e920ce40948a38dd30ffa1fec7ec8e7911a62334a418e110e863ee4108952d1236230445f8e4f1ff238b478293fb28a2493c86490e71dce444499d8e22a8a3251ca2883ef222254fc1e54e2d9b7e4af429194831c22392c317938b24e238dc46694cb204a17147168e1b22dd39e66df92cf27164a649a688c09fb34b3c11588bc9ba736fca6585230c5e4e2c93888411ffe374c2288fd89ba736fc31788411f6e4e2c81294cb1076161429191f728a64b3c45e927121d2451c9b08ee711a6374c73c55b99b7e532c291862f271647dc9389147259e22f440095b9237620eca299145084e4d847738fd89cf3559c73c90f52786522485c51459b7e2004a6585230c5e451c8c9842b22894e2e967821d11793f6646988852905545e7dc8e10a3af08ac45e54cb9b7e4af4317914711764b3c45e81330a46233438d94cb04560874108952d204a230445f91d72a2e3f649c588c9116e130c9c484eaa99736fc96788bd043a419a8ebd2bd1b7e23343a185231c9e475c38d94830c5e451c45d92cf117a04cc88891bb107620f499d94cb0ff61ff473e8ef31cea232c43a90a91e0a51847eb88b7244e069481a94a4a3af18bc8a392cf1b7e22ec45e8133119a18bc7ed88c90e2e54541ad91d7017a0844ac988c0a59f1ffc96751b39dce234a967d2bd1b7e4b3c8d9862f228e4804291936129524fb4930887110ee3bec2de863911823a7cacf54a9a9522332967d2cf29522332967cdbf257a1ffc291862f0cf6534493891472402087496750b79df6420cacf50ffa57a43fa8d9cdbf236642dca38862f2402148c112902524e243a4a888f63237a15f4275890d0bf60fdc85f55119b7e4af43178523044a49c4874947128ce40948d990b72a220e248a39201233a448484185550afa15fc45b84eb121a0864460944728ca40fc46994c121723694970944120ea44ac96988caa24308ac6df92bd233a22fc3178523044a49c487491b3216e51c41c4920122424b0446983eb217e3b04052909b24c213ac9cc9316a33b36fc3178523044a43ec10c88c0a3671c6c46650b7a16e1c6c46650b79b7e18bc8a39471071254443ff9192a2c345846df551188a24b0446954718ffe36fc317914711764804291907925762324112927128e2475c05b822b248e544410c88c0a8e336fc45d862f20f2148c1129271228e4804a06871f1f6e20ec888947124ae13ac05b8601216e08ac92351479b7e3fcc1289024a2df45bc27552c19b7e089494c821911813c3e78788c8a5ff22dc09a949100ca4bfc96055939b7e14a445e8ded115652a410e92e924e2436c45f946511a6568c22995b32a664eeaad8c219045656c446054a78c4622f29ddcded0815371695e8a869b7f4af445c55af9892454c58091971eda3dccad78b912382466c59491a3171a46dc8d691c3251e22ec6df8dc52776529c6208eb718aa3dacac991471ef646cc8e395592a8e30f48ce52d59ec23be298ed31d25a9562e7b995251eaa2e448e0919b1ed62c2c595932b171a46dc8d691c3251e415c8d5958b2ab23e348238e852a8e5554ac991c69bd700fc0bb52d5a5aa37aca5b52bda57a088c4614feb8c263faa8cfcfb707d620f2833d0671185446e45c94831fa238b2a94d26d215619ea743c7ff1d0e08ac45e4e879d0e230ca6587ff2a5222e43a588bd0ff61ff44bf8801223604cc0dd821111824bb445f919f242a412c835862d278a161c2c4930f26763bcca24921921523c1477d88b7244e069401c93511f364c64a18835325c63cc486f9512a61f193c4698f8306b65194229840aa0d722f409994b326be2322825c8bd0266561ca59935f1191467e743897f0ffe532c45e95290422230445c88c3233e04cc3a5884d209641acac394b326be2322835c8d325da54a445f81bb117a04cc46188010cc618e4adf909b116e3c149fd9227119a4d7c464835f267a3cc4876903703e20dec1e5953320d5412e743897f0ffe22f4a94813311721d2c9e294b326be232288dc8c32a5222e43a588bd0fae126ca68911b243249b431c904a9d0f1ffc10e88bca99720044bf87ff29963a1c9874e239c463a82987c8c30c5e49c40dd88bd2a5222e43a5930f116e04ec466935f0e362324021835f28464cf40bb82112a5a230445f864f21da234c1bd8ee69d0f1ffc10e88bca9971ffca9494cb1171467e8cf8e87117220c4732519f92fe1ffc8cf88bd0422087446092ed285e22fa8cfce87299622e2a17ce8711721d2c3fe897f285e20cc416919f2676) (q (ReplayFast.packedGroup 6 0x43de2668dbea7c34af4072515d89e636fa78fc4ed1b7d486695e9218a42f4af490b514d919a087445e87ff1b7e4af410e88bd229a133445b8f1309a608943a1820b11824d4c78281b729d6234c22a8f1f117e45742e98f571dd24f84453835b21ee3cc498f8feb0ada50ac9908583244a3944a69887310a218e49d29219103a3bec9258f3b1fa2399c6d392431f7256caa69cdbf117e45349a98f1321ee06dc26688b706b63cc42b6931f08aa534c10588c10ba63c147eb951b25fe0ea44659589103a39c492552259b7e3c7c45f820b118208748a69353117a3c4c11293e1114e43dc0db84cd116e0d6c98f942b1e6253ac469845522ba3d5c3259225022e043477484d3097e1d0c78290311ae6214c79d88731ade3f5c796951b034a377c6dc943aa7c336fc0db822529d6234c22a8f1f22ba3d5c774821d117a453426688b70e86082c9f088c09e3f36fc11294eb11a6115410e88bd229a133445b8743041623040db82371dd2228c9f0c87727c236fc3a193071e3e3f5c791515d9b7e087445e914d099a22dc10588c1117e174c8ae8fcea90336fca409346a6a736fc09a813326a622da8a6d14d041623028a6d14d043a22f28a6c7ff043a36fc0db8225119a45343a19129114e4d5c469845527be4c1c7909246a7bf36fc95e874320fa18f47749260a5e336fc95e8e5125e1453646692bd1b7e082c460821d117a0d6c22f8225036e1d0c8a688c927be232c73f911d242e49847768fa71df622dc95c803f1bd64ef43ff94eb27ce4b9c46991d30ba618f491294d31b2e35c445f887321da05347eb8f7904ce0694a5e8d7924bd4ef695e8dbf036e117c1ad914d11924f7c73f88cb043a082c460911d1f4e22dc95c88bd0ffe082c460821d117a53ac9f393bd11a544766df88bd224a14947748fdb05ce010c3ff817701864f9c0fa911ca29b1c546df92bd044a1d0c10588c1043a22f41ad845f036e45344658e7f0d923caca7588d32b5a22fc11b8ee924c23e9c45b917d28aa4f9ca8f54559b7e08943a188a328a945f695e8dbf0e864984923863d114621da973cdbf0e8642ac45592470c7a21da774cdbf224a3ba2ad6cdbf257a082c46082252b5a087445e835b036e174c923921127ce4c7c9739257116e011424a868122fa47f49224f2b843a1ffc45e514d86b6117c7df9517036e087445e87ff229a4894a7588d3046e3cac30a88bea9d736fc3a1889729d545366df845f06b63efc1c581b70e864494451914c9bd70d8c6f54fcf9b7e22fc2698039026a06dc1ad90f71e624c7c2b68fce9e4700e41ad8f2329c543e6466840b114643e49d653e3a57a4f8a791cf231e214c7e309951ea2cb4af48b28dbea9ff53fc46653559b7e445c29488cc9ca736fc3fd8e52aa6736fc88b85291199445e31682111182087448d88d321f622fc88b8dbf257a3ee496788cd1c221d0ca999355263e3bec0d28dbf257a1c5446482bb12621d0c8fa90a91e0a22dc8f58d89297e00ec6d58d79018a400404f80a12266099c13d933f1b5a4b1c1f791d4a22f36fc95e92cf0c5a0844460821d21f622fc9e48b9b1f1e17349388e4721d208ac6a78bc117f2246c4698a551dce44444668ce70e86445c2298d43267654147598f1b233e3ffc8dd923d24062e0494a87fd0ff6392c7799449243242a47828efb116e4fec91381a523e64f446f48df106a247fc92e8f3f11923f746bc935f24ce55846eb8f171c3a387c70c90c91e86493c00a831925463d2278bcf1711954f466df8dc5257a2304779921923be47cc5e08b3527a6465c7b68eb71ed63baca928b9120b246b48e190a928923d54827919b279e4f447cd8b291f1a3c649a891a3161a3ac44288b8d164a38a482b8f7d1ec246ac5c4914f2ab247348ac95371886471c8e4928d2a8e46fc94b8ed52522317c9668e1f1e9e4acc94151df98ea1aec6394eb39b7e4af46e2874327924f4c59a8a5521be1c3c38a9355273e51244649219116e3c141af834706a23bec01d8b01034a52fc06290011b560994759927723be566c76590931d622e0496a51179b7e4af4466874311a63b9c88892cf14aa23049e988bf27923adc5cd90e90c5a353c88b83c9072a45a46a1933b2a0a40dc1a88eb3287a1c3c9aa939f289248647828efb23420692a1ecdbf257a44443168f1b232646ec9fd87fd1e0a512281bcdbf1b8a4af446687431dce444499d83c9074a0e9c67388c127a6465c7b68bc1166a23246238e7327e64d7c38a88010ffe1ff43fd88cb18ea20f49018b811de65124363921921523c1477d88b727f6489c0d29037228647cc6f88b0123fe00d4a1e831b19b25214ac588751c3a317c73d8ea8a2d3234c1d283a7072a444445f835907d60d3c97088c920c645a404f80a121864e1c41995a6a5ab38a496a50c39b7e4af40d28efb117e234c8619063013e02849c388cb0e9656b4a6d9341254e4862967d2cf0e3623329b0cdbf07124d82967cdbf257a4b3c45e862f0a464e2c93890e91ba637b49be88c121f64a6445f88d308a6451c1c593fd1f39451e6df8dd32996148c317938b23ee4df4460929911a6114c87d88bf24e2519496788bd1bda43a48a3952d07923b9c1ca834f25c2418c05793faaa5b3ee47085169917e368c8b4537da59e084445e53fd9b7e4af4469838b06f60e1446592150c72426c78293fd1d66) (ReplayFast.packedGroup 6 0x49826c2c8cd29a64c8487b8f311b0a22dc9bb95731c01498645e93071fae534c43b924324c218f49f39247242222ec30a8f2121063efc81193dd27de22fc0d28da9226e4edc0589114a81f0874a07914d117649ac46694d310ee4c1c45e93211e62248ca75820b11a62304a6a93d51dd23d5c8ec907d24923a4ca9c53d5917a53547b3914d117649ac46694d329ba4d0498393d529064af46c28ff9215a22fc7f585d31d26457a9eacf67119a534c99b54d5a29a189c45d540fa29a22ec93588cd29a621dca0788d3043a22f49f3907d1246082c460863d1dd24982a07d4eb119949ae22b88d329d62332921d24324d622f4a07854f119a535422b845f11a6559c31393d522e24c8488054d5a4d6503c45e862724d622f446694d329aa490c84b88bf2902503c77493e3116e4c1c3ea94dd10ee153c82d88cb241e49248b89321224e54747dc93c722224dd49ff8f25266e25bcabf8fb71d064e344608f29243216d49115375a4d622f446694d327c622dc84b940f0a9e490c82d88cb26ea4cd48ed5097919a4c1c3e887d529a6537443b926b281e22f42a7924329aa416c46590971fd6184c7e38fb1116e2304907917127224c8422f91db0f463bdc7dc951d224a50ac7de4ef7a12e22dc8ed845f1fae3bdc1e491671d1253442da8fbd224a528c9c793f2a81f490ca0788cca4d70874921d24329a62332921c8c32486188ca68887710e216f493588c1119a44d4a158639243149ae10888bca487230ca6892431199459e45e909722ce49aaa6ac1bf2563230c7f981bb117618b492188cca19700ec86580c09e77369c79d92189f03230ca158f8ea4cb498431c887312fe21d2ad5d5ab12fe3bd2ad5d24b2b553d767ae8f6d15e646645858b2b24ca3e04958501f919a1c5480f4f8384224ba44604fdb915e545646694d326854dfe66d8cd9062a23349bf88d2ab1f188c3ff93a52b1e491c90b9515216e230273fc8011cfd4c9e78290f7116e448c993511ba85623328fbc62d042247dc4604ffb9e0a43dc9a99326a98702aca614dfb88a2505aa95d52b117d37fe4578dfea22b44440b291149b5336a46fd4f0f8bba50d29c6cfd711920d7c9c68f0f0fda3fea7bacce71ee954a6a68942b2a514e4630e9390a57722ec09992ba9ecf492c7b350e7a22e22f4311822521ce21a488d8fdb2b5d446e10c88c10852109421690e710d221bc4368fd7044a446c88b88bd0c463e0c7ed927129aa43ec87494652476234ca6090f9074e0e9445f835b069e4b8445d90631b46546c050809f116e448c9c34f8384322304214842d21ce21a4437822511963e0c88b88bd0c462334a1591ef28ca504c2054f839f0650ac46650e7a1ce086446050e7a1ce089488b88bd0c4646cc92490c9114a49c431a887b29a62332864d42b11995456938863324c146ce88b87ff1179439e873942b1199439e87391b3114a5454112911b222e22f43119271250e43ec87494652192234c2278efb21060e24a6081a5085a368c97090f89b47368c6d49106a193534c46650e7a36622941129117117a188c87392712192534c46650c9a42e48642f5863910f5439ea1588cca36708644605515a9a2089488b88bd0c4654547c7942b1199545645588cc9fb750ac466511ba22e22f431188cd2a3f50ac4558dbea22f233488b8ff32a3e446c41a862d042220e445d88c102663f6c464822b260e534ca8a8e111fae4d5c7dc835b23653d9e4298876a237547c466942b2236114c22f88d321b60844460551f9156233288bc22b119a50aca6988ab2a52445c41a862d042221dc45d88c106b618e485488b70376547a88bc8cd115650ac7c7845f223547de8fb95af1b7e436c88b511b919a50ac88d821d24e1446e466942b1b7e534c10e95af1f1e084446090db25d2519446988bf223623247b3835b1176173ca9983b121ce4324a4a4f679ece4eea88dc35905ce4eea6dfcff304a23e3a73fce7f244d5256466942b252652549f94f67a1be0b9c464901f11960e2c466942b29a63d9ca8b94151f7e3fcc12893c5117556be46194d11f1d37166e295aea0ef41dc6df5067a0ce36fa77ccdc51df14af695e911aa3e347c46df508da11a36fa983d3071b7d56fe95e95bea6eb4dd46df5021a04236fa966d2bd25994cd695e9334a42b48546df4e5b9cb636fa828d2bd20a155066df8dc52a81452e6df8dc5229555266e29548a33336fc6e29198a86b4af4a1a5193a32636fa84cd0991b7d39967328dbeaacf559c6df5515aa2a36fa815d02b1b7d42268448dbe9f1b37147c64f6b9b8a3daa7b6cdc51ed94bfe8108dbea9173714a455429a85236fa77acef51b7d416e82d8dbea81f503c6df4f139e2636faa29d4531b7d3dc66e28f709cff39fc6df4de1a57a3782a3bd4771b7d520ea418dbea12f425c6df5053a57a414aa24d2bd28914f4e9e98dbea7d74af49f5539fa57a4e7a9b3d3671b7d4c0e95e9302a66f4af499b53019b8a4c028f7d1ef1b7d41e683c8dbe9de73bcc6df50a9a57a42a2a8dd0771b7d426e95e909aa1274af48495243a04236fa81dd2bd207540c68188dbea03f407c6df5261a57a49827fbcff71b7d369e24d8dbe9ccf1cf46df4fd18e6a36fa79dc7411b7d492e39c8dbea74b1d2c6df54d38e8636fa912c4931b7d4c862698dbea85714a46df531f8a4636fa798c4bf1b7d))) (q (q (ReplayFast.packedGroup 6 0x4a3c8739284a9a309449585429a8522332885d111221550a64519429117a414c46194d10c463e02a14c8a32852066c84690c11b4e230c83394d12a5250ac1158f81202e193c7699043244a49ac41888bf11a622ec45b88011d0e068c8c388cb2a2e54ba6d3c8a320a54306451905321814236451908d20a64306461942b2586410c45d508d8e0a228ca14819b211a230ca689529285608ac80b864f1da6410c93588bf11a622eca6988011d0e430446595a32a2e450a846c8a320a550a646688a32852414c4615429919a228ca1488bd251e08948465429919a228ca94942b045650a4a6986391b4e42a4465932f26862322829c21d044a4a3c45e5225a44a414a925d24b25e2439c11288c2a5e34bc4461911b1fee37849258ecb25e2480c7e888cb1c9a394472a94671176010c7fd9239286a23327e8c8cb119a3f4410c88c09fa33f44461862322364ac41c98e4d1ca239548ae9287286a42a446988b71bf600ec9935203919a492c90182191181480e6f092f1118650ac311924b1d964a1c46988c90e2a50ac7e8862324063ee42288fc10ffe39ca978c22524953b2e45188cca497378494788a31199554e3ff88a524d537866f088c32aa650ac4665553aaa622f46f088c304561fec92588a525623b2c7fb88cb0422246c460915d10a64bc48288ef521523c1477d8fd70b7a22dc91391f7034a4d4445d8f371f35378610e88bcaaa7554c45e4ecb917a2004aa9c22b043a49ac45288c29fef3fdc11288cd114649ac7fb87ff043a22f27fbc8c31fee2334455926b28561ffcaa94ff7919a230ca158e511caa3fdc7658e4d045622f43118de1256222dc79d915d1cb64dec6b9931f1e0a234cad588b528ce1b2c73290e721f64a4c45d90df29de04d4a648fa121ae2324062918523fe09949ce55ab91a62334a158e511caa3fdc11588bd1bc222dcad58451203e22cc464803b282e449279dc219118156ae46695ab118650ac79d8e83227222cc11594a72b5d4a3e3ff926aa24b030489282252562234c9478e511caa3fdc6f08e4d263a37fca5c8389073a0e54891958f043223046b981a5277252faac7c389224a0894958822b1e0a563a98ed2cf0c46234c9498225256239347288e55117604d498e934f1bd20df491c8d732606069478295771fc54a3e7288e551fee44946f08225251e4ac4a0b528fa1be3992a0bc38908a2505c891838921be394446688a3251e505491e8f05295e3bec8b2528fa856393472890ff0432230272dce4d1ca25122aa9c8c3117a22949358e511caa3a1c45d9553118247dc4298fd71cb54806a15937b11a54c7e98f92009d5f2c2c5868b0125f63e32ad5c20b044a23043eb95aa9b1722dc8ff82651b163aba8dcc7ff1701369e6d393a52431426e5858b2aa403480484d5057a0ae46e45cc8b89279246647be528da51a4a3c74e8c40a0df22ec8379118a4d72334a69887724d6230ca1591ef26523d9c9ab88bd0c4647c46df93370c6a36149235357919a534c994935711a647bc93588c328564c1c7eb88771fe642247b591a927d648647dc957f0c723b9ca4195872222490c95d8845119239ac80f905328b93dae93588c3119a50ac9838fd71df647dc921c8cd29a64ca49ab91ef1a86353c84495051fe649ac46192cf24862cd49e991971eda2954a1592ed117e4f2475b8f6b1dd654947aa88d317362fe49838fd710ee339c45d8b0302664bec585959f29163e34595932b17823df45c9904f171e41648cd9057235a46ac8e195592a6e310c9468f7b257623249f9901f0e2a232c63a95171dce4444aba834906a621145c08e6b171247348a59547252e31b48e891cf2aae22dc84c90a8a1134ca493588c3119a50aca698877260e4224a8a88cb11924cbc854939f0c7238443f7926c9fe749ac46188cd28563fcc9e281bb11754ca64608211248623049948bc323de350c93588c3259e2954466942b17f24c1c7eb94d3268221dc6738b351a9e22f45bf862323e240846df90e9234e4c8487b8f311b0a22dca8e94ff21be4cdc38a95990ebe3ee43f78ecb2a7a3a0474188c91892234ca828c5f24323b9c77d90b70d72477c88883472aea0d44acf92491196210c45d8b011b8a3e948ba9123224e3edc7b8923124f649e48658f5b1b3236ec14b93e125420c728d3c8bd0c46469a8f7c8cd24d6230ca1593071fae490c88b88bd0c4636fc8f788c12922469e8d390b7241d524692191ef118249ac46188cd222e22f4311942b1b7e3e3c9838fd729a621dc99090f71e6222dca8e87ef2922234cab39337261952467dc8ee708a60d641e489211192448c3649491119547be93588c3119a445c45e862323de43a4a158dbf1f1e4c1c7eb94d310ee490c87d90db0c6a18e44699247249248649908f3121063beca8e81a51f721fbc6d18ee7128a4eba935c8cd29a649aca1594dd222e22f410588c126ae4b9c9908f3127a9537610e94dd04162302a6ec8bd24d62334a1590ab04a2534c7b393371b0a4b9e97391f4a4d749ac46694d329ba21dc983940f043a248ca75820b117a234c460921727ee509c96e883b1d1e3ad48888eb91c7a43dc86354278c2a509c77453f79ece22f438294870ec240c49fb9507105622fca768ee8a42f3d9c45e88cd29a6485c382870f2125485e45e88cd260e534c9018fb91b0a485c35c88cb1df6) (ReplayFast.packedGroup 5 0x87481555b3919a414c8154ec5a9a241e49359111105a3f14a298ec52b654ac63ff926a9d0f232c9358e87285623328f8c8cd23e2173c85551f1a0a63e02935d26b23e24ac4469864f04322302958d26b08a242ac466942b24d608ac45e8623044a4ac48f890e720ee52ac45b88c926c2464c38787050432230432590ff117e492c81851f1a4d608ac45e822523e22332855d0791186089485588bd251e228c46650aba0f208744615079a50a41e4a1588cca0f341e48558bf9160622ec30d88bf25f6548c88991b90c5e29545cd93c90c46200445e8211118250a459a8f5d2ab22f04a928b9120b246b48e1953723323df45c491cd2296551c94b8c6d04563a1c63a91d11062232ca8b838b22a6413c8cd928d1ef64f4c75b8f8d0ffa06ec95d88c91a9e04cc4b58d43119a339ca3b948329a6234ca828ee7239e0d4c89b906f21da568c0e694c2a9a7534c460864f109a3f2c3a9915b289141e6889907911821ffca795079a2261ffc83c9113100222ec0dd88bd114a08ac09994b311922334a1594d30e2a3a1c465905325d2545c86d8f8f24e222fc46990e925be499478295a31fb6450a96fc8bf0fe64b7c8a1919f2a5541e646691132372454c83c8e63178222ec9618b35160623049e991971eda3dcca928b9123825654aa988bd20a62fe48cd822b0ff6532c0dd92bb1192353c9a98f0514aa350c400942b29a61c5474390db25da232c63a88d3223e22fc5cd838b2a2e251c772924b27924bec84f95a320b2339ca3b83cb28fe3adc5798f5d1f1a46b488883531d5e3b7499d93cf20de4a349b3903b2a924e8c45b8efb2a7600e4a1093caaaa7554c112845124022332731c8bb26a63c1488988011cc60864aa95079a0f222f478f88cd28563e0a78fd11320f222f43fe9595299622ec0dd92bb14aa4b0c59a91b922a62c0c45f8b9b27924beca7991992a4623045e08f7d2a4a3d748278b891722473482c914b235a3b6c8d78edd251a54dc46688c9117a08ac6a795951a8650ac8fa94d31de63c7ca3e94ff20a630f45fc92ff21b640acaa388d3223e499477287f319ce4d6a83cc7ff22272334a1591131166089411588bd0c4641e422888d3250e0864460507991764a14889822b117a188c83c88cd044a22cca1581bb1da63c4c45f92ed04322302789c8bb1e26492c92b910b20613b4e46692851166444c112942b045622f476991f11c8e43a445d862320f24c440dd92472b6252cc464940d0e2a39cc96e91112886423c7338fa91cd638dc4428f0f2569444e452926aa36f3dcca928b9120b246dc5cd8b8d2226468c579909aa50b4a1488b821d11854a1645e88cd1146)) (q (ReplayFast.packedGroup 4 0x3844a1588c925da4cec45f8b9b1de64b349e492192152550477d88b724ee00ec80555b3ab66547c46655b3ab662334460864f21cd56cead98bc124d646e47438b01250a2304a148b3523e241e49e991971eda46dc8d6915311964ac445e822b1ca64e9489793632a4654945c891c1235e4b3c52a8af316162cac9958b8d20ae46ac76e928d1a9e350c469950508ae2fe44668ce7203e5564a15902b1f022324621953725da3dec45f8b9b24964f2475b91991f1a3df45c491cd238e551c61f8dc7273e20f4a29948322221e847e2857f0af63b9c76c8fd7242a336493286370eaa4bca9cfd42b118250a459a93d3178249ac45e822b0ffa232c9d28e5320f246e440092cf14aa1c149cf9487289240ec45b8f051c523bec0a0933d007639fc7b093cf1b164dfc77c55b3978249ac8dc8e8716024a144609429166a47c483c93d3232e3db48db91ad22a6232c95888bd0456394c9d2912f26c6548ca928b91238246bc9678a5515e62c2c595932b171a415c8d58edd251a353c6a18c7329a256cc325864f117e2e6c469950524964f247628eb7233220f47c68f7d171247348e38edb2a6e3dec10e935517f20e1490a9547279e18e494b904518da45648e891c9237e3b5463488cd28561c54a4391f52b7e31247148f751ec24c02873d2b1117a) (ReplayFast.packedGroup 3 0x2156233494788bd043a49aa855c22524d54a3e451928ea4d7230c93588b3119949ae935862d215549ae93591f10ffe22f28f8d1f12856414c938542ba85623328f8d1f1042223028f8d1f125620e2c83c94290c9e5344a9952b1a56222f4108926b256222f411587fd11964e9472988c1225e56cc942880d101621343278ef31c894a168298bf923e24a146a192b1117a08ac6a7950511a649acad98827104a2f048dc8e8716022304a148b3520f24f4c8cb8f6d236e46b48a988cb1ca64e9489793632a4654945c891c1235e4b3c52a8af316162cac9958b8d20ae46ac76e928d0ffa31cc4668ce7203e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000100000000000000000020001000000002100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000100000000000000000020001000000002100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000100000000000000000020001000000002100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 61, 96, 113, 188, 249, 253] 0x2200000000000000100000000000000000020001000000002100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
