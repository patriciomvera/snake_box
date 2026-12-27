import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1422744c895)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x103e00260)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd75a7248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x134e624c2)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xbe57523a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1388c0)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xed5d3254)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x165ec4298)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11a884)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110e1a268)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12781e)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1458da)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x121812)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x12a64d498)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf85e925a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x158880)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023f4608bd)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x10a60d264)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdcdb2362)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x142854)) (leaf 0x1fa3ec7a8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc4581300)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13a8c4)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf35df258)) (leaf 0x1822f45c8b1)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1776e72a2)) (leaf 0x5209404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb956b2d4)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1368bc)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe75c738c)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x156ea6290)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd259d338)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12fe584ae)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfcdf23e2)) (leaf 0x1a233c6588f)) (.fork (leaf 0x14624c42883) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 2 5 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1722dc548a7)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x1821041f821) (leaf 0x106e06262)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xdadae24a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1408d0)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x11e88c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x139842)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf05d93b0)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x16ced229c)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb6d662ca)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x113e2026a)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x128820)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x150e9a28c)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x122814)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x12d653278)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfadee3da)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x2bf)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 53 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 1 7 (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 21 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(start h 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xb0559232)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x10ce12266)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xdf5b724c)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x145e84286)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x120810)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13b846)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf5de43c6)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x181efc2a8)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xbbd702de)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1378be)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xea5cd252)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x15eeb6294)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd4da2246)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13e8cc)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1005f925e)) (leaf 0x1131d1)) (.fork (leaf 0x12e23c44887) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 3 3 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 22 7 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23645c899)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x10ca17) (leaf 0x105603262)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd95ab248)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x13766727e)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc057923a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11e635270)) (leaf 0x1111e9))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x12b826)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1696cb29a)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb4d622c2)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1358ba)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe2dbe24e)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14685c)) (leaf 0x1fe3ec5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xcdd94242)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x12c651278)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xf95eb3d4)) (leaf 0x1d2364648c5)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x2b7)) (leaf 0x820f41081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 31 4 (by decide))⟩,(bitC h 51 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 20 7 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(start h 3 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x2023f47c8f5)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1338b6)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12689c)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x142e7e284)) (leaf 0x2023f4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc6d8630a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x125643274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf4de2258)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x153876)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x11c888)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x117e2826c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1e21c437851) (leaf 0x15b6af55c)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x123896)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xfe5f525e)) (leaf 0x1a233464851)) (.fork (leaf 0x3105209411821441004) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 40, 120] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x17e2ec5b8b3)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x108e0a264)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xdbdb035e)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13be704de)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc357f2fc)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12263d272)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1706d95b0)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0xb7d68236)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x114e2226a)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xe5dc4386)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd159b244)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13d84a)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xfbdf03de)) (leaf 0x1131cb)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x7a0ec1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 12 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 54 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb255d2b8)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x134838)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xe05b924c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x148e8a288)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xca58d240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x128e4a276)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf75e725a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x15687c)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11b62f26e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1626bd296)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd5da4346)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x133e604be)) (leaf 0x1f23dc5c879))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x101dfc260)) (leaf 0x1b635c69853)) (.fork (leaf 0x19226444885) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 43 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1722dc4c897)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd85a9248)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbf57723a)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11de34270)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14d8ea)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb4561234)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x111e1c268)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xe1dbc24e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14ce9228a)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xccd92242)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13c8c8)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf8dea25a)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x2b3)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 44 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(start h 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2023f4788ed)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x10ae0e264)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdd5b3364)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x141e7c284)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc5d84306)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124e42274)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf3de03be)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1528f4)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xba56d2d8)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe218428849) (leaf 0x116e2626c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe7dc838e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x157ea8290)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd2d9e33a)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1306594b0)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12f8ae)) (leaf 0x1c2344668c9)) (.fork (leaf 0x113183) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1f23a45c8a9)) (leaf 0x12223c4380f)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1328b4)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xdb5af35c)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13ae6e280)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc257d23c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12163b272)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf15db256)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14f8ee)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x11b886)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11462126a)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe55c3250)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd0599244)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12de54278)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xfb5ef3dc)) (leaf 0x1b63346584b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 71 [72, 67, 7] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 35 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xb155b2b4)) (leaf 0x13225442815)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10de14266)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xdfdb824c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x144858)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc958b240)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x128649276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12d8aa)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1558fa)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xbc5712e0)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14b8e6)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd55a3344)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13365f4bc)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1308b0)) (leaf 0x1b635469853)) (.fork (leaf 0x19226444887) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [76, 66, 10] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 34 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fa3745e89d)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x105e04262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x12581a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13866927e)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc157b2f4)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11f637270)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xefdd8256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14e8ec)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb5d642c6)) (leaf 0x1b22e44c895)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11361f26a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe3dc024e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x14fe9828c)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xced96242)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12ce52278)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xfa5ed25c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x2bb)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 1 5 (by decide))⟩,(up h 76 [74, 92, 108] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(start h 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x119802)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x10c145) (leaf 0x10c611266)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdedb624c)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1438d6)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc7d8830e)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x126645274)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf55e33c4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x17e6f52a6)) (leaf 0xd212414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbb56f238)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x118e2a26c)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xe95cb252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x14a8e4)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd45a1246)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13165b4b4)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xff5f725e)) (leaf 0x1e234464891)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 3 2 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1f23dc5c8b7)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10960b264)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xdc5b1360)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13ee764ea)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc3d802fe)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12363f272)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12c828)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x108177) (leaf 0x173ee02a0)) (leaf 0x1201c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0xb85692d0)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x115623444)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe6dc6250)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1546a1540)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd1d9c336)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12f65727a)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x820fc1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb355f2bc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xda17426845) (leaf 0x10fe18268)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe0dba24c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x149e8c288)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xcb58f240)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x12964b494)) (leaf 0x1e23bc76871))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf7de825a)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x15787e)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11c63126e)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xecdd2254)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14c8e8)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd65a5348)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1346614c0)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x102dfe260)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444885) (leaf 0x1b23244c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 43 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1722d44c895)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x131832)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbed7623a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11d633270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xeddd4254)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14d86a)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb3d60234)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11161b268)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x12789e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14c69128a)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x121892)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc216428821) (leaf 0x13c848)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf85e93d0)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x18ff182b0)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 4 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 1 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 44 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fa3b46e8cd)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a60d418)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdd5b324a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1428d4)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xc4d82302)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x124641274)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf3de0258)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x152874)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb9d6c2d6)) (leaf 0x11419b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11662526c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xe7dc8250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x10c16f) (leaf 0x1576a7290)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd2d9e244)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13065927a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12f82e)) (leaf 0x1e2344678c9)) (.fork (leaf 0x3043085109211421841802) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 2 6 (by decide))⟩,(bitC h 12 1 3 (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x1822e4588a9)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x18210418821) (leaf 0x107607262)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xdb5af24a)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13a66d280)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xc1d7c23c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120e3a272)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf0dda256)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14f86e)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11b806)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x113e2043e)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1288a0)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14785e)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x122894)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12d6534a4)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x63e)) (leaf 0xe21a418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 5 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 35 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(finish h)⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xb0d5a2b2)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0x107147) (leaf 0x10d613266)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xdf5b736c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x146685286)) (leaf 0x1fa3d4768bd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x120890)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13b8c6)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12d82a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15587a)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbc571238)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x119e2c26e)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xeadce252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x14b866)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd4da2342)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x13365f27c)) (leaf 0x1f23dc7a8b9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x130830)) (leaf 0x1ae35469853)) (.fork (leaf 0x18e25c47887) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 3 4 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x17a2ec4e89b)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x105603404)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd9dac248)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x137e6827e)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc0d7a2f2)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11ee36270)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x12b8a6)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14e86c)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb55632c4)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x112e1e26a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe35bf24e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1468dc)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xce595242)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x2b9)) (leaf 0xc21741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 1 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(start h 4 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x2023fc7e8fb)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10be10266)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xde5b524c)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x143856)) (leaf 0x2023f4768bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc758730c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x125e44274)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf55e3258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1538f6)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbad6e238)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11862926c)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xe8dca252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x14a864)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd3da0246)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13165b27a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfedf625e)) (leaf 0x1e2384688c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 10 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822fc5c8b7)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x108e0a412)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdc5b124a)) (leaf 0x1121b1)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13e6754e8)) (leaf 0x2023f47d87d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc3d8023c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x122e3e272)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf25dd3b8)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1508f0)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb8569236)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x114e22442)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xe65c5250)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x1546a128e)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd1d9c244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13d8ca)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xfc5f125c)) (leaf 0x1da3346588d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 55 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 21 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb2d5e2ba)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10f617268)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xe05b9370)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x14968b288)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xcad8e240)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x128e4a492)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf75e73cc)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x188f0a2ac)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xbdd742e6)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11be3026e)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xec5d1254)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x14c868)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd65a5246)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x13466127c)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1025fd260)) (leaf 0x1ae34c49853)) (.fork (leaf 0x13222442809) (leaf 0x1722a44c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 17 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1822e450899)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x104e02262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd8daa248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbfd7823a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11de34466)) (leaf 0x3d03e0780e91cc39054068))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xeedd63aa)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x168eca29a)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb45612c0)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13583a)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe25bd24e)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x14d69328a)) (leaf 0x2023fc778df)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xcd593242)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x12be50278)) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf8dea3d2)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x2b5)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 4 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 31 3 (by decide))⟩,(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 20 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x2023fc788ef)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x133836)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12681c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14267d284)) (leaf 0x2023f47a8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc6585308)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x124e42482)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf45e1258)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x17aeee2a4)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11c808)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xe218428811) (leaf 0x11762726c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x129822)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x15aeae55a)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x123816)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x130e5a27a)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfddf425e)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3105209411822042804) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x1fa3b45e8ad)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x108609264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xdbdb024a)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13b66f280)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc2d7e23c)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x121e3c272)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1706d929e)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0xb7567236)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x114621440)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe5dc4250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd0d9a244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12de544a6)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xfbdf025c)) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe21b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 54 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 2 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 21 5 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xb1d5c2b6)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10e615428)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xdfdb836e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x1448d8)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xc9d8c240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x128649490)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf6de625a)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1857032aa)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xbcd722e2)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11ae2e26e)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12a824)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x161ebc296)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd5da4246)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x133e6027c)) (leaf 0x1f23dc6c8b9))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1015fb260)) (leaf 0x1aa34c49853)) (.fork (leaf 0x15226444885) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622b4548a5)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x820fc18821) (leaf 0x106605262)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x12589a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x140850)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11e80c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe38270)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf05d9256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x16c6d129c)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb65652c8)) (leaf 0x1b22e450899)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11361f43c)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe45c124e)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x15069928c)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xcf597242)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12ce524a2)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xfadee25c)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x2bd)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 1 6 (by decide))⟩,(up h 76 [80, 92, 108] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(start h 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x119882)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10c611420)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdedb636a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x145683286)) (leaf 0x2023f45e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc8589310)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x126e46274)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xf5de4258)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1548f8)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbbd70238)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13783e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe9dcc252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x15e6b5294)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd45a1340)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13e84c)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xffdf825e)) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [128, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 3 3 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 10 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 22 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3ec5e8bb)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xca13424845) (leaf 0x109e0c264)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdcdb224a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13f6774ec)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xc458123c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13a844)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12c8a8)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x151872)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb8d6a2d2)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13683c)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe75c7250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1488e0)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd259d244)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12fe5827a)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11a804)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x110619268)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xe0dba372)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14585a)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xcbd90240)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x129e4c496)) (leaf 0x1e23bc58871))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf7de83ce)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x18c7112ae)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x138840)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xecdd23a2)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1656c3298)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x124818)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x134e6227c)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1035ff260)) (leaf 0x1b2354698c5)) (.fork (leaf 0x1922a44c889) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 17 3 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34d62bd87090e7934ce34c869b1a630394695c16102912f761a6835519c933ce5818cf3160933c64f18cf113c9348e68f89211a462f7268fcd1b1a3e34aa691cd1f1a4623e268dcd2f1a36236268fcd1b1a3e2372697c8d111a634b6696877708661dd2696c0710ee610d43ba4d2b91ea23fc4834d1b9a362f944644d1b9a3633b445c4d1b9a2e346c4544d179a52345c44b4d29911e2244690c0530eee103c02787729a4b347469289749a3b259c67b89689a4b34946918d1f12c6254c47f8d1d121223dc47c88e911b6234c22387749a3b31bc6928d171a3633b468f8be512c623fc4b2894d1a4e24e448f8d1d112e22a469088b911922372693c95312a2249c3e689289a43345c68d8ced17ca254c4a8891f12422434487890711ea347444b88a91172232446c88d111a6025c23287769a3b243c486895312a2223c448809908ce1dda692cc6f1a4a253a637c94119de250a692cd251a3e348c49e893f124e24a463788db11f22f7448f8d19921a1f1c4874bdd91fe2422637c929124e23443e188d29a47347c69188e09a3f347c5f288ca9a3f347c67688ba9a3f346c68f88aa9a4b345c6924d1b9a2e346c44c4d179a2e34544424d179a2e33a4689886f10e2219c4348859108a20fc3d288409a4b349468d8d1f1a462f94676892511fe2424491890f121a226445588bb1196238447c88db11ba234446988c9117222a444b888f1122026c23587769a47348c5f288cc9a47348c67688bc9a47347c69188ac9a3f346c68f889c9a37346c68a88869a37345c68d88749a2f33a468b885a99d3214c67488549a4b349447f890a9a4b349468f8d2317ca33b468a8d1711f623f447388e918de221c44e88ad117a233446f88e111a6232c45d88ab113222145ee885b10de21a4224877497bb214c5ee885498df346c68b887310ea21a442d8c6f10a934966928be519da348c68f8d151a36345c68988e311ca234446688bd115a226c44e888f110e21cc43a886710ba004441f88449a3f345468f88889a2b21f4675887e9a4b2f9469288ce97cb230467a88c29a4b33b469288be99db22c467688b29a4b348c69288ae9a47348c68f889f1142223c444887d17ca21fa692cd251a46228a692cd251a2a2232692cd251a3221ea692cd251a3a2192692cd251a422142692cbd1179e20f2691cd151a3e222a68acd191a2a21e268ccd1d1a32218a68ecd211a3a213a690cbcf179a20ea68fcd151a3621da68acd191a2a218268ccd1d1a32213268ecbcd179620e268dcd151a2e217a68acd191a2a212a68ccbcb179220da68bcd151a26212268acbc9178e20d2689cbc7178a20ca688cba10f122e7a682cd051539343e6828a9a9a1b341454c4d0b9a0a2a5a684cd051529341e5498d058f022a42681c0090fea002a680c0090fe6002a67fc0090fe2002a67ec0050fde001a67dc0050fda001a67cc0050fd6001a67bc0090f9e002a67ac0050f7e001a679c0010f7a000a678c0010f76000a677c0010f72000a676c0010f6e000a675c0010f5e000a674c0010f56000a673c78b0f061e6a672c7890f021e62671c7830f161e5a670c7810f121e5266fc68b0015337633c800a99b719dc0054cd98ce6002a66bc67100153356337800a99a719b40054cd18cd6002a667c00b0cd20022666c00b0cce0022665c00b0cca0022664c00b0cc60022663c637000d331631a8006998718cc0034cc18c62001a65fc617000d32f630a80069977184c0034cb98c22001a65bc60f000d32d630680069967182c0034cb18c12001a657c607000d32b63018006995718040034ca98bfe001a653c5fd000d329600385fb0009328e00385f90009328600385f70009327e00385f50009327600385f30009326e2f08002993314140014c97894a002a64ac4a30015324e250800a9923127c0054c8f893a002a646c49b0015322e24c800a991312140014c87884a001a642c423000d320e21080069903107c0034c7f883a001a63ec41b000d31ee20c800698f3105c0014c77800610540004c75880e000a639c405000531c61f9800298df0fc40014c6d86420022635c31f001131a618e800898cf0c6c0044c6586320022631c3170011318618a800898bf0c4c0044c5d8622002262dc2f100113166177800898af0bb40044c5585d60022629c2e9001131461738008989f0b940044c4d85c20022625c2df0011312600482dd0015311e00482db0015311600482d90015310e00482d70015310600482d5001530fe1478004987b0a340024c3b8516001261cc289000930de1438004986b09ec0024c3384f20012618c277000930be13a8004985b09cc0024c2b84e20012614c00504de001a613c00504da001a612c00504d6001a611c251000130861278000983f09340004c1d8496000260dc15d000130660ad8000982f05640004c1582ae0002609c0d90011304606b8008981f03540044c0d81a60022605c0d1001130260678008980f03340044c0581820002601c0bf0001300605e800097ff02ec0004bfd817200025fdc0b700012fe605a800097ef01a40024bf580ce00125f9c06500092fc6031800497df01840024bed80be00025f5c05d00012fa602d800097cf00ec0004be5807200025f1c03700012f8601a800097bf00cc0004bdd805200025edc02700012f66012800097af008c0004bd58042) (ReplayFast.packedGroup 6 0x3bfe5908cf916453bf677e877716960a845a44efd9696194c5a44efb96d633fc5b64ef996fa3b0c5bd4d039706340c5c24ef597662ed477a8ef78e221df277acbb51cb62eca774cba31dd21e341c18ba49dd32e8c3688ba49dc72ea45d58ee31cab39543c74ee39dc63ba43c64ef399ca37ec17a83729de3154c7364ea59bf6367a612c10b02061e42613ca9f0b622a82614c7771852309c61281d31d493bbe7418e209ddb33f46714eeb875e0e2c75e4ee997520e345d54ee787160eba772c0cb09221dfa771cba91b662eaa770c64f0e793b7e0e2877c9dbb08543bf4edb81fa03e43c84ecd9d9a1e3276cce8302353b5e07f810d19c93b561a08ce49da705cc6704ed182c63b3e07281509d9b0df41d44ecb91ce10fc4744ec986ea313c1b84ec782a61ed40a84ec5931212e44c54ec386120c343c686850f093b06149829919c13afe1f387729d7b1e3c72a8eb49d770a043c64eb9846e1e8c6cb4eb79a2a34a274dc77700963a6a75ac7570f1d3ace14082ca9d630fdc1f34eaf82de399a756c0e503293aae3c8802d02313aa654f85bd15413a9e0b781969d4b1ddc7438ce100d602b2618cc311c9d3a8e03580731d153a863bb8e3b015601cc7434e9f887210f46714e9d82961f5c0a94e9b80de38ea74cc7590f1d37560b48dd50efd3a5e3a9878e9cf701bc3b94e7f9cfe39ea74ac4890eed3a4e1c1837d0e7d3a463c382430f4e0922747c58f0b261df40b7877a9d1b01d40368e8b854e0aac6704e898ef6201429b4e87810e02346704e858efa07045fb81c49d07041c07d8ce49d0305bc0ca4e7f840216443be4e7d83f6081c3bf8e7b8b2a1dea73cc051014d39de3c7855b09b6155c3ab86d919cd39d63c687650db61c0a739c5bf0b8638a2738c61b0c42338a737c62f0c5a0eaa736c77f018a076410a4e6b85220a9c1694e69812237c46704e6783a2399607281969cc7091c3ef82429cc31dcc1f787f707d1395672a86ed0ef5397e11f87869b47191c6d14e5d89061dda72dc70b07721e3a72cc7051caf1a343a04e559b660e543c64e5381621dda728c2ab1b31393e0d4877a9c9b0eac3c64e4b83861df2695c0e71a5539263c38227047d391e3c3825b044208fa722cd4506020be46068ce49c871e1c12087e70489390630f861919c538fe3bb847f0ff211f271ec14902a630346308ce49c77029c3bb4cc986720522667cccf19920d64715878e9c7307cc0f381f50f1e1df438487569c6f1e3c384858f0ec61d5a71ac2350f0938ce3bb847f0ffe120a718c1df042938be35486a719cd38b60d3877a9b6f124c2478db69c571abc3588ce69c53114c22c87929c4f072c0f5821a9b7712cc6dd4e258ee610342d783e69c4709741b84e21822e1de270fcdfb06ed38760ef8167066e052270dc1a50ef538663278dda9c1f383c5974d019a022dda70bce0f166138567078b329c2734045bc4e118eee18ec22d847c9c1f2cac67d8b2c9a032dcc6808b749b9f136c6e74de79bce2d0a706cde71689382e6f38b469c130aec1e883749c0f2d4c1598b549c0b1b3c368818e9c071dfc0b3821a9c03059c10d4dff8ef205846a24dfd99fe0b8a6fdc34f068e33926fcc5690ef937de0d6877a9beb0df40c74df38f1e0f546ef834f19c937c622e80950ef937be3bb848b0c8e11f26f6c3790fa60dd2616c78f185a30bc1ec4deb824e0cb40a54de982de065a6f3cb3f19fa2d026cec4df1b3937960f9821c9bc7317463381509bc3317c63581509bbf0f5463183d89bbb19146edc6a10e71376631e864b19c5375e3bc80df01f635126eac1650a261de26e9ccbf087a32e43bd81f31ba31d543c74dcf89ae339a6e6c779022a045c6038dcb98b233926e4c69d0f0d36f61828dbc9b8f1a8c19d87869b8b318463383769b87031c24687769b830ddc3f483729b7f19546714dbd84ca0dca6ddc4b719cd36e60b183709b6f085c3ee82149b6b0fb43b94db38dca1b7c3bd83970f1d36c614f829b0eee104c3c34daf86fa0e0c3a04dad87661c543c74dab82a236a6090812719c9369e08682f90235369604d81b702a5368e3bb86490c8a02ac6d0c0510f0d367e1ed878e9b3b13840918ce71a0233926cdc27f04fa33826ccc3d90f1d365e11c87849b2b2f0c5e94cf399e62c326c9ccf3161536466798b089b1f33cc5834cf199e227c26c6ccf113dd362e67889ec9b1333c44f54d8799e227a26c2ccf113cd349669289869a3b34744b94d839a3a25c26c0cd1d12dd35fe68e896c9afb34744b54c6f98de25326bdcc6f129535e663789489aef31bc4a34d7598de2512691cd23127535ce69189389a3f347c48e4d719a3e246a68dcd1b11e535be68d88f09a5f34bc46b4d6d9a5e23525f2cbe5118d35ae5f288c499db33b445b4d6999da22d268bcd17114d34a669488949acf34a44494d159a2a220a6b2cd15110133a667488589ac733a442b4d139a26211a6b0cd131089357e5e288309abb1e0c2eb4d5b8f1614a26acc78307c5355e3c483989aab1e041184d538f0208aa6a8c77300321e7400d4d4f803e1dca6a6c51d1a9a0e2c3bd4d4d8a3a14846a5c1ab0ef535261828265066e351e0b383709a8b04743bc4d4387f21dca6a0c54d0f1934fe2a1878c9a7b1dfc0ec82189a771de434f830909a612d425d8ce69a731e14110825b046934de323858b0e71)) (q (ReplayFast.packedGroup 6 0x3dc65168f749ad335a47b84e0d945e35a66b48a169c17286c6b4cd69140d3bf66b48a0a99e3277c6784f4f93c233c26c6c9dd1b193d364ed8d8c9b1727646c54d0193ae362a6c4c9d51b11361e4e98d889c27384c6c34f05939e361a6b4cd691e09384e4e88d699ad226da77cc9bb1ad335a44d04f49934a35a66b4898c9a0726446b4cd6912f535fe6b4897e9b0725746c14d8192b636027a3cf471afd35f64ab8d7e9ad335a46be4f479ad225626bdc9371af53ba649a8d7a9af324cc6bc4d77926235e2688cd111aed35d64968d769ad335a46ba4d11925e35a66b4891098df35a448a4d1b9a3631ba6b7cd6f18dd35a64808d6911d53ade6b488ee99d333a475b4d95978236526b1c82d1ac53b8e7718d111dd13d2e7a58f469df73bec6814f4b9e963d2277dcefb1df13d2e7a58e129df73bec6804f4b96d23d2a77dcb671df53d467a88f4c9ea73d4c7a74eff9dfe3bf27a8cf511c153d4e7a98e0c9dff3bfc6f34f519ea22cf27a9cf5316753bfe77f8b389ea33d4470a4f539ea6385a77fceff1c1d3d4658f8f509ea72c747a94eff96363bfa683ca831a0d3d667ac8f429eb73d6c7aa4f5d9eba3d5a7b7cf6f1ed53c0e7818f009ed33da45258f6c9ee328ac7b84cf199e23d126c6cd8d1ec9362e6c58f669b1336247bb4d879b0e3de2782cf05139a36126bec9551af935d64958d749a2f345c6974d699ad235b268bcd1717c935a66b48d6a9a2f345c6764d699ad222946b3886b1ac9358e6b18d5f1085396e72d8ef69ffb0a0c7fdcf2d0f093fe60ea857d0ef93bae775878c9a771a3c69d4e7789ae39da79ac4b11e69380e3b88e029b4b1f146d24f8d866a3e3279fcf3f0ef13c8e0e48f229e5310bc7944ff7885e1dd279bc6991e6d38c6718877e9c4f389c3bf4ff58a9e1dfa6d3cda70ef13fce69680769fe33b0c3434fef9a420152731ce630f0d377e6ef878e9fdb071c3be4feb8ada1df27f4c5a90efd33be67784869fcf158c3be4fe58aca1df27f1c5670ef93f8611b87849fbf0ea43c64fdd8ea21e3a7edc74f0f1d3f6623f87769faf00743b94fd582361de27e9c1150ef13f46381878c9f9f15ac3be4fcd8a6e1dea7e5c47b0eed355e6d98d569f93177c3c34fc799ea109a7e2c5cf0f093f0e1eb878e9f8306fc3be4fbf87ba1e3a7dec5d30f093eee67f86749f73085c3bf4fb784361dfa7dac3af0f193ece10a877e9f6308643bf4faf88fa1dda7d6c4790eed3eae24087769f530fbc3b94fa781561dda7d2c4510ee93e8e26987789f4302b43bb4f9f815e1dda7cec2430f0d3e6e12487869f3302a43bb4f978b9a1e127cac5d10f093e4e2e587849b3b04b46ce4f9182ce0ccc0a44c9182ea14943bd4c8f8efa323c648856a9f1f075c07881489f1b0a6c1e24f8b84be0dc27c4c3fb0ee93e1e2ee87869b5b396c6d6877c9f0b33e43024f8383ce07cc61cc77d0e121e3a61bcc3718723a427c0c1e703e61df469a878e9eff1aac35687929cab1e341c58f2e9b6736cc72a4f7d8ef20c1c08a4f7b84be0b2a674cce910d93c1678289f69ef33c144fc4f779e0a27ea7baca3914793dce51c8a3e9ee328e451d4f039e0629927b7cf0314cd3db67818a629e033c0453a4f6b9e0229da7b4cf0114e53bfe77f8b249dfb3bf45a64efb9df62dba77ccef916fd340e6818b869ecf3c144fe4f659e0a27fa7b1ca3914813d8651c8a429ebf28e45224f5d9e0629a27adcf0314d53d667818a6c9eaf3c0453c4f559e0229ea7a9ceff164d3d4677f8b289e9f3bf45a74f4d9dfa2d427a5cefb16e13d2677c8b809e8f340c5c44f459e0a28027a1cf0114f93bd677a8bb69a3b34744c24ee99dd22e9a771cee317593496692899a9e83143428783709e7f0be4083811a9e7b03740768ce498370dc41bb825518361e426d9c38d1b661e3279dc125007e3a7279ccd2100a2012c3c387730b5e19142ee4da18d361a5c6d0814a9e6f1a6c34b8da102913cd62db86950ce93cce74381c29e631e3c6578cb30ea93cbe1d6878c9e5b18bc3ba4f2b81d61dca794cd2d085a3c3c0c74f279a42012c23e880108f53c96690805108f1336e66d8ce69b9b1de408a80ed1b993c7678e88090ee93c8e0f3821a9e431a5c3c34f1f88b637e278ec3bd0f1a0a1418283a898fb31f46fc4c8198fe32046fc4f1b8a821dea78ccc6919c93c5e6fa8c0b03253c562a087789e2701ac6704f1188aa116c6714f0d82ee3c32787c0f10ee53c3607081949e170fac3b94e479a42102c2098e470ee53c260fa859b0ef53c1e3c6830f075135ce25684a9031d348e32287610e79358606384930eed349e1fb83fb0ef203946934d1388623a7a693c161022934560478ce09a533a2c3c74c6f91fe2412692cd251a3b34746378d1b1a5e2f946768d171a523454674886d10d2349c3bc8d130ee600c44334d1398de346c6978be519da345c6948d1519d221b4434877507f6219a693cc6f1a3634bc5f28ced1a2e34a468a8ce910da21a443384010ee931be6378d1f11fe2412637cc6f12c235ec4af8d27126933a66748d131abe20bc4168d61107e1e7c4204c6f98de348c6b8890f121a35cc49387c712513c164f98dd513e93c0e781877d14be15f45304f0394be07545304f019e021df4781877f14e207b45374f019e021e3c538859914dd3c0e5388e7f14dd3c065388e7d14dd) (ReplayFast.packedGroup 6 0x3846fd50c5824203840a950c381c6065a860c78f071605c475250bf9f5a31ec7d750bd9bd21dea85dcec906ea0bec84650b9809a3e3a62ac37106e60ccc1938c54a16f0e3c726500d81c2403285ac2f721670e1c7264e019c021dfa858c25d06720dc2711c3051c4542be5ca8e2b1725323e7c181e7191d38ae7158bdca15b049c76f50a186864282855cab30fc22ac2854ca9f04522a82853cf111f9542960f38fb099bb243c22e890c9bd7052c6f5812119c9323e66d8c8f1c72337467350a3a102191c16550a185fe0dfc0799028a13f2b6c3f28ad8a13b1e3c6738e2f0dd23ad284dc0eb031d42663538ebca12f2a7c2dc8aa09aa71e1c3b985bd1aa5425617c8ce4a12703940c750918efe059c7d94dbb9b761dea847c77910223e8a627cc4f211b319c6724e539ca61ecc7d0508b9d0e3f0273cd0810c8a191c73c8786a0831c343829040a1133e0c0fa904c99b7323c66d50879a423eb2842c8e7088623a283ec45f20f9420e39c881f0e85420632986510eee0a743c34f659a0e2b3c5748f551eea2b2c5728f64a0cf419c3c6507f8efe05ac7db507d9cd2115c67d8ce29e6b33fc79a507b903a3f4283cc30b1c4539863b9840b20ba3f2c7308c8319c616d47c25077808601243c850758082011c3c850738af241c63848740a0df3e0c0f387410af21df2836cfaf09da3f92835cdbf1ba141a60b98196a0cf20547e850658d1e1a7c67350638db23f42784cf090f1d415e2619056a0c33b0c7ea505f8b723e4a82ec42b086e338a82dc3e11cc130963c78df91fc63254612505993163b5c4c45057897a339a82ac64f0f0d414e3c78f311ce941462bd87090e7d413e0ba816f1fc941360ba816f1bf1412e6328f9ca09318fc3269044a08f1dcc822c77719c63c442158e5ca0873e0c0f3873f0af61df2820c78f03d61df281fcd21081a33243c3503d8efe059c7d9503b86a20d24672503981e2065a81bc77d02ee048476f50358d1a1a446dd502fa05e1dfa6adc77d02f6356a819ca9f04462a82818c9b5025226ca817c1671f6d40b63bb8e871f4140ae2c78e8f0efa08046a55029843e37f275cceb90f09409e3bb840b204b10b47d650238f0a102c20987730f0e34e60178d389ddf1e840778eee9c433e241fb8e20a043219c7c48868a03f2e545ee8b92a03b262c084898899170abc12b82d29b7f195c6df4c23810201f46704e358022005471a4e2b99ee38aa62acc5519c94066132901898af315c611835e991b32346458fcea0373a0c70d501984d2097c8098786a02f1df46488fcea02b065c7ea8c0f1b9533b66908ceca01f16bc80750138f0a0fe42d78f92a02305c40cb500f9a5a01bc75f500d82e20652805c2f305f63392803cd2100a2012c803500981ca0522803cebf0b5e1e1a612cce71c5e1b6475a50058cb640126bfc77902c6054468b8fd497ff2ffc0418d7e9db73b6c6128ce4a00b196467150039db6372a800c10719c93ffe3be8d9d1f9d359656d85d515b13d1655f8abd1e8a359277bc26506160dc26afcd110ef535965688acd15ce2b8c7aa8f659e862c5c58a8f651ed62d8c7a54d679956338a688cd110ef133b627e81489a2f303467282f518b20dda759c2651d6534467418fd49f1300c47c487729e8f0e4c7974d7f9b360b42681c2850c521e32709cdc5064e054277ec5410ee9382e5638ae09c1b2b1c56e4f75954a2ad2683caa515753da67b48d069ee328647b84f059e0a282270bc9a313713d267a489be9ad3268c4df4d7d92fa263a637cc6f1af935d66ba8d7c9a1334246b48e171eea38347058efd1c263be677c8f499e92340c6bf8c6f1e8d3cd633e8f3498df31bc6884f239e461dfa674cce91a2d35be6748d6e9a3733a468d4f6799d23d9a684cce91a1135a66748d689c2f33a470b4f7599d23dd2706cce91c19382e6748e0a9dfb33a477e4e1399d2384a77ccce91df13d266748f489a0733a46814d7f99d235fa7a3cce91e8d34466748d109d6f33a475b4c6f99d231ba6b5c6b50be12f9635a85d89adb1ad41f24d2f8dde1a226c2c20906c53de6104822c9eef0d841194d1f873601e268dcd1b1a3d3d9e68d89169adf35bc7b34eb79d6e244a68bcd1712253d9e68b891898df345c6374ef59dea2eea771cb991dc53d4e5cb8ee29e973d2c5c84f519ea23d4a7b2cf5116b533ce5768cf29eaf2bb47ab4f4595d63d5a7b6cac115a93d665608ad69a0b34145574f5f9ebe3d62774ca13144933c64e48cf09e9f27247a74d259a4a26c26bdcd25135d35c66b88d7a9a3f347c7744eb79d6e240a68bcd1712053c065de8bbe9ac720fc6b14efb9df62e3a7a9cf5316b93dae7a98b589dff3bfc5ab4d179a2e23b268dcd171a353ade68b8eb69deb2ec477a4ee3973a3b8a7a5cb651e953d4658c8f5099e72c046794f5795fe33ca6c9cafd1b253d5657d8d929b232be46c84f4395ee36426c7caf51b1d383e5798d8e9a13342455b4d699ad22a9a684cd69154534165478d049a1f2a346874d0d95163432685ca891a15385e70b8d089a0f2a146844d699ad2341a70bcd69150d3d6652e8f589eb7296c7ad4e1594b23d6a7aeca571eb9379e52a8f5c9edf294c7b74f0394a23dba7bacf751e053da65268f029ad335a47b44f759ad2293a7afca371ebd3d8651a8f609ec728cc7b14f7394623dca706ce0d1ee9))) (q (q (ReplayFast.packedGroup 6 0x1e34367910d0eee3b9439888170eea409c3b980eb02d61a841b882fd1bda3b2436686d10e3a324474c877d20da3c4467d8d3f02e2150c3bd4d3f8f0e33946328d3f1d221dec14882971da53a6668c8d3f0ef544360628ef0a2ff1a64352877902d61a843c3917f20f21e128bfc6990d4a1de48be91070f1a1b3c36686d10e6205ac40b862322fe1e3c8868ded06e20d1c17e8ef31e7a3a643bb912d03921df48ac877b03e63a0c0b88d451bee06447c48d2d0eea122c89284411f4945663c685430ee944b636786d1032a05c43ba85430ef53a6636786d103b206543ba81711b6f150c3bd517fa2fe031477850ef81d643ba8bfc6990d4a1de48be91070f1a1b3c36686d10e621c7440b869f0eee45fc6db8e9909161dd274cc77d01d61ddc883878d02d637b41b882fd1c563a64788906d225a456274cc6570db63a643ad8dfb068e0f4c1e6859723061dea6dbc77901d61e3468c877b0a861dd28bfc7790e6205ac40b877322fe1df43bb8db7204e1dd28bfc7790d321a7c40b86a522fa1c74398917f05fa1dcc883878d0d9a429c32b86db1ac23a643ad8f090b2e37b43bd8347079a46166fd91839d0646060b88d4a9ac31de417e816b1c560dd2853c7770ef20bf4205816b214e384432a8d61091e0dd471591271f720f4c74b517f8ef205ac1b850a78eee4174853517d8d42097c3c35033900a3e92854d0a920661dca8bdc06d19c13d2e5b18f4aa2f31e3c384906aa2ef0f0c1c1873ea2eb07348b44f2b8ef23e241fc8f2b1ef93f962938fe4a0c719ec831517383e641fa888c77d0dc61b847888dcf222141ee83d878ca20f05ac8834c7f98fe31ec7d24f9b9d223e747cd8d211d7e16e43b9517185e60e447da516f83e61d843c7516d860e3f7a86ac82521a93c1e1408f06a2d73edc3e48fb89ddb10ec776516983ce08728b3c27d05560b328b2c78d04fa0e24726516388da1c5c6fc51619cb61cea8afc1731d1637ca8aec45508b639c28add13306fa1ce28accc910321455e0ec81c90eee35c43be4eed88823bb4611515585220b3a8a9cd2d085e064a8a8d09b0ee5453e2c6858f0ef60e2c3c74ed586563b528a6cdf5031e44cc3278738a18310b43bb4c598ef61e346e3832506ca33947da8c59218236ba8a5c37306e20cc46fd513d9f5a44f472e51499992053460490baa1db053407990ec9b07371c1b84cf1981a372a708ce110eee417482286432225342619a8f8aa043142c7b2c3070ef1450e0a991430291441607890eea207440c8828f649e8b440c8828f44a12f425c8108d089df3408484b8ef89af735ec6784f4f9af63d3a674d02119d135be8108d6e9d6f408475b4f49a042425c7a44c6fa04231ba68dcd1b1b053d9e8108f669ea344147a84d7da12e35f27a5d1031e953bee8818efa9ed744147b54effa20a3bfa8a3d0971301451684b89829a3b34744cc4f21853a3c848a0514398c2304c672514185420a7c39c513f9d461e3a89ecc7f1986338a89dc5490ee942ee85d8370a27315043ba5137850a3fea89ac6990d360522899c6d107061e32898c00d0f2144be2a78774a25b34b40378fd909161dd262cc77b072231646a5512b8ef21a0c1ff8fa2a1a31e142d790d0a25305240a88be1182e1e42893c5990b1e3ee2892c7771e223f62891c5e70bd20dc2695c04d1a55448678481f31f06374c88fc75f0f1d44760b5911b84be441a824c7770af6412288cc4d909aa1e4a88bc5550ee9417e3c283fd20bd372e6338dcaa22b0df40ca51138eee3eac4058faca2231df47f188191fc9443e6908413029144361a782f506ed405e3bf8fb7032e3c2480b510b8b623e4a706c0db01d233926c7c5ab1f09383e7078d8f213e3832884cc0919c9441e18383709ae318fc387873c9a3307247404d259a5a14d48494c9182f632443be4d7b9a3a35ec4cf899d1a4a26243e8898a9a37408468d8929124e34646b8509f95de427c5785105966a3ff459b5103971a371c5c54d1d9a3a425e4bb80f512f140863ba886910ce408420087789a4b265c6924d719ece35c2819d033212e1e12660ccc119c540a61c29028a20338ac75a50ff99023e9287ecfd50f5a351287dc7e31f6943e627c8c8c9ae7239c61188e89de3059c7784e7b895639ec6b950f7953e089455050f598ca3392799cf330ef943060c290c0a1e7205c39f50f180f601fc67050c186fe061c0c18e5b1bd2065c3be870921813a96752878ea05303b41819028a1df01bc0c750d797e6393a808c0e120213bc63ba8ef103b23ecc0ec90d90a9e1de2778cef10eea076435286a10f0e435c7d990ef060e097c1b850ef8a9e1de286bc77503b2438c3c64ef183b208743ba833d1de2076486b9090a1db0384846cec9211a0dd2778c7751de21e32875cbd70f2143a6182826506e1439e1e58e4ca1cb18ac3128fdf060a1e1286bc1d90a9e14f43bc877b01ca0c1c0f781f102923f541b88377008a00fc08290d6a1c7154c7d950e18d523ad286fcfe3190a3f3a86ecc83190e37e2809c7850bca404a86dc77d1b9e3f3a86cc0e51e6d435e60e8790991f03748084dbb8d3e1a3c6dd8f090d1e323a86acf090d1a323a869c0e1032d3c2673e8f08a1a30ff47c950cf84461e1273bc78f0efa3f8c6fc8dcf0d6239da84ac301212943361a18e3ca197320c6da50c986020be46d550c781e6) (ReplayFast.packedGroup 6 0xdfc1be913303c207443bb877d0c8e414461f8e9321061e3c6ef8e5b0d361a5c1028fbf0f0e372c1ae8c01a0ee053a7dcc77f1c623ee47d981dd1f061ddc323873ea1c7438c2a981d70efd3166072877897eb2fd43ba4c29a2660ef472d87409ca71dd45fa877a987f0dc41df8c3e97eb42b46ea82c70a7a2fd261fcdc721052fd63bf81d71f65406e85682c70ee21dfc0b681d71f6542b616390ad0ee21dfc0b381d71f65351e6e38d46a15b42b43ba4e9ba09a065a856d0ad0f1a0b1c74d85550ef205840eb90e29d37154c3bf50ad8eea42b474d877f092a3fa429e8e7d0ef61e3c10085990ef93a6e856877507060b1c1be81d71d36191c821877b0a7a40f274dc1d706fa1dd4140878507063ff416382c10eee3a6c77887731b5e1ce41fc8f830cbe18e43208e790ef63a7c6968fa4a15b0b1c85681d702ce0872856c77507060e8413e8c2b058e0ae43bf8ff5092a1de47f4853d0ef60df41bf90ad1b32377c72d8e8320361cfc6a58bf50c8e19140c2817f19c21ddc3c38c3f1ca542b61bf837d0ef61de43bf838307420b1c160858f1d1e40ac3be8e83215a396c1dd873f1b36191c61450ad8efa07448564d378f1e39f46cc50658ef244cc1be85811bba1e1c1d083a706fe0e9416382c1058a1dec88d906506e631f46e3818d01ba060c0c4903b1e7a3a0c6e68d3718b20d4c7168bd50eee38ec6009074a0cb41943bc4fe58a7a1dfa730c2810f094196899837d06fe34442c08c7d1bba1e1a632cfb5033a064287cc04d029d33165018c911409406e80d877a988b311417e914a9bdb0d1c6f650bb81da03746fd8ef31bdb0c946f6509f958642ac7ba502d83a640b26c8c2af0f21459e8b38ec105960b3c1538d9aa1af2fdc86b4f2b87fe3caa807c06f0ee610448074c7d864a446a63dcc7b18f934560448d149b27364c7a88b151e86364484f8ade9d371ddc0f08e9a986f06543e08190a00b0ab4154900519ea3382750c77703a63a82711c77d0e123f3a7f0c7730f0a365c7f0822307f63afa69ccd390f0944de3c691371fbd39de19c8db8a2db45b43c64d25a26634925f9cbf319c1309661287650f1d451e0b08fb29ae71ddc24785831ae539a63b19072985f3f7c6178fb49ae7191c7d65107a20e169c0eb8e009be33d9c6b78df11ae53376487890d19ba39a43be4df1921e37c44864d819b02451a859c2f32165441e8be91070f1e07cc3bd85410ee9439e8738378a20f441c34c86a1102e1a948be87290f0e1d8488e825f0eea15243fd85410ef6079c3be8e770196083c062820b204e388c1b887730f0a34ec61b90bb009a03c40aa4d3b8c3618842269124986f1dd440b90270ee61dec350878704be1a940b880e3032a065c1c083a5073e34b461b8fad1f4a13ec27a8c231a7638b273bc5a702ce075c7d9515585f60dfc7da510d9f26417c6a0c2290ee53d2e4da84dd13653d4658b8f511ed63d2a61bc787052230dc1694ee58862338a83cc3d10599441e3c6917d0aaa1dd28bec6990d4a1de48be91070f1a41e43ae876b0f1e1e343bc8ee503ae45ca772c77b0a861dd283cc6990d4a1de48be91070f1a05ac350878720f21e14772917f8c5a1dd2772cee50ef21a640b5917d0d4a0dc417e8ec30d421e1c83c87851bda3b248bf91070f1a205c34f868f20f63f443bd8d41221a1df48aa8f091f06082c0f98e770f1e38ac36d86d91d2e339c6e78cc519ee43e486f8fcf19ca338c6488c65018a1ddc326905120ca39828aac16b220e1e341b88ec320f63f446d9910d0efa0bf46f6915522d63edc3bb81db230a1e3c36d86d90e1241446738dcf0c9a18fc6718f111fc946163bd834723094556883878d0aa61dd2886c77b1e46154c3ba4d419a821dd2832c0eb1d220f040ca4ee58d3245f435287791bda05ac1b882fd1d921a3c34f8ee5220e1e34832878f0db2339c67b8ce518ca1b743bd86db0d421e1c83c878522fe44348aa8ef121e645a60e49168a1e71ddc3c786a10f0e1a9440b869f0efa1c2473b90f91e22116c32690f31cc20a6c748510d8ef23b9434c86a522fa441c37b878ca0cb3b946d987790d3205ac8be86a506e20bf46f691070f1a0d1c6fd8cf720ca1b843bd81f31d0605c46a54ee58ef21a640b5917d0d4a0dc4761917f220e1e347e888090ee945fe8bf8ee50d321de4352917d220e1e34886877702d60dc417e8ded0d9a1c7440b869f22023f2c8938dfb02e205dc888877aa24f1e3c36e877b02de1df478891269f973f2c3c78e2b1d6a3c247478fb89f971e346fd81710eea150c3bd5101a2fe3b943bc869902d645f4352837105fa37b4883878d0e3a1a7c8808dfb02e21dd42a1877aa2031e343c786db22024556784859f1f7145fe77286990ef21a948be91070f1a1b3c8bf910d0eee05ac1b882fd0d4237b436686d10e621c7440b869f22aa1dcc3ba902709123ee437985430ef607cc71c8e2b0f1d449e8938e76a2ab1ddc075819503220724696807500da1df43ba915519c233ec8928f1109123f2c7dc84ed1e123f8a8aac787186e4552772c6990ef21a948be91070f1a1b3c886877702d60dc417e8ded0d9a1b4439886a10f0e205c77280c901861dd4813877301d63a640ca8191039234b403a806d0efa3eb48928d2119f633841488f9d1cbe319460f823b0026400c6a24e998d321a943bc917d220e)) (q (ReplayFast.packedGroup 6 0x45e63c7876122f135be68d89a91a3a35bc6bb90f71326269c4e18d8d192e28847b091d523be287c7b18f5b1a1e42a47a48ef91b12479450e8f731eba34347548abf15a23c0c68591e3157a2b345748f55234a3d3c7af8d051eda3d5c7828f711ed247046838c2715ca3d0c8a28f6b16c63bec5b08eff23c2382c7ba8cc515662ac4117910299e7341c5678c2715d233cc6c951ef860a1e32762c3391f1542ae6868ea89cef097c73b4d91856236428e0d1c11a0e42ac5678ec4a3db19148d15103936a26cc098910297b31de45ec87729b0f361c8f251eb8ec61c248d651e987423efa8f3c38b1c993ba6015811e97f302145fc50979a16478a881c12f0f213606161837297b300ac5ec4d4f86ae09641b94bd99a8a2f646a74f6f9ad2361c8f28a1d1ee63d746868ea91ea2478c6858f031ede291c7b890311c2f385c782509f82ce360a783cf070f1933663c682811ac143863c790db0dce4382668ccd119b23e52613cc27213d43de87b8d80a383309c8e09102998b331487b8c27212d3be687b8ef89e9343dc7a44c6fa1ee31ba6bad0f71ae93dd66138f749a0f309c6834d05984e3412782ccc51e093d3e7a78cc51dd147966628a0ca3c7309c55451e1a3822c4a68ecd1d138d477e6628a0e992f33145084ea9984e2aaa854cc27155945168e08b14a34b470458b4d1b9a362652762cae91d8943ee87d8f2ea3a71e3c04391d29e8b12c42538ce69c33162c70c4f51a3822afc55e8ad315ce3d546798f511e8a2c5485591a49bdb097c6f64f4b860e05ac1bb4d7b8716352a762cac91b2747046c9518783c203948c34e0f85023ff47cb4e0b9c16383a6c9cae51b2535c62bd8d709e9f34747a78ec50efa35ec7a589ca9d8b34748188f4e9a3b346c68e89951d8a1dec8a2901d13393b1668d8d1d132a4514762899e984f309c3c290a91d521e1a7a7c9c51e9d324e6498c971d1147763b983f90b6e3afa70dcfd31bae4252796c6fd1e5a3cba776ceed1c35476e2668f891fa547663ba80c50a9e1dfa846c25304c21e42604c149029a30248464d1b9a3643de4a98dc312a13aa675490f70ee537de0268df6a3af01348a4c33904be45228eacd8b206226f26c7ce711b1e338a8e9c08d1d1633841c48d98a3a303840798ce51bf60bcc1bb51cf829a31ac70651cd809a05528d8cd2d23613c4e0398f12a3973e74636814e9c8731b47214d418b7235028e4ce8b1f7d46fe0b791bea38f078c75651c586460cbc67251c383ae3ab28c4c7770c9e462280fcc4918863c0477a901f1ea547065888269161d46fe0e88eaca37b1dfc1c5853d0ef546ee7848f831ba146e66d986dd1c9946de6d98dd0a36b44cc1be9082a3673a2c7e151b1885e063a869c17721a543b60eb826902ce0ce48768df6a35f36cc76186f51f6946663bb8fad233238ca8d6c73f10461d028d5cfad195644f2625cc530292312c71e51a988061dd28d3c1d71f65469655c8f43159e2b8a852d0a50efd468e3b88738a3431dfc0ee9090a33f18743ba4f7f8efe059c7d94cef8e9a1d2c6778f7ea33b34842098e1ca3371df483e8fc09b1f37646c751318ee6353c5ec913099bf337c7f551998c963c4261acedf1c9633c461a83de97e742e43c34c35987630d45f951978ef23a0c87e4e7d840239f43bd859b0f1d465681b8ea4a3271de401790749bb7420414e829f1bb61e1a8c8d1910ef14306690805121823eb28c8cf3d1a21463e3b886450e7930e61c5816f187146360ce877aa3171f640c8518988263eb28c3c051199135863c6830f1c99429e2c086990e81460e140878507fe1dd28a3d1470efd37de0b38cc8a2b31e3c6e888271fb544b63bc816b1ef93b4e6408ce29a7f18fc8925003887e1dea60fcdd520423f4a74ccd210ca602947d651119b52054a6d8cdb1053e3eb274bcfed18d6392a855cac521562b0a65bce37196e3a5a81ad0350ef540266ea850d0a221de40289008999b1df4666870d21b53c7e3be870f1e3d449e38f8df89f9707443be51019baa1e3428590211f6a06747ea4f478f1a09f47a34ea19d823a82879c77907f20fec3c29075861e3f4a6e5cda91dbd45ee03a917a9b87370c3ba4bff8efe2ffc8a34dbf83b635ca63fcc3d1f3935ce0b58fb29dc70d143c34efb9df63b8a68ecd1d1359451668e89aa9a37346c8a24bff8eea370e24b8dc30efd458e23a91629a77113c69d50e58c4e43926ddcdbb22f940ae2c9902a9ddf3bbc3bc4bf997f22ffa729ce530eed351e4128d46a2ab45543c651779ff245da8abc1db22ad3ce61ff8774a16b42d43c6503f881640fa6d0c6991b41374e7848dd2a2e745cc3bf516ba2d61dfa814c33f205143f687e877899db03d46764f37876a0f126f7c6970e71427e5648acb213e2b1261fc2b51f7d3ee62c78d369f2b3e546588f92a1c73f0c3ed8fbea0cb0c3c1408fdea03710347d64bf581ce1dca613d0a9184e1e1a729c489085e3eb2856c2c7215a3754729877f03ae3eca729d0ad1ca637545fa901b0a1a142c3ba855320ca1e32816d02d0eed313671e8c4d0291394e3ba90ad1baa394c899901b1ffa0b1c15c82c521c61e3414083a507421e147dc88130ef203941bf8f3f1fa63f546888f89020203ec0828c3f1c2638f46f18de10bd634847df8def1e6e3ce26f7c4950eee37bc6b9864718fe10c46df8660987f) (q (ReplayFast.packedGroup 6 0x1dcc61590e5060e3ed48c6c779060e342c0728163186e34b40c090f3231947b62b7914f1a1946367ea9033231936fe8dd877a985731ec0f28c2b1b7e1dd2615c775092a059c3bf4c97992e1de42aa87749b7f370c24a8fb2992f325c3bf8c7b018a36fa769cdd31da5325e2a98774a07740ec1bb4c7b98f6325c2a987749a4739fc6cf4c97992e1e341838d231b8e325c6158f5d06e247b41628fdea3db325c6918c2b1eba371c3c68c7b06fe47b46c481e101ca384c4098d7e9b13348c27b91ed8f1a0dfc8f68c2b1a46371c64b8d8903c203947ae8e131afe3fd43ba4d898f1a0dfc8f68c2b1a46325c6c48c7b0d421a643c38dc10eea15c429e8e0b1a1a1e3c8a78e7f230947b669180c51de139a668687749857058c64b4d23992e1e34183878d18f6348c3c78c2b1f6a0e2c3bd853d0ee930ae691878f185639a43c68d8918f615c4899837f23da1e1c8f090ad0ee947863c68d8918f615c46148d2323c2370c7348fe9229e0af469b4d23a3c2370c734878d1b1231ec2b8858f0e123fa46d78d230ef614f43ba51e18eea30ac734878d18f6325c8f0853d0ef646d41838d239856325c3c68d8918f615c47da8db307161e3c71b87091a461e1c8c3878d1f6a0e442868dc1069a3cf48808c36a36b362463d8571192e44cc1bf8daf23da1c243c3878f060e42b663d853d0ef6325c8c38ff50a1a37041a78347232130ae7348c970f1a362463d85711baa0c1c6158dc31fd2453c7da90ad1c9930ae6ea877523c3325c3c683071cd2362463d857123c2382c686877b0f1e453c73f91e71f6a30ac8da8c291a6e30b461d81e11b4539a60628c971cd2058407281d91b1231ec2b8878d043a39e403787730eea12548fb877b22ea3e0c8c78daf0e7a45e43c391c305f2386a8fbc53d0ee939a63ba80c5192e39a463d849503b21e34877877323ee36242b8821d1bd20c1c29e877b22ea3e0c8bc4de98ae21cf47c1853d0ef539a63ba91331b1231ec734878f23ee031463d81d91bca14f43bd51f782d6325a63dc77f018a31ea8bcc7751f6a36cc0d08e2122f147d606e8197181e3f5287fcf89206531ee64b877f03b2451a7f6c3f92065325e64b8feca2f319040f98f09237645e463d865d21fd442607a8fa29fdb39b40b3877e9b1336247f6878d0aa61dd27f6c77d03a63fb488491f521b236248fb877b02de37a42d084cb0a1a03948df8eaf1e7e0dfc6148da91dbe36947e04de98efa1dec0b781d3060e03946f48e810eea0dfc2a788071a22341c7ba81270b0230a47f48e7d1dbd47de6c4853d0ee947d60b18fec999b123c2c18fe89b1336247364fe19a5a40ca6c4cfed02d61dfa74bc77b0efa05bc0e980ed1d2d377676186811fbd42966fd837a9fdb1de43ba854f0efa3fb43bd81d30efe03148524efb86fe3f7a7f6c7750a821de284cc1eb1cfa410484c878ea2131df43ba91091fda1dec7918efb0aa61e328b4cc6318be0dda683c77d02de074c0f38d0722d13bee77d8fed0ef61df40e98ddd01da0dfc7404ddd9df60c1c3be81d30eea44247f6877b1e4605bc0728e812266153c7ea8f7d1a222f5c6e28e130b0237746c4878718ba318c1b88edf1f82098c0fe808b18353fb63ba853d1cda44260b18efa98631dec3c683931862393274bc1110ef63a5c6a550ed80a243b274bc77d07260e447438e9722123fb277dcc970efe059c7364ffb98aa3932681cd031ff540ee81d879106a63bea87bcda91d39477e8998ec30df63ed264bc7750a9e1de26bece7f1d4936360b391689a3b34746c64f4d9a3a3d3268dcd1b135131be6378d7c9b1b363464b4f4d9e9a325a6c5cd8b23bd340668091de9af335e487b4eb99d723f82881d1030eed478e8f1877c9d433a843bb50d58d224352777cdd51ddd479e8f3878ca13f1a5c84f516ba2d61dfa796d1331e5946ee0f991ba983f142c60f4ccb99963332879c3f721e535ce6b9877e9b77205c6dd51f384d217ba8f8cdd50a3146968d2877e9f3f3e7c3bb506b8afe41aa686cd0d0efd476e6ea91daa1f743ec3c650e3a1c61e3a6dfcdbf0efd42ce859878ca2af3fe48ab4d938b0637be3278deea2073b0481651e18b1a4782662c0e50efa05bc0ff8e811a9640041bf83b71d054006072877d206e05bc7408edf1a960dfc09390009eeb1df479f8fd51a2237846d48e3d01363f02705c58f23c315c46864eff96a640145aa4efb869633927b5d0810e8541c6757906b20e21df28a2c5410ef53d0e65f91589ddf139c0968150a153339419681549a1f343c8544e1b80a205241a19142a06740cc3ba4dd79bae386c84a8eee984f11046714d07812e3a5a782c06f01d63c1275bc8ff1d6d470606e8177032d416e82d87729e0b074c7535085a10a338c473844511d13bb62c98eed0ef5418e831878c9ddb0e44083902a9d3f3a7c7764f578e0a1a343a151a590263fa27aac57123d53e7e7d087b11f3d478e6d48ce5076e3b7a685c1e121253aa62bc87090e8934364038fe89cf307848498e7922b535de6bb90f69f7b3ef43fb8f96a0d715c4757877c98f71e3c63d906a9ebb078486c51119c1a44428f2ccbb0eb536266e083770f0e371c8f64ef99b523fb27a4cedb1fa935d66ba8d7c9caf1c3472b516b82c245aa86bc7070e7d30ee61d90d719c130ae7da8c2b1c99475619683431a21472e3c3832d2395) (ReplayFast.packedGroup 6 0xdfc89990ef198a37547ae850d0b02142c6ed8eb30efa1dd46ee8e8720e606140c68fc11faa3714741853d0ef541ce8778d030f1a0c1c7ae85812266376c6ee8eb30efa0df41c090731afa40b26eecddd0f1941ce681878d060e3d74662850d1ced3ace6628eb31eb9452e12f914b1b0641cc3c74eb39a061e3487785812266376c75987850a1614346ea830706fa0dfc07284f709e639dc60f908320e61e1c7c4878f201e47d471d8e1e9ebb33146ea8d030f1a0c1c877918701ca1e1c3ba8f5d0efa440c037877321e642dc75987850a7a01bc3b98d2d0efa03946ea8f331c2e36942638e25200e3e9a85bc06b1a061e341bf8293216e366c72651039a061e341bf80e50efa362418391870f0e1dd475791030ef6160c8a68ef11fc936266238d889ebb340c3c68307198a37548c387870eea03941be837f226643bc7aa878f22ca3d747098f2100d601bc75191671d821dcc1688ffd074240647df84cf06ce35fa790ccc51baa340c3c691870f0e0df48998f5501ca1dd41c0837f032e3bcc29e877a9de71e3c80881731de53d763c785712266340c3c690ef1eba3c8475191e89afb38643c351ed8b02382c7f491ed1af947a616782d106d247a26eec27d1c9a30cc1684cc5998a14f43ba50b780d6340c3c68ec101460e3c87b51038f1a0e041bf819721a605e4672910304fa42da662ccc50efa37740b180e51a061e34183838106fe1dec79991d31b1a3a9c0b78e7f03fa1dd4035908b1a1a3794726858104fa384c79d8da51d423a0c7e08045023e38b409e812117aa40ea662ccc50a7a1dd2662cd030f1a0c1c6ee8e770f0e0df48998f55198a1e3a6eec16321b237743ba8f130a7a30c2789cddd0eea3c4c29e877a9e27058c8c387870efa0394681878d060e0e041bf90ef1e263c140b78eaf21163acc3b98f751c9a1e143418ffd0bce43426eec16321b2340c3c6837d22661dd42b887410e121e3c29e8cc4a0cb41943c64e618d0639846ee514f8ae2340c3c68d0d1c16453c89f8fb89f3f14f43ba4e17830a1df43bc80e51a061e341bf877b1e663cfc6d28e169ebb340c3c6837d226614443bc8dd50a1a3d742b887410e121e3c79080e507020dfc0cb8f9f1b261e1c8048fe11c360cb45fb82f9070e40548e44c319a061e341be858122661dec7998e7f20de3432799c77d1a061e341c0837f0ef605bc8458f331dbe352c6188c531b513e7e681878d06fa44cc2b887410e121e3c1c0837f032e3e7c5fb91411d160e941d09180a3a71df40b78d030f1a1e3c0ff91d31c95422e3be8391072636a48454dcb9dda372a6f2cd030f1a0dfc04f85831df23432662c0e50ef6340c3c68381071633142b88de51cd23a8c8348e8a9cd33ee47344de582c23792789cd030f1a44cc1498f210ae241ac3be806b030a3c4c04e8d9b07263f047268127024242526c7cce30862363a779ce8b1bf6438a5f3c03f02a62f9c7cc4eab9d561de28c0cf3d1f7d31163bd8c451bda3a0c8c08ef2a03f407c6ca4f019e023652637c37318de0dc26c4c3271b553aae76d8eaa9c2f36a47e04dd18e12163c6e84c6f866637ea7b8cf7118de385a7f0c29d00a202ca681cd030efe059c7364d038aa61dd26e6c62d0f093be63be8e7f1dda3be279ecde3202934a66e386971c2635fa8a0c381226643bc2b891411b5e0b443848d289c77051c19c90551c7543ae61485710efa160c0de8fa098333f547e98c1921d541fe2a9877ea1df43bc3b88e6d0fae41fa701c77301d63f4a83fd07f21de1dc43bf81d90ec21e3c70181f30ef615043ba507fa1de1da43c687710efe07643b687610f1e1de47a5917320fe0c1c0b5834f068e1dec1e58fb31e7a373472691551b863e246818fe1202943be8778d8918f637542858e6c98f731ec19b8c7b03ca325c3c6837d0eea45ac78a877b201a441463d81e5192e1e341be83c51e2e1dd4617916b1e2a1dec03580731cf633841c9827d1e5d39ee1da900a9e2f30bc63d8c970f1a0df40f28f171cf60bcc8e24e7b8eea31ec64b878d06fa079478b8193220a43bc6c48e7b185e3b0c8b583c51fea43ec797878507fe423c805877b076a05cc6cd4ff5a1de1dd463d81e5192e1e341be8ff50326153c2a0877b0336031469e5105853e31ea6c4cd8918f6325c3c6837d21de30bc0f291050ee61dd48728ec3066e0fdc87d8f2f0f0a340c809854f0f0e1dfc0288c3721da44326c4cc970f1a43bc6c4807300d61dd479b8ce107263c6a79bcc7b192e1e341be90ef185e079488287730eea439479b900b201a4512872c78d21ca478282fc8130efd478615287871d860c148094d8998f6325c3c6837d03ca44143b98c2f1d8645ac8778d890eea3c542a7877b0efe478468187e30f0a404c19b878700a230dc82f90ed8bd643b261bc2c51cbd478663d81e5192e1e341be81931e5e066c7004d89853e31ea617cc7b192e1e341be829f185e3ed487781e51b1201cc035877519c215043bd8391201a3cdc67280f323c230da79bc32b1e6d478664b878d18f60df47da90ef0eea15043bd81e50a9e066c7004d8998f6325c3c6837d03ca064c7ef8fb521de1dd42a0854f0ef6066c1638d3ca2d7325c3c6830721de31ec64b878d06fa3ed43ba85410a9e1dec3bf91c3033645aa615cc5b07223884819877aa1df1dd463d81e5192e1e341be877921de))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0a691cd010eee160c3b781d10efa31f43c78c2903ae38247a8837f1a461dd48ded1bd0aa63932691c78f07421dd46868dfb1a4538267a88189031634043bb858307020dfc76183a5073e313c7048e7f1aca1e3c67987710ede0c1c182900b05e61de46358fbf1d1633d46358fbf180a31843c2878f035e305c0998137025a04ac75283751e7241e4134825f0f0e35447ca8f690eea18847c94d518b5e16c46a84f698efa3c44671870f1fc533ce704820d1cfe33cc68087770b06469418387789acb38241068e7f19e634043bb85830ec646941838778995f32bc659875a9c130dfc7a88c4f073e0e940bf837d226638246cf900b1aca30547b48e4f17b631b463087631a021ddc0e8813702561df47aa90510f0e42043238f9d211a300c5fd82d09ed314ec18387789acb0e7c0bf8d4b0a760c1c3bc4e0998d6402a679cd010eee12243ba4f51981a04cc7a850799e061e44133907906e93d467a88cf30a9e1dd2851d0810c9e1e1c12f90a31c120b4a679c3070ef1339e22a846d1ce23e9272bc77d22660df472b87850e1231f48288fe30d221aec362864d19ce3c4437385c10eb632bc7cb4f5183123f542a78774a12f34043bb85830ede37ba781c25906ae0dd27b3d0810c8e193c1688f670f0d3dce2a787749b0f153c3ba4d7990363fa28d9c77d0b1e1df468087770b061d8c82887091fd211a47f14d7b9af61dea742cdd50a1640847ea50378efa1e3c6d490371d0a37ec8d94bf39b8e1a6434b8bf29d6f01343b9848921813d9e158908ca1eb44cc6b54ec99d9243d41ba4cb9995e32e47d24d4d8a3a1dec0f98d4c9f8f147c7e34f599e0e1e12855ce7f03e634326f3c12502a53ac675887729db33b643bc4d019a1615143ba5169871645548b44e159cee1de27a6cd1b1e9a28847b08e151a1e3d3c7af8d051382340450f8f631bce42ac55f8f591ece3adc6bc8993134e26f46c38a1d1ee63c0c84b8abd1ea22b4c6798d651ed242147b851f18ef2058c7a48c1906660dda64ccc99133e272c8f88f6f0a3634bc5d78f011dea1e3c3c2816317363d4c80f8b93215e383466783331bfa476c7f89123221547ce75e8e4c9897312c7e950f782920ccc87b4c77861e1e128c9c77901ce464a6acd1330d9e3f7a625cc4b1a893ef67de87849ad742041e087389e933d243bc4ef782c63bda685cd0b0efe0764062903c9adb35b46b58d5918ee47ca63ec7090af636ba685c1e11a1545a63c6838b22d21de43c68d1118fa1e1c7aa878f068e461c8714d0b8eea342c2a787789a17342c68183070f19312e0898c4a9a171dd4685854f0ef1342e07287750a9e342c681878d1f6a44dc751806f0ee61dd4403918c9a171dd42a78d0a98c744cc72d91ad18521e1c6d0c25f1b05342e3ba853d0ef61de4681878d06fa0dfc8998d0b1cb63684835816322d345a46884da18eea14f43bd87791a061e341bf8d0b02c637846884ea39d461dd4849854f0ef141ae3b790a69d473a8c83587790a9e1dd2835cd03060e1e32751c7751d4603942a787789d471dd42a787750ef23a8c835853d0ef53a8e3bc8d030f1a0df41bf91331a16396c7518da11cee058c3c391f518c646b462f876319ca376c3c74da19a061e340cb838106fe342c72d8ea30eea1f2c062876f1b5e3a4c6d090d90d22375409a8e970a7a382c6ce877b0f1e413c8b28d1508e23e62751cea3212644bc3bc4ea39d46153c3ba4ea38ef203943bc8ea31a163dac41087630f1e340c3c68779060e0df472d837f226643bc0b18e7723ea3f547be8c6318de353c3c38bed1b8e317c39d90810c9e38ec5f38fa117f23b6a7b5cd030f1a065c3bc8ea3060e0df41bf8d0b1ed6371c0b18c6386ee318c80a4ea39a16340c3c6837d0ede03940b1819721b23daa875cfdf18a23cba7b5ce5b22663dac8754ea58f1e37ec6728ea51f7e0c9c7044d0b9a16153c3ba4ef3864e402a8e4c78f02e605c48e44d0b9a161d8c3c78d030f1a1de418387751de63ed41c5853d0ef53bce6858d030ec61e34779818d06fe1dd43bc878f060e3a8c29e877b21c60d1c0b18d109de71de47799092998b1e343bc83070f1e058c8fa8dfb06ee0c9c6728387230e3efa8e4cdfb23913bce681878d07020dfc68587790ec603940cb8ef30ef614f43ba4d0b9a061e346858307225e1de2685cd0b198a44bc03787730eea340c3c68fdf1ffa3ed4403918ca3b3066c3bd4d0b998a342c8978778998b33143bc854f0ee9461e72682b506e53316681878d06fe0c1c6628dc3018a1dd48c3858123b2323c0c2818d012e453c7258fc11cfe3fa429e8dd50a1a1dec6e28d10a29f0634681878d060e0df41bf91330a7a453c3bd8dd50a1a34446248c7d0f0e3d543c78ea31bf60e2c7df4c8f998a461c06287751a06323c3be877501ca14f485e4e978efa1dd40628dc31a061e346ea8fe90a7a39fc3bd8e971d4d323e6e1878d060e0df41bf91330a7a1dec64791ed1baa14348a587871eaa1e3c6fd8d8123cd461e6628775018a370c681878d060e03940b191870f0e3d740508149064e3ee429e854f1c2d3ee6681878d06fa0dfc89985710a7a3d543bd878f071634447518fb923493d760b191870f0e03943ba8d030f1a0df41c0837f2266065c7ae877d1d5e3e7c3bd4ddb98de0b0c8594f5d8a7a3d54779877a998b340c3c683070702) (ReplayFast.packedGroup 6 0x3fa46ea911b226a1aec690804d196e411a835cd87060e41ac3be837d226640dc84b8787234a1df46c380e523a21e3c8f590f51a021ddc2c1838106fe37546bc8fe90ef639fc7768ef91b523b7c72d8c291d26371c3268deb20fa348472e8d2d0a623a9a8d2cd8720d603948e8878f23d643d468087770b060dfc7638da91dda469479f915f0ef540de3be8d8723a21e3c8f590f506fa34043bb858306fe44cc0b18c63206e469473f8dcaa0d7361c1be8d010eee44cc70c878720d60c1c73b506ba2660df468087771b0e47443c791eb21ea160c1bf850d20d63fa472d87091cfe3bb47478edf1b521df26c3cd870ef1382687a837d1a021ddc2c1837f226638228afc53d0ee947468e8877906fa34043bb858323d6457c6bc8dd521ea0dfc89983071c121e1c12f90a71e823b448ca8cf1218e3f52853d13306fa0dfc68087770b0643d48e88e0906721e1a8cac25f06f540de3bc911b1c121e1a8e8cd010eee160c8f5915f1af2375487a838106fe469428585111cfe164c2c6877d23a240dc1c39194a3a30df41bf8c29076e318c6e391d105e636aa8afd1eb21ea0df468087770b060e041bf91330ef60e2c8af90a7186a375465a877901ca3cfc81590711af607fc3be870920a2348c7aa8f670c9a191c6e387872146052402686bb1d9e1b04362877321be32bc7b4507181ca34043bb8583226606140c38c9102de05c48388e2319ca371c7774d7b8ef60e2c8998e4f1af62f6c74180fb020231346f08de323c60f7c7aa82b1055e41dc3c3502b9cfe3a3c2c7902b01f6478a61ac77b1a021ddc2c18fe91cfe3a3c2c7902b1c9e1df461a83b71d061dd42a78778a14f429c82f8778a14f44cc1be8d010eee38643c3915f0ef60e2c8f5858306fe429c7f48dd50a1a408462283d31b81429e68087771c321e1c3a4902b214e37b2622cdd50a1a097c6224d9f9d0633c46358d9ea2bf1dec8f590f506fa34043bb858306fe44cc8af8e7f1fd246946ea87791c121e1c12f91d51f96143485d8e84a3ab1de418380e523aa3b647638c6706f538263278e191c121ce26d0cdd5235a1d043c386c71b41457e3bd838b07020dfc8af8d7b17de37cc07d8cb50ef12fbe1bf83810ef60e2c8af8e4f1d162fbc3ba837f07020e2c8af90f50a9e15147328778a2bf05c48af51eb9a021ddc24487749c131de418380e502c634a2767c4e51baa371c34885111b3a3b3c3bc50f5a1ea0e9c1d2837d0eea44cc7048787212e47ac3c7818903a21df429e877b0a9e0df4899877902c645a2812c777081a409287ac77523d61e3c87a81d7237943d6183854f0ef132963bb8ca1194a10a48924db9860e36e2704ce090a7a1dd288dc339223538268f5878f1c1206241be8d010eee160c899877b21ea39fc10681ff0efa3d44323877122ee468c3878d010eee123c2c18771234a1de46e38ccd1baa191c88d86990a2e142436086c5029e43e47b38d210ee61e1485f8faf1c2239047394f518eea47ac3c7877b071605fc7a88e2d21ea083473f8e0903120dfc6868fcb1baa34043bb858304be0ce40a78eb7214614443bc80fb060e4292851cec5074a428a686cd010eee160c686876f0a9e46127a8d1eb0f1e34043bb877b21ea08340c48583033e3d4474290ab0ede3d927a8d0f5041a1dec8f5878f1a021ddc2c18f511eca1dbc855d0ab0ee93d9619c8f65074a32d470a4f6584be39fc68087770b061dd4686876b0a9e3d948734f51a3d61e3c3bd90f5040a080c7048189070237547a88ec504be0ce41d28e6b1e0643c46004f519baa43d43bd819f031214443bc83071fa93f2e286850b230b37b43bc50f584be05fc8f5878f0ef60e2c6a5837f20be1de474190f5230a0c940b1837aa0bf153c3ba4ded9bda3a0a65ac54f0ee943d618387790a9e1dd28f5d1eb1a4607443be51eba3d643d42c781d10ef947ae899837d23d61e1c6e38cb51baa075c88d905f0ef147ae68087770b0647ac7e550f58ec634043bb858303ae34343ba4cb586fa1d8c70481891a021ddc89990970f0e32d487a870920a2348c85381d70eea371c384858f0ec634043bb84891c16375435d814f21f232dc69090490ee543d60e8877ca3cb102c2168e5c996b32d40e8877c996b44cc1be90970f0e1d8c70481891a021ddc2c1858f0e12414469190a703ae32d46868774996b34043bb8dc70e12163c3b18dd50a221b0435d86c5029e43e469087731ece32bc82484890ee932be6578fbd196a47927b3c779061e3d9a739c7851ce63ef2704c18906fa34043bb858306fe44cc70481d103ae04cc3be90f51ea21d8c7aa858f0e1241443c3864d1d8a1a446ce8fff2366437c7f185110a2e142436086bb0d8a3da43bc8fd31f1232dc7b387851cae39cc2918e0f1f2e1dec38091e69ea30dfc704813303123d446788f731fa93d461bf837d1ea2382409981390f1e387c8999097182a1e1a7b3c2810eea14f42a991e70ef5305612f837aa1eb07443be8139026638247a8837f21ea348c70f878e9a4734043bb876318f943d60e8877d026e04cc09d8e091ea206241be8d010eee160c1bf91330ede425c614873921ea31f469185111faa33c460a83a11f7e1dd415a91cb0a7a3b643bd4c159faa3f4c5eb837f19e2305468087770f1e3d9c6728ed9070e1dec29f8e4c9ecf1e3c3c3812b23963d9c84682bb17fa)) (q (ReplayFast.packedGroup 6 0x11827bccf791b0a354c62b8d96a3af1e348eb87871b1e1e141408265060a3fec8698e35218940c67808baf1dea030c0648dc30f1a1df47fc90310ee643dc6fe8f90a1ef3fe43b98de70eea030c064877b1b1243dc3c682f31c3e3d2412c835106e5387e2a08774a1ef36243b9878d0ef643dc67290d3002215048964dfd86fe0bec1998dfd002a063a818cb9b11fe1dd43c68a270ef628543bb877d206229244e5842d21e640fc8198fab1ffa387c3bc899f1dce0c1c8b6878715de3f547098e4d07020dfc76b8c5b20b2381c83e8ce51d1243dc67b91c1182232146ad80171ac614ac7a68be51ea62e545c990af0d5e1acc1ad85bb23e23f246758be3198e357270fc5410ee940466b38cd30efa3c8c3bd80e522721de26f3c03d1bcd32663ba8d6719a61df479185430ef5334e2bd857523853b862c58587238536863bf8ff91e123eda7b6c5530efd343e3bf81f31f6d3d6e2aa87749ec7076c88a4d058a861dd2865cfb70332065266fccdf1bf141767c48ec309a23f4a6ecc63d0ee6376482e90ca9ebf154c68d4fd798223f5a74ac7751a023a5283ed07d121d3d862a38d1aa3971de48e58e831a893d3e690840b0291362e3a0880d0e8535a63239042a1af18fc86b505b8ee6129c82d4eff8faa053a703ce071dfe1e3a68ec7131bf1346e729878c9ba30a541e24e379ca61e342a987749d37342c3bb8d2d08da3a6a7e3c77d1f8e449431f8ce29f8f1df486e8c811e223f1a6bad10f17eb10345fa4ce98efe075c0b08fb69aef0a8c6704cdd99220652861cce122f605f48614d679a02160c3bb4cc981e201346644ee588523b9269fcc9f1a7d35c66b887411ace1cf26f8cd872279462e8c5818e98cb075c8d84e9d8eee462432790871d3941f683e890c9dd70bec6c4900aa3b70e2c7da4e539ca603943bc854f0ee9382e3d48192a387342c3bb501d83a236a4763501b8eee193c80d4ee7860e39da729c7750aa6394c773878f0a7a153c2a2901d2385432e8658e5ca3871d8c3bd87790eea3e2c8e18e0b237e1df28e1cfb50ef61de40b58fd5033a470a80ecee70f1e1d8c68087770b06394c3ba854f0ef214f43bd901d1452267c49385530a8a201c47f8f8b1baa16742d191db1faa3cfc53f80fb1dd63d1c83291371fbe3ed4632827f1b6606740d18d2d1be233744738d7719d2264c6ba89a7237e1df471b8dd119721e3c3848ac3133e1de480e8d1b138634746b48d8b144628547a78f611ebe341450f8f631eb6343c7b68dd50eee3b1462a91c70f0e2bbc15a82c5177236848c48ee123322d4c5af8cd30812176c56d8c989dd71de43c787631f1646fc3be87090d7e3baa729c7750a9e0c1c3bc4ee78eea14f43bd854f0ef2154c7c583071dcd43d62d5919a98df1e1c3278fac9f173e2c18387790a9e1dd27c5c7751f16153c0b187789b0f1ddc32684311f593e2e7c58d870ec61e3c3b58c6f1c9a0e2c3bd853d0ee931be6c3876f1a021ddc63790f50c9e3b143c350f58ef60df468087771b0e1dd424483a10ede1d8c3c790f50b060e041bf91331f5a394c696842d0ee640440788e1f032e371c8b091c89f17361c3b787630f1e43d4680877706fe3e2c60684130f0e0c946378d870eea1d8c3c7876f1b820d3c1bf877b0a9e4642637c53d0ee930361bf837d1a021ddc87a8d870ede1d8c3c78f8b1b8e34843b585832266452419387870c9e1cec72d8c0d18de37ec67290b3070e30fa606cd871a021ddc87a876f1a4245243c3840d0ee603c40a98c0d196a3f527c5ce1f1f161e1c070910e9b0f1dd46c383070a9e1de26c3cd871ef61dd4631821323a20dfc29e85530a9e1dec7268e0907221e1c8c883251f15318e6c38f7b0422084c8e8837d1a021ddc2c183a507420adc1618c630eea36646c18d230a9e40043bc4f7b9b0e474487a8d010eee160c7bd83a5212e193c3c3825f0eea447410e8d831b5e3e0c29e877aa23b1dd46c3816b0a9e1de284bcf7b074a361c8e8837d1a021ddc2c191330e72425c3c381671b8e3e2a84bc37d1a021ddc8998d8721ea059c704821d208614ec3bd4f7b86fa34043bb858323a23dec89987391b8e361c3ba90970f0e44742a78778a12f1dd42a78e089ef74204323864f1ef61e1a8e8cd870b4a47443bc854f0ee947463ba853d21ea0df48e886992266425c3c38d8702c203947638dc721721dcc6998d210d2241ac68087770b060dfc3bd87751d6e10b4879854f0aa618fc3918e5d1e7e36a47ff877d0d721adc8248cb9197a0c3c1408cd923ce46da65ec4550eea1e146738e71197a3ef27ffc37f1b521df43bd80e51b0e0df40b090f51a021ddc2c1872320923ffc65b8c91071607cc6a58d7b1b3d47463ba853d1b0e47443ba8d6b056e0844109854f0aa630e41838e4c98731dec68087770b0636bc61490f506fe0e7c1c5839118721e3c8c887090efa049c76f51d19b0e34043bb85831b5e43d48e8816b043947463ba8f830a7a1dea6b5cd871a021ddc2c18daf0eea35ac7c1853d0ef535ae1be8d010eee160c8ad8647226635ac84b878723a2097c16951d18eea34043bb85831b5e30a41d08d990e12400668087770b0630a487a853d0ef61514800506b8b3e361e6c3906b0efa05bc3bd853d0ee9361e6c380e523a21e3c8f590f506fa34043bb858322661c248288d231eaa163c326863f0f0e) (q (ReplayFast.packedGroup 6 0x43340a44eff9dfe0522756cfd318a6351264cc1d119323b843bd877902de3ab2701ce030ef145464018d0b0eee34b42169150a38715cc2bb91c2a35315043ba4c798d3231ce3b391a119cd31de63b878ca1bf057c0fb8fb6a32f07e406191969fdb10b47f650539b5e20946c451cb8efe058473ac1df1f6d391e7af8774a0ab371c19c905519cd39863408e610f19465e71b8fb09b6342046d8509ba2f6426a814cf8b1e51445676387869c6305847185075a0ea1de2628cc510ee93f1e7e38776998711a46614daf9ace1cea736cd670e8136266b3873e99cf359c39c4c2b9ace1cf2628cc5118553f1e6b38fc69987330c6734e9d9ace3a726f8cd671be1312e6258778a3eb47d43bc51dba3b61e3286bcd6721ad310e6218d889baf375c3bc50d59ace4352844cd672111361e6b38d86a037359c80d51899ace4622665cd6719953c7e6b38f1e9c47359c7114dbba20e36ea808cd670e8930a66b38c28993314fc68d4ee18aa2346a8d0c1d723423b843ba8dc3193236843b38d671c6e150c2aa8fb70ef61de47c1874120221e1473686f91b5e46ec07291149cdb1d9c6b38f830e821de48d0864d0c7e193c73680e50f0e1de481481f30f1e079c784877521023a6c8cb83291c8e374c73a905d1f49391e3c3825b0efa1de46718f11190239747d28d211c8e3e248e550119c6e3edc8d08ee10eea150c3bd81f30f1e079c3be8f831e1215543bc8dc31932193431f8e6d0ece359c33f901120c6414c7e88ce31dca3c4464090df1cba3e946398d2118f20fe41fa91a919de1dcc0758c4b1b9e13a42718fbb0b8e1b22808ce371f6e468477087750a861dec3b38d671f061d042aa87791b86368437c8daf2376039488acfb703ce1df47c18f090ef219346b38e9b222a432c8448d451e223e2465c4ee183ae38dc7d94e0387f246a47014c9990121dd26d0c54d0ee939b668080c51cda07647d94e6d82c2342c2a58778a3431ddc68091a102c239b28d0c7771a16152c3bc50c189122ffa75bcd671bde1e1c0eb87391a662fcc3b98eb717fe4302660c5430ee936de6db8774984b3c446124f1d9e3a0f12653c7410e72329c6604d679ace1dfc66980c523413e4607b8f9098ab31547da4ff98a821dd28c5c0f306fe462a669cd6719a61df43bf8ff91b421e3c0f5902e9b43359c3bf81671b413e8e3bc87fb1f4536866b38da11ace334c3be8f230ef6326407291390ef132667fc87770b12359c669877d1e461dec64c86dd0f1a1dd43758db31dc240446968ee521a6065c67e81791b363bac72650119ff2359c669877d1e461dec64c86dd0f1a3ecc6e18db320221de466c8785060e43fe3bc87751fa639bc87f50119ace334c3be8f230ef615043ba4c998eee16247fc8d6719a61df4791877b101a3b843bf8c991f663edc7138dc301921dd48088ecb207e362c89987210e663ca40ca8eb50d4e15043be81b11d8e06cc6b08c4d0f09362e80887770b123fe46b38cd30efa3c8c3bd8c990f1a1dd47708fb71b1634b479490d3032e0dfc64881b11d1205442a08da7064e33926c5d0111ff21ddc2c48d6719321e34669877d1f6e3ecc6e18ee11e461dec6c58f571d8e048409381b1032a0dfc80e8d490ef242547e98fd51f12316c8198ffd1c9935262a087749b171dd43c6877b06fa44547868c9103623a240a88ed50a82369a7abd03f0f0e1a5c76590111ff21ddc2c48d670efe32643c6877519a61df47db8fb30192370c7708f230ef620347ab8d8b1cb635243bc8d610f0a179c626819507020dfc7d58121024e36a484a8fd31faa46a462d8e6f20653eae3c3877702a634847d590f51f0d31363c385e70ef61dd464881b11d1205440a98d211f0e16b482b836b1fa935863be87790f0e1e343bb8281232643f48328d610ee6316c626838106fe10346d58da91f563f040bb832719c93f063be8fc1032d35266b38cd30efa3c8c3bd85410ee940fe76590111ff21ddc2c48d670efe32643c687751f663b84669877d1e461dec81f8d49060e15043bc4d498f1a35241bf8d891bce1dd406180c91e7a3fec12c854123e13fee3ba878d1ff6434c86280110a8244b279ec7751b863ff414082c30f0a0dcc79590331a5a3bf479e4d498f1a3c347758fdf1f6a0b0c62a503f9ff21ddc2c48d670f1a1dd47d98dc31dc2334c3be8f230ef61dcc21690f320663ff481f91331e1a3bac7ef503f9ff21ddc6b3878d0eea3ecc6e18773085a334c3be8f230ef643cc8198ffd101a40fc7d58ee11a9215043bc8ee7060e44dc3c38e131d9a39347ea838106fe34a462d8d8b19ca36a472d8177233535267fc87770b12359c3bf878d0eea3ff47d980c919a61df47708cf90c421e148748265060a35246e383391ff6362c86990c5024205dc72d8fc19f82024c0488fef1fe6347c02b4ecba0221ddc2c48ff91ace334c3be8f230ef61dfc64c878d0eea3b2c47f8ee11c4e3c047db81e91f66030c0648dc3175e289c50a880d124e29244e58a810ebe1c9c39587190e5e1d845cd8bb916be3bd48188ca1193a327c67c843123ae1dcc879903f20663eac7fe8e7119521e145628db51d7e43a46de8265060a324c1998339064e3fec5778fc91f0e431464d8c7516aa3f6c1ad8e2b095e1de44cf8eab20b2003c5ef8d63121a35ba63acc750e8e32247bc80591fde003c5ef8d6d08c6) (ReplayFast.packedGroup 6 0x3cac6739133221e3f7a673cd0119a6339c6d78f8310561dec3c7903303d634ec3be4d5fa00634040b0864f19a63eb48c48d2120361dcc7c883071c26357a6d0c1df0eea38cc6d083071c6e38c46e1816101ca46746848786a33b400c8ce864f1cf938ce1be91509b430df46d051b1861e46c26d0cd01200638dc7188dc31ace36847198c510eea31048e58f0903be05847418fad1a422fd46ba84131b5a2fc41a0832b1daa38f4888812318ca1df47e7851d1a9a1dec8df830f1abd46fe3ba878522ba46fc7618f630b563e4c1ff8dd69ec7400c3ba8dc31e2232cc2a48dd69d07400c3278da1a006359c3ba8e3723963c247188dc303be05843c383451b423a0c1be80e51ec6324477190810e6a0f14326872d0e6e06cc8d0877d1bf23c1c78887850c36374c7958fa49dc73404072837d1f5a3b8c84384ef1f9d36868018787068a359c6208e371c62370c8e581df02c20df46d08f2517e23f1c3bd81f30f1e0a6c3af83c5239e404436b86cf1e623d628e7c699239e44d27e3c5390ee9368680187750e4a19343968da11e0e1e1479885390ef53cc668087751c6e472c7848e311b8607cc0f38f311f8e039c6a18cb3996632e47a18fa4996732e465991589e6334043ba8e3723963c247188dc303e6079c7e391211e623e947c48549225931960ef8f631cfa304c6d64c51a00638dc7188dc318a20df43ba80e518ca3d8c74191190f0a0c3c8e5828120ca0ec40cd85430ef544666809003192203943ba8e3723963c240ef8161066e17b42f385e30f0e0a6c6b383c503661df46fc8fcf08a6457488c90331f4a1dec8908f111be219342779086a2330fe41fa8773223234aa628c2691ace31443c283370bce1e1c14d87750a721dec0728d4a98a334048018c510eea200c71b91cb1e1238c46e181610502356429c85490a9a1dec8c98cd903e6079c0d08f830ee636cc3c78e2122b21d7c65c8ebd1f8e1ae432690109abf14e42a48d5e9d23340480187851f5a409469090230ee638f48d84c5184d2359c1878785066e179c3c3829b18a21dec0728d4ba00634043ba85491c6e472c7c181f30f1e079c3c388031e1238c46e181df02c2352c3268fc70c3644847d283f91bae1dcc0268e9118da05526a5d0030ebe1df4792814902aa44d426e8ea90a5a3f3a628c5390ee934467fe917f1e5d31061be82f90eea31047fe88091fbd31061be81df0eea454417c8e371c62370c0b08c411a22039c3b98c510a9a3ed2688c77505f2344462d91be9a231dd417c854d1f6931061be81df0eea454417c8c47188238dc8e58f091c62370c0b080e51ec6324477f8fb507620a043c28f5b1a2243fc3bd4eff8eea36cc0cd8c5b0ef63a247ea84c5206545768ae90029b5b400c690841302a53b8e801837d01ca424c0ca8d2d036239f4690815302aa104c7714bf1866e400c5f880e51c6e077c0b08e831b5a38c46e18eff078a16146d84bf19a02400c3be8e371c62370c88981df01ca2fc48ce878697e336b41a2829b07893a0e8018e831b5a38dc7188dc32396077c0b0837d01ca1c94849819517e239f46908d4b08261e1c3ba834502aa35dc38d81b119f6342a73ecd011ace3eb26a5c0e51c393a0e6808dad1c6e38c46e18e8306fa359c7d68d2101ca387480181df08261e1c1a2829b078946fe2a48fd49d0719348014d2b83be0d146954c0b981e302c6a24e759c6e39d26dfc1d71c01322e68090030eea1c8c6e986991b8e191c6698bf30ee6322c1fb8fa5197232cc2a08dbe9917340480187751ba64204784877901ca3d3c8798e5d1f4a330c7fe8f310f0a322c83a802d22514156801833720a9455e0b981929933097c6044c6f9a02400c690804d18dd375e8798f891bae1dca6bacd752005421e680818f029234b48434f7d9ffa44cc6d986f11e5d35de1e28dd11aed41b67af87749f7716b43498fba9f171de47c5816120da03947be4f8b8ef205848368cff01ca3ab46ff8ce501f61dec3ba85430f1941b6836878d0ef21df47c581611c6e3c8c3bd85430ee936de71b8f231b6d3e2e3bf8f5f0ee941b63be906d0efe3d847c58c98a0db1de40728cff0efa058483691570ef63a0c688816f237e079c1cf8d4aa2af38dc3c291571a02400c669906d1c6e1de40b080e50efa074467f87751f6e389c73e878f207e34b4869819719ca425464881791b4e3a248dc86eb1dca33f46cd503f9c6e41b43be8cff0ef21dd40e8816117fe03947c490331e7e186c09091c1207e1dcc2db8ec71bb212c488a4ec7a0061dcc71291dd0f0e102c763503f9a0200440aa815323120ce43c3506d9c6e455c3bd85390ee9455e3be877f03961de40b081e71f6d3cfe801877902c21dd40728ce5212a3cfc7ea877b18b6430487f4e319c621dfa88fcf5f1c4e447a737c62d0f1a1de417c8fd518b639ba6ecd0031a021dcc2068dd91f59400e68087769847308c80151b1805e047a680cd010efe059c680877f03ba03146808fb2984f10ec6134ed39e123b4a8f2d1e50eed342e3be8d0b0eee359c78891251dca34b48d8870f0322455c648906c9d973d7c3bf510f9eda058c3678d0b0eee193c6b390250ee603ac414913303ae45447d6910f233a371c7658e4719d13b2e7c08d050ef53bae3bf81d702c23eda6e7c5430ef533be8d08ea8984b30943be50238f0a0a041879022a19b)))) (q (q (ReplayFast.packedGroup 6 0x5528d4c78f06fe0e9415b83a123523efc7ea901519e20d7462e8c19007a055263ed0030ebe31f2737cf2b10061dd27fbc1d720063cac0728d2d1b4205846ba90291f660b243ba8ff722a244cc1bf8e6f22de36e43bd8307064e0dcc7fc9014a2df400c8b78d689ccf400c0e58d7503d61e3c79580e51a5a36840b0877522a2200c8998e67036247043af882b1dce1e1c3278daf1b8e441c0a851c1a006072c6ba8f2b1a5a05843ba88031cce06c4648842d0ee647048c591512266079c3bd81eb0f1e3c240728da121ae3b9468986eb0a823f346d38ce522b6193c3c3832d2399456e68090031e5634b40b081cb0eea200c8c591c101ca35d40f3877b1e12399c64881eb0f1e36848a8913321ae150477286eb1a263f346d38ce519a6456c8be8c42a053400c79590290ee935d68018f2b02c23edc81487749e57400c6808da11e5635d48cb875f20da1df43848e6d20a21dd47af816103ae2ffc7758d3317e63b746908beb0ee6030c6459048a32f34048018da11e5635d43ba8f5f20da1df466981610f1e075c0728d0f17fe3bac76e919721be1dec69f80c9194a0adc15783cf19821e1487f8f3f1a6631cc79783811d1633d473890331fda3e243b98d451d1a44c2660ccc119b13296680900302c23cac6ba87751ebe1e3c0eb8d0f0ef62ffc0728e6f19a632943c2830f0502330485a8efb20460b4c12d87870c9e3a42811cd01200605843ba8f5f0f1e075c687877b0f0a33041408efb216a0c3c5ff80e519a6420474c8e7d204638f42a08fd4994b3404836877d1e5635d43ba8f5f03ae2ffc0b0878f1a1e1dec0728e6f19a643fc79f8ca5029205548c48c0b21e642041698f9d1ffa31b48198f891c8a380a879cd010eea05846d08f2b1aea3d7c3c781d71a1e1dec5ff906d0efa039477590f30a72334c87f8ca50292302c8c487871e7e34cc7379053204e339c72d87731c063efc1cf83a3071239ac84d4c0b9a021dd47af81d717fe462412f8786994b35d43ba8f5f03ae05843c78d0f0ef63cfc1b68ca49e7f15043ba4ca59a02368479581611aea075c669906d0efa1dd47af8bff0f1e343c3bd90ff1a6631cc652830106fe380c89bd1372065329680190f31b423cac6ba87751ebe3bac78481610f1e075c687877b17fe0394836877d1cde3294840864f05a61e1c7fe832d0a7240cc79f8f891c06302c1d28194994b3404669877b21fe34fc3ba9053194a3f6472d855d1ce23efc8198db31f123a246a28c4b1a763b5a879d0031a023684836877d1e5635d43ba8f5f03ae2ffc69f81610f1e343c3bd8eeb01ca39bc66983cb21e6303c16990811d323adc65287671df6336472687851ce240cc7f68f8907fe35146258cf1231205543c38c5d047a3f5c84a4c0f86d235d287fcd0120061dd46908c6f1cba1dcc8ae8feca1e71dd47fe828120661e147c490f307fe43fc3b98d4506020e946378cf102aa317484a8c0f0a72065269fd0031a02334c6518d3ea0971e1c196904a9cdf400c6d081610c8e1db475b506da00634040e581611b423cac6ba87751ebe3ecc6e1906d0ef6334c0728e6f0f0a0c3c140911f1bde1e1c69c877321e640cc12d8e270f1e46e472c8fb71e1233047268eb7214244dc84086470c9a0e041698541200a30cc87e907522b23f7462d802d0e461aa480e8d571e8a408c8f2839d1f523ae47bb8c83184235546588ca6a0db072c0f3906d1f6d39be8018d011cde3cac6d08cd301ca072c6ba81610eea447c8608def1d5a0ce43c34e6f8eea3ff47958da101ca072c6ba81611ebe447c3168fb31c4e370c3c785411cde36a477dc3011df536a68018d010c42186c86b8ce319a637bc3c381cb1b52407434c8f3518de0ce40aa4f359a02400c3fe87731e6a47942058c8320b63ea46da8e2f09e617142e486c89e57039468090031aea3cac67f81cb02c21dd47af8fb703ce1dec713878f0ebe3c247d98dc32266334c62390650f0a3c347568ffd0c3618847968fdf21d6426418090c91b5246240aa87871a4231bc792863f0e3e338c82d909c9d5b400c3ba8fed20661dcc7c483ff18de3f4c7568155060236a2786c5430ee9419679581cb02c21dd47af8fb703ce1dec899854320c9311e79581cb02c21dd47af8fb703ce1dec8998c470f0a150c8324c47a00634040e581610eea3d7c7db81e70ef63ecc6e1913319a6311c0ca8f0d0f0e193c7d681b11b593c360e5819519223c340b087751ebe3edc0f3877b1e123ecc6e1832d06863e2c84a8ce522fe3d6c77f90fe988f14e43ba4f8b9e1a065484a8ce519223ed489b8efe99ff34040e581610eea3d7c7db81e70ef63ecc6e1913319a633fc36a86cb19ae3c1c0728785032a06c40da85411f16311c893914302aa34ee8c4832d0f0d449e6908c6f23b93cae3ba91331ebe14cc0eb80e519d20654795819b0dfe0c1c7da4f2b9a0214cc072913303ae06546488f5f02c233a47848bff0efa334c3bd85431e0e1e14795915d224e34ea795c77b1e5640ca6bac1d7060e05846ba8ec50f0d35d607281611aea370c71b8fb29aeb1dd48018d0102c236843278cd31f5a35d46e391891a42406c3b98f911d3a0c1c6af8f5f1f6e42446de837319e246c47ea878507fe3d6c673854122661dec8068c549b7b400c68081611b42193c6698fad1aea0d9c6e383071b7a0b0c72987851f6e) (ReplayFast.packedGroup 6 0x2f665ec8e52a20f441c6c44e539ca61dfc7af87749ca7394c0eb81671d2a075c64f8ca31ace2fcc3ba8f5f1e523c8c66f4e959b863a547d94e53a266394c0f181d71b123efc3bf4e539ca61e3c3ba8f5f0efe059c68750418ece3622729ce53208134068e18d00a08344cc5f987070f1a42446b390410efe327c6518167207a3c8c73a87751b861df478491251aea413478750918eba3622729ce530efe2fcc0b390911e461df271fce3703ce073c7db4e518f1e07cc72850359a423b7481a50919aea075c6b38dbf212242246e18e3f1a7e1dcc69690389b9f0df43c64e339dce1dcc77281db1a5a1de471980eb0f1a065c8cf8dcf0db606648304d1da0ee3c2469687751dce1dcc40191c31e523c3c0789133192206d468e8ee522c637d43c6919f1b9e1b6c0cc8e1920ce41868308fd09c331dd44018ee70ee603c46968df50eba1e328b1cd890e12458c70c4cc59b8633147d950779f6e3d7c3ba4c07980e043c83b81549c333864883d1071b5d477e3c690fb23be3f12719c1db1c653b863af8ee09cdb1c948498fe2a35b1e342a68774a2771dd489d854d0f1944ee6d0913b0ef140d677e877298533c9c3ae8c290ef5435686a9034a08715243ba4d899b121dd2770cd890ee93c3e7738f0f1d8536266c4877d1ebe1dfc733877b0396079c0b38fb69ccf15042a187791cce1e32761cd2d1006065a6c4cd8902ce3faa6c4cd8903ae1dfc7af87749b13386482a8d891ace3b0c770877f0eea3ebc2a085550ff6370c7db877b0f1a3c240f98f83208646b4736878719921dcc8228785050243a418286bd23e541167738c7d1b423e0c82291491a42412472e8dd3198541167738f8303e63c243638cb321aa4114676912a9d871de4761878d1a3636843bf4ec39d86386482a877901ca05246908d670eea3a248678e470a9a20243bd8dc30efe3bac68790431b0e36847848f830f1e3f4474d86db18e73c4472e4ec39d861b0c3ba8c731ed93b0e70c90550ef203940a48ec31fa62fa47688fd517c2359c8678e471d121dfc775877b01863e0c60d91ad0f0d433e3ba8f5f1f5e1dfa5ecc54d0ee9393e0b98e4ea26f454489b4e198eea38643c68bd90aaa1de270cce1917b21de486781d71cd6394c3ba8c7920aa38041b88ec320de13dc27f8dbb1f4541be867906f0a821dea63cce6b219e075c729877517b21de434c8e6d1f6e3e0c2a0877a9c33386412f878697b31dd48678da10f1a39ac70c87871ebe2f647758c791cee41bc761830b0ef6373483d4bd9a19e36843c6855522f9433e765877498d331a48054d419a82433a735c1671fd543362a187749fd71dfc0b18ee10ef1393e6118e4e9fbf1e341408fdea05f075c8174f278a861dd27d7c1d72079464e6d7882918553a262a187749dfb059c7c74bd798fa3c427eacfd517ae3f4a7dfce530ed61e32820cf5f0ee9471e8998533238d414e2ac8e5c99f73c7c8e190449b132fcc3878d889c4b0ff471251f599a61e1a779c3751de60dca8d4c77d1bf2374c7884d1d8efa35d468e51ab9ba646aa614cd0f0f1d337e892877ca3cb44cc297900399ba32447054c25984a400a7f6cfed2005340668091e49e9f3d3c8014df19a0237c2772cee520053a766808e9c9b0f34046c350259a02409280dcd01203535c66b890029987330c8014e199c32400a8c4cd01231146ae68091aaa33334048cc4e999d32400a89ecd012279454e8a99002a2c7458c80150499a024122892cd012249444e6809112a08b34048225043a086400a813cd01204d3e067c090029e533ca48014f119e22400a792cf25200538fe6808e3e9c5338a48014e259c4a400a7eccd011fb1437e209900298fb19348014bf38c7e400a669c64f20053b7620690029e3f102c8014d359a6a400a7a5c473200533162449002a05310a48014ee7885a400a7fbc4772005424e23790029aeb116c8014e6f88aa400a795c80b200539766808e5c9f5b34047d64da1a00636847958d2d01ca399c3be8e6f03ae34946ba9093032e3c241bf8c911fee3b9c3c3864f20521e3c3848e231b5e13c46e3869d1b3a3b42814d0031b423fdc77387870c9e3cac73781d71a4a1dd46968e671aea424c3be81f31b9e40a4662870907a63d2a814d0031b423fdc77387870c9e075c6ba8f2b1a4a396c1e48f4b9b5e371c7a54cc58ef61dd41bf854119893fde68090031cce1df47fb8e6f03ae40a40b08da11e5634943ba80e51a5a065c6488d751e123c7c772842d0ee63b7406180c921260dfc6698bf318e631f43c781f30ef6437c840846d22c6337c61491a9060e39348fa83cf04d20b4a86fcd0120063cac7fb8e6f03ae40a40b08da11a4a1dd40728d2d032e32447338d751e123c7c3be9093085a1dcc5f98c7d0f1e07cc3bd8c7321be3b9467d8edd018603245ff8cd320a6396c82091a91f7e3bf47268db3070e3a242a091931faa1e1425f84c10bce17b42f18e290f0e3ebc7938feb09de433277ec2690f1e1dcc849838106fe065c18782f9073e1e142f38efd0f0e01347358bd92186313c8544fbfa00634b407290931dba1dd421687730ef646a43c78ee506fe349418391f4989f1e3c6098c4f19ca3efc0958d90a3eb400c3bd842d0ee634b40cb8c911c9a36cc1c38e89089615048c991f51faa1e1467290570cfa33447ca8fbb0f0e01341968d411c86)) (q (ReplayFast.packedGroup 6 0x3ca27d9cd672276454c6e78dd51f6e3c2466283371f66420439283c518fa1cb45f981bb1da63f3c7d28cdd099231627d9c3371baa399c8a98cc52276373c7c787731f6e3c247d99113210e3f648128d2101ca03840798787029a1de414d8c9903720fdc89c83c51f4a1dec72d8c6b22423f3c6728f1119223df48758cf91f6a0b0c6298dd1184638b28a9c5551fcd3e3e6378f8e9ccf399c6e785551fcd399e8e18dd5066e3edc6628f091fce203c7058e6722763f3c66e8c9122a6064c6d887a90ee646241fb8f1f0f0e3afc12f8d410286397a705ccc523860cdc72d83c51e5236c28f2cf090a6647947e781b51c1546be8d791509c17382c0ca4e679c7e1de4733877b0a821dd27afcf5f228d40d681a8c7e9a6334c463f502f98fe3d7c8174ed39da631fa883d10718fd39467288c7ea1ab435463f513ba27631fa7d7cc7f1ebe3eba77ecefd18fd3c8e7af8f229dd73d7c7754d0f9ebe343a640cf5f1e45336e7af8d0e99d33d7c674509fa13e31fa6fbcdf718fd3dfe7af8f7e9a8f351c63f4d739ebe35ca5ffcf5f17fd44868908c7ea02f3d7c80b51af83b631fa68ccd1918fd3c267848c7ea113422463f4f839f0631fa7c7cf8f18fd3e067c08c7e9a4f349c63f4e399c7231fa70ece1d18fd30260b38c7ea1bf032463f504b818631fa779c1d718fd402e0f78c7e9be3079c63f4cbf83e631fa7dbcf5f1f6d3ece7af8fb2a34f058463f4fb19ebe3ec28c1c1df18fd410e0b58c7e9ccf3d7c63f8e671e46410c6e781411a3138967128772a08738fc3bc85550ee9399e89d8c7e9c7f31fc3ba81611c7e399c3bd50fb86fe1e327bec3910f1936ce1c5878c9d3f0e7c3c64cab860e1e32615c27f0f1939b617d878c9fef3fdc7365171a2e21e32661ccc30ee931be6b38c6e9fdb3fb43ba4dbf83b631fa6d0cda11ebe36fc63f4e639ca6398c7ce8ce51b8e0cdc6298c2b19563a7a727c77b1c9e33826d0cc7f1ebe1e346d087791b6644cc7da8f2f1efa1df46b390fb02ce0bec82191830eea075c8d38f29198a0afc16190331f4a1dec65f900d1be2402c7798d21064e412c86f8c08a1f731fc784878d1b421de48998db321f61e148d78f2f1efa1df43848d6719b63754283851523061dd40eb8f29198a40cc7d2877b190232fc7298ce3195a32ac7c991df1fb2178c6388e2899b731fc784877d0e12359c66d8cd70da6335463f81d70f1a36843bc9133235e36cc7978f7d0efa460c84791df0eea1dec65d8f291ca63c446718df921ba47947854cdb98fe1d7c784878d1b421de48998db321f61e148d78f2f0efa1c246b38cdb1e7e371c34c873121aa46b46e1820f0416410c84391832211336e3be87091ace1a9c66d8e2f191a44ac3ba4f3f9ebe31fc6d991331f6a0dbc784878d1b421de487d8785235e3cbc7be877d0d92179c1b587750f0e410c8c18faf03ae370c15f8f291f4a3cfc6408cbf23561dec6b88d21201a3e346348f9ca35b31fc7af8167234d44f665f913c98ff1dfc7afcf5f0ee93f9e3bc80e51fce1e343ba8c7f0a861dea63fcfe70f1a31fc3bf91ad0ef205ac7918feb0ef946b63bc8c7f0efe05ac8d6877d1e461dec3ba8fe70a861e328d6cc7f0efe1de477581d71fce46b483f878d02d639bc68291730f1e1b6c651919f212230a48dd91331972432c7c48dfea33f328c7378fe70f1a1de463f877f03ae41fc7758d0522e61e3c36d919f02d638746908e7d0e6a1cb48dd8fd120ba32e2651c77918fe1dfc0eb8fe70f1a3bac7378d0522e61e3c6518775235a05ac69290910eba38ca682cd050ef539be3ba8fe70f1a39bc2a1877a9cdf39bc63f877f03ae1de43ba907f1fce1e34729917319c61e3c8668e1d1a42361a866c6cd212139be73790cd20521dea866cfe7219a1e32814cc7f0efe1de47758f831fce1e348148dc7066e0ce48fa9192a05331fc3bf81d70ef21dd4814907f02d605246908d671cb941fe6e18c7f0ef2451e3bf81d7228d3f9e3bc8c7f1b421dfa63fcf5f0ee937463c38dd1052a31fa609c0e1032a304c0a54f2b9e563f9a8d3d1a70efd31ce8e18c729f0b338c63e86d30b663e127f5cfeb20fe1dd27f5c1d71fd633bc71b8c2899df33bc7f581d71c6e41dc7d98dc30eea415489d8ef71b123c9c899877b1e5240348c4878704be0dd41b885550de61de471c82fd17b93bde3ba8555227633bc0eb8feb1c6e3ecc6e190550eea41dc78491c30ef2039477b878522fe150c6db877b1a1e1e3c68e8c9119ba471c761905322fa3e0c7548dd317ae3f8a6e9c7751ba61b6c7d2905d2331414e8e184ef20a534767f581d719de38dc3ba85430ef6343c3c78db71f66370c82a87791dee1e148bf80e51b4241dc68e91c71d86418c78491c31f06388c86d84dd09d6449c0aa4d1d8ef21e3c072877520ee3c248e181991bfe3e247c18e2309de34746c391a91f49415609f8145067241543c38e051a5a3a72677ccef1ebe1dd2677c77f03ae1dd43bf87671fd641dc78485430ef6394c0f981e70f1e33bc7c186cf1d96039488b87789d971e3c76591c319de332c66291330d961b343b98cfb19ba4382665c78f0e12470c83b8f0919de44cc36586cd23ca332c0ca4cef8d3233ba665c1b521c2332c6124feb82ce3faa8ccd13306fa3f4286fd0df2331394e7298bd91ec21dfa5eccbd90f1a36843bc90431ca5) (q (ReplayFast.packedGroup 6 0x479409681549c4b359c7d68d210ee638948138c98a1033bcc6c3877b22763f9c7c08c091f6e38fc3c28f831e12371c79483ff2102334c3c3833904be0dc47368c7d01ea03847648f9a98fb3e0466987870672302412f83711cda0dd463e8ef31b0e1dec89d8fe71f6e38fc3c28cc51f063c246e38f291e461df48058faf2096343c1ff8d67212639747888cc3197244f48448fdb032a0d6c74f8e52a1273484849814909de3f8a729ccd30f0e31f43bd8e531ace3974661913d184e3f6c7168bdd19e2301a844cc7d1e123f9c7c18d6702e242245ee9093198644f47ed4f299b7e359c7948f0f2266060c74d8dae9b8f361c3bd8f8118123c8c3be8fe71de63edc6628f83227636fc6b38dc7206a36247d68d2d1dce3ca47878773226643ec0c19107202e05446fb8dc91b39362639887291b1140d66e38c091a4214040a4903501e6326664c87869f033f9c71f878507fe44ec6c3877b1de636fc6b38f81104a1a5c6c4878722661c743988f29201a3d1c655878f197e36cc72a91db1f62344461582b705860afc6e18fa51b32393c6ef8f25187a398a655cef31b7e3e044128d890e3a361c3bd8cab1be230247db4df19b7e20946c491330d22359c7848df11b4238e435d8e2f191a39827c0cfe71c7e1e141ff913b1b0e1dec7298ef31b7e359c7c080f51dc234640ca877d205e1d7c69a870918fa39447698cc3211139467798c091f6d40be6c3877b0f1e32fc8174ee19b0e1dec6df91331dc21e3c65f902e9f03361c3bd8dbf1f0244cc770878f197e40ba6ccc77b0f1e32fc7d88dc31fce38fc3c283ff1ca6366472882a71d16393c67a81731ce23c3c7d24f819b0e1dec7c0875f0f1e32fc8174f819de63ca47f38e3f0f0a0ffc89d8d870ef6394c6df8d671b123e0463e871f19d23c246f88cbf1da61df43c78da1198638e46fc8fe32006325471791dd19aa3d2c7858cb3190e3b92674cef318123eda7c0cef31b0e1dec6df8f8118123eda6c3c5411fcd32ae6558ef30eea361c6748bff01ca3f9c7da85490329361e77980e51b0e469c5ff8ce91fce1dd47c18f5f17fa36fc6b3913321f63bac6558e1321be39dc3c38cd3204a36bc3b98dc7213e3b441bb8c1d1a2e3ba48944eeb8eea36fc8998fe71dc23baa6c3cef317fe3bcc07287751b7e361c8219107226614cc0ca8e7d19563ed67798fe70eea38fc3c283ff1f6a44dc8ec50439de63f9c7c190431f6d39f677990431f6d361e6c387751fce15043bd90931ace469c67484ef1e463c247c18fe29b0f3bcc0728fe70eea38fc3c283ff1b7e359c8d38fb7198a3c246c38f831cfa334c2a0878722761dec66d8f231d361df46398cb3195639da73ece7d1a4a441a7c1c7751f0615043bd4ee59dca39c47c24eeb8f1e15043bd8cbf1dd538fe6df8e3f2266351c770878f20823aec7f391ef1c9a36cc2a0877a9a8f351c2aa8fe69a8f3aec60491ef1b7e38fc8998d8904ca351c7ef878f105636bc66990b10f0d3f7e13291ef06e639341e5902e9c7f38fc8f78fde9c7f15547f350b1981247bc8584dbf981236fc3be8e3f0ef232042a0877a9b7f36fc2aa8fe69b7f36fc6e78c09198939863bc8e6121aa3e8a6e7cdcf18b2460c7948e1d0f0e406c3b98f1d066e3bf270ecc590536387419b8f1d230634c43bc8dcf2276304c77e8c090ee63cac0a64e1d866e316478e91831a621de46e7913b18260a6c1e28cd30a821dec70e917104be03cc78c8f9c98b33f9c62c90811b9e44ec6df8cd30f0e3c742a0877b1e8e3ca4680909304be1e1c6df83371cbe37446a08e490ee612ac7584d019b9e316489d8dbf21020cdc2a0877b1e8e334c3c38f1d1a021dcc12f8dd11c9339248bd4c599b7e31648d784ef222546be6e78dbf1e513c766df8dcf1e3a46bc6908e5b2102444c6e18d729cb70cdc6e783c51cb6359c78e8f070f0a46bc71f8d21234e33148898e5d1b0e31bc6a18d749e3b373c6df8f291e3a31bc6e18f7e9e3b359c6df8f1d1812454a78ecdcf1a4236fc7948f1d1cba370c7bf4f1d9b7e373c79487731e3a3a646e18f7e9e3b157c2b08dbf1e3a370c7bf4f1d9b9e34843bc8dbf07ee3ca48898d87181235d66e783370e5a35d47db8ed31f4a330c78e8784a2f745ec8ab8ce09b9f3f9c2aa8dce98b330248a9cfb7198a3c248a98c591b9e337473391c3066e06d40dd8193078a1ea484090270ee5399e07a91c31cce3fdc81380f10ee5337662c8dcf22a6470c7db8f09032a33740da8e0b1f9d31662a48fe69fef3fdc39b8502a2a73edc8a98cbf0ef614e47db9153197e1dec62c8cc5066e3e3c3b98f2f1ffa44e48198fed0ef231dc6934f2f9f6e32fc3bd8dcf198a0cdc79783c7078a42046b3908701ca3c528a9cc59198a3edc19b8dcf22a63e3c3b98bf321d639f48408d6722b943ae7fe90eb066e348476e8f4f029a304c3c380f319ca31ac14d83c497e70cdc6628c5922a6373c7c787730f1e1c245f991131a423b740a68c131a621e1c3bc829b1e57331489c877b066e31648898f4f01e60f14635917119c92fce7db8f09198a0cdc84083c51ace1cb463e8bf303763b4c7958fa519ba1fec0728778a2a715247f34f2b9e563f3a8aecf09066e4572733ce6722a631647d98dd51f6e3c2466283371b9e3e3c3b98d6720361e1c14d915d9e3a0f143c28e5b037645747f14c599b9e) (ReplayFast.packedGroup 2 0x6c38fe70aaa1dd26c3c7751b0e1dec7798dbf1fce44ec71f87851f0230247db8cc51e463e0c784877d1b8e3ca48408daf226640348b8915519ca0c9c6b351559fce3bcc6048fb71f06371c6df90811b5e44cc89d8d870ef64554079819b0329359e6048d671f5a33b469091331fce3e0c6728e2501e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000020000000000000100020002000000000120200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000020000000000000100020002000000000120200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000020000000000000100020002000000000120200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 56, 97, 113, 128, 185, 253] 0x2000000000000000020000000000000100020002000000000120200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
