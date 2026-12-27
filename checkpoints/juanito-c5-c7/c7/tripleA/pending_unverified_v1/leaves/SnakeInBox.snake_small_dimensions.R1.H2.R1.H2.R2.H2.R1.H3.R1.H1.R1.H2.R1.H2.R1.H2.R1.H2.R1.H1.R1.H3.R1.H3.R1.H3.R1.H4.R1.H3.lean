import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc4d82302)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xf1ddc256)) (.fork (leaf 0x1fa3ec758bb) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xdc5b1360)) (.fork (leaf 0x1131d1) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x10a60d264)) (leaf 0x1f23a45c8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd2d9e244)) (.fork (leaf 0x1fa2f45689d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfcdf225c)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe75c7250)) (.fork (leaf 0x1e23a4648a9) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x12223c4380f) (leaf 0x118e2a26c)) (leaf 0xb9d6c2d6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 5 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,⟨(up h 125 [126, 117, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 12 5 (by decide))⟩,⟨(bitC h 39 1 3 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩,(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 9 7 (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 21 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 116 [120, 100, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 67, 7] (by decide)),(inc h 29 7 (by decide))⟩,(prev h 2 6 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x121892)) (.fork (leaf 0x1141b3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf6de625a)) (.fork (leaf 0x5d03a) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe0dba372)) (.fork (leaf 0x1fe3846f8d7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x113183) (leaf 0x11161b268)) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd7da8248)) (.fork (leaf 0x3a06c0d019231844048) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x103e00260)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xecdd23a2)) (.fork (leaf 0x1fa3d45a875) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1141a1) (leaf 0x11fe38270)) (leaf 0xbed7623a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 20 2 (by decide))⟩,⟨(filled h 28 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 111 [112, 107, 127] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 0 1 3 (by decide)),(inc h 27 6 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 11 3 (by decide))⟩,⟨(low h 100 [99, 104, 108, 116, 68, 36] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 17 3 (by decide))⟩,⟨(up h 122 [126, 90, 58] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(bitC h 15 1 3 (by decide)),(inc h 31 7 (by decide))⟩,(inc h 4 2 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x120890)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x128649490))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf45e1258)) (.fork (leaf 0x2023fc7e8f1) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xdedb624c)) (.fork (leaf 0x1f23846c859) (leaf 0x144858))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10d613266)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd55a3246)) (.fork (leaf 0x19a32462845) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1005f925e)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe9dcc252)) (.fork (leaf 0x1fe3c4778eb) (leaf 0x14c868))) (.fork (.fork (leaf 0x1422744d88d) (leaf 0x11c63126e)) (leaf 0xbc571238)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 19 4 (by decide))⟩,⟨(up h 128 [127, 126, 120] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 108 [112, 124, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 5 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 22 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 4 (by decide))⟩,⟨(up h 119 [120, 117, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 7 (by decide))⟩,(inc h 3 4 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x122894)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfa5ed25c)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe45c124e)) (.fork (leaf 0x3d0760e81ca31052064) (leaf 0x1478de))) (.fork (.fork (leaf 0x19623c45883) (leaf 0x114e2226a)) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd9dac356)) (.fork (leaf 0x1c2344678c9) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x106e06262)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12b826)) (.fork (leaf 0x1fe3dc738b7) (leaf 0x152874))) (.fork (.fork (leaf 0x16a2b452825) (leaf 0x12363f272)) (leaf 0xc1d7c23c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 2 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 114 [116, 118, 122, 98, 82, 50] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 6 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 11 7 (by decide))⟩,⟨(up h 104 [103, 100, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 123 [127, 115, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 82 [86, 90, 18] (by decide)),(inc h 32 7 (by decide))⟩,(inc h 5 1 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc758730c)) (.fork (leaf 0x1762b45582b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12c828)) (.fork (leaf 0x1fa3b46e87d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xdd5b3364)) (.fork (leaf 0x1f23846c8c9) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10c177) (leaf 0x10c611266)) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd3da0246)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xfe5f525e)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x129822)) (.fork (leaf 0x1fa3c4768cd) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1722844c819) (leaf 0x11a62d26e)) (leaf 0xbad6e238)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 19 0 (by decide))⟩,⟨(up h 126 [118, 110, 62] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 108 [112, 100, 124] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 26 3 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 10 2 (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 22 3 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 118 [120, 126, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 76 [80, 92, 12] (by decide)),(inc h 30 3 (by decide))⟩,(inc h 3 1 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xce595242)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf85e93d0)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe25bd24e)) (.fork (leaf 0x400708de1b836068060) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1922a444885) (leaf 0x11361f26a)) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd8daa352)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x140850))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x105603262)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xeddd43a6)) (.fork (leaf 0x1fe3e47b8d7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x16a2b4548a5) (leaf 0x12163b272)) (leaf 0xc0d7a2f2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 20 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 14 3 (by decide))⟩,⟨(low h 112 [111, 110, 108, 104, 128, 48] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 28 3 (by decide))⟩,(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 11 5 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 24 3 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 5 (by decide))⟩,⟨(up h 123 [124, 127, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 82 [84, 86, 90] (by decide)),(inc h 32 3 (by decide))⟩,(prev h 4 6 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xcad8e240)) (.fork (leaf 0x16e2d459833) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf5de4258)) (.fork (leaf 0x4e01c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xdfdb836e)) (.fork (leaf 0x1fa3746689d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x10f617268)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd65a5246)) (.fork (leaf 0x19a31442845) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x101dfc260)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12a824)) (.fork (leaf 0x114a27) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ba2f44e81d) (leaf 0x11de34466)) (leaf 0xbdd742e6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 19 7 (by decide))⟩,⟨(filled h 13 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 110 [102, 126, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 27 2 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 10 7 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(conC h 9 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 78 [94, 110, 14] (by decide)),(prev h 31 3 (by decide))⟩,(prev h 3 7 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd1d9c244)) (.fork (leaf 0x1822f45689d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xfbdf025c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xe5dc4250)) (.fork (leaf 0x1d239c648a9) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x116e2626c)) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdb5af24a)) (.fork (leaf 0x1c234466851) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x108e0a264)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf05d93b0)) (.fork (leaf 0x1fe3f47d8eb) (leaf 0x1538f6))) (.fork (.fork (leaf 0x16e2a453827) (leaf 0x124e42274)) (leaf 0xc3d8023c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 116 [115, 100, 84] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩,(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 104 [102, 112, 40] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 18 3 (by decide))⟩,⟨(up h 125 [126, 127, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 3 (by decide))⟩,(inc h 5 5 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc6585308)) (.fork (leaf 0x15a2ac5182b) (leaf 0x126645488))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf25dd256)) (.fork (leaf 0x1fe3ec758bb) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdcdb2362)) (.fork (leaf 0x1c23646b8c9) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x133836)) (leaf 0x1fa3b45e8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x123816)) (.fork (leaf 0x1822fc5b83f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12f8ae)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe7dc8250)) (.fork (leaf 0x1f23a464869) (leaf 0x14a864))) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x1378be)) (leaf 0x11c808)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 6 3 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 18 7 (by decide))⟩,⟨(up h 125 [127, 117, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 108 [107, 112, 100] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩,(cycle h [86, 94, 118, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 116 [124, 100, 52] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(pinD h 3 0 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0xcd593242)) (.fork (leaf 0x1822e45b8a9) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf7de825a)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x12789e)) (.fork (leaf 0x1fe3846f85f) (leaf 0x14685c))) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1358ba)) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd85a9350)) (.fork (leaf 0x3943a86d0ce1963084504a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x1318b2)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xed5d33a4)) (.fork (leaf 0x1111f5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c62ac51883) (leaf 0x139842)) (leaf 0xbfd7823a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 111 [112, 127, 47] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 28 1 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 11 4 (by decide))⟩,⟨(low h 101 [103, 97, 109, 117, 69, 37] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 17 4 (by decide))⟩,⟨(bitC h 57 1 2 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(inc h 4 4 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc9d8c240)) (.fork (leaf 0x1622b454831) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf55e3258)) (.fork (leaf 0x2023f4708c1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdf5b724c)) (.fork (leaf 0x1fa3846e89d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10e615266)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd5da4246)) (.fork (leaf 0x1aa33462885) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1308b0)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xeadce252)) (.fork (leaf 0x1fe3bc7586f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x17a2844e81d) (leaf 0x11d633270)) (leaf 0xbcd722e2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 19 6 (by decide))⟩,⟨(up h 128 [126, 112, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 110 [112, 126, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 98 [102, 106, 66] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 16 6 (by decide))⟩,⟨(up h 119 [117, 127, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 2 (by decide))⟩,(prev h 3 5 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd0d9a244)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfadee3da)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1288a0)) (.fork (leaf 0x1e23a4738c9) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x13683c)) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12589a)) (.fork (leaf 0x1e2344668c9) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1328b4)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xefdd8256)) (.fork (leaf 0x112a23) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x16e2a4538a3) (leaf 0x13a8c4)) (leaf 0xc2d7e23c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 21 3 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 116 [115, 120, 100] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 25 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 18 2 (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 33 1 (by decide))⟩,(inc h 5 3 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc8589310)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf3de0258)) (.fork (leaf 0x1fe3ec778df) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x12689c)) (.fork (leaf 0x1c236464859) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10ce12266)) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd4da2246)) (.fork (leaf 0x1aa334648c5) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xff5f725e)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe8dca252)) (.fork (leaf 0x1fa3b4668ad) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b62ec4d81b) (leaf 0x11b62f26e)) (leaf 0xbbd70238)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 19 3 (by decide))⟩,⟨(up h 127 [125, 119, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 108 [112, 100, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 2 (by decide))⟩,⟨(up h 118 [126, 102, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 77 [93, 109, 13] (by decide)),(inc h 30 5 (by decide))⟩,(inc h 3 3 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xcf597242)) (.fork (leaf 0x1f23045c8a9) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf95eb3d4)) (leaf 0x70060))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe35bf24e)) (.fork (leaf 0x1d2394718c5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x113e2026a)) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd95ab354)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x105e04262)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xee5d53a8)) (.fork (leaf 0x1fe3e47b877) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca2b4548a5) (leaf 0x12263d272)) (leaf 0x11e80c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 92 [96, 84, 124] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 20 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 114 [113, 116, 98] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 4 (by decide))⟩,(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 11 6 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 24 4 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 123 [124, 127, 59] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 82 [84, 86, 114] (by decide)),(inc h 32 5 (by decide))⟩,(pinD h 5 0 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xcbd90240)) (.fork (leaf 0x1762dc59833) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12d82a)) (.fork (leaf 0x5a034) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xe05b9370)) (.fork (leaf 0x1fa3744e85d) (leaf 0x1458da))) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x110619268)) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x124898)) (.fork (leaf 0x1131c7) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x102dfe260)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xec5d1254)) (.fork (leaf 0x1fa3e47a8b5) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1822844e821) (leaf 0x11ee36270)) (leaf 0x11d88a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 7 7 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,⟨(filled h 25 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 110 [126, 78, 46] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 27 4 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(bitC h 34 1 3 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 23 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 2 (by decide))⟩,⟨(up h 122 [124, 126, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 5 (by decide))⟩,(pinD h 4 1 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd259d244)) (.fork (leaf 0x1822f45683d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f125c)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe65c5250)) (.fork (leaf 0x1d2394648a9) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x117e2826c)) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdbdb024a)) (.fork (leaf 0x1c234464851) (leaf 0x142854))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x10960b264)) (leaf 0x1722a44c889))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0xf15db256)) (.fork (leaf 0x1fe3f47d8bb) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1722a452889) (leaf 0x125643274)) (leaf 0xc458123c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 9 6 (by decide))⟩,⟨(up h 94 [96, 86, 30] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 116 [114, 100, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩,(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 104 [100, 112, 40] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 25 4 (by decide))⟩,(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 18 5 (by decide))⟩,⟨(up h 125 [126, 127, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩,(inc h 5 6 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc5d84306)) (.fork (leaf 0x1762b4558a3) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf1ddc3b6)) (.fork (leaf 0x1fa3ec5d87b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xdcdb224a)) (.fork (leaf 0x1ea354698c5) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x10ae0e264)) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd2d9e33a)) (.fork (leaf 0x1822fc5d83f) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12f82e)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe75c738c)) (.fork (leaf 0x1e23a454869) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x13a25442815) (leaf 0x13783e)) (leaf 0xba56d2d8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 6 2 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 18 6 (by decide))⟩,⟨(up h 125 [126, 93, 61] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 106 [105, 98, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩,(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 22 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 116 [120, 84, 52] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 30 0 (by decide))⟩,(prev h 2 7 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xccd92242)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf75e73cc)) (.fork (leaf 0x60040) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12781e)) (.fork (leaf 0x1fe3846f8cf) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x111e1c268)) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd85a9248)) (.fork (leaf 0x3a06c0c918c31044048) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x131832)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xed5d3254)) (.fork (leaf 0x3e83e07a8f21c83505a074) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1c62cc558a3) (leaf 0x11fe3846e)) (leaf 0xbf57723a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 8 2 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 20 3 (by decide))⟩,⟨(filled h 31 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 111 [112, 103, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 7 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 11 4 (by decide))⟩,⟨(low h 100 [99, 98, 108, 116, 68, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 24 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,⟨(low h 122 [121, 124, 114, 106, 90, 58] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 81 [85, 89, 113] (by decide)),(prev h 31 7 (by decide))⟩,(inc h 4 3 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc958b240)) (.fork (leaf 0x1822c4568a9) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf4de2258)) (.fork (leaf 0x2023fc7e8e1) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdedb636a)) (.fork (leaf 0x1fa3846e8cd) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10de14266)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd55a3344)) (.fork (leaf 0x19231442845) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x130830)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0xea5cd252)) (.fork (leaf 0x1fe3c4778e7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x13a26c4a88d) (leaf 0x1388c0)) (leaf 0xbc5712e0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 7 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 5 (by decide))⟩,⟨(up h 128 [127, 126, 112] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 13 3 (by decide))⟩,⟨(up h 110 [112, 102, 126] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 26 6 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 10 5 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 23 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(inc h 16 5 (by decide))⟩,⟨(up h 119 [120, 115, 127] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 31 1 (by decide))⟩,(prev h 3 4 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd0599244)) (.fork (leaf 0x17a2ec5689d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfadee25c)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x128820)) (.fork (leaf 0x1ce38c638a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x11562326a)) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12581a)) (.fork (leaf 0x1c2344668c9) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x107607262)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12b8a6)) (.fork (leaf 0x1fe3dc5b877) (leaf 0x1528f4))) (.fork (.fork (leaf 0x15a29442825) (leaf 0x13a844)) (leaf 0xc257d23c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 9 2 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(up h 115 [113, 99, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(inc h 28 7 (by decide))⟩,(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 24 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 123 [127, 91, 59] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(inc h 5 2 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc7d8830e)) (.fork (leaf 0x1d62b45582b) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf35df258)) (.fork (leaf 0x4007e8fa1e83b06e07c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12681c)) (.fork (leaf 0x1c236464899) (leaf 0x145683286))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10c611420)) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd45a1246)) (.fork (leaf 0x1822f45c8a1) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xfedf625e)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1298a2)) (.fork (leaf 0x1fa3c4768ad) (leaf 0x14b866))) (.fork (.fork (leaf 0x17626c4981b) (leaf 0x11ae2e26e)) (leaf 0xbb56f238)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 19 2 (by decide))⟩,⟨(low h 126 [125, 128, 122, 118, 110, 62] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 108 [112, 100, 76] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 26 3 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 96 [94, 92, 80] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 22 4 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 118 [120, 126, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 77 [73, 93, 13] (by decide)),(inc h 30 4 (by decide))⟩,(inc h 3 2 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xced96242)) (.fork (leaf 0x1822e454899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf8dea3d2)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe2dbe24e)) (.fork (leaf 0x1ca38c51863) (leaf 0x15069928c))) (.fork (.fork (leaf 0x15222442809) (leaf 0x11361f43c)) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd95ab248)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x105603404)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xee5d5254)) (.fork (leaf 0x1fe3e47b8b7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x15a2a452885) (leaf 0x121e3c272)) (leaf 0xc157b2f4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 92 [96, 84, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 20 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 113 [114, 81, 49] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(prev h 28 3 (by decide))⟩,(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 11 6 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 24 3 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 123 [124, 127, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 82 [84, 86, 66] (by decide)),(inc h 32 4 (by decide))⟩,(prev h 4 7 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xcb58f240)) (.fork (leaf 0x1762d459833) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf5de43c6)) (.fork (leaf 0x5602c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe05b924c)) (.fork (leaf 0x1fa3746685d) (leaf 0x14585a))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x10fe18268)) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xd65a5348)) (.fork (leaf 0x38c3986b0ce18e30843046) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x1025fd260)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12a8a4)) (.fork (leaf 0x400788ee1d83a0680b0) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270)) (leaf 0x11d80a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 19 7 (by decide))⟩,⟨(filled h 21 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 110 [102, 126, 46] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 27 3 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 10 7 (by decide))⟩,⟨(low h 99 [97, 103, 107, 115, 67, 35] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(low h 120 [119, 118, 116, 128, 104, 88] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩,(pinD h 4 0 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd1d9c336)) (.fork (leaf 0x1fa3045e8ad) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xfbdf03de)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe5dc4386)) (.fork (leaf 0x1e23a4728a9) (leaf 0x148860))) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x11762726c)) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xdb5af35c)) (.fork (leaf 0x1e2384688c9) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x108e0a412)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0xf0dda256)) (.fork (leaf 0x1fe3f47d8db) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d22e4548a7) (leaf 0x124e42482)) (leaf 0xc3d802fe)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 94 [96, 86, 126] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 15 3 (by decide))⟩,⟨(up h 116 [114, 120, 84] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 29 4 (by decide))⟩,(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 12 3 (by decide))⟩,⟨(up h 104 [100, 112, 120] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 25 3 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 18 4 (by decide))⟩,⟨(up h 125 [126, 127, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 84 [83, 92, 116] (by decide)),(prev h 33 3 (by decide))⟩,(prev h 5 5 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc6d8630a)) (.fork (leaf 0x1d62ec568ab) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf25dd3b8)) (.fork (leaf 0x1fa3d46e8bd) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xdd5b324a)) (.fork (leaf 0x1c23646a8c9) (leaf 0x143856))) (.fork (.fork (leaf 0x106a0b) (leaf 0x10be10266)) (leaf 0x1fa3ec5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x123896)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xfddf425e)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe7dc838e)) (.fork (leaf 0x1d638c658ab) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x119e2c26e)) (leaf 0x11c888)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 6 4 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 18 7 (by decide))⟩,⟨(up h 126 [122, 110, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 108 [106, 112, 100] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 26 2 (by decide))⟩,(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 22 2 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 117 [113, 101, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 2 (by decide))⟩,(pinD h 3 1 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0xcdd94242)) (.fork (leaf 0x1722dc54899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xf7de83ce)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xe1dbc24e)) (.fork (leaf 0x400708dc1b034050060) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x112e1e26a)) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd8daa248)) (.fork (leaf 0x1121cb) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x104e02262)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xeddd4254)) (.fork (leaf 0x1fe3e47b8e7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x15a2a4528a3) (leaf 0x120e3a272)) (leaf 0xc057923a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 20 4 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 14 2 (by decide))⟩,⟨(low h 112 [110, 108, 104, 128, 80, 48] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 28 2 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 11 5 (by decide))⟩,⟨(bitC h 36 1 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 24 2 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 123 [124, 127, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 2 (by decide))⟩,(inc h 4 5 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xca58d240)) (.fork (leaf 0x1822c456831) (leaf 0x12964b494))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf55e33c4)) (.fork (leaf 0x42004) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xdfdb824c)) (.fork (leaf 0x1fa3846e85d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x134838)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd5da4346)) (.fork (leaf 0x1ca33462885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1015fb260)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xeb5cf252)) (.fork (leaf 0x1fe3bc7386f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x17a2744681d) (leaf 0x11de34270)) (leaf 0xbd5732e4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 19 6 (by decide))⟩,⟨(filled h 1 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 110 [112, 126, 46] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 98 [102, 114, 66] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 23 2 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 7 (by decide))⟩,⟨(up h 119 [115, 127, 55] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩,(prev h 3 6 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd159b244)) (.fork (leaf 0x1fa2f45d83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe55c3250)) (.fork (leaf 0x1e23a4738a9) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x15a27446885) (leaf 0x11662526c)) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xdadae24a)) (.fork (leaf 0x1e2384688cd) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x108609264)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf05d9256)) (.fork (leaf 0x4007c8f61e83a06c078) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce2dc548a7) (leaf 0x124641274)) (leaf 0xc357f2fc)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 94 [93, 126, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 15 2 (by decide))⟩,⟨(up h 116 [115, 120, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 29 2 (by decide))⟩,(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 12 2 (by decide))⟩,⟨(up h 104 [102, 112, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 2 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 18 3 (by decide))⟩,⟨(low h 124 [123, 122, 128, 116, 108, 60] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 2 (by decide))⟩,(prev h 5 4 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x120810)) (.fork (leaf 0x17a2b45288d) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf3de03be)) (.fork (leaf 0x2023fc7e8f9) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xde5b524c)) (.fork (leaf 0x1f23846c899) (leaf 0x146685286))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10ce12422)) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xd4da2342)) (.fork (leaf 0x19a32462885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xffdf825e)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xe95cb252)) (.fork (leaf 0x1fa3b46686d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1422744d895) (leaf 0x11be3026e)) (leaf 0xbbd702de)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 19 3 (by decide))⟩,⟨(up h 128 [127, 126, 124] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 13 2 (by decide))⟩,⟨(up h 108 [112, 124, 76] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 10 4 (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 22 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 3 (by decide))⟩,⟨(up h 118 [126, 102, 54] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 6 (by decide))⟩,(prev h 3 3 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x122814)) (.fork (leaf 0x1f22e454899) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12e82c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe3dc024e)) (.fork (leaf 0x1ea394718c5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11462126a)) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd9dac248)) (.fork (leaf 0x1a233c6588f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21a428831) (leaf 0x106605262)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xeedd63aa)) (.fork (leaf 0x1f23dc5b877) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x15a2a452825) (leaf 0x122e3e272)) (leaf 0x11e88c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 114 [113, 122, 98] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩,(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 103 [104, 101, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 123 [124, 91, 59] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 82 [84, 86, 18] (by decide)),(inc h 32 6 (by decide))⟩,(pinD h 5 1 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x121812)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x12d8aa)) (.fork (leaf 0x5b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe0dba24c)) (.fork (leaf 0x1fe3846f8db) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3043085109211421841802) (leaf 0x110e1a268)) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd75a7248)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1035ff260)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xecdd2254)) (.fork (leaf 0x1fa3e47a875) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3403005089e13826048020) (leaf 0x11f637270)) (leaf 0xbe57523a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,⟨(filled h 26 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 111 [112, 109, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 11 2 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 122 [124, 126, 58] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(inc h 31 6 (by decide))⟩,(inc h 4 1 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd259d338)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfc5f13e0)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe6dc6250)) (.fork (leaf 0x1f23c4748a9) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x11862926c)) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xdc5b124a)) (.fork (leaf 0x3a03c0700d119c32048050) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x109e0c264)) (leaf 0x1722dc548a7))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf15db3b4)) (.fork (leaf 0x1fe3f47d87b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1722c454829) (leaf 0x125e44274)) (leaf 0xc4581300)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 116 [120, 124, 84] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 6 (by decide))⟩,(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 12 5 (by decide))⟩,⟨(low h 104 [103, 100, 112, 120, 72, 40] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩,(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 18 5 (by decide))⟩,⟨(up h 125 [126, 127, 61] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 84 [88, 92, 20] (by decide)),(inc h 33 5 (by decide))⟩,(prev h 5 6 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xb8418e483b84061e0a41cc01703560c5a41bc7c902961d2c3a8877c906b0b3c0b3832a90670a7c3bf483183ee1e0a417c03b063120b613e8101065920ae17782ed063e060c19a4829828604fc153882784e60caa412c03b0175208e0f681e70f0520863ce8780903f0454088877c903b02f418e481b8e261c8a3c7c78f0ccd20663c78664902f1e3c33148158f1e19823c6c78d0aa1204e3c6854e90231e342a6480f8f1a152a406c78d0a91202e3c685468f831f0427747b58f6a1352404c7b509a5201e3da84d0900b1ed426748038f6a13323c5c78b095d20063c584ac8fff1e2c25547fd8f1612a23fdc78b094d1efe3df849c8ff31efc24d47bb8f7612023fbc7bb08fd1ede3db844e8feb1edc22647cb8f9610d23f9c7cb08651cae39584248fe31cac21147898f1210523f7c78908251ece3d984048f8f1f1c1f947ed8f8e0fc23c3c78707c11fae3c383de8f0b1e141db47e98f0a0ed23d7c7af07491f9e3d783a28fcb1c541c747e386620b8a3f0c32704c91f7e193825a8fbb0cc410f47db864e067a3ecc32f03091f5e19780b68fab02fc18e47d38646035c07847d185ba0b7c05e47cf82d205ac3c047cd863a00ec05e478f8cba1e3c32f478d8a861e342a247c9829a0cb2393c563016615923dfc7bb090a1efc39347bb8f6e1eec3e447bf8f761efc22b47b78f961edc21b47bb8f6e1eec21d47cb885e10c401e83190386010418b47c988a6119c234875f08991ede3db872b084d1ede3db8789082d1ede3d987b7080d1ece3e387b307e91f1e1f683ef0f7b1ef418c81bf06351ef6011831703760c6a3e0c7b50f82135a3dac4c90f26132a3e0c7c10f7e1eec26284b30f8a1ed4235845508ae111421c8051085d1ed63c587c10f661edc3c487bb0e5613143e284c7095e1f0c24d84830f6a0fd420387bd082e109c21d47c5896a12cc1b0845c8f8712d4259848b06ca12323dec7b30f6e1e2439584b50966120c242847308ea119c22987b507ea101c20b8427086e10bc2188067039e0c623dac47508e612d425983ed07de01a40e883188f831e2c3e084b08f17128c3c584a48f831f043dd87bf093e1284245848d0f6a10e422b872709061ee6239836308e91c9e393846a8f6b1234245842f06ba10c23dfc7bb0f7e10fa3ddc7bb0e5610a23ddc7bb0f1210623ddc7b70f7610223e0c7b30f811ede3d987b707ed1ece3d9878707c51ece3d987850f5e0f341e783c5078e0edc1d1839d06860e7a3e0c7c10f6e1eec3df872b0f121224393846b090e11d423983f708121064214843f08ae10e421d842f0862109c20b840707ea0fb41f7806b03a60c62393c7bf0f661e1c3db87bb0f121cac3af87270f6210f41e6845507c611b41fb8451081210e420c84288f7f1efc395842a8f7f1efc3c4841a8f7f1eec3df840a8f771edc3dd83fa8f6f1edc3c383e48f6f1ecc3db83d28f671e143d983b88f0b0ec43c283b28f631ec422e47c18f821cac3c487bf0f761e1c3db846f08e211743af84550e4e10f4215841b08160fec1f283d10f630f141a483c68e4f1174217835b08611d7e22e844506be111a3e0c7c10f761efc39587890f0e1ecc22c845b088a111c3af83e507f6102c20d842b087a10fc2178429083210241fb83e30e4e0ee41e6805307891c9e1d8872707651d7e3db87b307a20f4c1e383b90ebe0eca3e0c7c10e561e243df87bb0f0e1edc3d987af0882110c217842b0836102c1fc83fb07da0f941e883d3078a0eec006839d07451eee3c387bb07cd1e1e1ed878707b91f0639587c108591cae20f879108411f063c487c108391e26207878908211f063df87c108191efe3df87bb07fa0ffc1f683e707b61cac1ee47c18f821efc20047c18f821ec41f547c18f821ed41ec47c18f821ee41e147c18f821ef41d747c18e421c7c1cd47bf8f621eec1f447b18f6a1ec41eb47b58f721ed41e047b98f7a1ee41d647bd8e3e1c741cc47bb8f621edc1ea47b18f6a1ec41df47b58f721ed41d547b98e3a1c6c1cb47b78f621ecc1de47b18f6a1ec41d447b58e361c641ca47b38f621ebc1d347b18e321c5c1c947af8e2e1c541c847ad8dde0cbc37647a18f4217c23d5c7a10bdd1ea63d085ec8f4f1e842f547a58f4217a23d1c5e70f430c942f2479f80120dec005479d80120de4005479b80120ddc0054799800a0dd40034797800a0dcc0034795800a0dc4003479380120d9c0054791800a0d5c003478f80020d54001478d80020d4c001478b80020d44001478980020d3c001478780020d2c001478580020d14001478386620c9c19f4781865e0c9419e477f864e0cc419d477d864a0cbc19c477b858e002a3bcc2b300151dde157800a8eeb0ab4005477380160aac00447718506001a3b7c26f00051db60f2800a8ed7078c005476983b6000a3b3c003038200023b2c1b300051d8e0d880028ec3069c001475f834a000a3aec16100111d6e0a980088eb300240a8800a8eaf04bc0024755825a00123a9c12b00091d4609480048e9f043c002474d821a00123a5c10b00091d2608480048e8f041c0024745820a00123a1c10300091d0607c80008e7f0284000473d810e002239dc08500111ce603b80008e6f00cc002473580620012399c02f00091cc601680048e5f00ac002472d80520002395c01f00011ca600e80008e4f004c00047258022) (ReplayFast.packedGroup 6 0x164c46a48d78b22235a473c58f11cd23a62c688e69097212c47448e58b1223a23f7c7ef11c9212e2c587ef8fde15da424c57b0fdf1fbc2b348a98fde15aa3c6c5410f19204e29f8812918714f440948118a762042406c5391021203e29b880e9183230440648ad8a6620323f7c7ef1159230629a87ef8fde1482453c5230fdf1fbc285479d8a1e1fbe3f784f4914b13e43f7c7ef09b920163f784e0901312fc4044807897a201a44dc89b1009200e25c88048fdf1fbc401489b8fde12ea400c49910011ff624b88008fff12543ff488d911a1ff23fdc4910ff91fbe3f787fa911b124c3f7c7ef08ed1ec63f7847a8f6f1edc3d847ef88be1fbc22447858f0a223240dc70f10351eb6388881a8fd30e2c3f4489991321eb444d479f8f3e22943ce86c3114d231646288c0918f231c46147958f2a22a2462c8c51091231e463884a8f2b1e543cc48c5918a1a62463c8c70d2d1e563ca8694918b231442648c7918e213a3cac7950f2d231633d88c4918f19e446347958cee1e523d1c5d50f45233646688bc919f233c46448d191a2232a471c8e311bd21e643c88aa91bb23742d388e091cb161c472478d8f1a22fa409c81311b1204640888da901f203c475480d901a23b2456c8ad0a62202a401c4b710051fee24787fa8f671ecc3e547ef8fde1fca3d9c7b30e551fbe3f787f08f671ecc3c447ef8fde100c3f683c90fd51fa63f487e50741228e43788a29253046c493c7f90651221e4438237064120a609c8828906f20dc196489f837a227a440c1bd11011efe0d687be924b1ef4012492384220c6a490c2310641247e0c58332923b0bdc199491b84460c7a48cc2a906591f6641587d8922f09ac195491584c60ca2489c0cd064124463cd82b0921f0644199490d81de0c8a485c0f1064524260d18316920f01cc18c490582960cb2481c2a706592406130832891ff097c19448fd815a087418f48fb809600d402e48f984d20caa47bc03f002a015a47ac27b05b523ce15e82b90f0523c6024804d0ef921ae06e80e306420bf419a482b905621aa477c0fb02951f063e085048f0b1e141e548ad915a155a476c8ad0ab123ae456855a91d3165c2cd48e78b2e1672472c5970b3121e643c85b891c721e42dd48e190f216da455c8ab0b91237e45585ca91bb22ac2e347958f2a1a02454c8a90d51236e456855c91b322b42af48d78b2e167a46ac5970b41234e2cb85a291a321e42de48cf90f216fa466c8790b81232e45585cc919322ac2e748c78f2a1a0a462c7950d09230e45486aa918322a435648a7914e1b22452c8a50da91e7e3cf86da917f22b42b048bd9156174241fc83f0e091ed63da84ea9137226c37a489991321bea45dc7b509d922e63e08506916f082c1028782916b1d3c3a2805c905705f4415833291670c64099806300e522c618e8047103922be0c783328ff30a3408f832c8f9b0c743e6803b018201723dfc1a9035e0c5c01c80568fcf062c199488186321ef40dc88808f5f010c3be475f85920caa3e2c32d0102052a3fac0790f1700ec02b473d908a1cf440e4787806e1df23e3c0e504920c7a3e1c1ef03d2211a3d8c7b108c51f063e087b58f6a1f0c3db87cb0e561e243d987c70f0e1e141e583c50f16130425987f500aa11123e1c7c30f761e2c26087c508c51f0e3c584c3100213043e184968f631ec43af87f508c91ec63d8878507961e1c3e387b30f121cac3e5875f08951e163c287af0fca0e341c587e7073a0d041cf478b8f161efc3fb847508e61fe42458363091922b618d8555042a154a43cc879064208dc2da4879910e16d2455c8ab064221e419185c501c2170a455c8ab066a171412385c290f3171443c85c29157171443b85c28f2b19f43ca867e915322a419588ab065a0a4c35348a991520c6435381410d4922ae45483190d4e04ec35248a98d4e0a7435248a78d8a1e6c36348a58da6224c368479f8dae1e7c36c483f8e021c0c41f88a386060c8241fc70310de1c0244dc6f111360ccc41f86f291371bc416f86f291331bdc37c889910d721ac19a48999132226c19948a18be609442fa485590aa084c191489f86321ef40dc885b00720c5a44ec219016a0c7a44dc6f702fa1be244cc6f710561be244bc7370ef9225627881f909e5224e0ae815f06660b141944891865609b41c4826a911f04c409a877c911b1e1c3e3488b8232052a444c5f304b217d2443c0d3063608f41914885864221f43be80b10199220e010804510b5220642d8875808a0c5a43cc87910e921fe13d82a690fb0184031877c90f709d415a82da90f303a4121832090ef039c075832310eb091418f4873864601fc06b80ee90e30c64037835900e121ae43582f3063d21be17f8199066921b60a7832c90d720ac0c0833290d301d418c486785860afc432c18d0665218e0f4831a90c30b3418d485f828604e409f832d054e09dc195485d850e0a143bf485b80da0c6242cc2d305a21e0a42bc2d505ae1e0a418c1f510612156053821301dd214e06f80f090a3049419447978f2e1a2a427c7970d1921363cb868e8f3b1e7436747978d0e1e5c344479d8d961e74366483b840e20ea3ccc7990d3d212e3cc86a090931e64351484781760c72422c31d02ea02ea421c273054d21060e581cd0efd1f5e190831f043a1f5a3ccc69b0f321a7241fc17b107b)) (q (ReplayFast.packedGroup 6 0x49c196832904ee0b0447a830d1231219e19580a7007601e402e805710720c6c43381eb03da079c411831710b223dc43d832890cf0c6c18f873b06fe0b0415b82bb10ce0ca43c1882b11ee0c5c0dc89230eda1dac484891b04aa24d23c4c64906561424191886b063e225403c84b30f120c8445288ab0f6e202445d85010a2a037c19a82fb0f821c9c2c285a50fe21b7c05385750076174c22e86e9014a0c6c29782410f1a123447087ff11a6201c27484fd0a2614ac46185710b02235446787ab0f4220c408e81130242049c08b832d0d76226c43e83290c3a1a4c499886904e622843de866b11f22464301824d061a22fc41986e50f2224f444c877d0f0a1d4c3fd863309ca13ec2888529101a15bc2bf88d711a21ea42ff88d90bfa1e9c47188e90afa15b440785250fde147c401820d09b520c618d824106560c8c19080df066a038418f803b00f2174c02e883103de208c10781eb0faa0bc40fb8317018e02cc48d88f7120e071c0e2893706521dfc424832c906300ec02b8839063e0c8439d8893123e21940bc88b5106221f4434483180760c7c02b88390e76224c43288b5123e05e42d285850aea0c84393852f0a1222542598789114a22ac3db88091176140428a848d0ffe201c27484fd0a2614ac46185710b02235446787ab09b6138c27d85110a5220342b7857f11ae23443d4860500ba1a443e0878d11c2234c3d0831b0c920cac36f87bd124620c43cd8911120e244c05880af018a1e0428e88990a4a203c2b6857d11d2238c3d386010c32233415e87750652187c2fa88f90bfa03fc442888f0cd220dc3a986bb1266250a39dc37f0401244e19087d51226003c39d809d124a023c3dd80269223031c40e87d502f2003c43e83170e9e095c4328893122120c62d285850aea0c843938509063e22542598789114a22ac3db88091176140428a848d0ffe201c27484fd0a2614ac46185710b02235446787ab09b6138c27d85110a5220342b7857f11ae23443d486050076015c41c805d0d221f043c688e111a61e8419588310402224c48f886502f205dc41588b510fa226c45b80b1015e02cc062877d111e1e0448d851d0ea21d4c19686bb1132071c0e285250d5e18cc3bf880f0ada15f447488e30f4e180430c88cd0fda0c5c47b8329109309cc12688f88fdb192419586df11121fb412a85fd0c3e212433488d8916f0c843ea89130e76027c41088b692930e1418d494790d20d344834945864601e448649438c6623624a0c12100ad24fe1918079127e242a3f8c30105f21fc249fc32304520c7c498831a927b11140e2844692770e1c18547ed865609cc3f64939853a0a5c14d8319065a04dc195493780f200ec02e88fb009e223a3c4c7890789247648e8332926b07140e3877e92671abc15286b0911b07ac44687c292630374497c235064124b6027877c8fcb0c6c11f831b063a1f944958241063124761c0891c92570c8c03c87d28fcb0c8c19987e504520c7a3f2c0dd046a0c823e3c7c706691fae35786b1028a051c3be47ed849e23e23c4c839078d1fc619a80df06411cae02e834700bd1f76190831d01661f723d9c5f301e617d2446c03f062d1ec610b831a91370c6443e8906900b147c45b851c913b158c44e85648f031b943e786e290af13cc04984f090670a8441947938f26215a3adc75b0f01229623a806508e5236e0aa81570f01236630c861711b218ac31386410c7a22f43cb86710cde236c46f86bf0f3d222e19680fd111523060918291066522a607f832890930cac149827911f1212e310863a8f33188431b48798bf2183a3d1c5f90c29237646e87a291cf15e447348e58af22392456c8ad0ad11e763ce85268fdf1434293480389be13da3fdc7fb1005213642687ef10f21e64425884911522304453c8a70f3b1e74452880511361ec444647858f0a1eca3dbc7850f6d1ff63c287fc91571e14455484d8f0a21323f7c7850fdd21e63c288788f331e143cc484b8f0a212a424c785109122a63c288a891831e1446048a78f0a229a3cec7850f3922963c288a4900b1e14402489b8f0a226a446c78511191ec63c287b08fe70b6414047cb85b20972405c2d9034123b617a82e491d703b40c447bb830e02423dbc7b70f751ff63db87fc91571edc23e47b38f6611e23d8c7b30f6120fe41f870891331b9c44c479f8f3e1b82462c8c51155232e46588aa91b7231435b478f8c8e1e3a464c6471191236632288c8917f186c31748cd8c3618c23d0c7a10c111e963d2860691a7234c46648e18ae6160a3c6c52d0f1922e645c851a8f831f0428c4801917214623ddc7bb10011fde3fb88008ffb1eec3fe47b38f6611823cac70b0e191fa61ce87e8918f231c3ca48ab918e1ae246fc8c70d651e563ca86b48f671ecc22547b78f661eda41fc6ff107d226637588988f3f1b043cf48c58cea2312465c67311891e3e32d878e919319643c748198cae206245ec6551031205e32988168f2f194440b48158c9e2052427c64d1029213642686108fdf1fbc2fd484d8fde17da3d0c5e30f411e962f087a08f57177c3d547a98bba1ea23d3c5db0f4d21e643c87a48f47175c3d247ef8fde1e8a43cc7ef0bb123362d988cc919f16c446748d18b5e2342471c5ad11c51e663cc887891bb16a443c47ef8fde23723ccc7ef0b55234e2ca88d291ab) (ReplayFast.packedGroup 6 0x8bc3e8c32301aa24fc49580cb0f7120f63fa83330f860c74190822f01aa24fc41e892b01921f4240bc81710a21afc3e6884f0f3220523fac7c306460c7419080d50fea1ec403c890c8feb0c743e18323064224ac06e831f04521f0c1918321063a24ac06e831f0636089c191831d00f224ac06a893f0fea032408b8113103a09044a3875b127220f23fac32301ba0c7c03c831d01aa1fd449f8839019621bc3f282410eb6241c49c88c4905b20b40a489029183230449347c384760c6a428c8510f85205640a87308f6b1ed440947fd8ffa144a40bc8171251204e4098888902320443a5480d901a1d2a458c8b106391fe614787f89217242c191485d90ba0c8a42bc82d04fd21e63cb81de8f671ecc19148bd917a21e23d5c7ab10ad2326464878f0fce19023fcc7f905122512419c833065920f619180d7127e1ddc41e47ff8ffe23b24a3c0d11135246641389390272246240cc8191131213e42787308f531ea44a3480f901e2132402c51f100a14723d3c7a70f0d2286450875291db23b4403489d913a23b4450873e914f23b4453479d91da1e72428c85111951e8e45087a28f4b22843d248ad913a22b2400c801113a2382426c89d0ad91e1e45085fc8e63214433647fd8ffa13fa3dac7b50a551d2e44e856e911322742b84947914217fa42bc8a10c0524a6428866e90f3214433848198c862062458c8b11039206631188510c7e2062400c7b50a5e20023dac7fd0f6a13f443c831f1252215c28448798ffa1ed444a84fc913b227443c831c91432284194894711120caa3fec7fd11db12d43cb84b291132224476831690a319ac4168668905720ac175886490b708ec11a88530641237e46f831a905f1ef40db882f10b5218643083228ff31fe442847558eaa1d2c39848a991be07a43ea4915922a0ca2416c82d115122c645887868e5f01e4486487f90fe0cb23d7c7c90e92223a463c839118e1ebc39780568f5f20e446380570e9e1eba45ac8b5022622ba3d9c0d910b91f1e0db87c690bb028c48647b58f6a145a494c7b50a291ff63fe892891bf07cc18b808d03e20c723cbc07d0632077404183228f8f1f1c18c4825904a0c72429c853064522e606d88b8918b0e14185490182fe1df241ec8a3061520ce13988328ea7188c31287530c3d22864a388a106551ec63d880a706451d6e3ad883c90f3158c47e85648ea718743a98878922b24541c4890090332064462866f0f2e205c3f38638900b026c402488391060c623fbc3330fee247a410c333023a247a398c7310ef9231e41c80588e8b247c3a2890e8f730c6403c87b8900b201446388208e7311140258446900f201c39c4853819e214a462c671118a237c42e47e3863a02243f14947928e1ecc18b485d8d7e1f0a44ec5630aca227410d8320918f147c28e8209013e0c823e6c7cd118d1cfe39f885d1099229e42e873f114d2006400878c8f3b217439f879c8ffb1ff440448ab90ba22aa465c7cd119523163e688c48f871f0c3cf48df8f9a237a39cc73f09c524a639f84e68f6b1ed428147e38fc60c7243ac87503d20c723fbc123124d210e196829310851d6e16f817b06651d763ae875a8f73035c01d89068f8f1ef40dc87c710b522e6191807912191e663f38798904f04e409f8827065923f605988fd064120063da88010a1222e4278836909e51ff642e87fd091a122c3dc87f68fcf19243f3864a8f9b1a443e683290d2624a4460832c92531a4449486928f9b1a443fc86928f871b7c41a86dc8f6b1ed439fc4d90e7e136a42ec3c710ba0ca40d783c490bb0f1c00d83c49173140445c47f791561fda3d9c7b310ba0ca243ac1eb10ea1f0a476c5f301ea17d2431c73f10c61f523a3c05700be1d1c39ac7350ef91f8e02288468fc304f43be48ef865a04dc4774771866622d408988648f8f04fc195487790ee1f1a478c133027a23c23bbc38506351d9641483288f9f0cb413882a312311e4e37287930dc51db63b68908927f0c6c49f824106311e4e3c987ce8ea718341b5860a928f17cc07b85f49217038c485486181ba242a3f2c847123e1cfc3f247e78c6a0dbc319493f927e0c8c03c80a3121921762f982530be920ce196883310ba24624a0c019128124fe49f831d047e0c6a49fc93f047e0c6a4a4c89b0641251647b8328927f0c8c03c893f12151f96449873a927f24fc19187e5128a25241838079007605ec423881d014e1f9c08e812106520c6c08b812702261cfc430823504820c8443e894690c30cb4053832b10c209cc4818919063608d40ea832101be226c43e80b1066a21a43be829f05461ef43a98891124623e43bd87650eee1dc43f087e311da099a3f3c8470e7e01e402b87e70f9a20e4449873b063d1cfe0f7831a92930c8c4a2803b127e01e43f2894912721cfc08e8113022e0cb414a889b063608d4190473f8e7e029c01d807900ba015c39c88390e5a1c943e2832b063624c411a831f0f120c823e2c93905320a4c483885b10da1f143948741066d25264a48323128a00ec49f86fd00f21f943d68707061624ec4358321063e037c3ca883f0fe2219c089811710fa251c120831a90cf0c84053803b00f2017402b883906361e261208947018e20743ea817903de21f439d874f112621923f8c3230642037c19a82fb01c21fc443580a706561e24433811d0242))) (q (q (ReplayFast.packedGroup 6 0x89c3c885a50b0a15d428488ab0ffe1ff418f889509f6144429487b50b02235446787ab101a15fc46b88d10f52186430f862b06521ba4190864906561af418e845d118e017447b88fb0e721cec39983170fd21e74453880f115a15f447388e511c623743d387a30c2e18a432188bd11421dcc12b88f91212245c3b78763101608843ee81fb1235202e40587f30fb61d9c42b48a191561ffc27d85110f3a203c2be88a7115a239c47187a711ca237445087fd0a5220342bf88d711a21ea430b87a30c5218fc3da858111aa233c3d5880111a61e9430c88cd0c56232440287928fab221c19987c3065a04743a4831b063a0c8c3e1832d00fe08d406b832110c20c7c113831d0e920c8c06b87c3065a01fc18d888706661ddc11a832110c20c7c43987eb115224343d887bf0e76224c3ea8241026e0cac49c87d30f161dc443e88690f7a003c4918891062e1dec127876d11e51d6e18d888706660c743a4832301ae1f0c196807f02ea1f243ad82350642218418f83110ebe228c113893e8fd71d242e9831b063a221c199817506461f0c196807f046a169406b832110c216142ba88730a12090424688a511561ffc3fe831f112a13ec28885290f6a160446a88cf0f56200446987a50e0e1bf442d8795107e04c40bc81770fa6243405880af018a1fac447881f0a3a14942978811101e15fc2be88d711d2234447187a90f4e186430b88cd0c5a23243c0874d10ca05bc41b822700b91f2618e874906461f0c196807f066a216c18d48738e9221ca3afc939026e1d7c18547af8f860cb43d789048e9308ec18d474d8d7a0cb43a687490c161f2430980fd02e218a430e86e910311e4e3c9889d10962262443c88704520c7a443c7c3065a08b4191807f0636221c18e80db10c208d41904887910e23123cac7951035231611788c50f860cb418e803b00f6207418d87d10fa622c4187885b066922c649f80c911620c823e8c23b0635231611787c3065a0c7403d88c5061e0cd442d831a918b1d6c18e822d127e228c18d88c5046a090449c87d1064121ce3e1832d063a0c8c051887290730c7401d807910721d1c40e484b9096205a3e1c7c306260cd418e8315064624ac190807910a524ae11a831a8f870c743e180db063624ac3d882130e5d24ae18e803b12560c743e1885d066605d406d873d10ea20941908797033a065446d479782c6236a412c235063521d618e87c310ba0ccc0ba80db063621d44958893104a1e5c099813d118222bc0ac832910520a2c01d881d12020c7c39d883900b61d3c39a472f8e5e0c8a460c8c106da1d92480c0ab120124ae18e803b06360c743e1892b0f62084c45c492b92560c7c42f831d0f862174199817501b61cf440e831b10ea20f448f88c10e8a243c3cb88210242045c19488510efa02c439b8321044a0c8c3bb87b903ae1fd23bec8c10efa064c0cb875706421f5c05c88eb0fb21d6441a87f50f7a075c438485190a2210a495c31d0f86036c42e833302ea20740548321046a0c6a42fc31d0f8621741998175123e23043cb882902420ca241ec31d00760c743e1885d066605d418d891f107a0c8c18e87c301b6217419981750f2e230442f8079121a1f4c0b6892a904b0c7401d81ff063a1f0c42e833302ea036c4238099104a0c8c03c890c904b08ac4128079064620f611d831a904b0c743e1885d066605d406d882511be0c6c01d873d107a1f8c18b8797116a25043e3832910fe1ecc0ad87f7121e247c4148117106a1fd411c8948906b20d40ce875d061220b40b9487f90ba0ccc18e803b12820ca43e180db02ea1f8c18b831b0f8e22d441288df0f2e21fc48682cb02b61fd411c87f7123e0c844148117113521fe42e8333063a00ec4a083290f86036c0ba87e3062e0c6c3e388b5104a237c3cb8095012e1e2c3fb8821022e20a443f82cb0fea07644a4479783920c6c3cb831d0f862174199817501b600ec446881d116a215412583230fa624b419588970eee1fd419081d51166031c05887e10f7124b63cb831d10ba0ccc12587d30f860c6c0ba803b027e059449548b5916a0cca42ec22f10b9225e06d8881027a06f43de80db110221a4099889690bb0e0442e4739888a111c39c892c92570c7406d881d033a032411a832090bb0c7401d885d0f86036c1168229064622e4495831f00f21ec443b80dd12160c6c19083350eee220c19588f1105e227c18b87f50ff2237c44681fd10c607b4422875b11fa030448e872b05ce0ba4194883b104609cc18288ff046624841268841120d23c618d831d0f86036c191807912160cd401d8939026604e409e88f100be1cac02e88390652230448a8829104e24643e788ff0ed20a7c150824d10661e443be87430ec2066c446476186361fd410081b5037a1d843bc88790fbe1f2c0f04883863a08b4191877704520c7c49580dd06421f0c45c831b0f6201e406d813f105e0c5c1198882905f0c6c0f5882f0feb1fd418d4851827e05940ce47f58706248a42ec85d00f20c8c11d831a90bb0c743e180db10ba08ec18d484390860caa450c7a311411f0e3e18235063522c611a831a90fb0c7406a8063018e21f40bc88b08f871f0c3fa8320907b0c74045817710491fd618d87f504760c8a3fac0a300f20c6c18e80d5047624323e1c31d00761f0c18e83210fea0ccc41e8939052a) (ReplayFast.packedGroup 3 0xc7444387490646035c3e4881d0f860cb403f890d0f621f4c45787bf01861f9418f47c9863a00ec44383330f860cb408e87c9063a221c3a483230f860cb403f831b0eee1f4c06b890d0f62241443688ef02de0cac432888110c2089c18f486190c2030c19088a90fe921b63e487c3065a1d24191807f10da0c744438333063605e406b805d0eaa090448347c9863a00ec18e87490646035c3e1832d00fe0c6c443833302ea1ddc3e482350642218418f87070dfa216c3ca883f114a09042468137026224e4439817902ee1f4c43b890d0f62174c3f588a90a5e1d6c3ea83290232056407e882b10ca1ebc03088690f7a)) (q (ReplayFast.packedGroup 2 0x1d24191807f110e0ccc40e87c911160ca23e4c88706661f0c196811d063a221c3a4832301ae1f2442387c3065a01fc486891f012e1efa40ec31d110e0ccc3a4832301ae1f24423881d11be1f0c196807f0fa624343d88131026a207c457891f0186224c04b831f0e760df441c481f8636207c058892e8f7f) (ReplayFast.packedGroup 0 0xc6c120823f06320c7401d87c3065a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000220002000000000100020000000000000100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000220002000000000100020000000000000100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000220002000000000100020000000000000100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 113, 128, 169, 185, 189, 253] 0x2000000000000000220002000000000100020000000000000100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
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
