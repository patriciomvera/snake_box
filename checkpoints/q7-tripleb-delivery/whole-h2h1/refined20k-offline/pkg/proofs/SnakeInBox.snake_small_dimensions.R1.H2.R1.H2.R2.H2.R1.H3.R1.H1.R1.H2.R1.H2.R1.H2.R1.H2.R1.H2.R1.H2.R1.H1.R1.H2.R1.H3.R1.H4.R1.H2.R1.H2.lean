import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101e9)) (.fork (leaf 0x17e2844f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61d439863) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1161a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b43284d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45582d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x102169) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134838))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b452825) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6789f)) (.fork (leaf 0x13625449883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c53867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e27c4d897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56831) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61cc31853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d22c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b634c6589b)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1ee2dc59837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x104a07) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0xda1942682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba36c668cb)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10e1b1) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a839) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1161ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x1822c457831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec39853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43a869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1d239c728e3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762cc4d83b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61d439863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17e2844f88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3746684d)) (.fork (leaf 0xf61dc39863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x10d1c7)) (.fork (leaf 0xe21b42682d) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c678c7)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61b435863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c456831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13625c49883) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2544681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1422644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232462889)) (.fork (leaf 0x10716d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a29451825) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xee1d439863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x16a2744c895) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2dc53837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12581a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c698cb)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1622bc568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc3583b) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e27c4781f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e42c839) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae31c61847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2ec5b8b3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023f44087d)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1be2844f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b448831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x13e2744d893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d454839) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a625449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b897) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4578a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22e454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0x10616d) (leaf 0x121892))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61ac2582b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c234448851)) (.fork (leaf 0xfa1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045f8b1)) (.fork (leaf 0xd219c32849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1be2fc5089f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c4578ad) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133836))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b43284d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x10f1c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1021c437851) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x15e2ac4782f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec39833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5388f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1da3ac728e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239464869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61dc39853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1151c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10d18f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf61b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x10e1d9)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d44c839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10813d) (leaf 0x1121ef)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x106a0b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2844e895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea39462865)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762cc5583b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b42682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x130830))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x112a23)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6589b)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0xf21d439865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c698c7)) (.fork (leaf 0x102a03) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11a804)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc51833) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0xea1cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6d05a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14227c4d897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c39e84eb953a2a1a272c2b70c9e1a8c32444dd907623f226dc25316b2093226cc905178e240a268c1bf15e5133e54b8a4915c512ee54e8aa106a912be4cd899d051d12761cf8497899a1282249c95b12ca2c3a245c90d0915123e21a88e7091724441494483899a023c100447b8ce62674324446f95e61c1c5d4870088db03b4077829088d722dc45d828e88ab082c5a48206887b04f43bf808f09aa080221acafd11c608ec473443389761d52218c33506660a32217c8b5127110b618c831f05210d4614f8351067e01ea215cfa91f710cae1958e0488530cac701442586563802210c32b1bfd107e1958dfc85930b2468b43f5859234521f8c2c91a250fbe1648d1087db0b2468742d985b234221f5c2d91a0d0fa616c8d0487c70b6468143e185b23402170c2e119d50f761708ce887b30b8467343d185c233921dfc2e119c50ebe0058cda875b0bb4644439985da321a1cbc2ed19090e4e1768c82870f052c63342e585ca315a1c2c2e518a90b9e1738c4885df0b9c62342cf98720bbc1678c2a86930bbc613434795de151208ecae9023902465768090855b0ab44128b00868b170c3e343438cda1c121a0c7090cae1b5219dc0070fae1e7c406432f8c7a18fc587405580aa0144029862110022bca195cdf9000237ea194cced0cbe33ba185c1bb15e50c26040807a860f267c4d0828e860b068c36b405b85e6016c17d430395e21b545c086d285d7317c63082e38af62bd2170ccdf056e338216cccfd19fe04f2166cced168633ba165cd191a3605a60b4817515e21a7c57942c99a160af4686414d999a332c59e8ca281a7034c65b400b8016331c65b82c700160b7c1768cc7029a31e46448c9b00160bb40a58cc7029a33246578cb11946325c643830318ed0b1e6468b3b191d053665b8c6f166631c2005c305029a0bb464582df18fa0bac63682e518ba0b2c16482cd05b20b84163800b1f6e3ed45f6400b80162fea163c2c718110b861708c1285b30b6461042cd859a30c2164c2c918810b2e1718c4e829b0bb416f814b05ca0b9c64f8ca1191e322463c8c7b18e231a462b8c49060e0b3c1658c291856309460c814d182d0c1e61c860f18690c1617682df029632cc65a8ca305fa326c6448c7b0607319c62f8b2f18c10bf66518c8d166e323a177c2ef182a0a5460b42ef85963062176cc7f0576320216fc14b05d631aa0a5c2ed05de0b7c16782cb187630f461a8c291856309460c814b182d0bbe1738c4a85db0b9462c42eb85d60b9c1718c4c85d70b9462d42e79886000c62242e598a20a7c62942e385920b7c61f42c9859a0b2461742cd85b20b3460f42d985c20b6460842e185c20b8c7da8fb317d50b8e0058bf885c30b1c60342df85920b3c61642c9859a0b2460e42cd85b20b3460742d985b20b7c7d98fb117d10b7e0058bf685b30b1c60242cf85920b2c60d42c9859a0b2460642cd859a0b3c7d88faf17cd0b3e0058bf4859b0b1c60142cb8592302c16582cd1f5a3eac5f142cd80162fc2165c2c717fd0b2616482cb1f5e3eb45f242cb80162fca164cc01058f2bb45fe400b95d22fba004c00916fe002a162c00916fa002a161c00916f6002a160c00916f2002a15fc00916de002a003c00916ba002a002c005163e001a15ec005163a001a15dc0051636001a001c0051632001a000c001162e000a15bc001162a000a14fc0011626000a14ac0011622000a149caef15d62c2a148caed15d22c22147caeb15de2c1a146cae915da2c12145cae500150a2656a800a850f2b4c005427f95a2002a13eca6f001509c6535800a84cf25dc005426590aa001a11dc853000d08e64288006845b21340034227901e000a112c80b0015088e349800684431a44003421f8d1e001a0fdc68d000d07a6345800683a71a0c00341b98b3e001a0dbc59d000d06d62cd8006835f165c003419f8b22001a0c8c58f000d06162b180028307156c00341818ab2001a0bfc557000d05ae2aa800682bb154c00341558a9e001a0a9c54d000d05462a58006829f144c001414d8a22000a0a5c50f00050526003850d0009051e003850b0009051600385090009050e0038507000905060038505000904fe0038503000904ee00185010001048600184ff0001047e00184fd0001043e00184fb0001043600184f90001042e00184f70001042626e8008820f136c00440fb88da0022079c2cf000903ae166800481d30b2c00240e385920012070c2c70009035e1628004819b0b0c00240cb85820012063c2bf0009030e14a800081830a2400440bb82aa0012053c153000902960a880048147053c00240a18296001204fc149000902760a380048137051400240998286001204bc10d0001021e0538004810b028c00240798142001203bc09f000901d604e800480e7026c002407181320012037c097000901ae03c800080d301dc000406780ea0002032c0730001018e038800080c301bc000405f80d6001202ec0670009016e0328004808f018c002403980be0012016c05d000900ae02d8004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bea186c30d15f51d4e5458b028e9700245734749950a2c0a3a2c7c315f11cfe3aa8af48e6726e45804725951a2c0a390ca8916051bd65438b028947128c581456b849e2be2128c25115f1136e26d8af889eb0a7c2b544158f8a2be2208c7bf15f10f663dd8af8872f002427a42e78822105458640b187b202c466a8ccb0c6e3332163cc8d191e171c57f40b18dea0e5c65b82c7072e32dc37a80b105ce32a46488393037e0bac1c282ef0d120d246118b2318490b1e6518ca7058e0b9a058cc8d0162323a38acebd0b2e3afa389caf90f7a2ecc3e041ab83562bc2383c7cf0af217da382caf302de04cc185470395fe2f242e946ff9a9e1c446a8434395e61c241a146898d1230da1cbc397197d12e625c8f7c8def12e47bd46f5872e3302175c2eb18c506fe0df8c728ddb292c51346e5807a017c17a46d19eae11947ac46cd9cd60c8473646cb9b421e5c6d146c79d7a244c75f40e185e6038417a46c58e36079c14986c3800a0a42360cddf04f2377235fcdaf1b6236846d18d9516b6363235ace6b114a39b2358c94d128e0b5417946a98ff21eea34fc5c30f751a6e3e687bc8d2704e4200469185f62c8417b468f85520d52346c2090402100403983a88d1728dc32041c383862bca2ffca9715262c3a2e6cb01153a2a8457e82a90789125e24b8b028b4b2c0415484b707890ebe22e815f08710e6635186ab051d09e63ff8af904f10e1e57c825b04950c960fc81f705190c4e2c5862085fb2bcc33b85a485db0d9c4898afc85c30c4c57d42df8d761af414742d996020e5421d83c4859b1adc357828e85932bd43ae8ba50eb1052e329875481a739ac1928e6c80170b3434582c905b20b9467d82e107320e1c005814b05be0bb466d8ccb19ba323417e80d3191e33342e68c6081a7319c63d80d3191e33342ff8c7081a7322463b8c87193a32bc0698cc2870f0e1c64b83af029a32aa1ccc3af029a0e646578cc500163372345c2cb1a490b3669c8d370d16349c1668d288d170b9467b83eb07ea0f761658d2285cb0f743458397198a0b941cc8cb08d1733641cb8cbf196e335c6668b3f19950e5e1728cad19560bf4173c2cf19250b96167838719310b3e1cb868b0d1a0b941738689059d1a361758c648d1706fc63a46898d1230cc2a18c348d132bec3448c350a8230ca344caf3186a016461946879bd6001c6f646859c4a0014713468395fe38cc43d468195fe3bbc4b48eec8a5f1a042978b011e9a291c7a7468195e23d342278f4e8a5f3d342258f4e897312e47bc85fd1eed12e6580852f1ef212e47bb452f8a5e2c0a33ecf99058a3e6a1d6cfa100123e8a1ccc387193a0eb40df82df18f10e1e1cc867d05d60e1a33ec1bf18ed0b2e68c82cb15f21afc68d46798cf2386415c8e168cf32bec70b88411c3119b657a8a9b0cab19743aa4647825e07240e141bf98de163463841bb9cca39e473d8e6b1cda397c5b58e5481372bcc0dd809b037d191629286d68c8719b43814641944e2f3a31fc75b15e918f632e875a8c3f04f42c6877d0401187679884131e65186658089bf1786270230ac8e115f90cc63a98af4864f0cc419382908c27113c02d44b9897217f458044a7894e2c0a308cafb085a0a4402585028c1f2c0c55f8995150918264c5898d051d181e3688af082d305a43548af88c07230c57f45fd955e2bd20c8c625032217c631882928bdf0bec02d8b01079a0f1407580a3052117ae09b82008753102c2068290874f02cc05a828c82130ea41d3828c820f0014084810705a117a657e88e7178623a20c8c625032218822efc8e315f9177625b8395095917564dd8b008ba724e457f45d1947a28dc51f8b0105520bca2dfcf3113de3cca2dbc1190a11169637f8af28b472c0420681190795168657c827b0b3f056c26d421d9b4208746d1459d8e421c94587450591aa14122cdcaf90d421d343de452f9eee3de42978a9f15f916663e987bc8b2f248c48e82928b2b161c1834593968a070211bc5a7046e1f022c8c999132e0a3a188c31115f5163e6aa8d6a8afb18cc31a85528af70dfc58644d991d62bf20c2c587030a13622b6c907172a2412125c24b15f115a657981c5168e13422b3c6510c9115967b082c11ec5144657c82730a21158e4b384d88ac33a3c752455d9df20afc77d45599f0615622adcb6d0951147628e8f8c8ab314747c5455793d2279c58745558d2e19cc27b455395762acc587454f8a9e189a2a8c5d10bae152c2a7cb870c51153655d87fd15cd152e2e885d70c4d148e55f85228a8b168c2b5453d8e6a192229dcaff0b6a24e229bc70b0e1e2c3a298cf31081e3cca297cf7709823de2291c83f11f9148648f8b0e8a3b3e1c1618f888a371d3c3a6828e83d3233c0f445198ba6177431345178c422e5c31145158e961d2414745138d4e289a288caf903de09220f4c8cd051d07160e28af2836b06d40f482928a1f06dc149450d95e21b3c5d686cc8a172ad455e8b0e8a130f245b183ca842736841098da2849b093457c448f891e2bf2124c24915f1141e3fc87be8a0b234c147450395f60c545b28310862b0c5457d44df8586137a129caf904f6094a280c25315f113fe2528b0289fb0b5c169828c89f72c041e283cd0146102c14844f995e604e422d830a845b23f4116890289ef0adc39e864f0c9113c609c83f889df) (ReplayFast.packedGroup 6 0x184e02d8613148e2bc242ac65b052509963b082650ba9214e3e688518d4e1f1a20ac17302be2bc43e681690829213e26084b70e4121364f589ed0525212e0b9815f15e205a42cc484995361bd2240c4811089211e13c82730f01164e579859309a1211626086f484df09bc1418b0c908704640d8483d8efe07ba41cc1f503e60a3241bc037105920d613c827307b120ce099876890630e8c1d0828c905f07240e68290905b0aa422482f290530e742fec4b7095913062fe84c116011a2e353868a904b00d40bb84708b7716ec27a48219322264c147481f95fe21e23dcc94d06f22bf2267caf90d321f343a242c5929e0b143ef84ce8f5b3c5479243f19e123b941f847ab9d823b4a3d4ce991d651e6e74c8eac8f3339c474347299c8a396a343ce451cc11a0e34386828e2f369c6de46d59b4e370a362cd7b1b211b066bd8d9687db0fb46b542cb8596351a342cd2d1a8d19e61658d40883f34b46a043d186921b04739434986921a1472e43498cf20d241e8841f1c1d19e633c8e4686931b141a487ad1ba91b1634d87ab1b7d1a6e33f87a91b5119fe33e879b1b2519f633e87991af919f61f686d51ad90fb61f083ed1aad0f8616583e11a850c2614f801308620c22165c3bf059634ba0bcc17315f2057c0bc869b15e100be007800d052a014427e802e8acb1c5c0f086c48a7b1ab44c382b70ce6194c29e4545919e15bc14f87410b0e15122a4c9750a9114be567867e89af2b7c500446995ba20a21c1cadd0e5102561c18094824b11a4092412389ae048a167c2cf0f710bae1678cbb05d619f466943bf859e0efc2b28cbc897314bc25c47af8f5e12e23d9c52f0f65206e3d787b290333cbc79f48179e5a3cfa40acf2f1e79204e7968f3c90233c3c790480f9e1e3c7a406cedd0849202e75d8ece900f3ae476747ff9d763b323fdceb91d991fde7478ea68fd33a4475247e39cce39f23edce691cf91f167348e7e8f870fbc728432b9b920caa3e0cdcb06551efe6cf8db28f7b367c6da400b8016358a3ddc00b1ac11ee665d83be859f1ee41678c948f73324465443ad9f220eb21facf8f07590fae7c88f9487bb3e3c7ca40b18162352a177c0b11a91002e058800b1a990b961778d3081631ee41ee83f507d602c41728cf88f730bbc69a47b585de34ca1d6cf93075914767c2851c89733dd425c47b39ee612e237bcf710ded1ec67b786f68a5f3d2c29747af9e9214ba344cf470d111a067a2868888533d0c21444259dd61092210cee908411576773855d0d023bca2aec55d1dfd1b0672c86858cf2390a1f7ce1507dd0fa670983e887c738441f146839c1a0f4233cc41f0d061a1470586791c351a163428e288d071a0c71b432b9bb60caa1c9cdd907250e166eb83848d0f374c1a4441f8f5a107c3438dd10d823782343c6871bdd1eb66dd87ab9b4a1ea66c7879b9af21e666b486d59aa60fb669f83e1859634aa1dfccd105d50b2e33e82cb07da0f846788ccf077d0b2e1658d1c8cfb32e42b2cc91194906fe61281be8857308c0df43ad88560eb433e8f9e875b0eb47d3442b8856159433e8f9c8acb0eb47d2452f8aca3d7c2978f548acb15947b446898d123d742978f528d1315947b3442988523d6c2978f50885315947b24425884a1a0477b44258aba3c0a210c4210d023bd2210c55d1e010fc61f886811de10fc62ae8efc87df0fbc1f886791c450fc63428e3087df1a0c71f43e987d20fbc33c8e2087df1a1471743e98d0638f21f1c3e307d219e470f43e98d0a38b21f1c6831c750f461e883e30cf238721f1c6851c550f463418e3886570cac1e886c11bd10f463438df6872710a41c986c11bcd0e4e3438df4870b10941c286c11bc90e163438df2869310841a486c11bc50d263438df085df0bbc1f880b119ea0fa2177c2cb1a410bae17583ef07c60f4467942eb8596347a0dfc393037e0bac1c282ef06921a22331c66315e919164c986530e7a192211bc279046d190e57987090c8519063208a2708ca2bea088c2b70722045c08840ab95e21c34322407b853e02ac047807a8cc32bc451b86610da9173654d85cc8acf0adc2b345b7960210342db4797856e05b409a8110801300245734795853e15123c7cabf158a13c22a6c0090a990d061a08af088f70adc23d449d893a2c0a3c5cccd0c6e332a255c5f5171a17ea127caf904962d3c127409180ce163404844a5960612ac5ac84a48a1314245804555933a1552054c2bb01511c063808af2895312a458144a189422c0a3c4c4ab16051d663ac8af48ebb1d7457a4787800e203236bc6d715e10d561aa8afc8f0b26f4580478385862b6a279c2c509e51e063e08af88eff1ef457c477d91ca2bf23bdc58d01210a5e00082968ee7239c57e455f8006157a3b5c2bf12fd0f161e28b008ed30adc088435386a62bf21abc35715f90d661ac8afc86bb0d7457e4389857e0e221adc35b15f91a5615e86948ecf0a7c03d4471852a00ba0e0c1c115e50b4600282d0879b0f3458043c387862c021e4c3c916010f1e1e38b0087970f2c5804157857a055a160c2c108e106f60de8af2836706cc57841ad835a2bc2036c00300d906c60d88af08cf704f4577867a8c930adc324430f861e2bea3b1c9bf16011d864e08b008da71b4c578475f8daa2bc2367c6cf15e11d6e4e18b008eaf0b145714317862e))) (q (ReplayFast.packedGroup 6 0x15de2bb829293fb17c431445cb95f2172c4fe4a1b8e8e28565618a8e941f2bf41ae8b2d06ad27f6087810b13fa2be24fbc9f716012816578843f13e1280e1bd80030521280615f8b0c93fb1f34352877e93ef1e145d1875a93e71ce457a49f1807e06aa4f4cb01055217ba4f3ca9b151d277e1048b310409270e4e182f4939f0ddc4dd481f95fe207c43b851a8a0f1a6428349c380760a4249dcb01051e208449d49c18a0a2a3a267c4cf15f126fe140830a9307260c331cabf151d133e3f984ce879f046420683ce8237046c3318b00937b16f443741e796061354463872083c3353c6a881e103ce0a422f8c62f0be112ee54d84bb05522c024ddc2a908760bca4dcc1ab014206b24acc625172218a2474c2a305f522be29f8624911f03cc148484195e2197451b86ce8a871fe4435405980b2150c57d477d806e05940d542b990820ae457d45078b86141a0e0caf3025e07240e044d995fa13643be442b95f216d43894329865210ac4744329960210ac795881912ea223a172c3291a7a2bcc5788d2911a60b946a28d58901b10ac45747b58856223a3d7c42b0f5d1b464ac880c87e31b444ac83f0885310ac214455d92b2157234dc3290f691a0e44f868287c7227c1f141bf865206fc34d8dc287d3227c1f447c3913e1f0a177c32905dd26de19482e4859706fc19482ca81630ca405843498652227c0df83488cff0ca40df867e87a306fc194889f07a23a1a33cc1bf065219e24d9c1bf06521a6c6de43ed865206fc1f643e1865206fc1f043bf865206fc1df414d865206fc0a6467d865206fc33e8d96903710ac40d44b9885612e23d9c42b0f651a2621586888d0310ac34048118da22042407c6d1101d10864ac8420884b256476f842493631b4478549af8da23c322d8c5ad0b620a3a4d6c1370ed126ae3e7899a935305b40b8828c8d531aa457c49a7827208224d1c17b02fa0a324cec6bf1aea35fa4c8ca2d14662c3a0c8c1430a6606423d1caf10156149438689908f271e9c3d1829285932bd439587930591266e3fc86b30f8d265e57886d713232e8c30345df9296177a4c7c03510ad261618f803b05f125fe581874715861d224becccd0c6e332a4bdc983109a1d824bccaf902e625de139825092eb3ce479d85bf1e463c9a4b9cf3106f63cca4b4c1bf06520f842c783ed0dfe34f24b1c31b063a2c324b0c42d05620c5a4aecaf304e604e40e149558e7207c41398500924f2bec3668e788f7714743d8855912ad002e19487bb124e34ec44889550015249e177800a9123234c69346d19e0a0e94783432999da1b446768cef11220ca457a489182362bc2368cb010cc633ba215c6d115f63d644488926837f25740df852d08552576578842b008606fa4accee306f23b824abcf970759255617280b0929f059c4a6c4590871251e37f8d28928711641fc493f84c222a439f437b93fa27ec149437186e20dec58648438392210a2d0caf9015e168249ecac1132a2a3a49dc81d0ba917062de85c1051d24e614785910cea139249bc989151d24d6578828f0732193c0b54033806611c20c0c1550302188a499c64f0d9d054e31381530c4121ce171857906b5149e318852710e62e2c2fa49318c6618d458745df8af2177a26ccb8d09b124be1498535032115fe317857f0c4d1e5622d84388b0b16143ca492794ba2bca41fc83f13c924965788a450cba1432488c44b16010a8615088f692172bcc0298af308c604e40b8830a914b0a3c16686651149093657c87e50fba09340ad8af091f32bd43ee864f035d23de159829686f30de44ab8afc91e703cc478c36d052118ee2c585168c7318ec31c8b0e86470c8c148408b899a12b203ec08b00f9227657c8273113923be384829291d72b0c2c588fc91d33cac40c888f0a623ce2473cf271e6923966a781dd1aa10bae37f8d3d083d0b3e22384bf09e50536167814d05d5238e041882e9153096c4548af491c339d446fce491cbd23766a7871f1aa1235e79889fd1e65234e6a781d11aa1229618388a487fb0ff45b28400919b3c5c793489991321b4a461cd4f0e363542460cd771afd22f61cc864a88cf119c57941ed83d607b414640a9811a02a245bce951d3922be791853110263ca479c888e9117102444548ad9b421e8c6d1464b8c961922454c65d15e1229e324828e83b7076c16048a5851e193432448a39d6a3b2203ec07d0ecd22867648ed8913f381c1558e08913b05cc12442b5856a0a5a0a8c15d02a2188a0b5c6cf02d61d7a44dca3114762c3a44ccba10c0d225e78d88959e523ce2449c2ed052122467ab84671eb1223e40d86810a3a1ec41ee855907e916862d08af8911b296c3a5488b880e2c322d0c25b0b4122263c98292910f35fc6ca48858ae613d2287c58b120608b4287862688af101c22b8400910715bc27a48818baa07ec3ad487f95f209245a6856a90eb18ac5c9862490e7149c31885f890df161c27a426b8d3a1ae41c38af084b32be412c826b09b521b657c825904d215aa432c7d310c9130655884c115f9060e0c1817f0be906be39f81af0c7d0ab631785750bed0aae15682ab15f921ae3e688658d321f1a422c4b71089218e57880e1105e06b242ec3d9175e1e02352c6a50d420a3a0dbc1b703721e1a42dc391071e0a321d2c9a3074a2c0a42cc58d0c41215e17a8b6105f1) (q (ReplayFast.packedGroup 6 0x1a6032806904011fa609c84048c8f392473281bb0f8a3a343f48ea10ff63ad43688ec910262b4c32387b4837739940dd44eb960622fc2754b4d96062d1e4638748968b169c3e787c6966b263455348c19b5e1afc36588c0934b106c20e82908897112c4d283a5078925e63c98af4913b2be44bc8b3511392d0e6a787231aa122b64568af4916339ac4588e6c940736b46ba86c492eb3c4478b4943883a280a267c16b12ea1d7a191c72b099d034e7358e6d01a60c8a08dc11b15e91c3e23d89430c91123e2478afc89271c2c3878492967f00141494b3d91de19741814b3b8e72150a501c41b1405027613a8207013a080259ccb0105b210ec486c0a3079915de2c38620891f15dc24742fd8a720bf226ccafd121a13624a1c13d1285264e4c98566966f046c3eb870b06092cce57c81750a212cc600b801115fe16a45424b2f95fe21e2594c4590c810c5e57d831716520b82596c73d0e820a3a593c6570f221c2434a430d95f6118c02b830c964724dc580493d8e6224f2211c4650846289a590c46309e12c7e58188d10e912c7626084b70ea5113e225844f160228dc578489f9b9e1f946e640b1913e02c458d8d44816302c46ae4b1b9a9e354469e8b551a75229e41088a68e671ccc5ec85d488ef130423b87529633262458040cd818e03341ad4b1781e6038c1ad4b1595e21f3442044f1899a13c23c2cb010f0a2f043b0473b8e762bd2589c1cf03962c32588c57109e92c2e47e8bd111fd017657a8a9d0fba1cf456a402d805a01740de4b09864a24fc3b44b079a521a145788d591ab6234c69d841e90a31fd42d38850960b0b7c3fa89178b4e1f1a0aacaf10a4a0552290c9170a412bde57887090cb21d7a577c8bf15fd136641184d882ab05544cb496f95222c3a17ecaf310020bf231dc96f0c752bb643b88790a29094657c824b167209423dfcaa30f051ef63df87bd1b42368c6cc8d8d16b52bae49f84b709492a865808a9b0ba929ee57a8a9b035d0a262ea82890ec526be65b82c7029900ce0198af1052a11c414780411265155e5808557161e2a8c3c2481195422c02407c86714f51096212881087c710944074385870a0f8a177c2ef1ab9227e0588d5e902326bc40843ef935e3c721f4c3e9113e0fbc7294a6387d2393a233c3e91c99108676d8420860b14b4182446588ca2bec53184668fcb1f9457a4a6d94da2bfa55dc73b0d4e1f3441e49bd8c122aea47bc01511ed221608f88848153008405449ab8b4e26aa2b9c8b50ae626f254cc8b91531002652d800883cf13340f34ae990ee2bfa573c87115fd2b9656184d5134d210e4218af084c3096c13088a90ebd06460a08190904b096c13088a90d9d0a861c782a0849b1f3c126426b8d6609aa2ddc7370ae616ea16dc2db10491a4e2668692861300341844939827624e2528c3a114a11b9646489bc8c3b3cc4799861d0dc929265248af8859f0dd4167485d90ba2be2075c0cb01d60fea350c7350c9e1a84324482785562bac41346858d361a12571caff129616a42e94ab19602112c5584ae190ce2b6c53d4acf959e259c57f4adf90f221dc1474add957e1c9256dc44708822c3256cca9d0e412b5e39c86f495ab193c39f4acf959e2bfa569ced9084113be58189a109dd2b461d2899509452b3e2d4842e959b05c4562c05308e12aee14782cd0ce21cb45534ab3960621e4183874891ef20c447b44439602110c558c40707992abe295852d05e52aae578851f10812a9e3298648841709cc099820a954b2aac3ab46658cca192a550c3c7079a046c22586ce953f07bc0454a99953a2a363988a14951724e4147493f87360e7414648298bfa20a41cd828c820b2bd4082873e8fc32bd43f0865d020a24fa530ca61160124e608f810d0e5a24e2217caff129610ba544c0b701720a32368c6d1101d255e1f083ed0b1e234c69d454192ae1b1c57e405980b215045794a8795fe232c74a894b12ce174a542caff119610c457e89671296174a4d8cec50abb26c476a855c950727d47994a819a9e16746a841df9a9e077c6a845f98bee2e042fc48ef8e1a23ba53ec7f50f8d29ee43d887105f6258c57d4a798f72252c57e82a906a525d6110829292af3af41b68ebe90332c047888f171e56206440d851d12ae15643d889750d0129d6553875691433ad445084208f5739ac5b58e6c87e31eac1f84a7395f221dc43c8a71051e1d0c3bf4a7190ee0b7a511caf302e6288a260c4c115e929be206813107f929b614788768b7316e4647814d196e25f40578ca3077d16262d7856f0e5e1622535c16302ca0a32530c65d146e1752442c46b110904165db833081ff222c07f8105075103a6074829094bf36546d548978d02191e4d78896837706ec49345df8c8e2bca10eca9d0bbd00264048008842708741098b0c815311b405443f987f2035c2004a59918a232414745899192162427a4a5186660a7416988f692f72c0454d897a949b00d41794a4b95fe170c51c4a4984a22cd41244a3f83de07c43a44a3995fe231c4b38702945f02e42384a2b851a0e9c23846e588322c32347cda10f26368a331caf104b606b232fc2f716be0bd2257c4af0cc507963dc894b0d1e2bf20f1c1e303ca2c3208dc11b0cbe2bc2070c0e10dca0a42514c7b90ba528964d78f1a944711741854a2196be0d6250fc13707f9) (ReplayFast.packedGroup 6 0x30ce2d386a898632c0c1838ad68b93172456f4c2f984e36aa616caf31a7a234c1a449018b1e001448081e0985721e443b89bc98530b343224b4196020f345a083c6805f02e40174c278d963632612c981144d1c5e38b8682972700f45e142179b42368c10b8b929847328c6948af1196e25f41634bb582b22ed242ac8550c3117ce6c68dab140617cc3474c219b42368c347821b042e1b0a4accda11b46086c10b842c8d3f1fd434f41ad839606b21f7c3ef1e511c5e600871685b71cb416d48c39c822bec72b86cd0f3122ae7358e6d116222aa2f9c8c30b1d14d629a895882bb05742f949af935e0efc2d08ca2983f2be41d38386983b397c6034103820603fa60dc2bd052109b613685008efb2bc4224877c86533b2474e8ad31d6210944d88328983337141c94c179e6226947994c158e561f3c3c04c1385be18245134c11971e26aa074c05f01d1303e6ac8788981b18241668a269633113c2248b19144d302e0b1889e98130c64474481995a63b14512855d1031301e73a8bce8cc700fc331487b883e163a323c467070a191a3c8c87b15fd1a5618c82d08cdf19bc4f6865b0f221a52602cca301be2e5a601c58f1b0130062c786c48def10a42acc6f70ab12ffe7258e5e97fb39d45e78e9c8aa7154c5474bfb92c62c4c1b78b2497e328947b68bf08efb1df45784bf99b820e125fbc291085a0b425fac58f1b0236525f9c03d063e0bda5f8cf291e721a043dd4b8996062cb427548e191c22f3a592c2fb164a0be244ac58d0a9d19d64098a25112a1ed2131cf3106f63cca0d6c26303590b6e33a8aa6815b013c05682da8c9b19343348b88976b07cc5da493d953a24f25f7c7cd15e92fb614785bb8b0e16ea354c7f90d522ee420847998e521e625f5c83b05991cbe396872f051d271641189c495af2c0c54e8ad68daf14dc36b465595ea2ab432a4be99b42086c6d1458595f21a9c39c877e8a2b14542c24be795fe2b7a182c11b0a6e0c125f2c51b133521463a38850818b03141794be382361d7a5f0c6710c912f7e578869d146e2bda3f5cb0f0fd60f425edcaf9171e1c4a384caf10e12195c36b4bd995f21a9c3bf4bd58cba04125e9caf10e1a14943034bcd83e207bc3bf49eb9a7627ac579415d82ba17da0a5c579155a052a470ce5715f6390436688e097831abc3388b34977f252c2f949eb8cf227aa5c9c21b052127ae2c78947058d24be4b8874a8aff15fc49744d99602208c4f5448f89b2123a392c4d5099a1c92315c5f1032214cc5c9862a976736846d54b8385760a4a571ca190de925d65c18bcd0bed0116018804492af1cbc2c248ab91560a4a3d8c7b10ab1203645a896715c5191e5df8bc10c8d0ca65e083ef065220344ba42c797660b1c4ab4819978220624b4cbb3058e25a23dacbc10f691e665df8798837f0b1c5d981be8fef2efc3fb4561977e1582165c2c7059519fe1638bb30cfd19e6163867893670b1c5d989b287db0b1c5d983ec87c30b1c1f0414d858e05322c7cbb30b1d19f65d982c70cf9002e5d9800b1ae6362228ecbc10a3915665e08558979f2efc7454b57976635c23c4cbb31add11c65df8e8c808b0114238443596061e245ab84a2836b10d40da48898f222222017c037005d2f361bc82f287a316d43e3434997662efc16383490f321eac1e847bb97821ecc3dd437b934a0aec1bd49f1889e28dc4f88af0979701bc1ad4aa18ca62a825e4c3b105e11b5636a8384978f2c0c54d8ad6978b2d9c1784299852210b414c82f8915f28dc513476992d622ba079c0f3036702ec148412b8fea1cac42940a3814e028c0d941138256044c3b44bc388920bc23d5ce550f56395a5e0cf7f09aa3e025dfce8115fe232c74146bf9b361afa4f1c13d09aa278c1fe4bbd960626543a94bb7896e2c0c260884517c21c825c1c5f7170617ea35cc6b902c22bca0dac73f036a1d625dac11710651dce57e88b512961dca5d9cd6503e2359a4cecd8d1b3226725c8cb03172212825b7cf271d8a2dba5d8c31f062d2ebe01e831f0cbd2eb6154893f004a0bca5d5cec9112d2ea65128f28974f010c1794a4d86ee29325d1c4fd106d27ae58089eb0eb50b6658082a905b12e8634e8a2697371c5c341452d96020aa45cd40438a5a010c5784b9f95f209d4544887e973712dc1e643c385520f0a5cccda1042e368a480c21b1aea368c6bf8a5e911b25b444648ff92022f5447f4b97858e32dc4be83e0877f0b1c1df473b9b02365450141f183e21cec57c4b9588ce398a44bcad3112d2e465b984a6971f1cd439b828e877f25f41df4b8d90621e5a5c5c57506612e2635d8648970b0aac154821c97032c0414882a709f51c4e57c87cf0e252dfe57c87390e250c9e73583271cd92df61c28dab1b812dee24f849904952de6052829096df157478b4b6396c61d225b5cb01071a1692476c94b11d9279633b89e482332c0408c840d0785087610e8afc96d3045c1e2407986aa01e41ae48ed8af223b244fc13702210e1644f83848d07227c3414393913e0e4a3e0c89f0f810cae44f832a8693227c1a443d1913e0f425b2cb01096e0e341e64b6397761c925afc2e309ea1d0457a405d95ea15e402e4b5d90e22bfa5adcaf904e60922471c35d06b20a8c47144b5896212d45894b55896a13ca44ecaf909da227250ac8c714292d4626a88c7151d)))) (q (q (ReplayFast.packedGroup 6 0x2ce658082a9167113764b384dc9983330457a4cc5852210b4158831686af01dc1ab4cc383c601b2660c4ed15fe2be439c8c791439087657e88bf04392da65b48b00997f2a6c4108a8e997b01e42f74cbb9536231c4c145858b0a2c0a64ecaf308ba015c64e4cb996ce0c3a640cb0110f22b7c3048c808d73056c35c8af3196b295c5134cb395f20e9c43f81f91719167e57c825b0b3d329614684fd15892f863968be0958b26a45624a2195e6056c652435795fa021c510835699231a6c5798d3d1a8a3242460cd7f133a366c4604cb195fe219a5c6caf904b62e32657c86715fd2f5657a87dd17a932ae57d887086af021c03b8356915f05a44574c4b8b52312a617c71103aa2bca577c3bf0d3635146078d810cfa30bc57a41ad835a2bc23ddcf390d021eea571c73709e92ade33f8ab6936736344d949659606141437a48e592ce25920f0cd4f1aa2078457886ff15e623940714ad7885a197a307cb03118e183a53acb03157e2d324a7c50b151d1dfe4a48a748cab10fc4a7417985aa05e22c2c4cd09fd05e63bf8b0315ea05e41d288b915ad05e63bf8b0315ea2a7439c87cd0caa11746558179087610e42c28aef15c532b61d482b1080532ae2da8afe90cb1fe4432477f8efe2bd439a873715fe2b7a3bfc65515fe1f4c2da884b0d4e0e5422e877f09da10ec21c490d921a0f12202c2b10809212e2da884a8de309e4378465595ea195439a8737195519565808af50f9a15e432a4cab95fe2b7a629c7f518a532a62e1812a8bf31fd43a389168ae315843fd450f8ae217e20a9c1530a1d329e15883fa994b2c4c0e14ca1905e071a64fc7cd0cba1d7a64ec2810e09067e0cf88fe8da71c343694c9b85620a4264cc4cf0ec12e763148b9d0c4516c63e985b0922f1f4c48b4c8398fa0a3402984f88b6316c43bf40e383aa0a42063c0e3018d0c460268310883328dc4c485d4882710642098b0c818f031c1fd4ad996061ce456c46478ac206ec72f8c828253294c58741158f86191a00bc1150252005a64bc20f12c5325614084f899271c440e34bed95fe259c2e1870291cf3c8c29888e6882b170c20a4ad58e6a2b5220ac72b0fea1052235c46b17d931f60bb8c7c8de304f4378830a99230bac647c891181d03c60788388950704bc0e3418195063cc20a8c15103021b4a646c58711f9322e02c80570c413226266813904011fa626687e8934f13344d34c878f9a2e3c3bf4c859afe297e52f8bf8875f10fc1d742eb8d0a303c17587889907301c40c4c818ca2175263fc7f5062519a615c88fc8c9719a43254c7d82de0a3263dc7390f9a1d125d9cd751afe2ecc57a47458efe2e743a24c798f9e16d43bf4c779b560e4a60ac5a7182931c61df8c70977b21c457f4ac196061d1c5608bbc98eb39e42384c7397361b2c57a46b58d6a3902638c685181d198e3318af085fb0bf45794aef89da2bbc58148199e222d5c75a88070da2206260ec01b182d25962c5890290072bec72b86cd18391fce3f986b318dd1d2e4b28ac910061d2a1f5c40f16c90eb61f583ac98df1f3c1e84c2783e6227a55bc6d5184e06fa1c2c1410709108676284208bef1f2c2fb47bf956e1efa636ca631cc531ae763842080f707d403d4bb38d8230ba1fac1f509390f761ee83f488572be439c87cf085517ce2f98bb289472dd42514c69805e2944192414b95ea1cd43e7814a98cf053420f4c659cf22d5a631cea90f353186047876692ef2be40ad89768653398c73c84710ff60ca262fc72b168922c66038bcf11621ca43478b9a8c7714fc400863a8653397c5ab8c071d6a0ca23d6cf191e4e3cec34084b907d60eb42ac84291e6a3cdc2988f110f590116022828c98bb012c0364c5b83ea2402501caff12ce170c2e949018502120a2f9cd8d0be624045014bdb8b6a21e443b8bda96df2dbc79a4b8d94d6136a584cf3112863cca471cac3126d206674e88188e0314cc380485195fa0ddc4714017802e004c58445158242042c28a47f783ee004c5c647c18fa62142326c9990e6a19321f4c7c107d10cae19583e88f871f043e1451d86561f0a1f5c51d07d50f7628e83dc88e311c43fb4c4188e23a8a5abc4711d410bbe1778b56816302c45ab43939b8e0e4a3c4cd5b0f1120465a0881095d72bac58148a5965a229241ec1f1107930ce6198af88d3f1a7c57c4c15982a2be2354c6a915f130d62e18b3a910b042c44248f7802223da054c01f015112061d28480978330d457c4bb5873a2ed216dc98705b5255e3968bc0911b15bc4ab480d901a2bfa332c8091119108e34b8664868f113c211432386462be208ec11b0239059602c834681e7021c079402f82ca00ba341cc410d052eae75a8baa98b336344ce873b0c8f37146e083930c8d0abe1578296989b31342ae49b393661a0a40ccec91d62206262bce631cf131562628b1298a71cac3e34c51840201cc1044c4f9b561b52617cc2f0e753136762862b9d523ac21c2c1430c5506fe0df83849897259c2e949098c3e24222d9c5af0b660a3a624caff10e119ce339864495a3260458084b708622b42623c93f086931162c786c08aef15dc1664c4395f209d40f7887e988335d44d94c3f95fe259c2e085d2987b10b417c4c3b95f621c261cc5870a9d30de4068afe85cb0b943c44b07960e1e225e7ce77179d30d62d387f51829) (q (ReplayFast.packedGroup 6 0xa861508a51163d131e28d844f186e2bf41238243047a08d41178cb1175e2bd415482cf18f22bcc23187b7163234744ae84d3098e072c5fd47b7847a08d43db40ff95e6073407f496592ca31e457a4965986e2bf411e8af309aa146c227823508c62afc5258ac3175e3472300cbf30f6d146e3008c37048e090c11e82350b8a146a446c9531252154a28dcaff10ce34142248afd05522bfc5f9851b0f6e22344d08af5165e1514536488d8c822bd43e78c5317c91ede3db8a170f8f1acc579846315fe1af435d850514e222343e3451b95fe265428d86b30d7a1edc35d89651a41146e4ca8d051a1a21e451388770a36276c58e8d20911b223457a4d21913e242c53a8431153d2f9643c88770a362f9457987c79a3a13542668b4c8c0318043a7874d15fe2b7a300c6010bb22bc43e985c50d4e1f1c3058aff118e14ea300caf10fa6171435387c70c1618043678aff10f22bfc4638aff0ba6175c43b84f5051e193c57a46d58ade1b920dfc2c71aea1b141df82eb17662bd436a81bf17d21a3c00281e095ab2b5457a4d1f8e6e2b7a1a2c7ed0689347609c868c9a371acc57983af0d4e2bc268cc39f1a0915966a88d4f1b42368c5f487a70ac9212e0b9884b15f1166657c86a70b3123a615488e89a2f1eac6034d1595ea36545e08d8c88df2fa423747bb9e5220543dd4ba185460be25a3caf302ee013c5d04b2b89da2be442e85c315fd26be581840109aa2d1a010c02100462bec16a842d0562116418b492595e214ac492446f8d1e000c5cc8290838b2bcc299870d08dd00d605882ef136e1a6c69d89af1a4d004605a80350021070e57981c316560712689caf90d4e170c43b887919d913762c58acb09b92fbe43b8879073216445134b839606132c58184e903de12a2101caf903e22fbc3a2408580e202141014a7d91ba2e0c0f0446195e6118409c802c8e8f1d1c53e4b8990ee21e45c44d118d4e1a740b48b5b15e5343e34e8d0d932a295c51344f38d3a295c513425f84be13ca044c98901112266578869d11de2262685c7150006224a684cb79025e0a42683caf11602197451b8cff07323262681cd031605341621f82d51299340e410808995361bd203fc07f01121d9a66ac5b719a90b2657a8575059134064e68f22854f0a9c176835299ff2c0432e8a3704c933f658184b7071a161267dc7b70de908162c6858b04093386266838d14dd25864b0829084c328dc130438795f229ac1c34cd799ae19742678c5e977705e41d78af0948f3a743daceb710161b444098a470f692b7655f8add17761d22631c55d18c63b1a251cb030946129a66acb0105220ea46704b23898212dc5914cc78d3a2e4a641caf10d4a1b3a5eec7390f9e211a0dacafd0b6a252c3e78579036a1c1a5d3c28100ae071a582c4cd160917ee02185fa92cb130425b896493d7057c3ca4969877e27aa163c969058e2bc25a9c5a912ce153a23fc2d5174d0bbe1778d4f016226dc6948d2716a63542228caf11222114223ac47f08e92c165ee8b02956f2adc57a4aef99062bca0dfc3ed037d2b163a38b048ccf047c33343ed87da2bba008c0111589325609889df01760ff263dc3ed198d16c62d88af891c7231c4714c798e7226aa62fccd516011c263848af0974332545794a5d94ba2e82625cc4b15fd1ae60b386b890cb31ec57c40178b4e2192007c00f002d2f5e63c8af8875f0b541d743f587ea2c0a3f9c72b0fe52c663fa8c5e94cb10fc58c48bb88ca29923a9c3a303e626b22adcb030ab6128237acb030ea62f5c37a43d987b22be203dc33500f51d163a28af88b7722ec2dd47f7801e1fda449c8931d7932d665a8c9085d70bac5834add95ba2c0a67cc01d0032078267bc023003e078267acaf90e721f3c3a24cf395e6056c4ae4b7184f21fd4100496d91aa220a1e1c4c1153a173457e8b71078515364b68a530a9917de31985f699e3170c42345538bfe154a0dac15d036933be21d805a990f2be43538c8699db321c57c4ceb857a1c52674c465144d339e4e488fc93d727ac43d4bdd89aa079c5ee874896f3070c01c8b7899cb02941044907957e241a3f3c7e70ead1c8e3f287d30ad5100e2018b4907fd181e391860680df01dc037820299c7021c03a820299c30a9c5a04cdf85560d52449cebf0a82224a66ec5f105261604314410395e21f4c55786ce81ff013426840fd81fe040c07e83a8917b2bc43ee88408ccf199c45e4cdb852220bc0ee8302982b305457c420d810e01d41064039838600e418543d988222ee41ec4b4b969606f266cc13d061532e651b803f15e10c3657d846300ae32e41864c9199222c1a074c07901d20d7223acaf5098211d419887a7040d335e57a873915ea19743e68a7a80f7020403d4613948a184a66ac65d15361d82669c28d1352014c0e34cd19062333e1588b20999b3adc40586d11026206c1d687b10d02291e79c8f29144a2b4c3158eca8c8f002c6c68d850e761ef44ce839317f21f0c2338e490fc6191a488ca471221332e2608a9b086932d660786ff160d21ee69d8af315e2349c37f887a84433afc75e87d70fbe32d20fdc22103f60c0a65ac91912422c3a50fc4cd143d2e4e4c08cb491d30c7c5c947098fba1c22293c9510a4d032e06588e899931b1c74a4cad995a0a4227dcb0105220a9427d4cc795de2fe24f3c73913cd) (ReplayFast.packedGroup 6 0x17ec588873715e917ee11e82470bea090c392802716022bf457f814b15bd090e1218afe8ab301340e681c68a7704e401c89a7191201cc68442438ab2259c463886f111a04e42fd85f5004e2c041238243047a08d42e2873f116e2bec582853b08c6080410488430b1a01cc5bc8059000a27f22acc027160221bc4468139048608f411a8aff0e7e231c57d8463174e2344582820113be023406e80a506221e4216fc2df1602260451b865d144e21e43b08adf13962e3c59a44b98e6a23e2214cadd1605027e72b8a631cc61f14493856116ae3ad440586d110263b245698a251e523ce434084b907ba15642148f351e4e3c5c2ae8ec5013e3ac2446caff1119245e227843f144d223644685f5048e08f445b48d18e722bd245bcc3715fa1c9440f488d95e614ec57d88708a77090c2fa801715e217144cd87d50f96009c5808247047a1acc61b8afd1a0a14ea421c84315e521be57f8ae910de1fd44398af491131f4c444422d8b16259c11648898d4e0f42164c7cf0591160e14988890b061e32439c58905be31ba437c72b15e92116579805715e604d4421c46306151d6e5e2875a8f831b1c45b474d9192323239fcaff10e117ee2fd87cf15e914ee3928aff12ce2624463853b0de2251439f4725960613342ad45fb8bf6009c580865b15e917ee3928b4902722bcc2fa8247047a17144068afd1336156c3a6874f0bf51c962fa8247047a210c0138b010e4a2a6c57a472595fe231c0138b01131205240a0823d046a1c9450d820912f21f02421cb03099a156c61b8afc8f8f0acc18b47c195ea1ce431f47b798a210b2157c7b715bd0a6e14d82ae8f6f2e3c36a47959d7a0d8c75f431195f610b4231831112c11df618c8ba08eb7113c65c82f28eb3342c74e874791ae333239fc8c70a1619944b789368e4328cc3ea8953152a1d5a378ca4f145a289a069cafb1cae034c62b45f58bea2bd219bcebd0a821c5419b82bd18791b2631a895f0c4d17d62fa87350e6e17ea361c05908ca1bf4185460b8eb62e943b1409f9c92027a300c65d0db117ee57f8ade8beb2bfc0138b01011217d411e823513562c64579806512162bec43845f595fe1aec35e85d78daa29b21a3c42d068d17366ba8ab68a9b1aec16d451b8d76142635e8a6c898f194c52c434785462c9210dcac70ffa294c49741e5954e14f466c408981122c0a04fc8031d39019641880651911009e04f8027071a2c0a031cafd05522dcc5d6806b00c60d52013c09f074a1714013806b00c62bfc4638967101a174c57e81e513e6082a013caff118e027c2e2896717da174c3dc881f0722027c3c8838f074a090c406828d15fa009c01282a9106e0bcc57886a7002e030c1a38af30de22bd4350821a81871a9c48b4029818600a414641b595ea2bf445f8a9d036912f65cc86c30d1d11de5498ab50e41027e04f8790889717c431343c9887625321e2caff10cd0ba621d87948543081c03b808706a50a1e227843b144d027e11e8247186e2bf404f8b030ab6133204fc09f15f621c457f422f93420c1c0f4886e8417130425b86f4822f0ddc01f882c813f2bd461b8afd14960aa43e781170b8a2bfc04f86a714e22bc42b78449018a029a04fcaff0b8a08d411e8243186e027c525824718f22bcc0d58879041615344ca8739168a1bb43f6822f0361082e57f8c7915e61f3c231828715fa0aa4353820a850f2c6409c80390a8a0c1c5f2422f928a223210dc54515bd082e57884490c0106ae21d845d0871027e525844f18f21f3c39c8117186e2bf4121823d046a171415480c5014e0b8c2b784d3063e027c08d80a1085a08bc0d584c10c7e086c57e84b709820c7c63c8af30e7211dc3e787390e8e2b0450487c6835730dc57e82a903560de40d841ab889e31e45798739047a08d41798353004a0634043807515e21f0451b820b035508be1218c79046a070c63c8af3027106c657f88c7189506ae57e83cd06aa0d4c468843101e62bfc5728ab281d32bf425e836906a5028605080990385027e61b8afd0552113c63c8af3048608d411780e91086027c51b83c881d3113c2e685c5022e1f3c61b8afd0552134c0628739048608f411a822f085a0a1c57e82a9089e12dc2d28a37035606c43be82e901d22a144d6428788960a1c10d89b50c7d0a1e22782a9078a14242e68c7915e61f3c39c80bb050e0de4179805b0bf603cc2b7887311a2213c5db884509aa267c2318ac51a390a1e14385f5085a0a84263444b8b8a045c3e7844f186e2bf415484d3048608bc225844f0b9a31e457987cf0e7208f411a85c508ee1d1c5048cfa88970f142258a37178e06ac0d888d105d203a2269c2fb06f20a1a053c5fb12e9027e053809f038511de26984d508ee281a269c1390411131e10d863e818b0ddc06242a180861b240d5428785ee010c34885f4822f30dc57e86330c6a146c227811715e21a9c5188a3714760aa415089170ffa182c5878af50bfe0a1c28d811715e228c431986350d4e171415089170ffa2bd42ff860b0fa6046c39f85d7098d0a1e1e284d30fa630dc57e85d70eb22b54143884f15fe21e428244d38b8a131e57f88c70ba50a8639c8af4822f2bd463c8af312ca30dc57e84c7132a1ce458e823d0542045c57e82a9046a31e42e28aff09a601ac031896706aa231c51444d3851a242a08bc1170f2d))) (q (q (ReplayFast.packedGroup 6 0x2f457c8b0307461c72012c43115120e9c27e8025196e328c4be8967186e312c1658e950f72254465a8e411182147460c84670fb615840dd8af50b1230aa0ddc1ef099a1c743108bb3066e2fe408a81410286000c72485410d1e305c0dd8c41148d0ca657d8870828f2c0c0a38a5115f621c20a3c53f078a130418a8af90b721a6c05e8b03006a002c6ba8d830f7a2bd42d58f231b72051c18a8b0115ea162461541479b1a1c7424e83a3173e0e9c65b8ca312fa259c61b82cb0c423a5465a86c5176623045fc8c1914c60fa40a38ed11e823c445808f6d029222b446b8b9b1c9606ec7328b570f8a15843da8e9d1006196c7208860828f21e461b8e951da23d041d28b03099a3c447b68147074a2c0434784c70e8d051e74e8329186e3a547688f111602050c0a3897307aa131c58043d59c8239240dd8e650eb10ca62f88b530b1a160414983850a4e09e472082011c920f540dd8e651e621d6208acc1907d22fe453187db1e4604547248f311e66235c19483d513f617c472b876912d609e4400875a8eb32d5c3e285610f69131e4a88a351896131c132474790e22382347c5f116a61604149852711c221c232dc6871119088e580865b04461e843ce89910ec114fe5818af903dd0f1657c80bd09462c0c0f7431595f202f4581838d0e3902f658185ab15f209045ac8aff017a32c418a8aff10e10c5657d8c271606259c67e806b119610c415ec4fd145220da05ecaff12ce02f2069c29105620c5205ec0d316062be457f82bd10e22bec3668a51078a3c4458085b909da3d045ac8233048235d457a85ab006a3db46dc85d30f2221dc43c894512a61b0c21782b7017a0a3a217cb03006a002c6ba8d830f7a36e4720851d1cae1f8c2d58af9085e3a542b08a4f14b62bfc2dc869b1da213b47a08b5904663c8c7b68a89074e32dc651897d059632d44608c1908ce398c73c8b570a7e322437e86fb10b114fe4b48bb317f2238474e8ccd1e623ccc46b89fb13f217c4587854f0fe2043e2c0838512e5034e5818035001635d46c187bd1b722be415e83c51c82147457f88711cae2bec36687e314a23c4458085b90d363b442768f4116b208cc1208af50b563c8c7b6810f0b1236343c880bd101a2a241d38e95196e328c2b0897d12ce161c1658b53196a18bc31886371afe23044b98d951832119c7318e7916ae333474e88e117f22ecc6d5896917d22e6440540bd95fe16242668d8d0016360c3de83c51c82147472b8afb0d9a1f8c76885ab1e460e8c08981370ea608241008073085a259c5148b25054607841488895034a34a45838d7f1182365460c846701a616ac20f8c051a7602f440540d3885e163c2f98bf911c2034c6208e9508e23aa43ac410f960600d40058d751b061ef46dc8af9057a0f14720851d15fe21c472b8afb0d9a1f8c5288f11160213b47918f6d0a7e04ec0878a6c8a7f2bec1e28e4115f22bfc2dc8ed11e8235d42d58db9059a1e4443c8adf0c12303415b86f1122e28cc51b880d15120e9c5d78b0718463a544608bb30ac2312c60c8bf9128a119c72488e10376310474e8ccd1e623ccc13189f90a7e0e1215ecaff10e22c0c57c8cb103062bfc4648afb14a22a2415b8ade830739046dc8d75160600d46c18af915fe16e40c18b071182306423388b51d2a232400587bd0a3a3c4476884ed1e823c8c7b6887115be2bec72b82b714a21b3473183a70fc639e4611856116ae2ecc5fc88e11d3a33347988f33083a3aa43a3418392fa32dc57c8b0315fe231446482cd116a3a5401a800b1aea360c3de8db91c8214744658f11160216e434d8ed109da3d0457a85ab1e463db43ee8871185624a456f8afb1cae0adc36687e30ac20af452883a71946206415682cb196a23045d98c1917f2119c72488e10376310474e8ccd1e623ccc46b897313f617c42998182857b2c0c01a800b1aea360c3de8db91c82147457c8aff09da2c0451b88711cae1f8c2b08af518562b7c15b8d8d10f2182457d87910b723b447a08b590b563c8c7b685850982320467f82ab057a23dc1d342bd9cae2c0451b87dd12fa32dc720869b19460ab416588ef196a18046bf88c10a4a365460c82930d1e36ac23382bd17f2398c75488e11cf21d1a0c1c5250306157e386855e90332bfc5ac8621125920266cc8dae8e772bfc2e988c915bd14fe3f88809161d0cde3668e41133a30642338d8d0e762fe47248e650f8a3c8c19b8c5906523cc479988d71cae27ec29f8cdc8d8716244ab8a6c8c430e34580839f074a32dc6518c23058e25a434e8a371a4e04e4139815b1912289c2c686c30df618823a3cf1116022d5c74e88190e8e342a458c8d71a1522563818791175d08f651a823c8cd719ac59347599c823c445808e5711c21d64323488d9a2e22c238ecb0303de1c92189c80106250c5618a87908e33353c6a887190e3a2c3a437cb4314f9202e57f85d30e061ee43c8842d164a0a8c148882f009a00f40364603800a17c430147c994ae27923adc89504011cfe4d5853d1a3d144e51b85128bf72bfc45f85fa8c071894314858d16e117ee4a585d28beb25142e945c596022bd454d8af1146e33fc3e68cd6868b1f241a24497825a07240e1424789aa23f2121ce41013d08f665c844f0eb508d643785f5048e08f411a85c5111a090c5818725092e322457e86030b1a) (ReplayFast.packedGroup 6 0x39e02c827901ce189212ec37504b91d3651d89530fcd1cce4b3874c801f05b400746d982821cca32bc8ef0cae1b623e5c0171c822bfc43346999a8a12f460744eb98320caa00bc01715fe21c224ec14d0d3500d61cf89ea802f00d400b8afe806b36dc28e849d15f202c417789b71a7a34a434c87f90b4e1f4c208401789d600d44db80b100162bd46ba8d830f7a1f0c00b88c081db03b404180ce802f1f2c6548d8d1b3236bc25e8c0f1a8a34f400b88790e6e1cd453644bd97d233e45a184bc8f970b944d587370e6a2b7a33fc2a50d2113ae01a89b7016236e424e851c806b00d43c8449d80161ef46ba8d8283d3163431b8b52826b07a44bf4035826a34a401a869b0162002c57f8af51aea1f346c187bd0f86230464885c313361cd439b8ade826b00d434d80b1001636e428e87bd1aea360a01ac49d006a2bfc6948afb15ea04d443c80170e6a1cdc53641359a4e053465b8802806b00d46dc81350a39127657f8b030b5212740a68cb7015e349c12d8d2915ea19fc43c8b3b1b72147409a82ef1a76255436a808910ce13ac3e58b008cff2bec0a68cb71a4e200a09ac00b026a1ef224ecd2702b634ec177800b093a349c0ad8af31a5205a43e987f915fe0f4433f873715e919fe57a873515bd12766dc851d0f7a35d46c1446195f21fd460a41359aea360a075c38b0939031e07580c705e1044609a8110850719fc441408581fa2bcc141813908c202141d4488d80fe0a42441cc73136521ee1548a4c89772bf41bb84bb06aa0aac1548a608ddb28c4376485d84f209cc42e486f95f21af467a4101820203b461c486186da0d4a42cc35311e6240a40ecb2d0ae5206646c836d179601da3a4caf304e607bc0b9874890171a9c432480395e6118c09c83c50502015c5a547db808200fc367460b8c162c0a3eac58b12ce23f2275cb03060e13aa394c1690d3213e238dcf311e6627ec20d8d4f1aa233e4437826315e21c6c29fc8d315e5117e29f8cc1073e12b21cbcc07179e1eac39443818702117c1cb47cb822e2bf23e2c1ef08562bd21e2caf300ae118c1e247bb8f8a1eec0f746ad8d5a2d123ddcaff15f229c43dd47c58b0e2bfc46a85a903e2220c57a47bb99ea2bd23dac2b316411e8e4b383128f430a3401b8ca48beb256c2fa479d9536128a3b4cb010ca227dc40e828e8eb70d941af8b128eb307b444f828c821301ec084474995e6116c06b456b8fca1f342b5474789aa2afc2ad4317885a0c5a138c67109ed050e0a1813f028209fc4e38271128627fa399c14912f11c4e5798057144518f657a87dd0c791b0e0f68c608d1f2c0c45c8ad88cb72bc451b83028c8f00f4661462196960c2a305c39f0e4911ce72b8afb0d9a1f8a1adca250f7501de03c807708e6081a03bc08700ee0d6a2f5c4cd0bd5094e0ad82528be72bcc69d86ff05d5125e579815b092d16e626a84890e9116ae4d48b5a8b1f0e7c06b453f894e2ddc27f452792d21b12287cb8f10d5141e3e587d5161d137e5508b00898f33ac44940d795e61a4c27880d70a751276158840b0805097612e84e3089a2d52217c7c50fb61eac731441f877e107a1eac13910850f2635981f118de2bd21e2caf3027226fa1d8c5f317f10cde0f7878086532be40f743158e262bd2175cd45181d0a863058b0083ff252c2d7850e83fb141c57c41bb9536079a0c1c1ef12ed051e0ff81fd038d0456586841309bd037e1c68a9e81a72afc45c8a8e81a309a413b8b0c818b1ccc58040738c1233fa012caff01a62c0c0398b011e2604540a38af9004a2bfc2768f4116b208cc120887116062be42dc8a5115ea031405c80b715122c0c06f84cd026e08042c480bc818b36e46ba8b03006a360c69382eb118230646588e4108ce002c3de83e90d9a1f6c72b8e631cf211c452882a90a623b447918f6d15f232dc4be8c371d2a2d5c6668e9d11c22fe45d9887b058e118c3498ca30f220e9c06880c481a72bec43840d187621d4a039c115028e2be457a802515e22bfc5818cb116b208cc3ee869d0b5622f451b865d00861d7c38880d1099a21c457d8a5101a612dc67e82a919c2232c0c18afb00e62a220c1c967186e312c51485d90f222d4c42b858d054210b2069caf515f2009457f8b03022a2bc43ee869d146e034432e875f0e2222f4021814716b208cc3668a5101a62a24039887081a7009457a8af10fba1a743d18bdf0e2a2aac45e8af915fe2c0c08a8cb11c8213b47a08ea91da2349c2dc82eb0b5600d47b68db9196e060c4be8967186e21c42e986c31d2a395c2f681bb0c8d03462c48c2a80e7133409b8c950412080403980d101b60374216806d01a506ee65182c6828f2be457a802515e22bfc5818cb109da1a742d583a507460e841c68a8916023c444388879030628dc57d89670ba61b3451386c3128a254c21741159d522be457a802515e22bfc7688d75160600d46c18d270b720bac46087dd0d3a1bfc00587bd0b563db46dc8147074a0e7c1d183a1071a2dd47a083a715122c047888ca317be1e8c4928a3703de2e5c61b87151c8229742c78e9515f62ecc3668114828f2be438e40bd90e22b7c57d82b714a20a32035c2d50791009657f80bd160600d40058d751b061ef457a85ab1e463db46dc8af90b721a6c18a8b011e22051c03588cb066629ac7688ea906521b3468c8f41004a)) (q (ReplayFast.packedGroup 6 0x23c1a5876684ab07bc12a484b9b1a26ba3d2c6851122300a3c1c49d123e15244698af11a4e1a144fc433783e20cda393c14d077e32dc03d8ca28df32c0c39c860e821302b4084425584e608d412a468b8e7232ea30dc7a50f05185e35383d88c0b15243658c768a93300c0dd454795fe1cdc63786b313f913e6139884707b21cdc0a78a6c89a71cd435d8c6e895b2bfc039873918de151435d8aff15bd12866ca84bc80e701cc39b873515fe2b7a1f8cd0b07e111a660388ac886703d403643ab8542130466f407386b601ca1c1cb03096e311a1adcaff10cd01ce11d8072859f01e466a428b886e13e211dcaff10e104d6183813480e701cc37c805915f609e423189fd027206f457886a715fe16d458188c70bea1ff43f686d514062acc56f8953156a193c44d859d060508961f28b64843f2bfc43840738df201cc13c805918922bec4fe83d515e209143538bd715fd07967b6835a80e701cc57f41bb9b1a36544fb8392835f01a414641659536238a039c7f500e621c20aac2a9096e01e2039c6f904f201cc02c89fd15f501ce0d78073074a16d442584a10df209e43e7805915e21a9c5ec8a370cba1a2c2898bcd02aa2104555823506061e4443b8afb08ca0a2c13e804302ca2b3411285470a92181430d86170daa0e0c2348a6915be22ec15b8b35197619340f2843113b227744e58727045623fc58581d903760aa41d58b91059e253426941bb854208ec41341af901a2bf2039c8710df209e402c8afb00e60cd419989fd0b6a1be413c87cf00b22bc45ec89a907a901ce37c8afb109609e402c8a1713fa332c2da87cf15e21a9c51b865d179a05545558303037610cc31e81af0ade087c0398292837710d40dd84ac942f1f3c25b84351976285c4fe8af090971fd44254a358cfe288e57e837701020fda425c84b0df209e402c89fd15f63122425c84b15fd26ce63689b294373af41b58ebe90972bc437c8c3716022bf43e7805904f231244258afa897b2df425e895a909716d45ec84b707aa037c528884a942f16d45ec87b507aa212c06f49f39b1a27ca425c6a70b6a2f645e689a900ce32223d5ce490f551c165f48c4e894312842768aff17ae2872250c4a110962bfa250caff073e01644388afb08ba0b542da8a1b15fa285c37c82790f9e0ebc68d884117ae010c11a8acd0fea1d243828bcd197610c426684a094372bfc4388afb073e2eea50bcb0103562bec57f8870935f300c4d74a0998063112343c687072d27fe0b0815b0e8927f609c84630c411eae44a87aa93e735d444389f2922b24543b549f99b1a365463b8393097a27de6ba8c0093e7256c25e8b7c93d715d426749e5873a2da24edc16113b50d7657e82a9096e0d724edc15b17ad261e4c38aa687ef2bf415484b706a90fce1f983f70c4127166dc82351b6d009e01385c717b10f36580893f079926fe5f98790862b07c418a474f916e1d3a4dac8b9151d1d3e69d8af3196e328c4be86790e9d15762ae8f1693671b3463249af9b2a256a1adcad306b5130e26484c3161903ae22c80ea8d532be42e186a885cb36dc5798af111a60b946018d1512b525d64658afe92df0734026806c9107392444142c985922bd20d5c395035525a657f85a9147125960fc89a2800f001c2ff4961973612f4341495f9c961a1a1ffc32514910fee1fd8b7507fd2126231893c8f3b13043ce478b90922c0a3a7ccb70f161d3a4a3cf3113f23cca455c8ab0d9a2bea3c4cc750f1211c2468c3bf0be634a245bcd3b11a11eae63288b70f131eac72f402b808e00ac0de467f80220a3218cc3190cfd092e3f287cd04951d3e60189470d0910e6276839508710b6608d865d160212dc16c45b1823e04843a785b0877f0efc60787891636107a2d1caf90d661aa227dc5a309f518863108af292b735d457a8b7d10e61b2c6c68c00819b2c5c06683fa92ab130454d84a6929b1314265896292870a4c42689c48abb15746858ec4927b2bcc02b827b013524be65b897d0cf124b6607889102991a6e60088910d350d1e1bb83469253116420148a98fca22a4198471395e609ec38945eb83e617aa493c9671915249664f8af0923f1b144ce491b960613b438e47838f06247c48d829291f31f7449248f7883e3002152c2a50d290f2e1e58b61078d223e296890d111d236609c8693135d05360a68c0f0f122c6c63348d1893a35143c485f31a52319a45fcaf11a4e1bfc638453f8d0a300c69486ff0a7e349a275c6c10d8a1ef44ce84ea83cb261c0f242cb893a0b2a45bce7b16ad22b673d8c4088e339ec238489f9cf23102217ca63085d22565318e6488cf119c217488388ce39921c9cdad072521ce6d68bf885df0bbc6c1478585de3612005c2ef001502c60588d828d8b02c46c246c18162002a163c2c70d811a6e16386c48d0b0b1c6c043bf877e1a1232bc3bf0d3505360a68684828b051432b45cd8e5621ca29dc53b15e50fb61f685cc8b5716ac57c46ad8e6a1ab23acca6b0eb11b0e00686c28ed31da43c241ab85aa06aa174c38b05d10a9e1538afc87870f0c580467b87da2ada297c6dd04fa074c45d867b0a5e299a138c69704e117d62fa8afe901722fc49e425384a62be216bca551849060e0c18af8840707bc101401185ae0042333c13b0ccd1f9e5ed8af882230564088462590162be21bacb631605) (ReplayFast.packedGroup 6 0x34720bcc31b02f109f61658c0e83fb0a7411e417982f22bf20fac5610ffd033609c84cd08c62bf466880810199074e2f0862683570e843da417986b212d442841778f3e1e1a0afc4d50cd2100a020c35b008101de26482850701010657f85c315fe01dc02084d302be30dc57e415980ae0a040ac816f8272316a0acccd102b1057e0af887115f623fc4b383fb0ff207bc139815b027213342318c8918a2163464585470f22008c1a34159829e04e4266846302b207cc2a3415f8d662bc451b89250dce1b84513898b131a21e42e4850e8083010435d86bd15fe29b439b86d4808330dc020414f90621ed4146404195fe21dc43c8b8f008200fc26985c3106a21c457d879111fe2bf41bb877d08c629444ed805280832bfc2e1807710ee21e45c7887109a62bc43e6865d146e214c492816b0ffa1fb40208aad116a1dfc2dd846b140618246098b35128209f429781d313962764587861b128501060a78aff0b8621dc43c8b8f15e21e444388afb162a010426988ff040620d457e83770efa170c5788c87146e19743e68967171e23fc266846314a2014c4d48245053e156c1f386a4829f2bfc4388afb10062bfc47f84d30f2221dc43c887115e228dc49287cd15f6015c140813908c60f140de81d50b862bec23184cd02720a046438bcd02da05c44808c51051a10b43e340ad90ba2f6412280d680ef23fc0a780ad00ee116c1cf816f02be05dc02b81ab02f228720d5c139099a0a0466787b51072151a0bcc16f02ee1e04276872b17ae2bfa0bbcaff15f621c20b7caf10f9a01dc1cf814f015a116c09c828102de015c0bc87b50e522bf403d8c7d051a0f145d387530e2219820b7caff15f621c20a7c8ff05162bfc2e1807708b60e7c0a7815f0f02287427686a907b209e43fa80d703ea07cc3da8aee829f01dc1cf828b15fe116c578814f0d26333c0d584cd027205e457e8a5106ee1f3416a85c302ee05a40b9816f18fa20e4432843107ea117c27384e1084e1044258827918a2269c46e80bb138506ae50e8af10f9a0e7c2e1845b035613b4208820303fa09e406b41ab899a2bc40bc8afd0b8606ac55d860b0ab61712029c3d50a76014c41c428b95f62bfc438414f95fe259c4f28336821309e42c7407795fe1a2c58189f900ee1e04276810907f6200a03bc9f902122bfc3458b0315e205e457e8a51073e246c03d8c7d078a0c8c03b410995fe1a2c58189f913020b5422e85c3029e057c01f843f0f02287427683d90d5209e43fa828b0212014c3f287cd1772281408d841515fa2ab445a83ab14062a9c50686b113a60f043b0414f95fe170c3458b03073e27e416a845d15e21f3432e817915fa0ddc1608aff12ce1a2c58189e510aa053a160c91b07f6185c50e8a37157609e416082f4882b0ddc528877d107214ea17ac7db0efa14ea160c68b16060e7c578817915fa246c266813914a20ddc32e87cd0b86260416a845d02ee05bc20a8c7d107210c41fa8a230b0a139c2708427082212c460482790fda1ff462889a711ba0bd4348803b00821f6c1558291132e290c52081d5041e02ec2ab82c114010eae2dd8ade82132bfc50e87450e6a1cdc56f409b87561d8203bc0ad15e205e457e83770cba1f3416a868b1606042451b86a70fb61d7c3be89cf013613b403b853d0dc21724208409b95e21f3432e8a370d4e1d7c4c0868b1606026c29e86e115be172439b886a81372bc43e6865d146e1a9c3af828100ae05e457e845d193a026c2c9843103ba332c14882bb09f101de16a8afd06ee1df403d828100ae02b422e8c9d0136164c218828d03ba0a7457e83770522080c046807693f32bfc57d887093cb170c63f46a58d4a0a3c64186490bb6187c5ce450988c609cc48589f689a72bfc3fa8b190b12134c284488593ca2c022d6c5ad110927de26681391072322406b853b1062018406642af90ee0aba4d7c5bb0d6a2b7a4bcc081019d238e03f828c85df002c3de8d7505dd215639587f516551e966ba8c848943195c6a288e30cf21e9425044d996022ab426c884d10a918564118614929b2e3c5eb493d90ee321a46ecc9708590da646e8b4306d10fee35986a88147028c1fd492d8746044a35ac7350d762f5a20bc38d0552112425b83ce809301242b442159caa2bec63686b482af105c10a8156837f06fc1f643458e720d1236ccda30db23682455c13f028222aa193c01900360c9a0dfcb43037d1ad663286b50f5523fe5818739011121463ad885091c7323c1df4369967e07821accafd162612d4417808306d20d6233acad31eda19d23e8ca510cfd1dfe3e88a330efd22ee01f83770552045c5b38bc28f030e7c1d746eb8dd61bf4513455b874a26242ad45cb8b96321a310c08f1061151e6288ca089f32c0457886a7146e197467f8c98895b1d844bc8b8b099d0cde57f84ad0f9e01cc57f85b509a613e419b873715bd12b657d887087cf16d43e78847066f16d403987cf00b21e0463786eb02ea0f5210fca510f41053e57f85b515fa01cc3e7805902720cdc580868b043e07c439a87370e4a0f9c39f84f914da18840a78aaa843f2bfc2da80730f9e087c1398780843f2bfc0398059111212b4578821f0a8e2bea256c07309a62b7a19bc38d15fe16d457e80730f9e12b419b8724915b31144ad488d927a22321cbc3971d391d9e6a2892c8697))))) (q (q (q (ReplayFast.packedGroup 6 0x312c2f688bc81fb009c57c81d309c613a45ac8aff12ce13ec231838d049e09cc09c84cd09e21a4c644868d0b1a09bc27d802715f2093c13981d316b2118c1c684cd02721a340268c89134e2bfc4b38afd076e03f430b85c7028e174c381805f008e1ee426440fd95fa13ec0138af9049e09cc0e98b5908c60e3426681390d1a0134644858d09c613a434980fd081213c415c8457134e2bfc4b389050c2e051c12c805f008e222c1b8836307120c0442b886684df013407e82b9116a32bc482891304de00ec03681d711160dcc1c4830110ad13263c88856876f231c4658cfc849f30dc57e84b7071a009c57c81d316b22bfc12788c711961612127c38d09f6118c27882b9004e2be4139824f15fa162c57f89670faa23ac2b681e70eda1dc41db85c7004a249c1d043b7871a13ec2318693081204e42668457004e2be41398afd096e074c27184e916b20964280888b06e21f941b183b70fee0a621dbc11b076e13243ae429995fa294430c424f804e2be430b84fa83a730dc2ae84fb004e2be457e81d304e606ac266845d149232cc4d383a702ea05c4578824f0ad610c414c8b010f3a19742ad8a3704ca05ac3b08793099e15d445441d395fe2bf42d889750aba009c57c8335066626a4524858b04f609e44b385a903a6312a2d8c02715f215742d88a4904e516c657e855d09f6009c57c817502b605b4578829916021e7451b8a51074e093c3f085e510490a6657c8b4f0531165613184c716dd15760138af903ee13ec0fc87d1186e2bf22a3cf11119913ee57d8aff10e10e0e57c81ef04e62bf4524845d02e210c4511838289930b8c1a944bf965e0c1a1a2c3630689117657c816d03ee292221cc9490fbe2a92094caf10cba26040b58a270dda1f5c3ef8128883b2a744ca8b2d01a50ffe0b7814e87f312dc21884a2836704e4266869307f206ca1dace9f04f90e76680879d0ec10d961af8694868b0aa425b859706d6000c1a2435f86be0d94586434595b6223a14ccafd15f20044528861707fd08ae7918f391e763cc479988d71e4e10742ae4027804e2bfc4b388b50b86252c2e941e78eee1de447e41859142057e7898b011e4614c42a340ad9602112427d404191c20a62013c02715e2010457e8b0115fe02b445d8866815b2bec5734085905e2a0c148402795fe010458080ad0e72009c04283a514ea21c41cd839d0c4a186457d4085804e2bfc2e180ad0e721f340208b01010a13240af845d0f2221dc21d86f90872172a0afcaff15f621c2042c0ad004e2afc57f89670b861ce44638afd00822c0443886a7132a183c312821b15f60d143768a8f055200442ff8b2f0ba61e44133808512ce0adc53681850dc902162188619056a241a013c0ad15fe30d439c88c70f9a2bf40208b010c36009c1d2838d071e12042d88b4d09aa18946788139121607b442d820106ee0aa4040806706a9009e30d846315fe02b461a85c30e72231c3e68afd00822c043128ca9004e214c13c81391216057c26084bf109e079c3c783fd010a0ddc15983b503da1a343cb802b00720a34115897882bf2bfc6548139015a1ce42e1885304f2010458086250c36118c4b388c715fa2cbc5f685d30f221ee4154898502be0ea4041835300ea021c671845509aa28fc2f3822e82bf04e44b388c711b216540af461b95f62b9a30cc01115fa10c451a461782da004457e8a510862288c4d445b1874a0e344bf44039d52100a2c9c89105d5163e57e8083041a0d4a2a1c3cb07590a6674e827d884e3ac4368845f0b25075657e837707ed02b60208b0115fa2c0c25b8aff0d4e170c056886706ee0aa40ea88cb066a0ccc4388afb0f2221e443b858f130a2e3c67684310b8a0adc56f85870c2e158a0eac04116022bf457f80ad10ce0aa41bb85c30d4e2c0c3e683f706ba055451182e30b6209f445d844f1a261e4443c887704e600444c28b8f0706150c372824515be164415b864f09ca19fc3ed875f027a0a640ea81c28c2f0f0c2e4c353054e23c2056cca91606170c55d87cd071a1c94573887910ee2bec5c784630a8602b22e2c00f0cfd09f658082a906ee12dc13e45b195f621c213ec27d111e16b601d831f05e109f6154839d127e13f4526414d829a224413e459390262b4c5f8458f8022344a2abc7fb11461b4433a453d87b23ce429e83dc8a8f12d45f8453d8d020f2a287c3d911460eb444b83ca89eb2eac1f344e78a6212d2235cf1708d513860f68d1c899305cc0b487448807109c75886d10806204c56983fb17520eb479c84c889a71b44569881317520fec79c83dd09931a041f344b5944a2052235ca251e55117e75b8eca884f3ad440344039d6a3b2a200c6c10f79002e00587bc87f73dac40d43f59ed61eca1f3cf6b0f610f667b6881a87ab3db43d943cb9eda1ec21e1c2e309e90b3e05b888c82930b3c57e405388c6014a04dc61901350266580840d079602641fe4145829205121e0c7370b5905560aa8afc82cb1cc40b243ab93e62bd21d0c3d515e50e062d7896c86d327f4579435990922bca1a3c5b115f10cde3fc86ac821b02dc361410b8216043456f406b871601aa191ca9b07850bd6145867c85971ad457c42c787f62be2160c28b058d00460068010842b26cc10a428b877e1a120afc15f08010a161b48c7a84df04e41fe840908c6115c18d831f04de) (q (ReplayFast.packedGroup 6 0xb4032848706660cd421889a90b8a04cc6288201085a16342b1879115fa0ddc57c8857000e038a032c0270002005c00a84fb01fa00b4032858d004e2be40f7827301fa3222032cb0115f22bfc4b3856315fa12dc1548a0f06c60dac1b3837702aa288c27184e903de09cc57f879115c2261414880cd025a083c15c82470411001e05f80c909b5000657e801516020aa41bb802715f213ec00884b703de22741398af115fe259c016845d14920e0c56884310c3205d44638abf14460554507800105a60e6c3768a2710f2024c41482b514a62cb408f84cb120e192c2578919000e0d1200bcaff10cd005607e802715f207bc44e827315e213ec57e802d130228dc065801509e6004400b8491090e0ccc19a8431135204cc419820118a2028408e8127012a21140484017805a009c57c8aff15e207bc44e8a3700ca3a5401684fb004e2be457e8aff15e207bc44e88671c82005c4388e570d9a1f8c2b08377130228dc2798d3d1da2032c788865d0b7e03f47a08d271d5236e446488c7118a0e6456f8bef056e1e440ea8c19172a319421386d101362bf41bb8f1115e228dc4c081290b7e3d044f68d01024a204c75e850e81373afc4518ad3096a0f641d683cb0d023ce45d48d010fa2020404d406580ca161c5f781471421019627d802715f22bfc13981ef01fa005444e8af1005a260451b84f310ce158c065879100ca05a443b839912ce1a8c2e0873b02a203ec00e805281f713ec016802715f22bf457f8af103de227400a886701fa09cc0658981146e13cc43b879100ca0e6414f856302d2259c35185c10e76054433f84e301f60a8c02940fb8266070c57e83771032074c41980a1023a0a440918c0908a603ea020ce410f5601020eac9b703aa35d405841d59b1a075207dc0fb08a1054657e8377053a20644c281d305360ad41488733025a13540a841d395fa121423c8a0f06ce0a44096815199ca070a032caf1146e26040e98a26802b13ec016802715f22bf457f81ef113a032c1398a4908ba05c42188151023e2bc451b8981017a2bf41bb802d004e2be40f78273149205c4578801500c9075648f86991011074e57e886706ee2bc451b898112ce158c0e9812985420aac4c2812883a7271c673415195fa009c57c817510ce0ddc5788791130221e44578adf14b20a7c2c389a90ac60a744c28129138e2724399412995e228dc32e898115fa1d8404d84c10106283c1b38c1b0249032e0138af909f600b406582b70531032e57c8aff10ce21dc57e82a906ee00440f78aff0b822b7c14f8587119224fc2b1879101c626140418b5f02521354575833308620ce44d485c510660a441dd83bd01960a92094cafd0106004414f893f055207bc57f873301260ae4066833308620ce42e2883307762fda092caf1146e248448c81290b2d0336008893f15fa0aa41bb835d052e0d9c06640fd95fe00b457889390b122b7a071cafd0552261457e8377096e0aa40ea82a706a60ccc1b680cd8b8a0a4205dc8c509b9024e57e82a900222bfc0b684310c321e4456f839b056a1cca032cb010cba009c57c817302da26a445784310102273404d402d986e009c57c802d02b6168407e8b0103a62d6457f896709f6118c57e80650b8e08cc05a80b302721334668814f0ab20adc496873b052231442c58165004a0da402c85e10c5101960138af9005a167c139402d986e03f40138af903a62d6427d8463005a09cc0d58139099a32244d38c51019a02bc12080b5016601941d3877b0d2620cc04980bb024a0472066c02715f200b413984cd03a62d6409c8c51134e13ec0d58af101fa2c042768aff08c60334280801101c60a7c668883100a606cc34e804d19260982071cafd06ee004443c8877035628dc05e83990c120cd41308a270dce1422066c02715f2074c5ac802d04e632242c684fb035613b407e8b0115e22bfc4b3816d02e226a41ff829f10f2182445780cd0df61bf428b40cd83a6009c57c84ed15e205c457e816d086213ec01681ab1352020457f846301fa2c045ac8273134e133409c8c51053e219c43c860901c60ddc06686cd1d2a39046dc8d27136e1c9c48f8c1910e2395c5ca8c6509d611cc2b083ff196e05d451b865d1e223b447a08f231d5234f463389f311c23a7413e8f31182e02ec0268cdb0379038e23e84ba805b2bf407e8b01004e2be40e98aff12ce13ec2c5816504e606ac01685c7015e090401283a707420adc02c873b0bc218a2016c139004e2be41398aff03a603f4580858b15fa2bc432e8b5912ce13ec231801106ee038c57e826f1c82005c1bb84fb0d9a009c57c8011027206ac1398aff03a613b407e8b0102ca162c74a8d27136e2bc451b865d1e223b447a08b5912ce118c7918ea91b7205d40b68229135210c414f808100f61c9c066807d196e1b140f0887110ee21e456f8c2b1cae18243978aa70cce34f43f1877518ce15840a88c030e2a1afc3fd8c190da22e5463288a315a62ea440b83d9075a0f2c3408f3904c600ec01640e38a021f9443b88790e5e038c08f829f0b7a232461f883109e20ae43ea856d03ce2ae4564876d04ce249c31f884315521a7429b826081c721dc0138af904e6140409c8afd08c602f46158399066a01f44ae803904c20334071402d805a033a137caff10cd09660728610849f1fbc4028b0e828f) (ReplayFast.packedGroup 6 0x231c56187310b122aca08ecd8d101230645ca8c6511462b4c5d4811d13623ac474e88e116fa36546bf83bf00ce34a409c8057038e16a44b38199145226ea075cb03071e2bd47898c4915f61b3472b8afd07220aa457f88c71da23a546dc8ca30cae32dc4be89690b52259c5978c4b0a8a053472085f51452254c169830714da247c27587911b1a0dd439e8c190fc62af455a820b172a1584632820d1e4614c47898e5715f61b346dc8ca30cae32dc4be814d09d61f8c2b08e41123e30645ca8c6504521b444098d8d0f220aa421d838b01d633bc4f48ea9042e15044518ad3175204744d88eb11d3a23845be8d951aea35fa106cf4106723a7447082b3164a35d44ac820d14bd0ace5788d2715020aca1cdcaf302721c4a1c7c38f15e90e4657a8b01071f2bfc597887716062cb42a28d028713113c143852f0ebd0e0e4d0854515bd0c061808af286e720dc3ac42f18a660bc21b8ce9515fa1a1c74e822b1d620f8c40983fb075a0f9c3408f39175210846358ebd1d7e1e6c1b3891d08de30b20a6c14d00cd0db616a865486d72c0422485b686c71c34292860086bf2bcc0ad80e315121e821a5c6ab155505162958a3d02890d162d3884686733c8c298840281233cc479988d704c627ec048827901fd0cbe1ec86810a850c9e69e8af312fa07b2190c5310a8d097e3d582291d3a097a09acb031632151435d86bd026906ee6c68d9518ee15940dd40cd9d52227c066430193520f12178c6310642157a169cb03060e0452161c579177d09f66c68ca3077e32dc5cb828b04f90ad61458d94817f3a5472487ab1cbe08a405f840285672e5c42542a795e6118c01c8b790752329a152c6af0ce50a864d88cc904650a6e251834b048d0a6613d89a904910a5e14b8af88093056c0244297951209ec43f427d9b2a0ec2137c22b15a5099e47c8af084bf228c7588ad3084a0492123c8310e4904964d883ef102e0f641d683cb0d023ce409285311e2108ce3d48c62845718ac22f42299d52109a107cd3b083d08364be8cb7194635fc0a6874e83db328c65b812d0d35079e31885348047007c0118084839b04e413984cd18a104be09781cc83b7101c22081da83c32bec15982d305c1011627e804483bf231c56188e483b3331457d41d58752101414841d3919e14520e8c03d12dd073661781bc835b27544eb8732831f1f4c2da859b15bd05e64d08be682a702c420041518b02153a066c42709a603343e088a2828f10b415d88ee824f049c5cd413390e6049e69d812715e504a66518128825b328c4974129996e25f4293412795e2349c37f88f6823b2c0478985310239049679c85bf0455048e5788715098e184c57b411f946e1a7451340fb8a6e196a066cea9084e3ac422f84d280cf195c468400180022bfa008c785133900060008b0300222c044c48a9b0dea1d0439e8ade802300045818aff002203344cf8b2f00cd033657f800100222e22033c81d097d0046033801115fa22ec57f886680cf2bec6244049839a09ec0244011802200045818b01153603ec1d286f500022c0c3a0873d15be2bfa008c00101f60e940088b8915fd004608f80fb027200041d28aff019a135408a8b03118e009c57c827315fa0e441c78af1002219fc065837703da0a7c040820100ce0d54240873d15bd047e57d8aff10e103ee0008b0301f6231c57f40fb81f600045818b0113121e2c3a0873d15fe2b7a08ecf171e72239c1fa868907ce0eb208acb03158603360668b0281fb04e41398463121600e427040fb80022c0c07d8545097d03ee07d802715f200440008b0315fe032409c827308c6231c1ba84d515861e3c53782b303da314468e842d0076219c07e83770f22215a07ecafd171103ee6248afa80132af4004409b9d7a3afc2a08367123a078404d40e384f62112066c8c706e9032e15582a91602197454d841881932c0c4638995085102fe3688e9d1026301c1fd832711560eb426384f48143353c6a881df03c207641af409b88de1c5a04acf410a79024e13c8c8a812325ac2d4857e80cb12cc12f402d946e331a00bc32f052500562c983be800f3d043404001901a13ec0138af915fa2bfc4b3802d000216840ad825b000e2c0400a897516da0ccc43c827303de22740c1859f09d2138c24884870b8e0e9c41987030ba60adc099879110ee1ee4536803f0b0e158c1338017146e113c5168a33035a198c32f886303a2258c62882c3159619bc032401795fa00fc3be802715f209cc580898102b6005c0e181cf039620bc0c7820d0b1e197c155831b12c60a8410c811480cb093c0a94015800e2c040138af90002096c0ad8afd09f6060c27484e3196200fc1bb8791002a00b427d802715f22bfc0038b01000232c443b8791007e09cc2cf80b50b8e07bc44e85a102b601940138af915fe0004139859f016602d42c480bd15f9019600b8afd08c6105200bc98112ce2e4c37486eb0aed005651b844f0cc605e432f4007800213ec57e88bb1961000657e84fb004e2be4578827303de03f400a8b01096e005c00883770552000448885ad00ca0ccc19a84311352171449f845d0266121c628888f085a0d4c00382f080cb2bf458082a906ee12dc5118155141e24fc447400195fa0054580802715f207bc57f83b7004e2be4000801709f6004400a8b0101fa07bc1398afd15fe))) (q (q (ReplayFast.packedGroup 6 0x138c2748af1047e07847208ca30cae34a41df86c5080235d446087c30fc635fc67e8f1104ea00bc5288ed115fe3d0457a8f230fe636340ac8d951a76107c0dd8b9518ea0acc0a58257053e082c1e042b39d2a319411486d11d5209b4147889311462b4c5d48817065e3ce438d8c1718021c12147c4cd013a188464a420b851a16342f541e584762bec3668e570042085c276813516b22bc40f08e411946195c69483bf0d8a10046ba88c10f861f8c6bf8cfd1e2209d47688f411e46006467c8ea903ca3aa411d8afb063e2bc467c80190d9a395c010821709da04d45ac81e11c82328c32b8d29077e1b142008d7511821f0c3f18d7f19fa3c445288ed11e823c8c0ad8245048229ac69d8db9021a023c20f8c19115a2e5463a820b1d2a0d441a6828e83cb0acc7548cf900360064001823b15f61b3472b8021042e13b409a8b5909c613a4578823f03c2390465186571a520efc36284011aea23043e187e31afe33f4788802f1da22bfc7a08af51e461fcc6c681591b2a34ec20f81bb18022e5463a8c371d2a31941058229189e1b446d08da30db21e9c685897311460792159cdb918322e5463a82a71a76107c456820b186e3a52153c13908c61562147c791164909b672088e104da150412f426d9c822384105825f1e22105c449425795fe2b7a11fcafb14a22bcc024835f04f6056c2318057066a02dc03f8359059e134421682a305621d6c0e582d1061a0dfc173423b95fe21c211bc25704d9085e57a8af9042e1acc61941858da21b1c0c2421795f22bd410b86a715fe0b2c5eb873715bd085e5788c4915f6200a106c69d146e0a3c60686510dce196a105c1db183a01020f0caff10cd076e72088e1008222c412f41c195fe21c20dfcafd129622d42da815d091d05e654e8179151906d61cf836c831b0cb40ed416184ea2bcc1e2890b02de05b40a74135986e2bf2010c02115e9040e35985070fd500e65798463063e013401c81e11351030e57887d30b4e1a9c51b80c319ba196438f830281872bc4292860681572a4c1828322804302ac5818c79004102ae5818545097e2bcc01081350272030c58180ab15e2189411f82450f9e1ce411b810316022bfc11d88c7169a2bec2dc8ae518a20a9a055c791160600840b08afd117213bc34780ab15fd0586579810316020aa458180210f9e1ce41a28139089215144ff835b047606c425f8afb06f21bd40e182f3031a0c8a081c8ff004102ae57e8a9d0af202ac56f40c380422c0c63c80c2819b11dc58140c39606008406687cf0e72169c2a2816115e2030c30681b500422c0c39c816115e2030c3fe87ed0d4e04d42a288ff16021f3c1548aff047606c45978a6d097e2d341bc89450f2213943278ab511360e2408141b595fa22e4255851f18610586066880304762bea066c021160631e4066802116061ce40da8afe819b2bfc01088ff160214c45798b0303823c4c651897d196e053432b891f0d8a10046c68d751afe3654193839307d234f409687391e46219c720846702c2328c4be8cb7029a195c0e0891f0d8a10046c68d751afe3654193839307d2219c7208467004223fc58085311e2634f45798f230416328c4be8cb7029a195c0e0891f0d8a10046c68d751afe3654193839307d22c0c4338e4108ce259c01085a7118e28a447f8b010a623c4c69e85450e723c8c353887918620c1c74a86f50ac203342248323034620b43c840cd9a4e06fc7248895019a0aa421d811c819b3d044388afb11c21b3476880cc84172bc469488d302b60fb472488950f12082c7a08ed104762bec47086cd019905866db862517ae26bc1728af11a52058474a8e4911a6082c2b087ab0d063d041148ea906e1082e16e82e8838304d401041998ade1d520b3c5750ea9054e3ee836282330a8c1b24115869224741b3846e81d7268c03540bf9e623ccc46b89fb19b9024e57984630382024c2ef4021901a0082058c89b068102ae3a0838111ea1dca037caf10fba0d2a010c3910a622c0c57f8ed11d2a36e47918ca30cae312457d8e570d9a0e3c7898af500423d040378af11a4e1f741df86c5080202c4720851d0fc6158405f869d10f221dc075891f18322e5463282290da2204c1fd83ad07ce1a0479c8ea917522b4c451854514da229432780ab0e2902fe74a8c491cae2bec3668db91946195c0378d27077e1b14200838f15ea02c4720851d0fc6158457880211e823c4c1c885311da22bfc7918d3d083e3aa443c80eb123e30641d580be81d7162416940b195fe219a037caf901d609d4581838f15ea2bf41c88aff196202c43c8887910ee2cb408a806f0daa0c1a037cb0315ea2cb42248c4915f60aa45f9880315fe231c1ba820b0dea135408c832302362cb41058c4915f62bfc46385a9189615145148a6d059a30243248291027a01bc6718a78822b259c57f40b196062bd457f81150b1212fa010c0eb16062bd46248afb15fa0e441548af908760e6c0108af10d3a02c408ecaf10fba312457d8aff118e16a44b38b2f0a8a28a45368a0d08fe24ca058caff10cd00861c88b0318922bec7548af901d6008422c838b08760b5413a838f15ea3c4c3668e5715fa0aa42988aff118e3b4474a8db91e46328c32b85b702ce35d40588153023a2bfc433411d9c822fcc28e821711261f8c2b087fb0da2204c08e8b0315fe) (ReplayFast.packedGroup 6 0x121c52886cd1cae00f437f8b011d523b4457f84ed1e8213a42718b5915ea39045ca80f90fc631d40208121008e312457d86cd1cae2bd4010821715fe031c65181350032036407a88bf0cae1b142008e4101f21f8c63a8b01096e0e3401e869d1d520aa47898ed109da3d042da805f026a0c7c4d587370225017e00e87fb0da2057c56988a3150e3192023cdb9004a212c20f8d3b1352011613a8a51071a0aa42318693035234740c6840903ae017c0238045161a1fdc1b78bc88243312457d86cd1cae2bd4010821715fe031c65181350032036407a88bf0cae1b142008e4101f21f8c63a8b01096e0e3401e869d1d520aa47898ed109da3d042c48121026a0aa418f8112824300743fd86d102be2b4c4518c65186e3a52089c97500420cd457f89670b5228a43c880bd00620be207cc51d0f8636e43f9899c81ef193c36b40f596020aa425b8449110a00bc21840d9826a085c00c8b0100422d6467e40c7826a085c0108af5007a1f7457f84e909c62d64579827b18922bec11f8a5102c2015c2c480c7066a26a40718843086213f409e8295145e010c43b8adf07321cbc32784e5140e1b3a063c021042e2d6409a8019160233f2020ce571c822e5458085311e263c8c4708041113e3a541148184803b2c043ee8541098e0ea4292881080332bd401e87dd0042085c7688aff09da3d045ac81351e46328c32b8a370cba031c57d8e570d9a2944089869d0dfe07840a98e41025e363426681a11a4e22fc0378bdf0a1a0c0c362899d0e2a010c38884010f861f8c00c8335092206a464a8ea91a76107c2a48c03172a365463a87fb003a048406c897515fe2ab419e833f09161e4447682f91046051a06cce9518ca228c5698425024a3ac474e88e1097a30446dc401d818e2bec3668e570042085c276811303c239046518657034222fc362840115ea2bfc01e812f133a1f0c3f186ff1a4e04d4528865d146e1a74181871100320cd40d48d3b083e15245ca8c751d521f74286804302a62f7c38a8ed11e823c8c3c880bd00a228bc1228db91096238412f8c371d2900660638afb0d9a395c010821709da044c0f08e411946195c0d088bf0d8a100457a8aff007a04bc4ce87c30fc6197451b869d06061c443ee850d0086054c5ef87151a4e1bfc09a8a511da23d0427484e316b23c8c67e8f1100320a7c0d48d3b083e15245ca801d15f61b34791804b063e01b407b80f501f218740ff8e950ac2319411486d110260f641d683cb0d023ce45d48ad31d52228a00ecc7504c63aa43fd86d110260f641d683cb0d023ce45d48ad31146319461b8e948033008410b8b59026a2bd42768aff007a044c0978cfd1e22031c57d86cd1cae07847208ca30cae068445f86c5080226743e187e30cba28dc34e83030e221f74286804300de349c6c681530dfe3b447a08f230c121e4443b8adf023e083452d852f1a761a8420f8db90a92212c5ca88e118ea049c57d801900360074025831f0c220364036412784c6308475482571aea049c46141a988c604e44d48ba68343085c0108af509da2bfc01e8113025e09d40f08135018e2bec5288b59005e06a414f88c90b5e15bc535828d106226b42c381a115c6009426d41a9817a0cd40a5ca370d3a21e43048641026a2bec0178021017a02dc3c8828f029600bc13a8135004206a40c48baf0f2106a63c8887915be02f45d78609016e120c0d4813d0d4214020a5c07f03b104be4ab858915bd044e09a8021018e2bec5288af5007a1f7410b8aff09d2138c5ac8af3047e0584037858902260cd44d480e3151232940218a6d0d462102089caf5004204d410b8b5909c613a4063823f15f62bcc02b846304f6294401e865d146e0f1409c830102ea09040de807f06061e440ee812f03b1031e57f8870807b008410b84e909c62d6409a8af104762bec528802f007a008409a821716b2138c2748af1047608fc57d802f14a21b3472b8ca30cae34a41df86c508023b4457f84ed1e822bd479181e11c82031c2438335092210c45358ea9022609d460581371e2235d446087c30fc6071c11d8afb0d9a395c010821709da04d45ac84e309d22bc411f81e11c82328c32b8d29077e1b142008d7511821f0c3f18d7f005e031c2188c0b1e2209d42488a51066a29ac08982b71d523b4457f8f4115ea3c8c67c831f054e34ec20f8c450c0a2e5463a814b1d2a076c4ad8db9135621e40c541c79126071c24381e116b2082c3db814a838f3a540dd8561172a1fec63286d111462b4c5d4881707b20eb41e586811e72305c6288589185500f658084b705520e3422483cf08862d04442840908622a2414684a500fe0f5c1ed80ad085a00f4025830f06fe078c21984c28377328c32b83bf0d8a23046bf8021183236e43f98159041e06ea0c5c73714d9052e19e833f164a1e42063c021042e13b409a8b5909c613a4578823b047e07847208afb0d9a395c65186571a520efc36284011da22bfc7a08af51e4635d46bf88c10f861f8c0f2814b1b72009460c8b9518ea30dc74a826d04ea13340178a5102b604e4231805704a608dc0e38023039e062c0ca81930fee0a3403f829105620464063836f05cd09b669d841f1d5209b4456856516fa36546c682b38b1230aa12bc89f0769082e57f89570b12095a0a5c1e504762bec3668e570042085c276813516b2)) (q (ReplayFast.packedGroup 6 0x29440258013073e0b5422c8045001a2bfc0b28af4808b2c0425b806b087603ac59c8c4912ca14b419a80b70bba0f6c03f831680272bfc57a85891d52004c15b8ade80272bd43658021026a00c401e8aff00261fcc6dc8ca314a2012c0068165118e1cc45618b2316020aa40228051117e2bc437f8d2700be34ec20f8c031aea31145be86570d8a1afc2008c1907d20e34298858902f23a547898c491e823b4479184fd051a000c433824280bf004c010803d026a2944025803115fe2bd402287f3065216243f98299017202f2028cb01005e1124442828c808b008409a803115fe2bd400681651602012c463873115862c8c19a80de802700340108135006200f402580450026008409a803115fe2bd400681651602012c463873115862c8c19a80de8027004c3dd4045801a008409a8031009631240228af10d4e17e2025caff15f216d457a87cf0b1229ca024c04915e500f66248afa80630034010847d0932126c01e8aff15ea023c0188275011a115461b835680630e0c0288af1001a00846248afb007a023c0b0869d15fe09d409a847d0912125402f809916022bd427484e3093615143c88afb085a2b7c27b813d07fa080424189df08160ea405e8611009600c41bf80d500da0304445408f801a2bd457f8589097e0144578800d011e2bfc57a858904e22b7a047caf50042003457f8589118e05e409a805115e2032c24c847d011e01e41bc81b0811f2bcc6248afb08c6015c0108aff001a2b0c463847d0912125402f8099085a1e4417082b90fa9017e57a805115e21f74010803d15fe312457d800d1982262454d806f0cba05940b0869d023e196c43b86dd165a06644534051804200f409a8c4915f62944006849b0912125424c847d005e017c0828051026a008400684990912126c6248afb14a200f4017805f020a023c0068021198204d424d8c49007a138c274823f15fe219c57a8a9b00be12643ee814b0cba1d040cc408f98922bec006802115ea04d424d803d09c613a411f8aff005e262454d8275118e023c5478877015a23ec1c080bd01b22b7a056c021026a00342448c4900be125457d849b192a3c8c660803d15ea138c274823f15fe231c01781591a7626244338d291cae39046ba81bb172a1b341778ca30cae019c36280f90fc631d4047804f15362a3c55e87911d52107c6c68d7f1b2a031c6dc83b111c2227c1148275015a21dc2d785b301b202f2056c5f5085a3b447a085fb1452174c74a8b2512a63a7415482a30e3208ac78882910c22300456983e3175e0dfc5d4844f088a084c40b8b9b11862bfc4638ed10bf628a474a8b250f3608cc15587ad11020fc2028cb01015a0aa42248050820b09d462881371512238a06cc43d1851031e4c48aff118e16d439086b30bea1bc4081408f801a2bd457f873d0e822b7a02fc021026a003424c849b189200f457d802f15ea2bfc528849508fa059458082a908922214544828d00fe02b43c8886717e501460f089be809f2a4455a8a8e8087296c3a5403d801a2bd401e842b15fd00f657c800d15ea1ce46248afb10060f14578816917ae2bfa00ec347031d00665a38af3193a053a006c135004200640068b0115ea0e3401e81f100861c7457c8aff0d662f5a001caf50fba1a7475e8ebf003a248c48e8003063e00c414981450682113c17b4043807a07c409a8019001a2c04010838d096e2bd457982810e3a10d40f98af908622bfc3e785b51892013c5ec8afb06d22bc201ec135003200345808021071a1c92006c019026a00847918ca30cae00f45ae8afb1cae1b345288aff1da200340b084cd04ea1c740f7860b0ab60e341d18f411e222a2457a8043026a00845ae8afb14a200f400c800d0e3a0e8c54481ef005e0a3c218824705360d6c251807f021a10b41a78b250f21010e5788d27117e099c51b8d110dfe1c8c32e81530d8a26747208a270682196c38a840101f2119437387e31a76107c2a48b9518ea010c32e871d071a07bc266855b04ea0cd4086808f09461e741718cff08ea23ba021c4fd00863aa42ab8c65186e3a52006c021007a04d45ae8afb15fe294402f800d03e207e41928af5052a01442c480c71855003657f800d15ea162461540c78c122bc4579827b08c626a4185813d09ca2b7a03bc79d0209010e57d8f3104c60f4c5d8400d80be008401e813500322d7457d8aff15e62bd42c4806f0c12003402f8af500de008401e813500322d7457d8aff0b12182457887dd15e629443538b15046a0b240218077066a26a40718ca4801b0034009407789461e7425b84f880bf00640108135007a2d740228aff15ea1624615404595f631a412e8af300ee08fa009caf304f629444d4824901c62a22006caf10cba28dc3ee827b001a004c19a80b707f21e741248bd519fe0112023ca5106bd01163b0817513d501064a98a330ead00f657a803d15fe1f9a01ecc4915f62be457a8aff0b6a200c578806f190e21da00cc1350042328c32b821716b2138c274803d00322c0406386ff18922bec06c8487066a03d469388bf0d8a32c4020804515ea008410b8019026a031c62480d915f603d465880411946195c45f86c515fe1fcc6dc8c191aea2302022c99d183215246dc89c5083e09140228d3a8083328c32b80c7004204d410b801918922bec06c80f5117e1b142008d27066a) (ReplayFast.packedGroup 6 0x65c4bb404b95fe025401080f9001a2bd402580910b1230aa048cb01071a1c72025c09501f20034010812b012a00840f78ca30cae000c4be8cb7029a1b14694805f08020f8457a8af115e6234c69e82f50c0a0fa46ba867b085e04942d484630b1602540ad8967012603fc61b8e951da203e400680211e46024419a8975189617d4754895312a21ee42b88e410f56228c56984250242204c06083dd079603645d48f1102222e8c02540919946195c001897d196e05343628d2900be10041f08af515e22bcc4698d3d05ea18141f48d750cf610bc09285a908c6162c04a815b12ce024c07f8c371d2a3b4407c800d0d9a008479184a3096e04347888db90506035463281f50da23aa445180b115a6024472b412b96020e3438e41219e623ccc0c0894711ae27ec127844a821b2bd43fa85cd10ed02562308af48123079c5d480910129042e3688813024103e661b8afc812b205c04a40b181aa31944518ad3084a2ffc5fe8eb113620fbc40b80c1026a0f72006c00d000600842768af90b4e1fd457f858b143a259c208869f0a321d0c39d400d828a008409286cd1946195c001897d196e053436284011e46053c27484e315fe3b442d4800d100202c4006815915e902c65808f1315ea14c43f98ea91b72162c40681e10f462d4c1c2863b0216010c36485891d2a390402c86370c66395c53680f90fc61abc0868af11a4e1f7402f8c19172a319405b86d1102603041d683cb01b22ea456988a31d7a3afc38a89210161043678986cd025635d42b888c10da230644098b9501823194086415985662bfa0a0cbfd04dd04ee46f8bfd1da23c8c089822b03ea0502095c7951436131c18f86468227220c23488df177a395a006c00315fe3b4409286cd1946195c4be8cb7029a1b147918d3d02762c047898af50a621b2c754880d03c23a54720812b15e2349c654805f1b7230640a386d1102603041d683cb01b22ea45698d75001a2df43d58113045633dc5fe828312bd044e010814f1da204ec7898f23160214c46518003196e25f469e81451d52203474a8aff03c239040958af11a4e2bd46548db9028e1b4440980c1075a0f2c06c8ba915a6195c0a686c500be30642c482a916b204943d588a30a82224c216811319f9051e32b814d0d8a100402f87c31832119c2b8809f1d7a3afc2a087ab12460a12095c021029e000c57f85a9028a04ec58081e11c82203474a89670b163aa41c6853115ea3c4c69e812d024a2bcc2318ed11946195c4be8cb7029a1b142008f2302b6234c1b58d7500ba03fc00687c30c0a04ac21787ab0ae2228c093413b80062bfc76881250d9a328c32b897d196e053436284011e46056472b880d03c23a54720815f15e2349c51b805f0f861f8c57a8d750d96162403787dd1952003463b8a6d0c1236e45be8b9502761cb4333821511be24d45fe8715045601b40a3415f829e000c57f85a903c239044068e9512ce162c0ac8e571a7a04b40928af308c63b443668ca30cae25f465b814d0d8a1004791815b11a6024c02e87c30fc603fc57a8d750d96003463b8b9518ca01b409588df17fa08ac0a3cad3028310946268136825735d457a895b0cf636e40958d2881ff2bcc6858893028203fc0a382790c6e189a0accaff10e1049e3688ad3024d053e5e08af482972b4c1198136828f1504263842d03a10436451810c828b203457e413787de205c06083ad026b0f2c06c8321000d04ce45180c1021b2b4c08683ac824f2ea425a80db81b603642a1412595f63122090c0c115a60f74086cba901b20f2a082cafb10e1040e29282f081c72bcc0b680e2802b195c00a806681bb22dc24e8766800f3cec00340db9e720f5206ccf39000d03567258894818f3d0437b40c19e820f6205ccf410f5d02de63a8426815b11c4213409f8ac2109a047cc750ff501b663a87fe80bf0a2c35f405d98061afa029c9f715e500e601c8afa80a3014c5794023848e2c0a00dc01b0045012e1fc8b02808b05343c1403d89da06d2018c1ed0251007643c8afe803307ac605400992e20022009ca3b087100360a68d3d0cf214fc5798c4511220b02001c02100261334001801d026a2bfc00680190f8a231c5288031007a06d45788af505b201145788af50fba1a744c48a9b117a1d3432d804b0e7a1d0456f404b8cda013c2f185cf0926174a022cb0101d60cd42ee403d801a00840018aff0026007400c842b15e90066579816f0031007657d8c488007003457a854500263634010800d007a04d40188aff003a2bd40228ca308562c041c684cd0f8a17f407a88bf1aea35fc6ca87910cae247c0258db918321b142008af110ce390407c8ed118920cd47548531055212dc7898a511e823c8c56f80bd00ba02e40018e950b5604cc04f404b8042004c01e800d15ea2bfc63c804582c2200c57c8af10b6a1ce42cc401d801a008401e8aff0026262400e8c49008a2bc451b869d023e21e452d887715ea2a6c3ee865d165a066456f8af1132619442978302808b00340098135007a00840188045189209d457f801d0f8a231c528802f051e2bd40258c43173e17ac04680db01ba10b42818790809726242da87210d661ce44f385f50de2013c55e8102808b00f4010800d00262bfc00e842b15e900760b08803078a2be45788169003900f66248afa802700c409a8021007a)))) (q (q (ReplayFast.packedGroup 6 0x21dc50e8a190362254c4a288c7165e2bd457880090096000c0108b2d05b2013c07d405396022bd421d82a90239012e61b8afc808b07bc1398c88800b2bc451b869d1679000e57a8005004200346518657000625f465b814d0d8a26742008f2315fe3b4461b85a912ce0b1c57e8e9503de012c02a8aff10e22bfc57a800500b2014c57d800315ea001457f82c7001a3634651897d196e05346dc804504fa34a451b86ff0d3a054c42586791a7604e4139815b08c6156403b404595f61b340018c371d2a32c47208e571946195c4be8cb7029a1b14006899d18322e5463284010f861f8c0258af5000a2bfc16389670b523b4479188df17fa02441158ad3084a052c46180451e623ccc46b89fb083617c42378b531736043c006802103de36340018b87017e04fc58481cd1aea04a2022ce57000600846588e4111be2e5457d86cd1946195c4be8cb7029a1b14006899d08021f0c3f18053009630dc74a8afd1da21334791804500563af475f85411e220bb41c68a6f055211244df829080ab2c047898531076e33f42e98335066625443dc879110e221e4720837315f6395c02687c315e2349c3668db90fc61bfc1f08c1910962e5402a407798421e92030cbfd012208ac085405993560cdc39b8ade80ab237c015405395f61b3472b804b000630dc74a8af5000a328c32b897d196e0534362800d133a36342008af11a4e01bc1338a370dfe1a743ee865d07c20ad4720816b0a922f7c3e184670e2a01140268db9097901364d58337031501165ca8c651da20112025c02115ea000c0028aff058e07bc61b8afd099a151425f81b118922cbc463886714da254c4a287b915f629443c8804b0e7a1abc46380090a8a16a432286f1197e013c09e850b12621f643f88b5310ea081436d817680972c041c68b85096e012c2248373066a32f2025cb0115ea1cf400286af001200340108af10fba13dc327838916d62abc17986cf01562cdc518894e808b237c0a0813a800b001457f4007902e001c025402b88d22ff4048822b024d007674a8bfc800b00ac57a804515ea001400e404596020074010800d008a30dc57e404583de0e3457984cd19fa2cc419a8c49135203f457d40419552010200ecaf905960074157403195e201bc49e400592ce01340188045048a000c0108c3709c613a40068af304e607bc09c84631086070c06b853b00b2124400280530185011657d887080630154010804d186e2bf400681ef15e604e4266827304120734231803109220cd46248039036500c6010800d1d5236e4001804d186e3a5457e81e11c823b4427184e903de00ac69e897d196e328c67e8f1100a62bc469381470da235d40018021009a30dc74a81e11c822bcc006897d196e328c69e812d15ea01146c68af109421eac57e8ed109c613a40f781cd00563c8c0188d3d15e62bc4693896112be0e5c1158eb115a604dc4d882331d7a3afc050811480ab2bec624405395e609cc48581ab08c62bf40f78139099a08240e6815b092e33cc0288053085a072c0e782b105460dbc0838b0c809b013457d8870809b00ac57a800d15e609cc485802103de04e42668209186e2bf438e855b00460e3414f833500d22554126804d001a00840f784cd12aa30dc57e855b15e609cc23181cd03c201540ad849719e609542168193032a197c3c8405595e201bc27c84b914d90136126887f16662bc445e8a370cba33fc29284ac8057008402a8af5001a00ac030849b092a16a4579846300ee2bcc23189890a8a231c24d84950b5204e42668273039a06c459785f50412035c0d9887715be254c596817502b60134329804f197e196c57881bd157a167203bcaf90c4a1ce45ee8af113b6035a030cc4915f500ae0308b010a8a008423e8495099a026403b8af308c6219c010849b092a003409c84cd04e607340d8868d085a1e443dc802b10ad01de43782cb14d901866248afa80ab2bd402a8af500ee02542a280ad001a2bcc139890b004207bc6448139099a231c4b385a9145206ac2318989153615145978c3714da21dc05e86530e7a0cd4030806900a60fdc126815b02ce341a056caf919ea29c204acc3715f901de6248afa80ab01dc04a8af308c62c042a280ad004212dc1c6800d15e604e426681ef04e607341048c4900a902b643782cb14d9025661b8afc80ef312457d405595e609cc09c808b03660cd401c400d80062bfc2d4800d0b1606c45618b2f12ce2bb443b8055100215440e9822f15be0b3450a86710c921e343a88af480ab003457f8021118e312457d896715e6015457f800d02ca2bd202acb01071a23ac15c8b208097031c05c83ac801b0034010839f012a246c61b8afc801b2bfc04a802101f200340258055025e2bd202acb01071a1c72025c09501f20034010804b16020e3438e404b812a00840f78095004203e4006804b071a1c72025c05515ea01bc2c48609009619743ee800312ce162c00680770042003407c8af3012a049419a82731216008a03bc79d00ee29842ba8d07118a089c62588fd0a961d943b7863c81233aa40564055812a03e4006802101622bcc025812501f2162c04a89670b52056c57a85890042294404881f103f207dc192821f052a01541188609108604f42728ade81232bcc0258125001a025457a8ca908c60242058cb01071a1c72048caf319e6) (q (ReplayFast.packedGroup 6 0x237c5fe809104561b445698045076e013c2c68ea918962d4c75886310bb226c43848714801f003c4384039812a2be402c827315fe000c06481ef001a0054011801b014e00b4438800f88c6133409c81cd071a33f44858335086200e400781d48053025457c805904e62bfc00180c903de003400a802300360064053401b986e16a44b387dd0006032425b82a9132a2afc46384990912006c2a28b2f1452113c224887715be0d745f78399165a24d427b864b0b2e27744844023802a2bc4224800315fe032404a84b705522be400680a70032006e61b85a912ce000c06488c7093212545978a290f2221dc5968cbb1979005657c800315fe032405380951602006c016803715fe00340018b01003621c472b8e411b72328c32b802d1a7a005448f8c19172a029c36684eb0fc6008c2df8f1115f2032476884e309d207bc02c82731b1a025465b897d186e128474a87ab11be2ff4048822b0da22b4c2318139039a12d475480c11d62012c1d687990796036423589b11d7a1e5450d80a1144200a201bca51013100a669386828037000c57c8aff019200340538059012a2bc4014805702b6138c27481ef04e6118c09c81cd134e0a9c00d8085174e10b40e082a30562072c0e7830d020e15ea014caff0052395c43840299c8236e465186571a520efc48f8c1915f2000c57f80c9186e3a5402c8af111a62e5c42587ab110625f465b84eb08ce056c0118b010b7e3c4476880a70d9a09cc6c688df17fa024411586d115a6011415384b50b1a03041d683cb01b211ac11987990d0634f45a98631098e26c47548eb08047000c5808aff19761cf43a08ade801b2be40018aff019207bc014800d00b60252006caf900062bfc06481ef160226040068a370cba01640118511115e05c404a816d086201846dc8ca3005a34f47208b3305ae395c139887f1a4e107c01480a70d9a00da030c39d160100de61b8e951da2328c32b8003160200b469e801509d6247c60c84670b7e3c445ca803718ca237c788884b19f233dc44981f51d521b444518ad300d9008e006800315fe2c04016805915f2025406480a70052008a01bc4691da230dc030402383de09cc2668139121601a4011402995fe000c0648095005212dc57c8059006e025457f8059001a029c00180cb013615144ca80c915f209cc5978a6d056e1cf4272813d099a294448581ae806f14440b681710862037a014caff00062c0465d873d0e822b7a006c0a715f2000c57f80c903de0164139809515e2060c43f802900062bfc0648af100b200dc57c827303de21fc0c185a915fe231c2248003019202544b38545001a28a45978a6d0f221cf4031882d197606742d2403780b2000c57f80c915e2060c57c827303de21fc0538095006e00a2030ce9500c100de0018b0115fe32ec39e874115bd00a60f7827308c6133409c81cd14a21c9403483a3004600a466980370392065456b40a795fe2bec438409b8006343c2278003132a343c43c8a3b1462029a036cb011e2216fc25a8ba900cf030406c83cb0759016657f886700b1016e1c6872480b3030c579800301362bfc06487dd0d3a295c65180671a7602546dc8967187600842d486cd00b63aa47688c370f223a54001899901620e94651865709d6247c60c8e4108ce00b45808f130d3a1bfc06a8d27083e212c02c405b80062bcc57f8c3b0d9a16a40618ca300ce390404a809b005a2c0415480c915f207bc78987dd0d3a1bfc52b8d3b144e0a1c43887911cae016c2d48967076e28a202dc5d105f62abc02d831b02060b0c2638e951da201b427484e301a501b66dc8ca30cae247c60c8b9509d6119c632806d0da23aa44518ad3009e26c47588bfd11be212c096841f017e349a02cca0710e2395c5ca8c65016e1b445e9871500b103565808449105a068c2d240d383de2c04266822516ca0ea4445826918a1030e579800301362bfc2aa854515bd02fe0d3818704a1029e2d488770f221f7400185550a0a2cb456f856f014e18d4319857d0cca154a058c7b90e7502b623480b700561b4474a88130d8e04ca025c22b15a602dc75886d10542012a04dccb115e22bfc056809b012a000c61d8af90032032204dcaff10ce2bc457f8003186e3a545798c3b0d9a39046dc8ca30cae019c48f8c19160221c472b8b9518ca13ac23385bf1e223b440568d3b1a52107c6c680951aea221c1d888df17fa024411586d115a612d406083ad0796036423582331186026c4d88ea91d6100660f78cfd076e294400c8335189613f43dc8372815b2bfc04a800315e621e42a280c915e2295c53686af054a1cf423d8a6502362daa055c62f02a10266579816f0601025661b8afc80ef197432d405991be2ff44518eb115a626c4027c46b09ce030402783ac80ab289c43c859080a72f8456f404f879614c406c404b896a11ac06d40218c862e1c1a1400d953a000c4ca854501a61cf456f400395ea000c010804b001a13b457c804f0b4e1f3c579845b09da10dc50e8411107a0422027caf50042000c02584ed058e2bfa025c04b0042000c1cf800d009e2bcc3a48af90b4e28746248afb075e2bc43e98bd90406207c305404f8096000c57f804f0ff20f243058c7915e9013e57f804b0042000c1cf8af91236219c6248afb143a0db4029804b000600841cf8af91236312457f8afb06da) (ReplayFast.packedGroup 6 0x18e579870d0e010086579869d1002295c33b8acb127202ec01081c505fa1cbc52c822d0b0501860248b0100b232c445d405f95fe21c202ccaff0209015e580838d0d3a00a438a852d0cd6113c0fd405386fe03c2028c753183d012e52481631965012661b8afc807711b401d402f9b1a34ec5788d27005e319c25e404790e22bea022c0ef007500de01b8044807700ec18f8c5c808b30dc57e404194de32b2018caff147216f4578886912ce0b144638b011536197452288210ed224ec132873d0d2e108c65f80310526010457d885e8083160455e873d0d2e159c32e839f0e1e278c15c89f5120a14843eb870b0fe206da018c03115e100e659689c0806f2c0c1cf891a806314a4369402195e61a7452b8020805f22dc69d8af315e2349c37f8c6717e900a6206840f0cd6342a011c00d00062bd401184ed01922bfa011c00300462bd40648afe8047008c0068029072a07bc25b802f02fa05ec218808a805f0034014806b15fe00ba014c029073e0032014c02915fe2bd4018858900062b2c0068b01006e2c0457f8af500621624615403795e60ebc578806f12722a2c52c883b0fa900c6001802303de1d1c006802915fe2c0457a871d007a11644c08af1146e317c4f7803100062c044c08af5001a00f45788c5f13a2008c16c87dd15361434292897b0aea0cc40dc819e80632bcc0b982730fd20ac429d402f95f621c2014cafb1891008e61b8afc803b003450e400b8f0a002a00dc0dd0f0900360068af4803328244ad4015914608ac363801c801f2b4c00d400d801a2bfc00787350e6e2b7a007c00f16022bfc0118003019200343e785b500322bc43538bcd076e005457f801915e2003400187cf0b6a266c35383d110f2175c15b802304f22f5c0648029121610c2014caff0daa000c00c8af1001a1a9c3e783d10b6a21e42c887ed043617d43768a0312a6154c064800f1602008c5e68cfc804730dc57e401995fe003400c86bb0d7a008c39b8a6c80471aec35e85d680332bfc00680190e6a1cdc56f40198f2200a4579800d15fe16d40f080030192003c58080150f9e0f4413c8bd7186e2bf45da80230daa00644ed8bcd071a000c4cc8afd04ba2c0425b82a915e611242d28cbd02360dbc3dc8649036204f427f8b8318aa070a014c9ab0019005657d8c48801f003457f8003130200a457f800d001e1aec35e818b0bad003e0068aff00061cfc57980c9001e2ed43458015186e2bf401185b50f9e2f3467e402995e201bc353851310ee2e3c36a8adf13c2261a00cca6d10f1005657d8870801f003457f8003001e16242a68ade801f006400a800f001a2bfc00180c90b6a00a40178037006100be00a802910060062014c01515e600343e78aff0082000c4c085b50436259c017800d15fe00a439a873715bd00a657f800d0daa146c0068aff0f9e005457983450032276c36a800312ce003c06485b5179a2d1403980390c9a261c09e802880732bfc5368878805f2bc403786a70dda144c51b865d10ee05ac5c786d5111229b416f80730fda19344c38aa319ba272c58789310ec6251411c891480532944266860300a1006657f8afb10e100560068aff0e7e000a007c00d15fe16d457e894b15fa00545e88afd16022ab40018981043615e43e7870702ba0ab42fb800f0be218d426c884d04461efc4c8401580062c044c0821b15fa15e43e7870702ba0ab42fb85e90c6a13644878990801f2bf45568614801b003c00a8aff000603240068589012a0064578893915bd006600c8caa8037109409b401995e6015c57c802f02b6097413d800318d22944071804706b201241f988430ad20a5c544843100fe0a441f281cb039e13a408c4015801a2bfc0018589002a266456f4015801a2bfc0018589002a2bfc00685891855005600a801915e224e456f401995fe000c064809516020aa4006800f15f2112400c8afb01ea00a200ccb010cee295c56583eb107d00560018aff001a162400a800d15fe231c5468003012a2c0415480c90b122b2c224832316ca046c207805317d61f2200acaf112722b7a007c00f0006003457f858912722b7a007c095001e0aa457f8003019212dc5788449002a22140068af90032006c0118029896e0e345b283df0949008e4b385a9066a25d42188cb10579006e57d887080330aa400180c90892162c4b385a91016219c463852314522bec47484b7110a0e340a484310f2220da00acaff001a05940018af1001e032404a8af9003632c400c400f95fe00345808165000616fc788897d196e328c32b814d0d8a34a402f84011b7230641f48af10b16259c2c485a9012a2be475480bb001e2bcc69e815b11a631ec217801b0d9a008c74a8ed1196239043d5809f0da221c472b88df17fa08ac7588ad308c6024c00a80ff1361008e580858900062b2c45a8aad15be239416d865311b6282c062401b95f621c200ac4b508d6019a007c3130a7226f2006ccb1001a2be40018aff0192029c02c809510e207bc1398045039a29444d3816f01ca06a43c880a506210036011801515f2000c57f80c9001a029c0f7805904e6025400d800f00723c4c72080a70d9a2be40018aff019200346dc8ca30cae32dc4be814d123e30646c680291a4e0ad40118b97097a044c441809500b209cc0f78015003613ac2338c371d2a3b4434e88711cae))) (q (q (ReplayFast.packedGroup 6 0x2c0451b800b1536262467f8c5f099a0b5406583770062261401481ef14a213b4524827904960e9c50f8a1300c60dea015c07d005500a6267816b05760dec014403795fa294427680eb066a288a016cc4915f50026004880d15f9002657f800b00122c04044873d0e822b7a004c02d006e002201dcaff10cd00de65888ba8013002c000800900162bfc39e874115bd002657f838315e600245978aff118e0334578869d0dea2a5c0d887dd0bda251407b85d680672bfc438402d98922bea015c9a500530ff449481311935002e57f800115e6002c0268878804b04c4051402186fa111c2718064801f07bc621802c801700a4010800b006e36e47688aff000234ec579803315e2349c37f869d0cba28dc43889b705d62bec72b8785133a13ac36687e31832012c7208b95004a1f945ef816b0e2a003c0008d3b0066349c4db8af315e21bfc175800b1b1a00946ba8887006e00843f28a370d3a19740b582610e2220946dc8785133a306457f88711cae012c7208b9515f61b3427587e300523c8c58181ef00923b440228c2104c63aa45be88df0bda02b402a8c4a801f32dc01788df08d202440078bfd186e3a52007cf230456003c4d88ea91d6100966dc800b000234ec0198d27136e2bcc57886ff05d61e144ce8c1900422bfc01b88711cae1a740258e41172a259c57d86cd09d61f8c51b804900523c8c58181ef1da200ac0008af3006e00840198af10d3a012c57f896710e22bec51b865d00162c0c01484cd009200940f783770fba01bc45e80770b52176c2f687db0e22312c574873b01da23243c8898d181a1df459486e30dbe18b42c6809d00760762015ccb7005e237c3ee88bd0b5220345e985ed01563a544b98c4b005601561db8f108067002c581802900022bcc02480251e4600840f78d8d006e36e47688aff1a76096c0218cb712ce127445b801b133a13ac60c887115f6395c23986cd0096390445d8b951e22011c26d803304f234a463385a9101a02ac0c88e9512e600ac46f83b11aea221a023ca51007e096c1bb805514d500ce0108a37008e2bfc0008af316060124014802512ce00fc12d81ef06ee136c02b8083019e1f742d48637020201c407383090f2221dc01980bc80af000457980490052009412d8b0309b609a457f8043009607bc4388afb14a200b4274825d00b6000457980490052009412d8b0309b600dc0108a370cba2bfc023887115f6010c02588bb03de29444b3803f0556015c57f898d10f2013a02bc11f10f21bc42ea828914b61e4455485a9009e24c415b8b5301ce163402b405b8f22014e01f83770efa261459282f30522258c0d2819b0262055a025caff10cd011e0008af315fe2c0c0248029004a010c35b86af009d010e13a807b171a2944023402d807e096c1bb8055070d00a601b800115e6008457f802d15e200fc12d898114ae2c0c0f7804906ee219c43c80431876012c0298b93122e1e4411e865f053a016c61d803f04b60ddc12080550051016e4dc842d00b20e9c15b804e80b3020c57f896704b6136c06785a9009e18dc03882b701ce015e1848a2a80ab020418481e9019d014e0008af315fe00dc02480211606010c43c86af009f2bfc52c89670b52312c53685e11871012e01b800115e62bfc5818049004230ec52b8867005a2bc412e803f04b626040f783770096000457980370092008457f8b030086259c43c81ef0d5e09ac52c85c70ba629b42f08c3880972e4c48b8791047a197c14e831d0636012c06884b1098a12a42538335005227c404b8c1e808700b4578825b03de02bc13a807b0a0200a402340219606002c0f7804906ee00dc6dc8ed1000234ec5798b011e260aa425b804315e2349c37f89b705d613ac3c2899d1832013c7918cfd0a62016c7548333066a32c4720846700a61b3401080831892395c5ca80ad11be00bc61b8cb700ce0d4a010cb0116060aa41bb8aff004226143c8405398922bea027c0570d9a00dc0008af31b72002c69d80490086349c4db8af10dfe0bac3c2899d183213ac5808f1316063b4457f88671c82119c02c805f1cae2e5402a85411d52023c368804f0106138c27482a906ee019c05482190422203c4b1805315b5013e65b802f11be11a400a8ad3009e26c47588bfd186e3a5202ac00115e600dc024804315e22bfc433837716020aa434e8a57160612dc3c8838d0bde113c14381ad00a9019e046827503de2b3c0438155090e081a030cb01096e27a443d893e80bf2bfc438405980922c0458181ef00b5015e57d8aff10e1010e0218b01196222ea021cafb1891002e0008af302b2002a014c98106ee29ac0fe86b880430e341d48ce1143e10b427e828d10ce263a005c049160201640058af1196222ea005c00115e6012457f8037160230dc0108b030a6234ec0308d27136e17cc3c2805f1d52010c02c86cd1d2a3c4c6dc8057149e00a40058c191aea2302005c00b1cae0cac2398f231da215c4368881301820eb41e580d917522b4c4518c65172a32c4720405795fe00847918b010a6234ec69389b70be6002c72b8ea915e61a744008e951e262c0c768806300ae019c69d8d27136e17cc3c28d751181019e60c832b08e615c4368881301820eb41e580d917522b4c4518c65172a219c720402996020e3434e84b7055200a402b82210a5a0f1c386844f17c5) (ReplayFast.packedGroup 5 0x2bc434e89891536219c0b2865d10f233a4016826510ee2cb43ee8a7b0009001e4068afd00022bcc5978011000e1abc027400780160024014801916022bf457f898919d2001c05980b50a8a02f2003c00b165e2bfc0008af3001200ac00c8b01000e2bf40f7879114a20ddc578803f04b6219c4c48047001e2dec23e80130556137c027401395fa1df40f78af104b6261417c835500f20a440408025125a0bfc515401195fe002c597800115e60024015800703de1e44433844f002202cc05a854501790046528837715e200fc12d8aff008e198c4dc805901c1001e00c800b1602262451b8c5f00522bfc0008af30d3a21e443b8b2d1536001c4da827f00262d44004802b0f76047c52d86f114c233fc32e89670ae6229c452813d0dba1bbc379801110ea188c2e3892b0b0223d430f8205052609a413b833b0a160afc3b5801502fe180444c844d0312104c125849507f900563c882ab10fa22cc34840118c72005a003c01900162c044c48a9b19fe2bfc014800110ee219c53088271056135c01582ab0f2228dc00487bb18be3c4465b8f231b723b440038afd14a20ddc12d803f04ba0bcc0d281890ea601441d384e9093211f426d807904d2014a003c6cd1d2a2bcc4338e4110e2395c37f88b71a76006c6938c6700ba30645ca8c650d3a1e4457e8377130a262451b887910ee2cb43e587e3023e296c3788a9b118e059449b802f11be3aa404886d11c82395c45b8d3b002230645ca8c6515e600bc46f8bfd002a3ac45698ba9000e150411081430245001e57989b1119a001c0a98594803300ac00c880d15e22bf401d88ba803320340188f13005600ec298800915fa0ddc15488bb0f222614670802b0d9a3a540008af3005200ec72080331cae36e437f8cb7116e34ec00d8d2718ce017460c8b9518ca1f2c3f18f231da2224c754857111461b4456988131752036405c83ad018e3cd446689b11d622ff446f8d750031008657e82a9096e0ddc1c68021089e2ac42d6852d121a2e0420481550106127c246835301e623cc03a836103be081c068403180022bcc0058b2f15fe00ec463869d00120e34010802b13122a6c51b816516521e4443b87bb099a2cb449b80310c8a013a018c13d13c6102420383b307721a4418f831b01a21a32016c38d099a29bc3dd879100422bf41bb84b7055226146568155010603a424c835310da021c03a836108aa09dc570402b98922bea014c80d001200b401b800b1602262401e8af1146e317c57e8a5101960ddc16a839f00022bcc0f784cd00622614014817d02f6268c1d38431005500a6004839f005a00f40008af315e21a7457e82d9006e)) (q (ReplayFast.packedGroup 4 0xc5430540098012003450e8005001a13b41658bd70e6e2b7a004c00d000e2bcc00282d5087e00d2003c0230b6a2bc42cc82cb0e6e2b7a002c00301922bfa000caff00022be401382c715e50006002800b000231e4579400580162bfc0028007160200243c8886710f221dc08b841d15f90026002800b157e2bfc463800f000e2c040008af314ae2654578869d050e155443380090f2221e443b8adf083a00e414f8afd09820ddc065806110f6261400f8083079a259c2c38858801f2bfc57d8870800f0004579800b000a0a9454d8aff15be23543a08982800b00141bb8c3715f9001657f8867001e00fc002844f0f220bcc155800b0012001c05780430439003e002844f000e00ac004800b15fe2bc451b8a3d16020e340078a9d0f2221e443b87bb140e0c645968a9916a2325413a88710f2215cc56f84e5027a314412c8200801f28dc5808a3d0041001661b800b15fa00240038275015e00ac528807b171a2bc4065800516020e342668a6f096e2bfc4338791130a21e443b8b2d00022bcc34e88c70052003c4b38afd096e268453f83070b82161c1e185c91205003e674800f005a010453b88e501062182007caff10ce001c057802b005200240058a8d19d200b2002c02b00162bfc014800115e600240038275015e2bf4528807b171a) (ReplayFast.packedGroup 2 0x2bd4000800318922bea001c00300462be2001caff0006001400684ed003a2ba443c894c8007001c0068003160200141ca83af15e6008c3f340038f9e002457e857900062ab40df864d0b762b7a004c5b5001a001400584ed0b460022005c0090b6a1f3c011800d16fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000080080000000000a000000000000080044020000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000080080000000000a000000000000080044020000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000080080000000000a000000000000080044020000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 77, 86, 90, 103, 157, 159, 203, 215, 235, 250] 0x40008000080080000000000a000000000000080044020000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
